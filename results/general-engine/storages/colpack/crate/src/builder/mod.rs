//! Builder of the colpack family: every table of the schema (table id order), every column of it (column order),
//! read whole-column from the workload's flat sources through `crate::sources_flat` (by table id and column id),
//! each column encoded by its declared type (`encode`) into the slots of the family's part template: per table its
//! layout slot (part 0 for the first table, holding the layout of the whole store; an empty part for the others),
//! then every column's fixed slots by type class, then a nullable column's validity slot (empty for text). The
//! declared types come from `crate::schema_exec` at run time; the generated `crate::whole_schema` states the shape
//! of the schema and that the store's relations are the database's tables, so the text names no table or column.
use vstd::prelude::*;
use crate::gendb_abi::OwnedPart;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_entry::layout::{owned_parts_view, owned_part_view, PartView};
use crate::gendb_entry::sources::{Stores, StoresView};
use crate::gendb_entry::{sources_bound, sources_ready, storage_parts};
use crate::gendb_entry::storage::{represents, stored_relations};
use crate::spec::types::{Column, SqlType, TableSchema};
use crate::spec::value::{Database, Row, Val};
use crate::schema::schema_spec;
use crate::whole_schema::stored_type;
use crate::exec::relational::schema::{view_schema, view_table_schema};
use crate::sources_flat::{column_slice, flat_table, flat_bound, nullable_column_slice, lemma_nullable_column,
    lemma_flat_table_unique, slice_value, table_rows, ColumnSlice, TABLE_COUNT};
use own::iface::{KIND_DATE, KIND_INT32, KIND_INT64, NO_PART, column_held, table_held, layout_of, tab_base, width,
    column_of, col_kind, col_pos, col_scale, col_valid, col_ixs, col_ixlo, col_ixsp, col_ixpp, column_vals};
pub mod dict;
pub mod encode;
pub mod ints;
pub mod keys;
pub mod own;
pub mod plain;
pub mod plan;
pub mod plan_data;
pub mod small;
pub mod sort;
pub mod text;
use encode::{LayoutEntry, BuiltIx, built_ok, full_view, grows, prefix, col_ok, enc_vals, opt_val, opt_len,
    lemma_enc_vals_extend, lemma_enc_vals_prefix, lemma_col_ok_grow, lemma_view_prefix, lemma_prefix_trans};
use plan_data::{Plan, KeyCols, TableEnc, ColEnc};
use dict::row_in;
use sort::TextOrder;

verus! {

// ------------------------------------------------------------------------------------------------ the schema

/// Every table from `t` on has at most 1000 columns.
pub open spec fn narrow_from(s: Seq<TableSchema>, t: nat) -> bool
    decreases s.len() - t,
{
    if t >= s.len() { true } else { s[t as int].columns.len() <= 1000 && narrow_from(s, t + 1) }
}

proof fn lemma_narrow_from(s: Seq<TableSchema>, t: nat)
    requires narrow_from(s, t),
    ensures forall|u: int| t <= u < s.len() ==> #[trigger] s[u].columns.len() <= 1000,
    decreases s.len() - t,
{
    if t < s.len() {
        lemma_narrow_from(s, t + 1);
    }
}

/// The schema's shape as the builder uses it: every table flat-stored in the sources, at least one and at most 1000
/// columns per table, at most 1000 tables, every column of a stored type.
proof fn lemma_schema_ok()
    ensures
        schema_spec().len() == TABLE_COUNT,
        TABLE_COUNT <= 1000,
        forall|t: int| 0 <= t < TABLE_COUNT ==> #[trigger] flat_table(t),
        forall|t: int| 0 <= t < TABLE_COUNT ==> 1 <= #[trigger] width(t) <= 1000,
        forall|t: int, c: int| 0 <= t < TABLE_COUNT && 0 <= c < width(t) ==> stored_type(#[trigger] column_of(t, c).ty),
{
    crate::whole_schema::lemma_schema_shape();
    assert(narrow_from(schema_spec(), 0)) by (compute);
    lemma_narrow_from(schema_spec(), 0);
    assert forall|t: int| 0 <= t < TABLE_COUNT implies 1 <= #[trigger] width(t) <= 1000 by {
        assert(schema_spec()[t].columns.len() >= 1);
    }
    assert forall|t: int, c: int| 0 <= t < TABLE_COUNT && 0 <= c < width(t) implies stored_type(#[trigger] column_of(t, c).ty) by {
        assert(stored_type(schema_spec()[t].columns[c].ty));
    }
}

// ------------------------------------------------------------------------------------------------ one column

/// The slots of a column of no rows, by declared type.
fn encode_empty(data: &mut Vec<OwnedPart>, col: Column) -> (e: LayoutEntry)
    requires
        old(data)@.len() < 0x0fff_0000,
        stored_type(col.ty),
    ensures
        grows(old(data)@, final(data)@),
        col_ok(full_view(final(data)@), e, Seq::empty(), col),
{
    match col.ty {
        SqlType::Text | SqlType::Varchar { .. } | SqlType::Bpchar { .. } => {
            let ghost d0 = data@;
            let e = encode::encode_text_empty(data);
            pad_text(data, col.nullable, Ghost(d0), Ghost(e), Ghost(Seq::empty()));
            e
        },
        SqlType::Numeric { precision: _, scale } => encode::encode_numeric_empty(data, scale, col.nullable),
        SqlType::Int8 => encode::encode_plain_empty(data, KIND_INT64, col.nullable),
        SqlType::Date => encode::encode_plain_empty(data, KIND_DATE, col.nullable),
        _ => encode::encode_plain_empty(data, KIND_INT32, col.nullable),
    }
}

/// The validity slot of a nullable text column, unused (its NULL is a code): an empty part.
fn pad_text(data: &mut Vec<OwnedPart>, nullable: bool, Ghost(d0): Ghost<Seq<OwnedPart>>, Ghost(e): Ghost<LayoutEntry>,
    Ghost(vs): Ghost<Seq<Val>>)
    requires
        old(data)@.len() == d0.len() + 5,
        prefix(d0, old(data)@),
        enc_vals(full_view(old(data)@), e, vs),
    ensures
        grows(d0, final(data)@),
        enc_vals(full_view(final(data)@), e, vs),
        !nullable ==> final(data)@ == old(data)@,
{
    if nullable {
        let ghost d1 = data@;
        data.push(OwnedPart::U8(Vec::new()));
        proof {
            assert(prefix(d1, data@)) by {
                assert forall|i: int| 0 <= i < d1.len() implies #[trigger] d1[i] == data@[i] by {}
            }
            lemma_enc_vals_prefix(d1, data@, e, vs);
            lemma_prefix_trans(d0, d1, data@);
        }
    }
}

/// The key index of the integers `v`, the values `vs` of a NOT NULL column (`keys::build_index`); `None` when the
/// index checks fail.
fn index_of_i64(v: &[i64], Ghost(vs): Ghost<Seq<Val>>) -> (r: Option<BuiltIx>)
    requires
        vs.len() == v@.len(),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Int(v@[i] as int),
    ensures
        r matches Some(b) ==> built_ok(b, vs),
{
    match keys::build_index(v) {
        Some((lo, sorted, starts, perm)) => {
            if lo < i32::MIN as i64 || lo > i32::MAX as i64 {
                return None;
            }
            proof {
                keys::lemma_kindex_vals(lo as int, sorted, starts@, perm@, v@, vs);
            }
            Some(BuiltIx { lo, sorted, starts, perm })
        },
        None => None,
    }
}

/// The key index of the integers `v` (I32), the values `vs` of a NOT NULL column.
fn index_of_i32(v: &[i32], Ghost(vs): Ghost<Seq<Val>>) -> (r: Option<BuiltIx>)
    requires
        vs.len() == v@.len(),
        forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == Val::Int(v@[i] as int),
    ensures
        r matches Some(b) ==> built_ok(b, vs),
{
    let n = v.len();
    let mut w: Vec<i64> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            w@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] w@[k] as int == v@[k] as int,
        decreases n - i,
    {
        w.push(v[i] as i64);
        i += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] == Val::Int(w@[i] as int) by {
            assert(w@[i] as int == v@[i] as int);
        }
    }
    index_of_i64(w.as_slice(), Ghost(vs))
}

/// Column `c` (declared `col`) of table `t`, all `n >= 1` rows, encoded into its slots (`narrow`, `text`: the plan's
/// encoding choices of the table; `want_ix`: the plan asks for a key index of this column).
fn encode_column(stores: &mut Stores, t: usize, c: usize, col: Column, n: usize, data: &mut Vec<OwnedPart>,
    narrow: bool, text: u64, want_ix: bool, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Result<LayoutEntry, QueryError>)
    requires
        old(data)@.len() < 0x0fff_0000,
        1 <= workers <= MAX_WORKERS,
        flat_bound(old(stores)@, db),
        flat_table(t as int),
        c < schema_spec()[t as int].columns.len(),
        col == schema_spec()[t as int].columns[c as int],
        n == db.tables[t as int].len(),
        n >= 1,
    ensures
        final(stores)@ == old(stores)@,
        match r {
            Ok(e) => grows(old(data)@, final(data)@)
                && col_ok(full_view(final(data)@), e, column_vals(db.tables[t as int], c as int), col),
            Err(e) => e is WorkerFailed,
        },
{
    let ghost rows = db.tables[t as int];
    let ghost vs = column_vals(rows, c as int);
    // NULLABLE-BEGIN
    proof {
        lemma_nullable_column(t as int, c as int);
    }
    let (s, valid) = if col.nullable {
        let (s, v) = nullable_column_slice(stores, t, c, 0, n, Ghost(db));
        (s, Some(v))
    } else {
        (column_slice(stores, t, c, 0, n, Ghost(db)), None)
    };
    // NULLABLE-END
    proof {
        assert(opt_len(valid, n as int));
        assert forall|j: int| 0 <= j < n implies #[trigger] vs[j] == opt_val(valid, j, slice_value(s, j)) by {
            assert(rows[0 + j] == rows[j]);
        }
    }
    match s {
        ColumnSlice::Int32(v) => {
            let ix = if want_ix && valid.is_none() { index_of_i32(v, Ghost(vs)) } else { None };
            let e = encode::encode_i32(data, v, KIND_INT32, valid, ix, Ghost(vs));
            Ok(e)
        },
        ColumnSlice::Date(v) => {
            let e = encode::encode_i32(data, v, KIND_DATE, valid, None, Ghost(vs));
            Ok(e)
        },
        ColumnSlice::Int64(v) => {
            let ix = if want_ix && valid.is_none() { index_of_i64(v, Ghost(vs)) } else { None };
            let e = encode::encode_i64(data, v, narrow, valid, ix, Ghost(vs));
            Ok(e)
        },
        ColumnSlice::Numeric(v, scale) => {
            let e = encode::encode_numeric(data, v, scale, narrow, valid, Ghost(vs));
            Ok(e)
        },
        ColumnSlice::Text(offsets, bytes) => {
            if (text == 1 || text == 2) && valid.is_none() {
                proof {
                    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i]
                        == Val::Text(plain::src_text(offsets@, bytes@, i)) by {
                        assert(vs[i] == opt_val(valid, i, slice_value(s, i)));
                    }
                }
                let e = encode::encode_text_plain(data, offsets, bytes, text == 1, Ghost(vs));
                return Ok(e);
            }
            let ghost d0 = data@;
            let o = TextOrder { offsets, bytes, base: offsets[0], rows: n as u64 };
            let e = match valid {
                Some(vb) => {
                    proof {
                        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i]
                            == if row_in(vb@, true, i) { Val::Text(o.value(i as u64)) } else { Val::Null } by {
                            assert(vs[i] == opt_val(valid, i, slice_value(s, i)));
                        }
                    }
                    encode::encode_text(data, o, vb, true, workers, dispatch, Ghost(vs))?
                },
                None => {
                    proof {
                        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i]
                            == if row_in(bytes@, false, i) { Val::Text(o.value(i as u64)) } else { Val::Null } by {
                            assert(vs[i] == opt_val(valid, i, slice_value(s, i)));
                        }
                    }
                    encode::encode_text(data, o, bytes, false, workers, dispatch, Ghost(vs))?
                },
            };
            pad_text(data, col.nullable, Ghost(d0), Ghost(e), Ghost(vs));
            Ok(e)
        },
    }
}

// ------------------------------------------------------------------------------------------------ one table

/// The entries `es` of the columns of table `t` stand in `ents` from `base` on, eight per column, and each encodes
/// its column of `rows` in the parts of `data`.
pub open spec fn table_built(data: Seq<OwnedPart>, ents: Seq<u64>, base: int, es: Seq<LayoutEntry>, rows: Seq<Row>,
    t: int) -> bool {
    &&& es.len() == width(t)
    &&& 0 <= base
    &&& base + 8 * es.len() <= ents.len()
    &&& forall|k: int| 0 <= k < es.len() ==> #[trigger] ents_at(ents, base, k, es[k])
    &&& forall|k: int| 0 <= k < es.len() ==> col_ok(full_view(data), #[trigger] es[k], column_vals(rows, k), column_of(t, k))
}

/// The eight entries of column `k` from `base` are `e`'s.
pub open spec fn ents_at(ents: Seq<u64>, base: int, k: int, e: LayoutEntry) -> bool {
    &&& ents[base + 8 * k] == e.kind
    &&& ents[base + 8 * k + 1] == e.first
    &&& ents[base + 8 * k + 2] == e.scale
    &&& ents[base + 8 * k + 3] == e.valid
    &&& ents[base + 8 * k + 4] == e.ixs
    &&& ents[base + 8 * k + 5] == e.ixlo
    &&& ents[base + 8 * k + 6] == e.ixsp
    &&& ents[base + 8 * k + 7] == e.ixpp
}

/// `ents_at` survives appending entries.
proof fn lemma_entry_at_grow(n1: Seq<u64>, n2: Seq<u64>, base: int, k: int, e: LayoutEntry)
    requires
        ents_at(n1, base, k, e),
        0 <= base, 0 <= k,
        base + 8 * k + 8 <= n1.len() <= n2.len(),
        forall|i: int| 0 <= i < n1.len() ==> #[trigger] n1[i] == n2[i],
    ensures
        ents_at(n2, base, k, e),
{
    assert(n1[base + 8 * k] == n2[base + 8 * k]);
    assert(n1[base + 8 * k + 1] == n2[base + 8 * k + 1]);
    assert(n1[base + 8 * k + 2] == n2[base + 8 * k + 2]);
    assert(n1[base + 8 * k + 3] == n2[base + 8 * k + 3]);
    assert(n1[base + 8 * k + 4] == n2[base + 8 * k + 4]);
    assert(n1[base + 8 * k + 5] == n2[base + 8 * k + 5]);
    assert(n1[base + 8 * k + 6] == n2[base + 8 * k + 6]);
    assert(n1[base + 8 * k + 7] == n2[base + 8 * k + 7]);
}

/// `table_built` survives adding parts and entries after it.
proof fn lemma_table_built_grow(d1: Seq<OwnedPart>, d2: Seq<OwnedPart>, n1: Seq<u64>, n2: Seq<u64>, base: int,
    es: Seq<LayoutEntry>, rows: Seq<Row>, t: int)
    requires
        table_built(d1, n1, base, es, rows, t),
        prefix(d1, d2),
        n1.len() <= n2.len(),
        forall|i: int| 0 <= i < n1.len() ==> #[trigger] n1[i] == n2[i],
    ensures
        table_built(d2, n2, base, es, rows, t),
{
    assert forall|k: int| 0 <= k < es.len() implies #[trigger] ents_at(n2, base, k, es[k]) by {
        lemma_entry_at_grow(n1, n2, base, k, es[k]);
    }
    assert forall|k: int| 0 <= k < es.len() implies col_ok(full_view(d2), #[trigger] es[k], column_vals(rows, k), column_of(t, k)) by {
        lemma_col_ok_grow(d1, d2, es[k], column_vals(rows, k), column_of(t, k));
    }
}

/// Push the eight entries of `e`.
fn push_entry(ents: &mut Vec<u64>, e: &LayoutEntry, Ghost(base): Ghost<int>, Ghost(k): Ghost<int>)
    requires
        0 <= base, 0 <= k,
        old(ents)@.len() == base + 8 * k,
    ensures
        final(ents)@.len() == old(ents)@.len() + 8,
        forall|i: int| 0 <= i < old(ents)@.len() ==> #[trigger] old(ents)@[i] == final(ents)@[i],
        ents_at(final(ents)@, base, k, *e),
{
    ents.push(e.kind);
    ents.push(e.first);
    ents.push(e.scale);
    ents.push(e.valid);
    ents.push(e.ixs);
    ents.push(e.ixlo);
    ents.push(e.ixsp);
    ents.push(e.ixpp);
}

/// Every column of table `t` (declared `cols`) encoded into its slots, its entries appended to `ents` (`ixn`: key
/// indexes asked for the leading `ixn` columns).
fn encode_table(stores: &mut Stores, t: usize, cols: &Vec<Column>, data: &mut Vec<OwnedPart>, ents: &mut Vec<u64>,
    narrow: bool, text: u64, cenc: &Vec<ColEnc>, ixn: u64, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>)
    -> (r: Result<Ghost<Seq<LayoutEntry>>, QueryError>)
    requires
        old(data)@.len() <= 8_100_000,
        old(ents)@.len() <= 8_100_000,
        1 <= workers <= MAX_WORKERS,
        flat_bound(old(stores)@, db),
        flat_table(t as int),
        t < TABLE_COUNT,
        schema_spec().len() == TABLE_COUNT,
        cols@ == schema_spec()[t as int].columns,
        cols@.len() <= 1000,
        forall|c: int| 0 <= c < cols@.len() ==> stored_type(#[trigger] cols@[c].ty),
    ensures
        final(stores)@ == old(stores)@,
        match r {
            Ok(es) => {
                &&& prefix(old(data)@, final(data)@)
                &&& final(data)@.len() <= old(data)@.len() + 8 * cols@.len()
                &&& final(ents)@.len() == old(ents)@.len() + 8 * cols@.len()
                &&& forall|i: int| 0 <= i < old(ents)@.len() ==> #[trigger] old(ents)@[i] == final(ents)@[i]
                &&& table_built(final(data)@, final(ents)@, old(ents)@.len() as int, es@, db.tables[t as int], t as int)
            },
            Err(e) => e is WorkerFailed,
        },
{
    let ghost s0 = stores@;
    let ghost d0 = data@;
    let ghost n0 = ents@;
    let ghost base = ents@.len() as int;
    let ghost rows = db.tables[t as int];
    let n = table_rows(stores, t, Ghost(db));
    let w = cols.len();
    let ghost mut es: Seq<LayoutEntry> = Seq::empty();
    let mut c: usize = 0;
    while c < w
        invariant
            stores@ == s0,
            old(stores)@ == s0,
            flat_bound(stores@, db),
            flat_table(t as int),
            t < TABLE_COUNT,
            cols@ == schema_spec()[t as int].columns,
            w == cols@.len(),
            w <= 1000,
            forall|k: int| 0 <= k < w ==> stored_type(#[trigger] cols@[k].ty),
            n == rows.len(),
            rows == db.tables[t as int],
            c <= w,
            1 <= workers <= MAX_WORKERS,
            d0.len() <= 8_100_000,
            prefix(d0, data@),
            data@.len() <= d0.len() + 8 * c,
            base == n0.len(),
            n0.len() <= 8_100_000,
            ents@.len() == n0.len() + 8 * c,
            forall|i: int| 0 <= i < n0.len() ==> #[trigger] n0[i] == ents@[i],
            es.len() == c,
            forall|k: int| 0 <= k < c ==> #[trigger] ents_at(ents@, base, k, es[k]),
            forall|k: int| 0 <= k < c ==> col_ok(full_view(data@), #[trigger] es[k], column_vals(rows, k), cols@[k]),
        decreases w - c,
    {
        let col = cols[c];
        let ghost d_before = data@;
        let want_ix = (c as u64) < ixn;
        let e = if n == 0 {
            let e = encode_empty(data, col);
            proof {
                assert(column_vals(rows, c as int) =~= Seq::<Val>::empty());
            }
            e
        } else {
            let ctext = col_text(cenc, t, c, text);
            match encode_column(stores, t, c, col, n, data, narrow, ctext, want_ix, workers, dispatch, Ghost(db)) {
                Ok(e) => e,
                Err(x) => {
                    proof {
                        assert(stores@ == s0);
                    }
                    return Err(x);
                },
            }
        };
        proof {
            assert forall|k: int| 0 <= k < c implies col_ok(full_view(data@), #[trigger] es[k], column_vals(rows, k), cols@[k]) by {
                lemma_col_ok_grow(d_before, data@, es[k], column_vals(rows, k), cols@[k]);
            }
            lemma_prefix_trans(d0, d_before, data@);
        }
        let ghost l_before = ents@;
        push_entry(ents, &e, Ghost(base), Ghost(c as int));
        proof {
            es = es.push(e);
            assert forall|k: int| 0 <= k < c + 1 implies #[trigger] ents_at(ents@, base, k, es[k]) by {
                if k < c {
                    lemma_entry_at_grow(l_before, ents@, base, k, es[k]);
                }
            }
            assert forall|i: int| 0 <= i < n0.len() implies #[trigger] n0[i] == ents@[i] by {
                assert(n0[i] == l_before[i]);
            }
        }
        c = c + 1;
    }
    proof {
        assert forall|k: int| 0 <= k < es.len() implies col_ok(full_view(data@), #[trigger] es[k], column_vals(rows, k), column_of(t as int, k)) by {
            assert(cols@[k] == column_of(t as int, k));
        }
    }
    Ok(Ghost(es))
}

// ------------------------------------------------------------------------------------------------ build

/// One column of the finished parts is held: its entries stand in the layout from the table's base `base_l`
/// (`ents` from `b`), its encoding in the data parts.
#[verifier::spinoff_prover]
proof fn lemma_column_built(ps: Seq<PartView>, data: Seq<OwnedPart>, lay: Seq<u64>, ents: Seq<u64>, b: int, base_l: int,
    e: LayoutEntry, rows: Seq<Row>, t: int, k: int)
    requires
        ps.len() == data.len() + 1,
        forall|i: int| 1 <= i < ps.len() ==> #[trigger] ps[i] == full_view(data)[i],
        layout_of(ps) == lay,
        tab_base(ps, t) == base_l,
        0 <= b, 0 <= k,
        b + 8 * k + 8 <= ents.len(),
        forall|j: int| 0 <= j < 8 ==> #[trigger] lay[base_l + 8 * k + j] == ents[b + 8 * k + j],
        col_ok(full_view(data), e, column_vals(rows, k), column_of(t, k)),
        ents_at(ents, b, k, e),
    ensures
        column_held(ps, rows, t, k),
{
    let vs = column_vals(rows, k);
    assert(full_view(data).len() == ps.len());
    lemma_enc_vals_extend(full_view(data), ps, e, vs);
    assert(lay[base_l + 8 * k + 0] == ents[b + 8 * k + 0]);
    assert(lay[base_l + 8 * k + 1] == ents[b + 8 * k + 1]);
    assert(lay[base_l + 8 * k + 2] == ents[b + 8 * k + 2]);
    assert(lay[base_l + 8 * k + 3] == ents[b + 8 * k + 3]);
    assert(lay[base_l + 8 * k + 4] == ents[b + 8 * k + 4]);
    assert(lay[base_l + 8 * k + 5] == ents[b + 8 * k + 5]);
    assert(lay[base_l + 8 * k + 6] == ents[b + 8 * k + 6]);
    assert(lay[base_l + 8 * k + 7] == ents[b + 8 * k + 7]);
    assert(col_kind(ps, t, k) == e.kind);
    assert(col_pos(ps, t, k) == e.first as int);
    assert(col_scale(ps, t, k) == e.scale);
    assert(col_valid(ps, t, k) == e.valid);
    assert(col_ixs(ps, t, k) == e.ixs);
    assert(col_ixlo(ps, t, k) == e.ixlo);
    assert(col_ixsp(ps, t, k) == e.ixsp);
    assert(col_ixpp(ps, t, k) == e.ixpp);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i][k]
        == own::iface::enc_value(ps, e.kind, e.first as int, e.scale, e.valid, i) by {
        assert(vs[i] == rows[i][k]);
    }
}

/// The finished parts (the layout `dir + ents`, then the data parts) represent the tables of `db`.
proof fn lemma_built(ps: Seq<PartView>, data: Seq<OwnedPart>, dir: Seq<u64>, ents: Seq<u64>,
    es: Seq<Seq<LayoutEntry>>, db: Database)
    requires
        db.schema == schema_spec(),
        crate::spec::typing::db_wf(db),
        db.tables.len() == TABLE_COUNT,
        ps.len() == data.len() + 1,
        ps.len() <= usize::MAX,
        dir.len() + ents.len() <= usize::MAX,
        ps[0] == PartView::U64(dir + ents),
        forall|i: int| 1 <= i < ps.len() ==> #[trigger] ps[i] == full_view(data)[i],
        dir.len() == TABLE_COUNT,
        es.len() == TABLE_COUNT,
        forall|t: int| 0 <= t < TABLE_COUNT ==> #[trigger] dir[t] >= TABLE_COUNT
            && table_built(data, ents, dir[t] - TABLE_COUNT, es[t], db.tables[t], t),
    ensures
        represents(ps, db.tables),
{
    lemma_schema_ok();
    let lay = dir + ents;
    let tc = TABLE_COUNT as int;
    assert(layout_of(ps) == lay);
    assert forall|t: int| 0 <= t < tc implies #[trigger] table_held(ps, db.tables[t], t) by {
        let rows = db.tables[t];
        let b = dir[t] - tc;
        assert(table_built(data, ents, b, es[t], rows, t));
        assert(tab_base(ps, t) == dir[t] as int);
        assert forall|k: int, j: int| 0 <= k < width(t) && 0 <= j < 8
            implies #[trigger] lay[dir[t] + 8 * k + j] == ents[b + 8 * k + j] by {
            assert(dir[t] + 8 * k + j >= tc);
        }
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i].len() == width(t) by {
            assert(crate::spec::typing::row_in_table(rows[i], db.schema[t]));
        }
        assert forall|k: int| 0 <= k < width(t) implies #[trigger] column_held(ps, rows, t, k) by {
            assert(col_ok(full_view(data), es[t][k], column_vals(rows, k), column_of(t, k)));
            assert(ents_at(ents, b, k, es[t][k]));
            lemma_column_built(ps, data, lay, ents, b, dir[t] as int, es[t][k], rows, t, k);
        }
    }
}

/// The number of leading columns of table `t` the plan asks key indexes for (the first entry naming `t`; 0 when
/// none does).
fn ix_columns(ks: &Vec<KeyCols>, t: usize) -> (r: u64) {
    let mut j: usize = 0;
    while j < ks.len()
        invariant j <= ks@.len(),
        decreases ks@.len() - j,
    {
        if ks[j].table == t as u64 {
            return ks[j].columns;
        }
        j = j + 1;
    }
    0
}

/// The text encoding of column `c` of table `t`: the first column override naming it, else its table's `text`.
fn col_text(cs: &Vec<ColEnc>, t: usize, c: usize, text: u64) -> (r: u64) {
    let mut j: usize = 0;
    while j < cs.len()
        invariant j <= cs@.len(),
        decreases cs@.len() - j,
    {
        if cs[j].table == t as u64 && cs[j].column == c as u64 {
            return cs[j].text;
        }
        j = j + 1;
    }
    text
}

/// The encoding choices of table `t`: the first override naming it, else the plan's.
fn table_enc(ts: &Vec<TableEnc>, t: usize, narrow: bool, text: u64) -> (r: (bool, u64)) {
    let mut j: usize = 0;
    while j < ts.len()
        invariant j <= ts@.len(),
        decreases ts@.len() - j,
    {
        if ts[j].table == t as u64 {
            return (ts[j].narrow, ts[j].text);
        }
        j = j + 1;
    }
    (narrow, text)
}

pub fn build(stores: &mut Stores, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<OwnedPart>, QueryError>)
    requires
        sources_ready(old(stores)@),
        1 <= workers <= MAX_WORKERS,
    ensures
        match r {
            Ok(p) => forall|db: Database| #[trigger] sources_bound(old(stores)@, db)
                ==> represents(storage_parts(old(stores)@, owned_parts_view(p@)), stored_relations(db)),
            Err(QueryError::WorkerFailed(_)) => true,
            Err(_) => false,
        },
{
    let ghost sv = stores@;
    let ghost db0 = choose|db: Database| #[trigger] sources_bound(sv, db);
    proof {
        lemma_schema_ok();
        assert(db0.tables.len() == db0.schema.len()) by {
            assert(crate::spec::typing::db_wf(db0));
        }
    }
    // The plan (data only): narrowing, the text encoding, key indexes; its sort keys are reserved (every table in
    // canonical row order). Checked here against the data: an inapplicable entry is ignored.
    let pl = plan::plan();
    let sch = crate::schema_exec::schema_exec();
    let tn = sch.len();
    proof {
        assert(tn == TABLE_COUNT);
    }
    let mut dir: Vec<u64> = Vec::with_capacity(tn);
    let mut ents: Vec<u64> = Vec::new();
    let mut data: Vec<OwnedPart> = Vec::new();
    let ghost mut es: Seq<Seq<LayoutEntry>> = Seq::empty();
    let mut t: usize = 0;
    while t < tn
        invariant
            stores@ == sv,
            sources_bound(sv, db0),
            view_schema(sch@) == schema_spec(),
            tn == TABLE_COUNT,
            tn <= 1000,
            schema_spec().len() == TABLE_COUNT,
            db0.tables.len() == TABLE_COUNT,
            forall|u: int| 0 <= u < TABLE_COUNT ==> #[trigger] flat_table(u),
            forall|u: int| 0 <= u < TABLE_COUNT ==> 1 <= #[trigger] width(u) <= 1000,
            forall|u: int, c: int| 0 <= u < TABLE_COUNT && 0 <= c < width(u) ==> stored_type(#[trigger] column_of(u, c).ty),
            t <= tn,
            1 <= workers <= MAX_WORKERS,
            data@.len() <= 8001 * t,
            ents@.len() <= 8000 * t,
            dir@.len() == t,
            es.len() == t,
            forall|u: int| 0 <= u < t ==> #[trigger] dir@[u] >= TABLE_COUNT
                && table_built(data@, ents@, dir@[u] - TABLE_COUNT, es[u], db0.tables[u], u),
        decreases tn - t,
    {
        let ghost d_before = data@;
        let ghost n_before = ents@;
        if t > 0 {
            // This table's layout slot: the layout of every table is part 0.
            data.push(OwnedPart::U64(Vec::new()));
        }
        dir.push((tn + ents.len()) as u64);
        let ghost d_mid = data@;
        proof {
            assert(prefix(d_before, d_mid));
            assert(view_table_schema(sch@[t as int]) == schema_spec()[t as int]);
        }
        let cols = &sch[t].columns;
        proof {
            assert(cols@ == schema_spec()[t as int].columns);
            assert(width(t as int) == cols@.len());
            assert forall|c: int| 0 <= c < cols@.len() implies stored_type(#[trigger] cols@[c].ty) by {
                assert(column_of(t as int, c) == cols@[c]);
            }
        }
        let ixn = ix_columns(&pl.key_indexes, t);
        let (narrow, text) = table_enc(&pl.tables, t, pl.narrow, pl.text);
        let Ghost(et) = encode_table(stores, t, cols, &mut data, &mut ents, narrow, text, &pl.columns, ixn, workers, dispatch, Ghost(db0))?;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] dir@[u] >= TABLE_COUNT
                && table_built(data@, ents@, dir@[u] - TABLE_COUNT, es.push(et)[u], db0.tables[u], u) by {
                if u < t {
                    assert(table_built(d_before, n_before, dir@[u] - TABLE_COUNT, es[u], db0.tables[u], u));
                    assert(prefix(d_before, data@)) by {
                        assert forall|i: int| 0 <= i < d_before.len() implies #[trigger] d_before[i] == data@[i] by {
                            assert(d_before[i] == d_mid[i]);
                        }
                    }
                    lemma_table_built_grow(d_before, data@, n_before, ents@, dir@[u] - TABLE_COUNT, es[u], db0.tables[u], u);
                    assert(es.push(et)[u] == es[u]);
                } else {
                    assert(dir@[u] == tn + n_before.len());
                    assert(es.push(et)[u] == et);
                }
            }
            es = es.push(et);
        }
        t = t + 1;
    }
    let ghost data_v = data@;
    let ghost dir_v = dir@;
    let ghost ents_v = ents@;
    let mut layout = dir;
    layout.append(&mut ents);
    let mut parts: Vec<OwnedPart> = Vec::with_capacity(data.len() + 1);
    let lpart = OwnedPart::U64(layout);
    let ghost lpg = lpart;
    parts.push(lpart);
    parts.append(&mut data);
    proof {
        let ps = owned_parts_view(parts@);
        assert(parts@ == seq![lpg] + data_v);
        assert(owned_part_view(lpg) == PartView::U64(dir_v + ents_v));
        assert(ps.len() == data_v.len() + 1);
        assert(ps[0] == PartView::U64(dir_v + ents_v));
        assert forall|i: int| 1 <= i < ps.len() implies #[trigger] ps[i] == full_view(data_v)[i] by {
            assert(parts@[i] == data_v[i - 1]);
        }
        lemma_built(ps, data_v, dir_v, ents_v, es, db0);
        assert forall|db: Database| #[trigger] sources_bound(sv, db)
            implies represents(storage_parts(sv, ps), stored_relations(db)) by {
            crate::whole_schema::lemma_colpack(db);
            crate::whole_schema::lemma_colpack(db0);
            assert(db.tables.len() == db.schema.len()) by {
                assert(crate::spec::typing::db_wf(db));
            }
            assert forall|u: int| 0 <= u < TABLE_COUNT implies db.tables[u] == db0.tables[u] by {
                lemma_flat_table_unique(sv, db0, db, u);
            }
            assert(db.tables =~= db0.tables);
            assert(storage_parts(sv, ps) =~= ps);
        }
    }
    Ok(parts)
}

} // verus!
