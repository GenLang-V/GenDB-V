//! Base-table access by table id and column id: every column of every non-empty table as one whole-column slice of
//! the flat storage (no copy), with the cell reader `cell` proved to return the bound database's value.
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::spec::value::*;
use crate::spec::typing::{db_wf, row_in_table, value_in_column};
use crate::spec::datetime::date_valid;
use crate::schema::schema_spec;
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::source_check::date32_val;
use crate::flat_tables::{TABLE_COUNT, flat_bound, flat_table, is_flat_table, table_rows, lemma_flat_table_unique, column_slice, ColumnSlice, slice_len, slice_wf,
    slice_value, slice_fits};
use crate::gendb_entry::schema_exec::schema_exec;
use crate::exec::relational::schema::{view_schema, view_table_schema};
use crate::agent::values::sql_values::*;
use crate::link::query::{proj, proj_all};
use crate::link::source::lemma_proj_all_index;
use crate::agent::storage_access::key_indexes::*;

verus! {

/// Dictionary codes of a text column, one per row, in the narrowest width the dictionary allows.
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

pub fn codes_get(c: &Codes, i: usize) -> (r: u64)
    requires i < codes_len(*c),
    ensures r as int == codes_at(*c, i as int),
    no_unwind
{
    match c {
        Codes::U8(v) => v[i] as u64,
        Codes::U16(v) => v[i] as u64,
        Codes::U32(v) => v[i] as u64,
        Codes::U64(v) => v[i],
    }
}

pub fn codes_copy(c: &Codes) -> (r: Codes)
    ensures r == *c,
{
    match c {
        Codes::U8(v) => Codes::U8(*v),
        Codes::U16(v) => Codes::U16(*v),
        Codes::U32(v) => Codes::U32(*v),
        Codes::U64(v) => Codes::U64(*v),
    }
}

/// Entry `d` of a dictionary.
pub open spec fn dk_entry(offs: Seq<u64>, bytes: Seq<u8>, d: int) -> Seq<u8> {
    bytes.subrange(offs[d] as int, offs[d + 1] as int)
}

/// The dictionary's entries (`offs.len() - 1` of them) are strictly increasing bytewise (`lex_cmp`): distinct, and
/// their codes compare like their values.
pub closed spec fn dk_sorted(offs: Seq<u64>, bytes: Seq<u8>) -> bool {
    forall|a: int, b: int| 0 <= a < b < offs.len() - 1
        ==> crate::spec::text::lex_cmp(#[trigger] dk_entry(offs, bytes, a), #[trigger] dk_entry(offs, bytes, b)) < 0
}

pub proof fn lemma_dk_sorted_intro(offs: Seq<u64>, bytes: Seq<u8>)
    requires
        forall|a: int, b: int| 0 <= a < b < offs.len() - 1
            ==> crate::spec::text::lex_cmp(#[trigger] dk_entry(offs, bytes, a), #[trigger] dk_entry(offs, bytes, b)) < 0,
    ensures
        dk_sorted(offs, bytes),
{
}

pub proof fn lemma_dk_sorted_lt(offs: Seq<u64>, bytes: Seq<u8>, a: int, b: int)
    requires
        dk_sorted(offs, bytes),
        0 <= a < b < offs.len() - 1,
    ensures
        crate::spec::text::lex_cmp(dk_entry(offs, bytes, a), dk_entry(offs, bytes, b)) < 0,
{
}

/// Distinct codes of a sorted dictionary name distinct entries, and code order is entry order.
pub proof fn lemma_dk_order(offs: Seq<u64>, bytes: Seq<u8>, a: int, b: int)
    requires
        dk_sorted(offs, bytes),
        0 <= a < offs.len() - 1,
        0 <= b < offs.len() - 1,
    ensures
        (dk_entry(offs, bytes, a) == dk_entry(offs, bytes, b)) == (a == b),
        a < b ==> crate::spec::text::lex_cmp(dk_entry(offs, bytes, a), dk_entry(offs, bytes, b)) < 0,
        a > b ==> crate::spec::text::lex_cmp(dk_entry(offs, bytes, a), dk_entry(offs, bytes, b)) > 0,
{
    let (ea, eb) = (dk_entry(offs, bytes, a), dk_entry(offs, bytes, b));
    crate::bridge::equality::lemma_lex_cmp_zero(ea, eb);
    crate::bridge::order::lemma_lex_cmp_antisym(ea, eb);
    if a < b {
        lemma_dk_sorted_lt(offs, bytes, a, b);
    } else if a > b {
        lemma_dk_sorted_lt(offs, bytes, b, a);
    }
}

/// Two rows of one dictionary column hold equal values exactly when their codes are equal (NULL is the code past
/// the last entry; `Val::Null == Val::Null` structurally).
pub proof fn lemma_dk_same(codes: Codes, offs: Seq<u64>, bytes: Seq<u8>, n: int, i: int, j: int)
    requires
        dk_wf(codes, offs, bytes, n),
        0 <= i < n,
        0 <= j < n,
    ensures
        (dk_value(codes, offs, bytes, i) == dk_value(codes, offs, bytes, j)) == (codes_at(codes, i) == codes_at(codes, j)),
{
    lemma_dk_wf(codes, offs, bytes, n);
    lemma_dk_value(codes, offs, bytes, i);
    lemma_dk_value(codes, offs, bytes, j);
    let (ci, cj) = (codes_at(codes, i), codes_at(codes, j));
    if ci != offs.len() - 1 && cj != offs.len() - 1 {
        lemma_dk_order(offs, bytes, ci, cj);
    }
}

pub open spec fn dk_dict_wf(offs: Seq<u64>, bytes: Seq<u8>) -> bool {
    &&& 1 <= offs.len()
    &&& forall|d: int| 0 <= d < offs.len() - 1 ==> #[trigger] offs[d] <= offs[d + 1] <= bytes.len()
    &&& dk_sorted(offs, bytes)
}

/// One stored column of a table as typed borrowed slices (any storage layout the engine reads).
pub enum TCol {
    I32(&'static [i32]),
    I64(&'static [i64]),
    /// Numeric coefficients at the scale given.
    N32(&'static [i32], u32),
    N64(&'static [i64], u32),
    N128(&'static [i128], u32),
    /// Days since 1970-01-01.
    Date(&'static [i32]),
    /// Text: row `i` is `bytes[offs[i] - offs[0] .. offs[i + 1] - offs[0]]`.
    T64(&'static [i64], &'static [u8]),
    /// Text: row `i` is `bytes[offs[i] .. offs[i + 1]]`.
    T32(&'static [u32], &'static [u8]),
    /// Text: row `i` is `bytes[offs[i] .. offs[i + 1]]` (I64 offsets from 0).
    T64Z(&'static [i64], &'static [u8]),
    /// Text: row `i` is dictionary entry `codes[i]`, entry `d` is `bytes[offs[d] .. offs[d + 1]]`.
    Dict { codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8] },
    /// A nullable flat column: row `i` is NULL when `valid[i] == 0`, else row `i` of the slice.
    Nul(ColumnSlice, &'static [u8]),
    /// Text as a sorted dictionary (`dk_dict_wf`) and one code per row: row `i` is entry `codes[i]`, or NULL when
    /// `codes[i]` is the entry count (`offs.len() - 1`).
    Dk { codes: Codes, offs: &'static [u64], bytes: &'static [u8] },
}

pub open spec fn tcol_value(c: TCol, i: int) -> Val {
    match c {
        TCol::I32(v) => Val::Int(v@[i] as int),
        TCol::I64(v) => Val::Int(v@[i] as int),
        TCol::N32(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        TCol::N64(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        TCol::N128(v, s) => Val::Num { coeff: v@[i] as int, scale: s as nat },
        TCol::Date(v) => date32_val(v@[i]),
        TCol::T64(o, b) => Val::Text(b@.subrange(o@[i] - o@[0], o@[i + 1] - o@[0])),
        TCol::T32(o, b) => Val::Text(b@.subrange(o@[i] as int, o@[i + 1] as int)),
        TCol::T64Z(o, b) => Val::Text(b@.subrange(o@[i] as int, o@[i + 1] as int)),
        TCol::Dict { codes, offs, bytes } => Val::Text(bytes@.subrange(offs@[codes@[i] as int] as int, offs@[codes@[i] as int + 1] as int)),
        TCol::Nul(s, valid) => nul_value(s, valid@, i),
        TCol::Dk { codes, offs, bytes } => dk_value(codes, offs@, bytes@, i),
    }
}

/// Row `i` of a dictionary column: NULL for the code past the last entry, else its entry (closed: unfold with
/// `lemma_dk_value`, so proofs that never meet a dictionary column do not pay for it).
pub closed spec fn dk_value(codes: Codes, offs: Seq<u64>, bytes: Seq<u8>, i: int) -> Val {
    let k = codes_at(codes, i);
    if k == offs.len() - 1 { Val::Null } else { Val::Text(dk_entry(offs, bytes, k)) }
}

pub proof fn lemma_dk_value(codes: Codes, offs: Seq<u64>, bytes: Seq<u8>, i: int)
    ensures
        dk_value(codes, offs, bytes, i) == (if codes_at(codes, i) == offs.len() - 1 { Val::Null }
            else { Val::Text(dk_entry(offs, bytes, codes_at(codes, i))) }),
{
}

pub closed spec fn dk_wf(codes: Codes, offs: Seq<u64>, bytes: Seq<u8>, n: int) -> bool {
    &&& codes_len(codes) == n
    &&& dk_dict_wf(offs, bytes)
    &&& forall|i: int| 0 <= i < n ==> #[trigger] codes_at(codes, i) <= offs.len() - 1
}

pub proof fn lemma_dk_wf(codes: Codes, offs: Seq<u64>, bytes: Seq<u8>, n: int)
    ensures
        dk_wf(codes, offs, bytes, n) == {
            &&& codes_len(codes) == n
            &&& dk_dict_wf(offs, bytes)
            &&& forall|i: int| 0 <= i < n ==> #[trigger] codes_at(codes, i) <= offs.len() - 1
        },
{
}

pub closed spec fn nul_value(s: ColumnSlice, valid: Seq<u8>, i: int) -> Val {
    if valid[i] == 0 { Val::Null } else { slice_value(s, i) }
}

pub proof fn lemma_nul_value(s: ColumnSlice, valid: Seq<u8>, i: int)
    ensures nul_value(s, valid, i) == (if valid[i] == 0 { Val::Null } else { slice_value(s, i) }),
{
}

pub closed spec fn nul_wf(s: ColumnSlice, valid: Seq<u8>, n: int) -> bool {
    slice_wf(s) && slice_len(s) == n && valid.len() == n
}

pub proof fn lemma_nul_wf(s: ColumnSlice, valid: Seq<u8>, n: int)
    ensures nul_wf(s, valid, n) == (slice_wf(s) && slice_len(s) == n && valid.len() == n),
{
}

pub open spec fn tcol_len(c: TCol) -> int {
    match c {
        TCol::I32(v) => v@.len() as int,
        TCol::I64(v) => v@.len() as int,
        TCol::N32(v, _) => v@.len() as int,
        TCol::N64(v, _) => v@.len() as int,
        TCol::N128(v, _) => v@.len() as int,
        TCol::Date(v) => v@.len() as int,
        TCol::T64(o, _) => o@.len() - 1,
        TCol::T32(o, _) => o@.len() - 1,
        TCol::T64Z(o, _) => o@.len() - 1,
        TCol::Dict { codes, offs, bytes } => codes@.len() as int,
        TCol::Nul(_, valid) => valid@.len() as int,
        TCol::Dk { codes, offs, bytes } => codes_len(codes),
    }
}

pub open spec fn tcol_wf(c: TCol, n: int) -> bool {
    match c {
        TCol::I32(v) => v@.len() == n,
        TCol::I64(v) => v@.len() == n,
        TCol::N32(v, _) => v@.len() == n,
        TCol::N64(v, _) => v@.len() == n,
        TCol::N128(v, _) => v@.len() == n,
        TCol::Date(v) => v@.len() == n,
        TCol::T64(o, b) => slice_wf(ColumnSlice::Text(o, b)) && o@.len() == n + 1,
        TCol::T32(o, b) => o@.len() == n + 1 && forall|i: int| 0 <= i < n ==> #[trigger] o@[i] <= o@[i + 1] <= b@.len(),
        TCol::T64Z(o, b) => o@.len() == n + 1 && forall|i: int| 0 <= i < n ==> 0 <= #[trigger] o@[i] <= o@[i + 1] <= b@.len(),
        TCol::Dict { codes, offs, bytes } => {
            &&& codes@.len() == n
            &&& 1 <= offs@.len()
            &&& forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len()
            &&& forall|i: int| 0 <= i < n ==> (#[trigger] codes@[i] as int) < offs@.len() - 1
        },
        TCol::Nul(s, valid) => nul_wf(s, valid@, n),
        TCol::Dk { codes, offs, bytes } => dk_wf(codes, offs@, bytes@, n),
    }
}

pub fn tcol_of_slice(s: ColumnSlice) -> (c: TCol)
    requires slice_wf(s),
    ensures
        tcol_wf(c, slice_len(s)),
        forall|i: int| 0 <= i < slice_len(s) ==> #[trigger] tcol_value(c, i) == slice_value(s, i),
{
    match s {
        ColumnSlice::Int32(v) => TCol::I32(v),
        ColumnSlice::Int64(v) => TCol::I64(v),
        ColumnSlice::Numeric(v, sc) => TCol::N128(v, sc),
        ColumnSlice::Date(v) => TCol::Date(v),
        ColumnSlice::Text(o, b) => TCol::T64(o, b),
    }
}

/// Every column of every table: `cols[t][c]` holds rows `0..rows[t]` of column `c` of table `t` (an empty table has
/// no slices).
pub struct Tables {
    pub rows: Vec<usize>,
    pub ncols: Vec<usize>,
    pub cols: Vec<Vec<TCol>>,
    /// `ix[t][c]`: the key index of column `c` of table `t`, when its storage carries one.
    pub ix: Vec<Vec<Option<KIx>>>,
}

/// `r` (rows, columns, key indexes) opens table `t` of `db`: its row count, one well-formed column per declared
/// column holding the table's values, and sound key indexes (what a workload module's `open_stored` returns).
pub open spec fn stored_open_ok(db: Database, t: int, r: (usize, Vec<TCol>, Vec<Option<KIx>>)) -> bool {
    &&& 0 <= t < TABLE_COUNT
    &&& r.0 == db.tables[t].len()
    &&& r.1@.len() == table_width(t)
    &&& r.2@.len() == table_width(t)
    &&& forall|k: int| 0 <= k < table_width(t) ==> {
        &&& tcol_wf(#[trigger] r.1@[k], r.0 as int)
        &&& forall|i: int| 0 <= i < r.0 ==> #[trigger] db.tables[t][i][k] == tcol_value(r.1@[k], i)
    }
    &&& forall|k: int| 0 <= k < table_width(t) ==> (#[trigger] r.2@[k] matches Some(ix) ==> kix_ok(ix, db.tables[t], k))
}

pub open spec fn table_width(t: int) -> nat {
    schema_spec()[t].columns.len()
}

pub open spec fn table_ok(tb: &Tables, db: Database, t: int) -> bool {
    &&& tb.rows@[t] == db.tables[t].len()
    &&& tb.ncols@[t] == table_width(t)
    &&& (tb.rows@[t] > 0 ==> tb.cols@[t].len() == table_width(t))
    &&& tb.ix@[t].len() == table_width(t)
    &&& forall|c: int| 0 <= c < table_width(t) ==> (#[trigger] tb.ix@[t][c] matches Some(k) ==> kix_ok(k, db.tables[t], c))
    &&& forall|c: int| 0 <= c < table_width(t) && tb.rows@[t] > 0 ==> {
        &&& tcol_wf(#[trigger] tb.cols@[t][c], tb.rows@[t] as int)
        &&& forall|i: int| 0 <= i < tb.rows@[t] ==> #[trigger] db.tables[t][i][c] == tcol_value(tb.cols@[t][c], i)
    }
}

pub open spec fn tables_ok(tb: &Tables, db: Database) -> bool {
    &&& db.schema == schema_spec()
    &&& db_wf(db)
    &&& db.tables.len() == TABLE_COUNT
    &&& schema_spec().len() == TABLE_COUNT
    &&& tb.rows@.len() == TABLE_COUNT
    &&& tb.ncols@.len() == TABLE_COUNT
    &&& tb.cols@.len() == TABLE_COUNT
    &&& tb.ix@.len() == TABLE_COUNT
    &&& forall|t: int| 0 <= t < TABLE_COUNT ==> table_ok(tb, db, t)
}

pub proof fn lemma_table_row(db: Database, t: int, i: int)
    requires
        db.schema == schema_spec(),
        db_wf(db),
        0 <= t < db.tables.len(),
        0 <= i < db.tables[t].len(),
    ensures
        db.tables[t][i].len() == table_width(t),
        forall|c: int| 0 <= c < table_width(t) ==> value_in_column(#[trigger] db.tables[t][i][c], schema_spec()[t].columns[c]),
{
    assert(row_in_table(db.tables[t][i], db.schema[t]));
}

pub fn open_tables(stores: &mut Stores, Ghost(db): Ghost<Database>) -> (tb: Tables)
    requires
        flat_bound(old(stores)@, db),
    ensures
        final(stores)@ == old(stores)@,
        tables_ok(&tb, db),
{
    proof {
        assert(db.tables.len() == db.schema.len()) by {
            assert(db_wf(db));
        }
    }
    let ghost s0 = stores@;
    let sch = schema_exec();
    let mut rows: Vec<usize> = Vec::new();
    let mut ncols: Vec<usize> = Vec::new();
    let mut cols: Vec<Vec<TCol>> = Vec::new();
    let mut ix: Vec<Vec<Option<KIx>>> = Vec::new();
    let mut t: usize = 0;
    while t < TABLE_COUNT
        invariant
            stores@ == s0,
            flat_bound(stores@, db),
            db.schema == schema_spec(),
            db.tables.len() == TABLE_COUNT,
            schema_spec().len() == TABLE_COUNT,
            view_schema(sch@) == schema_spec(),
            t <= TABLE_COUNT,
            rows@.len() == t,
            ncols@.len() == t,
            cols@.len() == t,
            ix@.len() == t,
            forall|u: int| 0 <= u < t ==> table_ok(&Tables { rows, ncols, cols, ix }, db, u),
        decreases TABLE_COUNT - t,
    {
        let w = sch[t].columns.len();
        proof {
            assert(w == table_width(t as int));
        }
        let mut cs: Vec<TCol> = Vec::new();
        let mut xs: Vec<Option<KIx>> = no_ixs(w);
        let mut n: usize = 0;
        if !is_flat_table(t) {
        let (pn, pcs, pxs) = crate::agent::workload::open_stored(stores, t, Ghost(db));
        n = pn;
        cs = pcs;
        xs = pxs;
        } else {
        n = table_rows(stores, t, Ghost(db));
        if n > 0 {
            let mut c: usize = 0;
            while c < w
                invariant
                    stores@ == s0,
                    flat_bound(stores@, db),
                    flat_table(t as int),
                    t < TABLE_COUNT,
                    db.tables.len() == TABLE_COUNT,
                    n == db.tables[t as int].len(),
                    n > 0,
                    w == table_width(t as int),
                    view_schema(sch@) == schema_spec(),
                    c <= w,
                    cs@.len() == c,
                    forall|k: int| 0 <= k < c ==> {
                        &&& tcol_wf(#[trigger] cs@[k], n as int)
                        &&& forall|i: int| 0 <= i < n ==> #[trigger] db.tables[t as int][i][k] == tcol_value(cs@[k], i)
                    },
                decreases w - c,
            {
                proof {
                    crate::flat_tables::lemma_nullable_column(t as int, c as int);
                    assert(view_table_schema(sch@[t as int]) == schema_spec()[t as int]);
                    assert(sch@[t as int].columns@[c as int] == schema_spec()[t as int].columns[c as int]);
                }
                if sch[t].columns[c].nullable {
                    let (s, valid) = crate::flat_tables::nullable_column_slice(stores, t, c, 0, n, Ghost(db));
                    let tc = TCol::Nul(s, valid);
                    proof {
                        lemma_nul_wf(s, valid@, n as int);
                        assert forall|i: int| 0 <= i < n implies #[trigger] db.tables[t as int][i][c as int] == tcol_value(tc, i) by {
                            lemma_nul_value(s, valid@, i);
                            assert(db.tables[t as int][0 + i][c as int] == if valid@[i] == 0 { Val::Null } else { slice_value(s, i) });
                        }
                    }
                    cs.push(tc);
                } else {
                    let s = column_slice(stores, t, c, 0, n, Ghost(db));
                    let tc = tcol_of_slice(s);
                    proof {
                        assert forall|i: int| 0 <= i < n implies #[trigger] db.tables[t as int][i][c as int] == tcol_value(tc, i) by {
                            assert(db.tables[t as int][0 + i][c as int] == slice_value(s, i));
                        }
                    }
                    cs.push(tc);
                }
                c = c + 1;
            }
        }
        }
        let ghost before = Tables { rows, ncols, cols, ix };
        rows.push(n);
        ncols.push(w);
        cols.push(cs);
        ix.push(xs);
        proof {
            let now = Tables { rows, ncols, cols, ix };
            assert forall|u: int| 0 <= u < t + 1 implies table_ok(&now, db, u) by {
                if u < t {
                    assert(table_ok(&before, db, u));
                    assert(now.rows@[u] == before.rows@[u]);
                    assert(now.ncols@[u] == before.ncols@[u]);
                    assert(now.cols@[u] == before.cols@[u]);
                    assert(now.ix@[u] == before.ix@[u]);
                } else {
                    assert(now.cols@[u] == cs);
                    assert(now.ix@[u] == xs);
                }
            }
        }
        t = t + 1;
    }
    Tables { rows, ncols, cols, ix }
}

fn no_ixs(w: usize) -> (r: Vec<Option<KIx>>)
    ensures r@.len() == w, forall|k: int| 0 <= k < w ==> #[trigger] r@[k] is None,
{
    let mut r: Vec<Option<KIx>> = Vec::new();
    let mut k: usize = 0;
    while k < w
        invariant k <= w, r@.len() == k, forall|j: int| 0 <= j < k ==> #[trigger] r@[j] is None,
        decreases w - k,
    {
        r.push(None);
        k = k + 1;
    }
    r
}

pub fn cell(tb: &Tables, t: usize, c: usize, i: usize, Ghost(db): Ghost<Database>) -> (v: SVal<'static>)
    requires
        tables_ok(tb, db),
        t < TABLE_COUNT,
        c < table_width(t as int),
        i < db.tables[t as int].len(),
    ensures
        v@ == db.tables[t as int][i as int][c as int],
        sval_ok(v),
{
    proof {
        assert(table_ok(tb, db, t as int));
        lemma_table_row(db, t as int, i as int);
        assert(value_in_column(db.tables[t as int][i as int][c as int], schema_spec()[t as int].columns[c as int]));
        crate::exec::relational::schema::lemma_db_wf_ts_ok(db);
        assert(crate::exec::domain::row_ts_ok(db.tables[t as int][i as int]));
    }
    let s = &tb.cols[t][c];
    proof {
        assert(tcol_value(*s, i as int) == db.tables[t as int][i as int][c as int]);
        assert(tcol_wf(*s, tb.rows@[t as int] as int));
    }
    match s {
        TCol::I32(v) => SVal::Int(v[i] as i64),
        TCol::I64(v) => SVal::Int(v[i]),
        TCol::N32(v, sc) => SVal::Num(v[i] as i128, *sc),
        TCol::N64(v, sc) => SVal::Num(v[i] as i128, *sc),
        TCol::N128(v, sc) => SVal::Num(v[i], *sc),
        TCol::Date(v) => {
            let x = v[i];
            proof {
                assert(date32_val(x) == db.tables[t as int][i as int][c as int]);
                assert(date_valid(x as int - 10957)) by {
                    lemma_date_column(db.tables[t as int][i as int][c as int], schema_spec()[t as int].columns[c as int]);
                }
                assert(crate::spec::limits::date_min() == -2451545) by (compute);
                assert(crate::spec::limits::date_end() == 2147483494 - 2451545) by (compute);
            }
            SVal::Date(x - 10957)
        },
        TCol::T64(o, b) => text_at_slice(o, b, i),
        TCol::T32(o, b) => t32_cell(*o, *b, i, Ghost(tb.rows@[t as int] as int)),
        TCol::T64Z(o, b) => t64z_cell(*o, *b, i, Ghost(tb.rows@[t as int] as int)),
        TCol::Dict { codes, offs, bytes } => dict_cell(*codes, *offs, *bytes, i, Ghost(tb.rows@[t as int] as int)),
        TCol::Dk { codes, offs, bytes } => dk_cell(codes, offs, bytes, i, Ghost(tb.rows@[t as int] as int)),
        TCol::Nul(sl, valid) => {
            proof {
                lemma_nul_wf(*sl, valid@, tb.rows@[t as int] as int);
                lemma_nul_value(*sl, valid@, i as int);
            }
            if valid[i] == 0 {
                SVal::Null
            } else {
                slice_cell(sl, i, Ghost(db.tables[t as int][i as int][c as int]), Ghost(schema_spec()[t as int].columns[c as int]))
            }
        },
    }
}

/// Row `i` of a `TCol::T32` column of `n` rows, as a borrowed value (apart from `cell`, so that its proof does not
/// meet the offsets' quantifiers).
fn t32_cell(o: &'static [u32], b: &'static [u8], i: usize, Ghost(n): Ghost<int>) -> (r: SVal<'static>)
    requires
        tcol_wf(TCol::T32(o, b), n),
        i < n,
    ensures
        r@ == tcol_value(TCol::T32(o, b), i as int),
        sval_ok(r),
{
    let _bl = b.len();
    let lo = o[i];
    let hi = o[i + 1];
    SVal::Text(slice_subrange(b, lo as usize, hi as usize))
}

fn t64z_cell(o: &'static [i64], b: &'static [u8], i: usize, Ghost(n): Ghost<int>) -> (r: SVal<'static>)
    requires
        tcol_wf(TCol::T64Z(o, b), n),
        i < n,
    ensures
        r@ == tcol_value(TCol::T64Z(o, b), i as int),
        sval_ok(r),
{
    let _bl = b.len();
    let lo = o[i];
    let hi = o[i + 1];
    SVal::Text(slice_subrange(b, lo as usize, hi as usize))
}

fn dict_cell(codes: &'static [u8], offs: &'static [u32], bytes: &'static [u8], i: usize, Ghost(n): Ghost<int>) -> (r: SVal<'static>)
    requires
        tcol_wf(TCol::Dict { codes, offs, bytes }, n),
        i < n,
    ensures
        r@ == tcol_value(TCol::Dict { codes, offs, bytes }, i as int),
        sval_ok(r),
{
    let _bl = bytes.len();
    let d = codes[i] as usize;
    let lo = offs[d];
    let hi = offs[d + 1];
    SVal::Text(slice_subrange(bytes, lo as usize, hi as usize))
}

pub fn dk_cell(codes: &Codes, offs: &'static [u64], bytes: &'static [u8], i: usize, Ghost(n): Ghost<int>) -> (r: SVal<'static>)
    requires
        tcol_wf(TCol::Dk { codes: *codes, offs, bytes }, n),
        i < n,
    ensures
        r@ == dk_value(*codes, offs@, bytes@, i as int),
        sval_ok(r),
{
    proof {
        lemma_dk_wf(*codes, offs@, bytes@, n);
        lemma_dk_value(*codes, offs@, bytes@, i as int);
    }
    let k = codes_get(codes, i);
    let ne = offs.len() - 1;
    if k as usize == ne {
        SVal::Null
    } else {
        let _bl = bytes.len();
        let kk = k as usize;
        let lo = offs[kk];
        let hi = offs[kk + 1];
        SVal::Text(slice_subrange(bytes, lo as usize, hi as usize))
    }
}

/// The dictionary column of `codes` over the dictionary `offs`/`bytes` (for a storage's reader).
pub fn dk_col(codes: Codes, offs: &'static [u64], bytes: &'static [u8], Ghost(n): Ghost<int>) -> (c: TCol)
    requires
        codes_len(codes) == n,
        1 <= offs@.len(),
        forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
        forall|a: int, b: int| 0 <= a < b < offs@.len() - 1
            ==> crate::spec::text::lex_cmp(#[trigger] dk_entry(offs@, bytes@, a), #[trigger] dk_entry(offs@, bytes@, b)) < 0,
        forall|i: int| 0 <= i < n ==> 0 <= #[trigger] codes_at(codes, i) <= offs@.len() - 1,
    ensures
        tcol_wf(c, n),
        forall|i: int| 0 <= i < n ==> #[trigger] tcol_value(c, i) == (if codes_at(codes, i) == offs@.len() - 1 { Val::Null }
            else { Val::Text(dk_entry(offs@, bytes@, codes_at(codes, i))) }),
{
    proof {
        lemma_dk_sorted_intro(offs@, bytes@);
        lemma_dk_wf(codes, offs@, bytes@, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] tcol_value(TCol::Dk { codes, offs, bytes }, i)
            == (if codes_at(codes, i) == offs@.len() - 1 { Val::Null } else { Val::Text(dk_entry(offs@, bytes@, codes_at(codes, i))) }) by {
            lemma_dk_value(codes, offs@, bytes@, i);
        }
    }
    TCol::Dk { codes, offs, bytes }
}

/// The nullable column of slice `s` with validity `valid` (for a storage's reader).
pub fn nul_col(s: ColumnSlice, valid: &'static [u8], Ghost(n): Ghost<int>) -> (c: TCol)
    requires
        slice_wf(s),
        slice_len(s) == n,
        valid@.len() == n,
    ensures
        tcol_wf(c, n),
        forall|i: int| 0 <= i < n ==> #[trigger] tcol_value(c, i) == (if valid@[i] == 0 { Val::Null } else { slice_value(s, i) }),
{
    proof {
        lemma_nul_wf(s, valid@, n);
        assert forall|i: int| 0 <= i < n implies #[trigger] tcol_value(TCol::Nul(s, valid), i)
            == (if valid@[i] == 0 { Val::Null } else { slice_value(s, i) }) by {
            lemma_nul_value(s, valid@, i);
        }
    }
    TCol::Nul(s, valid)
}

pub fn slice_copy(s: &ColumnSlice) -> (r: ColumnSlice)
    ensures r == *s,
{
    match s {
        ColumnSlice::Int32(v) => ColumnSlice::Int32(*v),
        ColumnSlice::Int64(v) => ColumnSlice::Int64(*v),
        ColumnSlice::Numeric(v, sc) => ColumnSlice::Numeric(*v, *sc),
        ColumnSlice::Date(v) => ColumnSlice::Date(*v),
        ColumnSlice::Text(o, b) => ColumnSlice::Text(*o, *b),
    }
}

/// Row `i` of a flat slice, as a borrowed value (`v` is the column's value there, `col` its column).
pub fn slice_cell(s: &ColumnSlice, i: usize, Ghost(v): Ghost<Val>, Ghost(col): Ghost<crate::spec::types::Column>) -> (r: SVal<'static>)
    requires
        slice_wf(*s),
        i < slice_len(*s),
        v == slice_value(*s, i as int),
        value_in_column(v, col),
        crate::exec::domain::val_ts_ok(v),
    ensures
        r@ == v,
        sval_ok(r),
{
    match s {
        ColumnSlice::Int32(x) => SVal::Int(x[i] as i64),
        ColumnSlice::Int64(x) => SVal::Int(x[i]),
        ColumnSlice::Numeric(x, sc) => SVal::Num(x[i], *sc),
        ColumnSlice::Date(x) => {
            let d = x[i];
            proof {
                assert(date_valid(d as int - 10957)) by {
                    lemma_date_column(v, col);
                }
                assert(crate::spec::limits::date_min() == -2451545) by (compute);
                assert(crate::spec::limits::date_end() == 2147483494 - 2451545) by (compute);
            }
            SVal::Date(d - 10957)
        },
        ColumnSlice::Text(o, b) => text_at_slice(o, b, i),
    }
}

/// Value `i` of a text slice: bytes `o[i] - o[0] .. o[i + 1] - o[0]` (no copy).
pub fn text_at_slice(o: &'static [i64], b: &'static [u8], i: usize) -> (v: SVal<'static>)
    requires
        slice_wf(ColumnSlice::Text(o, b)),
        i + 1 < o@.len(),
    ensures
        v@ == slice_value(ColumnSlice::Text(o, b), i as int),
        sval_ok(v),
{
    let _bl = b.len();
    let o0 = o[0];
    let lo = o[i];
    let hi = o[i + 1];
    proof {
        assert(0 <= o@[0] <= o@[i as int]);
        assert(o@[i as int] <= o@[i as int + 1]);
        assert(o@[i as int + 1] <= o@[o@.len() - 1]);
        assert(lo == o@[i as int]);
        assert(o0 == o@[0]);
        assert(hi == o@[i as int + 1]);
        assert(b@.len() == o@[o@.len() - 1] - o@[0]);
        assert(0 <= lo - o0);
        assert(hi - o0 <= b@.len());
    }
    let a = (lo - o0) as usize;
    let z = (hi - o0) as usize;
    let sub = slice_subrange(b, a, z);
    SVal::Text(sub)
}

/// A stored date value lies in PostgreSQL's date range.
pub proof fn lemma_date_column(v: Val, col: crate::spec::types::Column)
    requires value_in_column(v, col), v is Date,
    ensures date_valid(v->Date_0),
{
}

/// Two databases bound to the same parts are equal: every table is stored losslessly (flat or compressed), with
/// every column.
pub proof fn lemma_bound_unique(sv: crate::gendb_entry::stores::StoresView, a: Database, b: Database)
    requires
        flat_bound(sv, a),
        flat_bound(sv, b),
    ensures
        a == b,
{
    assert(a.tables.len() == TABLE_COUNT && b.tables.len() == TABLE_COUNT) by {
        assert(db_wf(a) && db_wf(b));
        assert(schema_spec().len() == TABLE_COUNT) by { crate::agent::workload::lemma_table_count(); }
    }
    assert forall|t: int| 0 <= t < TABLE_COUNT implies #[trigger] a.tables[t] == b.tables[t] by {
        if flat_table(t) {
            lemma_flat_table_unique(sv, a, b, t);
        } else {
            crate::agent::workload::lemma_stored_unique(sv, a, b, t);
        }
    }
    assert(a.tables =~= b.tables);
}


pub fn materialize_from(tb: &Tables, t: usize, Ghost(db): Ghost<Database>) -> (rows: Vec<crate::exec::value::ERow>)
    requires
        tables_ok(tb, db),
        t < TABLE_COUNT,
    ensures
        crate::exec::relational::schema::view_rows(rows@) == db.tables[t as int],
{
    let n = tb.rows[t];
    let w = tb.ncols[t];
    proof { assert(table_ok(tb, db, t as int)); }
    let mut rows: Vec<crate::exec::value::ERow> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            tables_ok(tb, db),
            t < TABLE_COUNT,
            n == db.tables[t as int].len(),
            w == table_width(t as int),
            i <= n,
            rows@.len() == i,
            forall|j: int| 0 <= j < i ==> crate::exec::value::view_row((#[trigger] rows@[j])@) == db.tables[t as int][j],
        decreases n - i,
    {
        let mut row: crate::exec::value::ERow = Vec::with_capacity(w);
        let mut c: usize = 0;
        while c < w
            invariant
                tables_ok(tb, db),
                t < TABLE_COUNT,
                i < n,
                n == db.tables[t as int].len(),
                w == table_width(t as int),
                c <= w,
                row@.len() == c,
                forall|k: int| 0 <= k < c ==> (#[trigger] row@[k])@ == db.tables[t as int][i as int][k],
            decreases w - c,
        {
            let v = cell(tb, t, c, i, Ghost(db));
            row.push(to_eval(v));
            c = c + 1;
        }
        proof {
            lemma_table_row(db, t as int, i as int);
            assert(crate::exec::value::view_row(row@) =~= db.tables[t as int][i as int]);
        }
        rows.push(row);
        i = i + 1;
    }
    proof {
        assert(crate::exec::relational::schema::view_rows(rows@) =~= db.tables[t as int]);
    }
    rows
}

} // verus!
