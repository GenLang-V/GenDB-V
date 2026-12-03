//! The default workload module: the opening of the storage family `colpack` (every column of every table of the
//! schema, by table id) as the engine's tables (typed column slices, `crate::agent::storage_access::base_tables::TCol`, and key indexes,
//! `crate::agent::storage_access::key_indexes::KIx`), with the proofs `crate::agent::storage_access::base_tables` needs: the opened columns are the bound
//! database's values, every key index is sound and complete (`kix_facts`), and the parts determine the tables.
//! The layout of each column (narrow integers, dictionaries or plain text, key indexes) is read from the store's
//! layout part, never from the workload's plan.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::typing::db_wf;
use crate::schema::schema_spec;
use crate::gendb_entry::stores::Stores;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::exec::relational::schema::{view_schema, view_table_schema};
use crate::flat_tables::{TABLE_COUNT, flat_bound, flat_table, ColumnSlice, slice_value};
use crate::agent::storage_access::key_indexes::*;
use crate::agent::storage_access::base_tables::*;
use crate::stores::colpack::interface as cp;

verus! {

pub proof fn lemma_table_count()
    ensures schema_spec().len() == TABLE_COUNT,
{
    crate::whole_schema::lemma_schema_shape();
}

fn codes_of(c: cp::Codes) -> (r: Codes)
    ensures
        codes_len(r) == cp::codes_len(c),
        forall|i: int| #[trigger] codes_at(r, i) == cp::codes_at(c, i),
{
    match c {
        cp::Codes::U8(v) => Codes::U8(v),
        cp::Codes::U16(v) => Codes::U16(v),
        cp::Codes::U32(v) => Codes::U32(v),
        cp::Codes::U64(v) => Codes::U64(v),
    }
}

fn tcol_of(p: cp::PackedCol, Ghost(n): Ghost<int>) -> (c: TCol)
    requires cp::packed_wf(p, n),
    ensures
        tcol_wf(c, n),
        forall|i: int| 0 <= i < n ==> #[trigger] tcol_value(c, i) == cp::packed_value(p, i),
{
    match p {
        cp::PackedCol::I32(v) => TCol::I32(v),
        cp::PackedCol::I64(v) => TCol::I64(v),
        cp::PackedCol::Num32(v, sc) => TCol::N32(v, sc),
        cp::PackedCol::Num64(v, sc) => TCol::N64(v, sc),
        cp::PackedCol::Num128(v, sc) => TCol::N128(v, sc),
        cp::PackedCol::Date(v) => TCol::Date(v),
        cp::PackedCol::Null(valid, inner) => {
            let s = match inner {
                cp::NonText::I32(v) => ColumnSlice::Int32(v),
                cp::NonText::I64(v) => ColumnSlice::Int64(v),
                cp::NonText::Num128(v, sc) => ColumnSlice::Numeric(v, sc),
                cp::NonText::Date(v) => ColumnSlice::Date(v),
            };
            proof {
                assert forall|i: int| 0 <= i < n implies (if valid@[i] == 0 { Val::Null } else { slice_value(s, i) })
                    == #[trigger] cp::packed_value(p, i) by {}
            }
            nul_col(s, valid, Ghost(n))
        },
        cp::PackedCol::Dict { codes, offs, bytes } => {
            let ec = codes_of(codes);
            proof {
                assert forall|a: int, b: int| 0 <= a < b < offs@.len() - 1
                    implies crate::spec::text::lex_cmp(#[trigger] dk_entry(offs@, bytes@, a), #[trigger] dk_entry(offs@, bytes@, b)) < 0 by {
                    assert(dk_entry(offs@, bytes@, a) == cp::entry_at(offs@, bytes@, a));
                    assert(dk_entry(offs@, bytes@, b) == cp::entry_at(offs@, bytes@, b));
                }
                assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] codes_at(ec, i) <= offs@.len() - 1 by {
                    assert(codes_at(ec, i) == cp::codes_at(codes, i));
                }
            }
            let c = dk_col(ec, offs, bytes, Ghost(n));
            proof {
                assert forall|i: int| 0 <= i < n implies #[trigger] tcol_value(c, i) == cp::packed_value(p, i) by {
                    assert(codes_at(ec, i) == cp::codes_at(codes, i));
                }
            }
            c
        },
        cp::PackedCol::SDict { codes, offs, bytes } => TCol::Dict { codes, offs, bytes },
        cp::PackedCol::Text32 { offs, bytes } => TCol::T32(offs, bytes),
        cp::PackedCol::Text64 { offs, bytes } => TCol::T64Z(offs, bytes),
    }
}

proof fn lemma_absent(lo: int, sorted: bool, s: Seq<u32>, pm: Seq<u32>, rows: Seq<Row>, c: int, v: int)
    requires
        cp::index_ok(lo, sorted, s, pm, rows, c),
        v < lo || v >= lo + s.len() - 1,
    ensures
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i][c] != Val::Int(v),
{
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i][c] != Val::Int(v) by {
        assert(lo <= cp::key_of(rows[i][c]) < lo + s.len() - 1);
    }
}

proof fn lemma_bucket(lo: int, sorted: bool, s: Seq<u32>, pm: Seq<u32>, rows: Seq<Row>, c: int, j: int)
    requires
        cp::index_ok(lo, sorted, s, pm, rows, c),
        0 <= j < s.len() - 1,
    ensures
        s[j] <= s[j + 1] <= rows.len(),
        sorted || s[j + 1] <= pm.len(),
        forall|p: int| s[j] <= p < s[j + 1] ==> 0 <= #[trigger] cp::index_row(sorted, pm, p) < rows.len()
            && rows[cp::index_row(sorted, pm, p)][c] == Val::Int(lo + j),
        forall|p: int, q: int| s[j] <= p < q < s[j + 1]
            ==> #[trigger] cp::index_row(sorted, pm, p) < #[trigger] cp::index_row(sorted, pm, q),
        forall|i: int| 0 <= i < rows.len() && #[trigger] rows[i][c] == Val::Int(lo + j)
            ==> exists|p: int| s[j] <= p < s[j + 1] && #[trigger] cp::index_row(sorted, pm, p) == i,
{
    let m = s.len() - 1;
    let n = rows.len() as int;
    assert(s[0] <= s[j] && s[j] <= s[j + 1] && s[j + 1] <= s[m]);
    assert forall|p: int| s[j] <= p < s[j + 1] implies 0 <= #[trigger] cp::index_row(sorted, pm, p) < rows.len()
        && rows[cp::index_row(sorted, pm, p)][c] == Val::Int(lo + j) by {
        if !sorted {
            assert(pm[p] < n);
        }
    }
    assert forall|p: int, q: int| s[j] <= p < q < s[j + 1]
        implies #[trigger] cp::index_row(sorted, pm, p) < #[trigger] cp::index_row(sorted, pm, q) by {
    }
    assert forall|i: int| 0 <= i < n && #[trigger] rows[i][c] == Val::Int(lo + j)
        implies exists|p: int| s[j] <= p < s[j + 1] && #[trigger] cp::index_row(sorted, pm, p) == i by {
        assert(cp::in_bucket(lo, sorted, s, pm, rows[i][c], i));
        assert(cp::key_of(rows[i][c]) - lo == j);
    }
}

proof fn lemma_facts(k: cp::KeyIndex, ix: KIx, rows: Seq<Row>, c: int, v: int)
    requires
        cp::key_index_ok(k, rows, c),
        ix.lo == k.lo, ix.sorted == k.sorted, ix.starts == k.starts, ix.perm == k.perm,
    ensures
        kix_facts(ix, rows, c, v),
{
    let (lo, so, s, pm) = (k.lo as int, k.sorted, k.starts@, k.perm@);
    assert forall|p: int| #[trigger] kix_row(ix, p) == cp::index_row(so, pm, p) by {}
    if v < lo || v >= lo + s.len() - 1 {
        lemma_absent(lo, so, s, pm, rows, c, v);
    } else {
        let j = v - lo;
        lemma_bucket(lo, so, s, pm, rows, c, j);
        assert(kbounds(ix, v) == (s[j] as int, s[j + 1] as int));
        assert forall|i: int| 0 <= i < rows.len() && #[trigger] rows[i][c] == Val::Int(v)
            implies exists|p: int| s[j] <= p < s[j + 1] && #[trigger] kix_row(ix, p) == i by {
            let p = choose|p: int| s[j] <= p < s[j + 1] && #[trigger] cp::index_row(so, pm, p) == i;
            assert(kix_row(ix, p) == i);
        }
    }
}

fn kix_of(k: cp::KeyIndex, Ghost(rows): Ghost<Seq<Row>>, Ghost(c): Ghost<int>) -> (r: KIx)
    requires
        cp::key_index_ok(k, rows, c),
        k.starts@.len() <= u32::MAX,
        rows.len() < u32::MAX,
    ensures
        kix_ok(r, rows, c),
{
    let ns = k.starts.len();
    let r = KIx { lo: k.lo, sorted: k.sorted, starts: k.starts, perm: k.perm, ns };
    proof {
        assert(cp::starts_ok(k.starts@, rows.len() as int));
        assert forall|v: int| #[trigger] kix_facts(r, rows, c, v) by {
            lemma_facts(k, r, rows, c, v);
        }
    }
    r
}

proof fn lemma_store_tables(db: Database)
    requires
        db.schema == schema_spec(),
        db_wf(db),
    ensures
        crate::stores::colpack::declaration::stored_relations(db) == db.tables,
        db.tables.len() == TABLE_COUNT,
{
    crate::whole_schema::lemma_colpack(db);
    crate::whole_schema::lemma_schema_shape();
}

/// Open table `t` from the store: every column, with the key indexes the store carries.
pub fn open_stored(stores: &mut Stores, t: usize, Ghost(db): Ghost<Database>) -> (r: (usize, Vec<TCol>, Vec<Option<KIx>>))
    requires
        flat_bound(old(stores)@, db),
        t < TABLE_COUNT,
        !flat_table(t as int),
    ensures
        final(stores)@ == old(stores)@,
        stored_open_ok(db, t as int, r),
{
    let ghost s0 = stores@;
    let ghost rels = crate::stores::colpack::declaration::stored_relations(db);
    proof {
        lemma_store_tables(db);
    }
    let sch = schema_exec();
    proof {
        assert(sch@.len() == view_schema(sch@).len());
        assert(view_schema(sch@)[t as int] == view_table_schema(sch@[t as int]));
    }
    let w = sch[t].columns.len();
    proof {
        assert(w == table_width(t as int));
        assert(w == cp::width(t as int));
    }
    let n = cp::packed_rows(&mut stores.colpack, t, Ghost(rels));
    let mut cs: Vec<TCol> = Vec::new();
    let mut xs: Vec<Option<KIx>> = Vec::new();
    let mut c: usize = 0;
    while c < w
        invariant
            stores@ == s0,
            flat_bound(stores@, db),
            rels == crate::stores::colpack::declaration::stored_relations(db),
            rels == db.tables,
            db.tables.len() == TABLE_COUNT,
            0 <= t < TABLE_COUNT,
            w == table_width(t as int),
            w == cp::width(t as int),
            n == db.tables[t as int].len(),
            c <= w,
            cs@.len() == c,
            xs@.len() == c,
            forall|k: int| 0 <= k < c ==> {
                &&& tcol_wf(#[trigger] cs@[k], n as int)
                &&& forall|i: int| 0 <= i < n ==> #[trigger] db.tables[t as int][i][k] == tcol_value(cs@[k], i)
            },
            forall|k: int| 0 <= k < c ==> (#[trigger] xs@[k] matches Some(ix) ==> kix_ok(ix, db.tables[t as int], k)),
        decreases w - c,
    {
        let pc = cp::packed_column(&mut stores.colpack, t, c, Ghost(rels));
        let tc = tcol_of(pc, Ghost(n as int));
        proof {
            assert forall|i: int| 0 <= i < n implies #[trigger] db.tables[t as int][i][c as int] == tcol_value(tc, i) by {
                assert(rels[t as int][i][c as int] == cp::packed_value(pc, i));
            }
        }
        cs.push(tc);
        let xi = match cp::key_index(&mut stores.colpack, t, c, Ghost(rels)) {
            Some(k) => Some(kix_of(k, Ghost(rels[t as int]), Ghost(c as int))),
            None => None,
        };
        let ghost x0 = xs@;
        xs.push(xi);
        proof {
            assert forall|k: int| 0 <= k < c + 1 implies (#[trigger] xs@[k] matches Some(ix) ==> kix_ok(ix, db.tables[t as int], k)) by {
                if k < c { assert(xs@[k] == x0[k]); }
            }
        }
        c = c + 1;
    }
    (n, cs, xs)
}

pub proof fn lemma_stored_unique(sv: crate::gendb_entry::stores::StoresView, a: Database, b: Database, t: int)
    requires
        flat_bound(sv, a),
        flat_bound(sv, b),
        0 <= t < TABLE_COUNT,
        !flat_table(t),
    ensures
        a.tables[t] == b.tables[t],
{
    lemma_store_tables(a);
    lemma_store_tables(b);
    cp::lemma_represents_determines(sv.colpack, crate::stores::colpack::declaration::stored_relations(a),
        crate::stores::colpack::declaration::stored_relations(b));
}

} // verus!
