//! Evaluated sources: a node's rows as a tuple list over its inputs (`Src`) and what that means (`src_ok`), and
//! a materialized relation built from rows.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::agent::relations::inputs_and_tuples::{
    Input, RowSet, inputs_wf, posmap_ok, rowset_wf, bag_ok, src_rows, MRel, mrel_wf, mrel_rows, NULL_ID, prefix_width,
    input_width, tuple_ok, src_tuple, tuple_row_k, tuple_row, slot_row, mrel_row
};
use crate::agent::storage_access::base_tables::{Tables, tables_ok};
use crate::agent::values::sql_values::{SVal, svals_ok, svals_view, sval_ok};

verus! {

/// A row source: the inputs of a block, their column map and a tuple list over them.
pub struct Src<'a> {
    pub inputs: Vec<Input<'a>>,
    pub posmap: Vec<(usize, usize)>,
    pub rs: RowSet,
}

/// The source's environment is well formed and its rows are a bag-equal outcome of `q`.
pub open spec fn src_ok<'a>(db: Database, tabs: &Tables, ctx: Seq<SVal<'a>>, s: &Src<'a>, q: Query) -> bool {
    &&& tables_ok(tabs, db)
    &&& inputs_wf(db, s.inputs@)
    &&& posmap_ok(s.posmap@, s.inputs@)
    &&& svals_ok(ctx)
    &&& rowset_wf(db, s.inputs@, &s.rs)
    &&& bag_ok(db, svals_view(ctx), q, src_rows(db, s.inputs@, &s.rs))
}

/// A materialized relation as a one-input source with the identity tuple list.
pub fn mat_src<'a>(m: MRel<'a>, Ghost(db): Ghost<Database>, Ghost(ctx): Ghost<Row>, Ghost(q): Ghost<Query>) -> (s: Src<'a>)
    requires
        mrel_wf(&m),
        bag_ok(db, ctx, q, mrel_rows(&m)),
    ensures
        inputs_wf(db, s.inputs@),
        posmap_ok(s.posmap@, s.inputs@),
        rowset_wf(db, s.inputs@, &s.rs),
        bag_ok(db, ctx, q, src_rows(db, s.inputs@, &s.rs)),
        s.posmap@.len() == m.width,
{
    let n = m.len;
    let w = m.width;
    let mut ids0: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == m.len,
            n < NULL_ID,
            i <= n,
            ids0@.len() == i,
            forall|j: int| 0 <= j < i ==> ids0@[j] == j,
        decreases n - i,
    {
        ids0.push(i as u32);
        i = i + 1;
    }
    let mut pm: Vec<(usize, usize)> = Vec::with_capacity(w);
    let mut c: usize = 0;
    while c < w
        invariant
            c <= w,
            pm@.len() == c,
            forall|p: int| 0 <= p < c ==> pm@[p] == (0usize, p as usize),
        decreases w - c,
    {
        pm.push((0, c));
        c = c + 1;
    }
    let ghost mm = m;
    let mut inputs: Vec<Input<'a>> = Vec::new();
    inputs.push(Input::Mat(m));
    let mut ids: Vec<Vec<u32>> = Vec::new();
    ids.push(ids0);
    let s = Src { inputs, posmap: pm, rs: RowSet { n, ids } };
    proof {
        assert(s.inputs@[0] == Input::Mat(mm));
        assert(prefix_width(s.inputs@, 1) == prefix_width(s.inputs@, 0) + input_width(&s.inputs@[0]));
        assert(inputs_wf(db, s.inputs@));
        assert forall|r: int| 0 <= r < n implies tuple_ok(db, s.inputs@, #[trigger] src_tuple(&s.rs, r)) by {
            assert(src_tuple(&s.rs, r)[0] == r);
        }
        assert(src_rows(db, s.inputs@, &s.rs) =~= mrel_rows(&mm)) by {
            assert forall|r: int| 0 <= r < n implies #[trigger] src_rows(db, s.inputs@, &s.rs)[r] == mrel_rows(&mm)[r] by {
                let tup = src_tuple(&s.rs, r);
                assert(tup[0] == r as u32);
                assert(tuple_row_k(db, s.inputs@, tup, 0) =~= Seq::<Val>::empty());
                assert(tuple_row(db, s.inputs@, tup) == tuple_row_k(db, s.inputs@, tup, 0) + slot_row(db, &s.inputs@[0], tup[0]));
                assert(tuple_row(db, s.inputs@, tup) =~= mrel_rows(&mm)[r]);
            }
        }
    }
    s
}

pub fn rows_to_mrel<'a>(rows: Vec<Vec<SVal<'a>>>, w: usize, Ghost(outs): Ghost<Seq<Row>>) -> (m: MRel<'a>)
    requires
        rows@.len() < NULL_ID,
        outs.len() == rows@.len(),
        forall|i: int| 0 <= i < rows@.len() ==> (#[trigger] rows@[i])@.len() == w,
        forall|i: int| 0 <= i < rows@.len() ==> svals_ok((#[trigger] rows@[i])@),
        forall|i: int| 0 <= i < rows@.len() ==> svals_view((#[trigger] rows@[i])@) == outs[i],
    ensures
        mrel_wf(&m),
        m.width == w,
        mrel_rows(&m) == outs,
{
    let n = rows.len();
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::with_capacity(w);
    let mut j: usize = 0;
    while j < w
        invariant
            n == rows@.len(),
            n < NULL_ID,
            outs.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] rows@[i])@.len() == w,
            forall|i: int| 0 <= i < n ==> svals_ok((#[trigger] rows@[i])@),
            forall|i: int| 0 <= i < n ==> svals_view((#[trigger] rows@[i])@) == outs[i],
            j <= w,
            cols@.len() == j,
            forall|x: int| 0 <= x < j ==> (#[trigger] cols@[x])@.len() == n,
            forall|x: int, i: int| 0 <= x < j && 0 <= i < n ==> (#[trigger] cols@[x]@[i]) == rows@[i]@[x],
        decreases w - j,
    {
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                n == rows@.len(),
                j < w,
                forall|y: int| 0 <= y < n ==> (#[trigger] rows@[y])@.len() == w,
                i <= n,
                col@.len() == i,
                forall|y: int| 0 <= y < i ==> col@[y] == (#[trigger] rows@[y])@[j as int],
            decreases n - i,
        {
            col.push(rows[i][j]);
            i = i + 1;
        }
        cols.push(col);
        j = j + 1;
    }
    let m = MRel { width: w, len: n, cols };
    proof {
        assert forall|x: int, i: int| 0 <= x < w && 0 <= i < n implies sval_ok(#[trigger] m.cols@[x]@[i]) by {
            assert(m.cols@[x]@[i] == rows@[i]@[x]);
            assert(svals_ok(rows@[i]@));
        }
        assert(mrel_rows(&m) =~= outs) by {
            assert forall|i: int| 0 <= i < n implies #[trigger] mrel_rows(&m)[i] == outs[i] by {
                assert(mrel_row(&m, i) =~= svals_view(rows@[i]@)) by {
                    assert forall|x: int| 0 <= x < w implies #[trigger] mrel_row(&m, i)[x] == svals_view(rows@[i]@)[x] by {
                        assert(m.cols@[x]@[i] == rows@[i]@[x]);
                    }
                }
            }
        }
    }
    m
}

pub proof fn lemma_exprs_each(db: Database, row: Row, es: Seq<Expr>, vals: Row)
    requires
        es.len() == vals.len(),
        forall|j: int| 0 <= j < es.len() ==> #[trigger] eval_expr(db, row, es[j]) == Ok::<Val, SqlError>(vals[j]),
    ensures
        eval_exprs(db, row, es) == Ok::<Row, SqlError>(vals),
    decreases es.len(),
{
    if es.len() == 0 {
        lemma_eval_exprs_empty(db, row);
        assert(es =~= Seq::<Expr>::empty());
        assert(vals =~= Seq::<Val>::empty());
    } else {
        let d = es.drop_last();
        let dv = vals.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies #[trigger] eval_expr(db, row, d[j]) == Ok::<Val, SqlError>(dv[j]) by {
            assert(d[j] == es[j]);
            assert(eval_expr(db, row, es[j]) == Ok::<Val, SqlError>(vals[j]));
        }
        lemma_exprs_each(db, row, d, dv);
        lemma_eval_exprs_step(db, row, es);
        assert(eval_expr(db, row, es[es.len() - 1]) == Ok::<Val, SqlError>(vals[vals.len() - 1]));
        assert(dv.push(vals.last()) =~= vals);
    }
}

} // verus!
