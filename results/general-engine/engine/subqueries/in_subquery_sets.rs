//! The value set of an uncorrelated `IN (SELECT c FROM ..)` subquery read from the typed column, without
//! materializing the projection. For `q = Project([Col(i)], input)` where position `i` is column `col` of a base
//! input `k` of `input`'s FROM source (`query_evaluator::eval_src`: a tuple list bag-equal to `input`'s rows), the projected
//! values are the integer cells of that column at the listed rows of `k` (each row of `q` is the one-value row of a
//! row of `input`, `spec::eval` of `Project`; the bag equality carries membership both ways), so the set built
//! from those cells is exactly the set of `q`'s first-column values (`subquery_plans::rows_set_ok`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::relation::collect;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::subqueries::subquery_plans::rows_set_ok;
use crate::agent::execution::query_evaluator::eval_src;
use crate::agent::storage_access::base_tables::{Tables, TCol, tcol_value, tcol_wf, table_ok, tables_ok, table_width};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::engine_link::bag::lemma_bag_contains;
use crate::bridge::collect::lemma_collect_all;
use crate::agent::relations::sources::{Src, src_ok};
use crate::agent::planning::subquery_conjunct_plans::{IntSet, set_has, vals_has, build_set};

verus! {

/// `vals[r]` is the integer at position `j` of listed row `r`.
pub open spec fn col_vals_ok<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, j: int, vals: Seq<i64>) -> bool {
    &&& vals.len() == rs.n
    &&& forall|r: int| 0 <= r < rs.n ==> #[trigger] src_rows(db, inputs, rs)[r].len() > j
            && src_rows(db, inputs, rs)[r][j] == Val::Int(vals[r] as int)
}

fn gather_vals<'a>(s: &Src<'a>, tabs: &Tables, j: usize, Ghost(db): Ghost<Database>, Ghost(ctx): Ghost<Seq<SVal<'a>>>,
    Ghost(q): Ghost<Query>) -> (r: Option<Vec<i64>>)
    requires
        src_ok(db, tabs, ctx, s, q),
        j < s.posmap@.len(),
    ensures
        r matches Some(vals) ==> col_vals_ok(db, s.inputs@, &s.rs, j as int, vals@),
{
    proof { assert(posmap_ok(s.posmap@, s.inputs@)); }
    let (k, col) = s.posmap[j];
    let t = match &s.inputs[k] {
        Input::Base(t) => *t,
        _ => { return None; },
    };
    proof {
        assert(input_wf(db, &s.inputs@[k as int]));
        assert(table_ok(tabs, db, t as int));
        assert(col < table_width(t as int));
    }
    let nrows = tabs.rows[t];
    if nrows == 0 {
        return None;
    }
    let ids = &s.rs.ids[k];
    let n = s.rs.n;
    let ghost inputs = s.inputs@;
    let ghost tc = tabs.cols@[t as int][col as int];
    proof {
        assert(tcol_wf(tc, nrows as int));
        assert(s.rs.ids@[k as int]@.len() == n);
    }
    let mut vals: Vec<i64> = Vec::with_capacity(n);
    let mut r: usize = 0;
    match &tabs.cols[t][col] {
        TCol::I32(v) => {
            while r < n
                invariant
                    src_ok(db, tabs, ctx, s, q),
                    posmap_ok(s.posmap@, s.inputs@),
                    inputs == s.inputs@,
                    s.posmap@[j as int] == (k, col),
                    j < s.posmap@.len(),
                    k < inputs.len(),
                    inputs[k as int] == Input::<'a>::Base(t),
                    t < crate::flat_tables::TABLE_COUNT,
                    nrows == db.tables[t as int].len(),
                    nrows > 0,
                    tc == tabs.cols@[t as int][col as int],
                    tc == TCol::I32(*v),
                    tcol_wf(tc, nrows as int),
                    forall|i: int| 0 <= i < nrows ==> #[trigger] db.tables[t as int][i][col as int] == tcol_value(tc, i),
                    ids@ == s.rs.ids@[k as int]@,
                    n == s.rs.n,
                    ids@.len() == n,
                    r <= n,
                    vals@.len() == r,
                    forall|x: int| 0 <= x < r ==> #[trigger] src_rows(db, inputs, &s.rs)[x].len() > j
                        && src_rows(db, inputs, &s.rs)[x][j as int] == Val::Int(vals@[x] as int),
                decreases n - r,
            {
                let id = ids[r];
                if id as usize >= nrows {
                    return None;
                }
                let x = v[id as usize] as i64;
                proof {
                    assert(tables_ok_src(db, s));
                    lemma_cell_at(db, s, j as int, r as int, k, col, t, tc);
                }
                vals.push(x);
                r = r + 1;
            }
        },
        TCol::I64(v) => {
            while r < n
                invariant
                    src_ok(db, tabs, ctx, s, q),
                    posmap_ok(s.posmap@, s.inputs@),
                    inputs == s.inputs@,
                    s.posmap@[j as int] == (k, col),
                    j < s.posmap@.len(),
                    k < inputs.len(),
                    inputs[k as int] == Input::<'a>::Base(t),
                    t < crate::flat_tables::TABLE_COUNT,
                    nrows == db.tables[t as int].len(),
                    nrows > 0,
                    tc == tabs.cols@[t as int][col as int],
                    tc == TCol::I64(*v),
                    tcol_wf(tc, nrows as int),
                    forall|i: int| 0 <= i < nrows ==> #[trigger] db.tables[t as int][i][col as int] == tcol_value(tc, i),
                    ids@ == s.rs.ids@[k as int]@,
                    n == s.rs.n,
                    ids@.len() == n,
                    r <= n,
                    vals@.len() == r,
                    forall|x: int| 0 <= x < r ==> #[trigger] src_rows(db, inputs, &s.rs)[x].len() > j
                        && src_rows(db, inputs, &s.rs)[x][j as int] == Val::Int(vals@[x] as int),
                decreases n - r,
            {
                let id = ids[r];
                if id as usize >= nrows {
                    return None;
                }
                let x = v[id as usize];
                proof {
                    assert(tables_ok_src(db, s));
                    lemma_cell_at(db, s, j as int, r as int, k, col, t, tc);
                }
                vals.push(x);
                r = r + 1;
            }
        },
        _ => { return None; },
    }
    Some(vals)
}

proof fn lemma_cell_at<'a>(db: Database, s: &Src<'a>, j: int, r: int, k: usize, col: usize, t: usize, tc: TCol)
    requires
        tables_ok_src(db, s),
        posmap_ok(s.posmap@, s.inputs@),
        rowset_wf(db, s.inputs@, &s.rs),
        0 <= j < s.posmap@.len(),
        k < s.inputs@.len(),
        s.posmap@[j] == (k, col),
        0 <= r < s.rs.n,
        s.inputs@[k as int] == Input::<'a>::Base(t),
        (s.rs.ids@[k as int]@[r] as int) < db.tables[t as int].len(),
    ensures
        src_rows(db, s.inputs@, &s.rs)[r].len() == s.posmap@.len(),
        src_rows(db, s.inputs@, &s.rs)[r][j] == db.tables[t as int][s.rs.ids@[k as int]@[r] as int][col as int],
{
    let inputs = s.inputs@;
    let tup = src_tuple(&s.rs, r);
    assert(tuple_ok(db, inputs, tup));
    lemma_tuple_row_k(db, inputs, tup, inputs.len());
    let pm = s.posmap@[j];
    assert(pm.0 < inputs.len() && pm.1 < input_width(&inputs[pm.0 as int]) && j == prefix_width(inputs, pm.0 as nat) + pm.1);
    assert(j == prefix_width(inputs, k as nat) + col);
    assert(s.rs.ids@.len() == inputs.len());
    assert(tup[k as int] == s.rs.ids@[k as int]@[r]);
    assert(input_wf(db, &inputs[k as int]));
    assert(tup[k as int] != NULL_ID);
    assert(slot_row(db, &inputs[k as int], tup[k as int]) == db.tables[t as int][tup[k as int] as int]);
}

/// The database facts `lemma_tuple_row_k` needs, from the source's tables.
pub open spec fn tables_ok_src<'a>(db: Database, s: &Src<'a>) -> bool {
    &&& db.schema == crate::schema::schema_spec()
    &&& crate::spec::typing::db_wf(db)
    &&& db.tables.len() == crate::flat_tables::TABLE_COUNT
    &&& inputs_wf(db, s.inputs@)
}

proof fn lemma_project_one(db: Database, ctx: Row, i: nat, j: int, input: Query, rin: Seq<Row>)
    requires
        i == ctx.len() + j,
        0 <= j,
        eval_query(db, ctx, input) == Ok::<Seq<Row>, SqlError>(rin),
        forall|x: int| 0 <= x < rin.len() ==> (#[trigger] rin[x]).len() > j,
    ensures
        eval_query(db, ctx, Query::Project { exprs: seq![Expr::Col(i)], input: Box::new(input) })
            == Ok::<Seq<Row>, SqlError>(Seq::new(rin.len(), |x: int| seq![rin[x][j]])),
{
    hide(eval_query);
    hide(eval_exprs);
    let es = seq![Expr::Col(i)];
    let q = Query::Project { exprs: es, input: Box::new(input) };
    crate::engine_link::ops::lemma_eval_op(db, ctx, q);
    let outs = crate::exec::relational::domain::project_results(db, ctx, rin, es);
    let want = Seq::new(rin.len(), |x: int| seq![rin[x][j]]);
    assert forall|x: int| 0 <= x < outs.len() implies #[trigger] outs[x] == Ok::<Row, SqlError>(want[x]) by {
        assert(outs[x] == eval_exprs(db, ctx + rin[x], es));
        lemma_one_col(db, ctx + rin[x], i, rin[x][j]);
    }
    lemma_collect_all(outs, want);
}

proof fn lemma_one_col(db: Database, env: Row, i: nat, v: Val)
    requires i < env.len(), env[i as int] == v,
    ensures eval_exprs(db, env, seq![Expr::Col(i)]) == Ok::<Row, SqlError>(seq![v]),
{
    let es = seq![Expr::Col(i)];
    let er = expr_results(db, env, es);
    assert(er.len() == 1);
    assert(er[0] == eval_expr(db, env, es[0]));
    assert(eval_expr(db, env, Expr::Col(i)) == Ok::<Val, SqlError>(v));
    lemma_collect_all(er, seq![v]);
}

/// The set of the integer values of `q = Project([Col(i)], input)` (uncorrelated in `ctx`).
pub fn block_in_set<'a>(fuel: u64, q: &'a EQuery, ctx: &Vec<SVal<'a>>, tabs: &Tables, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>) -> (r: Option<IntSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
    ensures
        r matches Some(set) ==> eval_query(db, svals_view(ctx@), view_query(*q)) is Ok
            && rows_set_ok(eval_query(db, svals_view(ctx@), view_query(*q))->Ok_0, set),
    decreases fuel, 2nat,
{
    if fuel == 0 {
        return None;
    }
    let (exprs, input) = match q {
        EQuery::Project { exprs, input } => (exprs, input),
        _ => { return None; },
    };
    if exprs.len() != 1 {
        return None;
    }
    let i = match &exprs[0] {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    let c = ctx.len();
    if i < c {
        return None;
    }
    let j = i - c;
    let s = eval_src(fuel, input, ctx, tabs, workers, dispatch, Ghost(db))?;
    if j >= s.posmap.len() {
        return None;
    }
    let vals = gather_vals(&s, tabs, j, Ghost(db), Ghost(ctx@), Ghost(view_query(**input)))?;
    let set = build_set(&vals)?;
    proof {
        let cv = svals_view(ctx@);
        let qi = view_query(**input);
        let sr = src_rows(db, s.inputs@, &s.rs);
        assert(bag_ok(db, cv, qi, sr));
        let rin = eval_query(db, cv, qi)->Ok_0;
        assert(rin.to_multiset() == sr.to_multiset());
        assert(cv.len() == c);
        assert forall|x: int| 0 <= x < rin.len() implies (#[trigger] rin[x]).len() > j by {
            let y = lemma_bag_contains(sr, rin, x);
            assert(sr[y] == rin[x]);
            assert(src_rows(db, s.inputs@, &s.rs)[y].len() > j);
        }
        crate::exec::ast::lemma_view_exprs_index(exprs@);
        assert(view_exprs(exprs@) =~= seq![Expr::Col(i as nat)]);
        assert(view_query(*q) == Query::Project { exprs: seq![Expr::Col(i as nat)], input: Box::new(qi) });
        lemma_project_one(db, cv, i as nat, j as int, qi, rin);
        let rows = Seq::new(rin.len(), |x: int| seq![rin[x][j as int]]);
        assert(eval_query(db, cv, view_query(*q)) == Ok::<Seq<Row>, SqlError>(rows));
        assert forall|x: int| 0 <= x < rows.len() implies (#[trigger] rows[x]).len() >= 1 && rows[x][0] is Int by {
            let y = lemma_bag_contains(sr, rin, x);
            assert(sr[y] == rin[x]);
            assert(src_rows(db, s.inputs@, &s.rs)[y].len() > j);
            assert(rows[x][0] == rin[x][j as int]);
        }
        assert forall|x: int| set_has(set, x) == exists|y: int| 0 <= y < rows.len() && #[trigger] rows[y][0] == Val::Int(x) by {
            if set_has(set, x) {
                assert(vals_has(vals@, vals@.len() as int, x));
                let r = choose|r: int| 0 <= r < vals@.len() && #[trigger] vals@[r] as int == x;
                assert(src_rows(db, s.inputs@, &s.rs)[r].len() > j);
                assert(sr[r][j as int] == Val::Int(vals@[r] as int));
                let y = lemma_bag_contains(rin, sr, r);
                assert(rows[y][0] == rin[y][j as int]);
            }
            if exists|y: int| 0 <= y < rows.len() && #[trigger] rows[y][0] == Val::Int(x) {
                let y = choose|y: int| 0 <= y < rows.len() && #[trigger] rows[y][0] == Val::Int(x);
                let r = lemma_bag_contains(sr, rin, y);
                assert(sr[r] == rin[y]);
                assert(src_rows(db, s.inputs@, &s.rs)[r].len() > j);
                assert(sr[r][j as int] == Val::Int(vals@[r] as int));
                assert(vals@[r] as int == x);
                assert(vals_has(vals@, vals@.len() as int, x));
            }
        }
    }
    Some(set)
}

} // verus!
