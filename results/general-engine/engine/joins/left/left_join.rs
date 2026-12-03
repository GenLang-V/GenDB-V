//! LEFT JOIN: `left LEFT JOIN right ON on` as a tuple list over the left source's inputs followed by the right
//! source's inputs (an unmatched left tuple is padded with `NULL_ID` for every right input). Both sides are
//! evaluated as row sources; an ON equality between a left and a right column (integer, date or text keys) is a
//! hash join (the right rows are chained per hash bucket, in row order), otherwise every right row is a candidate;
//! the ON conditions not decided by the key codes and right-only kernels are evaluated on every candidate pair. When
//! none is left (exact integer keys), every chain member matches and the left rows are probed in contiguous chunks
//! on worker tasks that emit the output ids directly. The ON condition must be total by the class
//! analysis (so its outcomes are uniform, hazard H1), and the result is proved equal to `left_join_rows` over the
//! sides' rows, hence bag-equal to SQLSpec's outcome (`lemma_left_join_bag`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::relation::{null_row, keep_true, left_join_rows, left_join_one, collect};
use crate::schema::schema_spec;
use crate::exec::ast::*;
use crate::exec::relational::schema::{view_schema, view_table_schema};
use crate::exec::relational::domain::left_join_results;
use crate::gendb_entry::schema_exec::schema_exec;
use crate::engine_link::classes::{VClass, in_class, row_in, nullable_classes, pred_total, table_classes};
use crate::engine_link::classes_values::{lemma_table_rows_in, lemma_row_in_concat};
use crate::engine_link::classes_sound::lemma_pred_total;
use crate::engine_link::classes_exec::pred_total_exec;
use crate::engine_link::classes_exec_ops::{table_classes_exec, nullable_classes_exec};
use crate::engine_link::ops::{left_join_op, lemma_eval_op};
use crate::engine_link::congruence::{lemma_left_join_bag, on_uniform};
use crate::bridge::collect::lemma_collect_all;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use vstd::slice::slice_subrange;
use std::sync::Arc;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::row_evaluation::ev_pred;
use crate::agent::planning::conjunct_totality::{env_classes, mrel_classes};
use crate::agent::execution::query_evaluator::eval_src;
use crate::agent::planning::column_references::skip_range;
use crate::engine_link::locality::{env_agree, db_agree, col_read_ok};
use crate::agent::relations::tuple_lists::null_tuple;
use crate::agent::joins::left::index_left_join::gather_rows;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::relations::sources::{Src, src_ok};

verus! {

// ------------------------------------------------------------------------------------------- key codes

/// The code of a key that matches nothing (a NULL key), and the end of a hash chain is `NULL_ID`.
pub const NO_CODE: u64 = 0xffff_ffff_ffff_ffff;

/// Values hashed as join keys: equal under `=` exactly when structurally equal.
pub open spec fn key_kind(v: Val) -> bool {
    v is Int || v is Date || v is Text
}

/// `code` is the bucket of key `v` in a table of `cap` buckets (`NO_CODE` for a NULL key).
pub open spec fn code_ok(code: u64, v: Val, cap: u64) -> bool {
    ||| v is Null && code == NO_CODE
    ||| key_kind(v) && code as int == (val_hash(v) as int) % (cap as int)
}

pub open spec fn eq_true(u: Val, v: Val) -> bool {
    ||| cmp_truth(CmpOp::Eq, u, v) == Ok::<Truth, SqlError>(Truth::True)
    ||| cmp_truth(CmpOp::Eq, v, u) == Ok::<Truth, SqlError>(Truth::True)
}

pub open spec fn has_key(p: Pred, x: nat, y: nat) -> bool
    decreases p,
{
    match p {
        Pred::And(a, b) => has_key(*a, x, y) || has_key(*b, x, y),
        Pred::Cmp { op, a, b } => op == CmpOp::Eq && match (a, b) {
            (Expr::Col(i), Expr::Col(j)) => (i == x && j == y) || (i == y && j == x),
            _ => false,
        },
        _ => false,
    }
}

pub proof fn lemma_has_key(db: Database, env: Row, p: Pred, x: nat, y: nat)
    requires
        has_key(p, x, y),
        eval_pred(db, env, p) == Ok::<Truth, SqlError>(Truth::True),
    ensures
        x < env.len(),
        y < env.len(),
        eq_true(env[x as int], env[y as int]),
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            assert(eval_pred(db, env, *a) is Ok);
            assert(eval_pred(db, env, *b) is Ok);
            let ta = eval_pred(db, env, *a)->Ok_0;
            let tb = eval_pred(db, env, *b)->Ok_0;
            assert(truth_and(ta, tb) == Truth::True);
            assert(ta == Truth::True && tb == Truth::True);
            if has_key(*a, x, y) {
                lemma_has_key(db, env, *a, x, y);
            } else {
                lemma_has_key(db, env, *b, x, y);
            }
        },
        Pred::Cmp { op, a, b } => {
            match (a, b) {
                (Expr::Col(i), Expr::Col(j)) => {
                    assert(eval_expr(db, env, a) is Ok);
                    assert(i < env.len());
                    assert(eval_expr(db, env, a) == Ok::<Val, SqlError>(env[i as int]));
                    assert(eval_expr(db, env, b) is Ok);
                    assert(j < env.len());
                    assert(eval_expr(db, env, b) == Ok::<Val, SqlError>(env[j as int]));
                    assert(cmp_truth(op, env[i as int], env[j as int]) == Ok::<Truth, SqlError>(Truth::True));
                },
                _ => {},
            }
        },
        _ => {},
    }
}

pub proof fn lemma_key_eq(u: Val, v: Val)
    requires
        key_kind(u),
        key_kind(v),
        eq_true(u, v),
    ensures
        u == v,
{
    match (u, v) {
        (Val::Text(a), Val::Text(b)) => {
            lemma_lex_cmp_zero(a, b);
            lemma_lex_cmp_zero(b, a);
        },
        _ => {},
    }
}

/// For every pair of rows: a left row with a NULL key, or with a code other than the right row's, does not
/// satisfy the ON condition.
pub open spec fn codes_sound(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred, lcodes: Seq<u64>,
    rcodes: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() && (lcodes[i] == NO_CODE || lcodes[i] != rcodes[j])
        ==> #[trigger] eval_pred(db, c + lrows[i] + rrows[j], on) != Ok::<Truth, SqlError>(Truth::True)
}

/// A pair whose right code is not `NO_CODE` satisfies the ON condition exactly when every condition of `rest` holds.
pub open spec fn rest_pair(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred, rest: Seq<Pred>, lcodes: Seq<u64>,
    rcodes: Seq<u64>, i: int, j: int) -> bool {
    lcodes[i] != NO_CODE && rcodes[j] == lcodes[i] ==> ((eval_pred(db, c + lrows[i] + rrows[j], on) == Ok::<Truth, SqlError>(Truth::True))
        == all_conj_true(db, c + lrows[i] + rrows[j], rest))
}

pub open spec fn rest_sound(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred, rest: Seq<Pred>, lcodes: Seq<u64>,
    rcodes: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() ==> #[trigger] rest_pair(db, c, lrows, rrows, on, rest, lcodes, rcodes, i, j)
}

proof fn lemma_codes_sound(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred, x: nat, y: nat, wl: nat,
    lcodes: Seq<u64>, rcodes: Seq<u64>, cap: u64)
    requires
        has_key(on, x, y),
        c.len() <= x,
        x < c.len() + wl,
        c.len() + wl <= y,
        cap > 0,
        lcodes.len() == lrows.len(),
        rcodes.len() == rrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl,
        forall|i: int| 0 <= i < lrows.len() ==> x < (c + #[trigger] lrows[i]).len()
            && code_ok(lcodes[i], (c + lrows[i])[x as int], cap),
        forall|j: int| 0 <= j < rrows.len() ==> y - wl < (c + #[trigger] rrows[j]).len()
            && code_ok(rcodes[j], (c + rrows[j])[y - wl], cap),
    ensures
        codes_sound(db, c, lrows, rrows, on, lcodes, rcodes),
{
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len()
        && (lcodes[i] == NO_CODE || lcodes[i] != rcodes[j]) implies
        #[trigger] eval_pred(db, c + lrows[i] + rrows[j], on) != Ok::<Truth, SqlError>(Truth::True) by {
        let e = c + lrows[i] + rrows[j];
        if eval_pred(db, e, on) == Ok::<Truth, SqlError>(Truth::True) {
            lemma_has_key(db, e, on, x, y);
            let u = (c + lrows[i])[x as int];
            let v = (c + rrows[j])[y - wl];
            assert(lrows[i].len() == wl);
            assert(e[x as int] == u);
            assert(e[y as int] == rrows[j][y - c.len() - wl]);
            assert(e[y as int] == v);
            assert(code_ok(lcodes[i], u, cap));
            assert(code_ok(rcodes[j], v, cap));
            if u is Null || v is Null {
                assert(!eq_true(u, v));
            } else {
                lemma_key_eq(u, v);
            }
        }
    }
}

// ------------------------------------------------------------------------------------------- inputs side by side

pub proof fn lemma_prefix_left<'a>(a: Seq<Input<'a>>, b: Seq<Input<'a>>, k: nat)
    requires k <= a.len(),
    ensures prefix_width(a + b, k) == prefix_width(a, k),
    decreases k,
{
    if k > 0 {
        lemma_prefix_left(a, b, (k - 1) as nat);
        assert((a + b)[k - 1] == a[k - 1]);
    }
}

pub proof fn lemma_prefix_right<'a>(a: Seq<Input<'a>>, b: Seq<Input<'a>>, k: nat)
    requires k <= b.len(),
    ensures prefix_width(a + b, a.len() + k) == prefix_width(a, a.len()) + prefix_width(b, k),
    decreases k,
{
    if k == 0 {
        lemma_prefix_left(a, b, a.len());
    } else {
        lemma_prefix_right(a, b, (k - 1) as nat);
        assert((a + b)[a.len() + k - 1] == b[k - 1]);
    }
}

proof fn lemma_trow_left<'a>(db: Database, a: Seq<Input<'a>>, b: Seq<Input<'a>>, ta: Seq<u32>, tb: Seq<u32>, k: nat)
    requires k <= a.len(), ta.len() == a.len(),
    ensures tuple_row_k(db, a + b, ta + tb, k) == tuple_row_k(db, a, ta, k),
    decreases k,
{
    if k > 0 {
        lemma_trow_left(db, a, b, ta, tb, (k - 1) as nat);
        assert((a + b)[k - 1] == a[k - 1]);
        assert((ta + tb)[k - 1] == ta[k - 1]);
    }
}

proof fn lemma_trow_right<'a>(db: Database, a: Seq<Input<'a>>, b: Seq<Input<'a>>, ta: Seq<u32>, tb: Seq<u32>, k: nat)
    requires k <= b.len(), ta.len() == a.len(), tb.len() == b.len(),
    ensures tuple_row_k(db, a + b, ta + tb, a.len() + k) == tuple_row_k(db, a, ta, a.len()) + tuple_row_k(db, b, tb, k),
    decreases k,
{
    if k == 0 {
        lemma_trow_left(db, a, b, ta, tb, a.len());
        assert(tuple_row_k(db, b, tb, 0) =~= Seq::<Val>::empty());
        assert(tuple_row_k(db, a, ta, a.len()) + Seq::<Val>::empty() =~= tuple_row_k(db, a, ta, a.len()));
    } else {
        let k1 = (k - 1) as nat;
        lemma_trow_right(db, a, b, ta, tb, k1);
        assert((a + b)[(a.len() + k1) as int] == b[k1 as int]);
        assert((ta + tb)[(a.len() + k1) as int] == tb[k1 as int]);
        let x = tuple_row_k(db, a, ta, a.len());
        let y = tuple_row_k(db, b, tb, k1);
        let s = slot_row(db, &b[k1 as int], tb[k1 as int]);
        assert(tuple_row_k(db, a + b, ta + tb, a.len() + k) == tuple_row_k(db, a + b, ta + tb, a.len() + k1) + s);
        assert((x + y) + s =~= x + (y + s));
    }
}

pub proof fn lemma_tuple_concat<'a>(db: Database, a: Seq<Input<'a>>, b: Seq<Input<'a>>, ta: Seq<u32>, tb: Seq<u32>)
    requires ta.len() == a.len(), tb.len() == b.len(),
    ensures
        tuple_row(db, a + b, ta + tb) == tuple_row(db, a, ta) + tuple_row(db, b, tb),
        tuple_ok(db, a, ta) && tuple_ok(db, b, tb) ==> tuple_ok(db, a + b, ta + tb),
{
    lemma_trow_right(db, a, b, ta, tb, b.len());
    assert((a + b).len() == a.len() + b.len());
    if tuple_ok(db, a, ta) && tuple_ok(db, b, tb) {
        assert forall|k: int| 0 <= k < (a + b).len() implies
            (#[trigger] (ta + tb)[k] == NULL_ID || (ta + tb)[k] < input_len(db, &(a + b)[k])) by {
            if k < a.len() {
                assert((ta + tb)[k] == ta[k] && (a + b)[k] == a[k]);
            } else {
                assert((ta + tb)[k] == tb[k - a.len()] && (a + b)[k] == b[k - a.len()]);
            }
        }
    }
}

proof fn lemma_null_tuple_row_k<'a>(db: Database, b: Seq<Input<'a>>, k: nat)
    requires k <= b.len(),
    ensures tuple_row_k(db, b, null_tuple(b.len()), k) == null_row(prefix_width(b, k)),
    decreases k,
{
    if k == 0 {
        assert(null_row(0) =~= Seq::<Val>::empty());
    } else {
        let k1 = (k - 1) as nat;
        lemma_null_tuple_row_k(db, b, k1);
        assert(null_tuple(b.len())[k1 as int] == NULL_ID);
        assert(null_row(prefix_width(b, k1)) + null_row(input_width(&b[k1 as int])) =~= null_row(prefix_width(b, k)));
    }
}

pub proof fn lemma_null_tuple<'a>(db: Database, b: Seq<Input<'a>>)
    ensures
        tuple_row(db, b, null_tuple(b.len())) == null_row(prefix_width(b, b.len())),
        tuple_ok(db, b, null_tuple(b.len())),
{
    lemma_null_tuple_row_k(db, b, b.len());
}

pub proof fn lemma_rows_width<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, pm: Seq<(usize, usize)>)
    requires
        db.schema == schema_spec(),
        crate::spec::typing::db_wf(db),
        db.tables.len() == TABLE_COUNT,
        inputs_wf(db, inputs),
        rowset_wf(db, inputs, rs),
        posmap_ok(pm, inputs),
    ensures
        forall|q: int| 0 <= q < rs.n ==> (#[trigger] src_rows(db, inputs, rs)[q]).len() == pm.len(),
{
    assert forall|q: int| 0 <= q < rs.n implies (#[trigger] src_rows(db, inputs, rs)[q]).len() == pm.len() by {
        assert(tuple_ok(db, inputs, src_tuple(rs, q)));
        lemma_tuple_row_k(db, inputs, src_tuple(rs, q), inputs.len());
    }
}

pub fn concat_posmap<'a>(lpm: &Vec<(usize, usize)>, rpm: &Vec<(usize, usize)>, ml: usize, Ghost(lin): Ghost<Seq<Input<'a>>>,
    Ghost(rin): Ghost<Seq<Input<'a>>>) -> (pm: Vec<(usize, usize)>)
    requires
        posmap_ok(lpm@, lin),
        posmap_ok(rpm@, rin),
        ml == lin.len(),
        lin.len() + rin.len() <= usize::MAX,
    ensures
        posmap_ok(pm@, lin + rin),
{
    let mut pm: Vec<(usize, usize)> = Vec::new();
    let nl = lpm.len();
    let mut p: usize = 0;
    while p < nl
        invariant
            nl == lpm@.len(),
            p <= nl,
            pm@.len() == p,
            forall|q: int| 0 <= q < p ==> pm@[q] == lpm@[q],
        decreases nl - p,
    {
        pm.push(lpm[p]);
        p = p + 1;
    }
    let nr = rpm.len();
    let mut p: usize = 0;
    while p < nr
        invariant
            nl == lpm@.len(),
            nr == rpm@.len(),
            posmap_ok(rpm@, rin),
            ml == lin.len(),
            lin.len() + rin.len() <= usize::MAX,
            p <= nr,
            pm@.len() == nl + p,
            forall|q: int| 0 <= q < nl ==> pm@[q] == lpm@[q],
            forall|q: int| 0 <= q < p ==> pm@[nl + q] == ((rpm@[q].0 + ml) as usize, rpm@[q].1),
        decreases nr - p,
    {
        let (k, c) = rpm[p];
        proof {
            assert(k < rin.len());
        }
        pm.push((k + ml, c));
        p = p + 1;
    }
    proof {
        let ab = lin + rin;
        lemma_prefix_right(lin, rin, rin.len());
        assert(ab.len() == lin.len() + rin.len());
        assert forall|q: int| 0 <= q < pm@.len() implies {
            let (k, c) = #[trigger] pm@[q];
            &&& k < ab.len()
            &&& c < input_width(&ab[k as int])
            &&& q == prefix_width(ab, k as nat) + c
        } by {
            if q < nl {
                let (k, c) = lpm@[q];
                assert(pm@[q] == lpm@[q]);
                assert(ab[k as int] == lin[k as int]);
                lemma_prefix_left(lin, rin, k as nat);
            } else {
                let q2 = q - nl;
                let (k, c) = rpm@[q2];
                assert(pm@[nl + q2] == ((k + ml) as usize, c));
                assert(ab[(k + ml) as int] == rin[k as int]);
                lemma_prefix_right(lin, rin, k as nat);
            }
        }
    }
    pm
}

// ------------------------------------------------------------------------------------------- totality

proof fn lemma_nullable_row(r: Row, cs: Seq<VClass>)
    requires row_in(r, cs),
    ensures row_in(r, nullable_classes(cs)),
{
    assert forall|i: int| 0 <= i < r.len() implies in_class(#[trigger] r[i], nullable_classes(cs)[i]) by {
        assert(in_class(r[i], cs[i]));
    }
}

/// Classes of every position of the environment rows of every tuple (NULL ids included: every input's classes
/// are made nullable).
pub fn tuple_classes<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Option<Vec<VClass>>)
    requires env_ok(env, db),
    ensures
        r matches Some(cls) ==> forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
            #[trigger] row_in(env_row(db, env, tup), cls@),
{
    let no_inputs: Vec<Input<'a>> = Vec::new();
    let no_pm: Vec<(usize, usize)> = Vec::new();
    let cenv = Env { ctx: env.ctx, tabs: env.tabs, inputs: &no_inputs, posmap: &no_pm };
    let mut cls = env_classes(&cenv, Ghost(db))?;
    proof {
        let e = Seq::<u32>::empty();
        assert(full_tuple(db, no_inputs@, e));
        assert(row_in(env_row(db, &cenv, e), cls@));
        assert(env_row(db, &cenv, e) =~= svals_view(env.ctx@));
        assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) implies
            #[trigger] row_in(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, 0), cls@) by {
            assert(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, 0) =~= svals_view(env.ctx@));
        }
    }
    let sch = schema_exec();
    let m = env.inputs.len();
    let mut k: usize = 0;
    while k < m
        invariant
            env_ok(env, db),
            view_schema(sch@) == schema_spec(),
            m == env.inputs@.len(),
            k <= m,
            forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==>
                #[trigger] row_in(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, k as nat), cls@),
        decreases m - k,
    {
        let ghost inp = env.inputs@[k as int];
        let ic: Vec<VClass> = match &env.inputs[k] {
            Input::Base(t) => {
                proof { assert(input_wf(db, &env.inputs@[k as int])); }
                let c = table_classes_exec(&sch[*t]);
                proof {
                    assert(view_table_schema(sch@[*t as int]) == schema_spec()[*t as int]);
                    lemma_table_rows_in(db, *t as int);
                    assert forall|id: u32| (id as int) < input_len(db, &inp) implies #[trigger] row_in(slot_row(db, &inp, id), c@) by {
                        assert(row_in(db.tables[*t as int][id as int], table_classes(db.schema[*t as int])));
                    }
                    assert(c@.len() == input_width(&inp));
                }
                c
            },
            Input::Mat(mr) => {
                proof { assert(input_wf(db, &env.inputs@[k as int])); }
                let c = match mrel_classes(mr) { Some(c) => c, None => { return None; } };
                proof {
                    assert forall|id: u32| (id as int) < input_len(db, &inp) implies #[trigger] row_in(slot_row(db, &inp, id), c@) by {
                        assert(mrel_rows(mr)[id as int] == mrel_row(mr, id as int));
                    }
                    assert(c@.len() == input_width(&inp));
                }
                c
            },
        };
        let mut nc = nullable_classes_exec(&ic);
        proof {
            assert forall|id: u32| id == NULL_ID || (id as int) < input_len(db, &inp) implies
                #[trigger] row_in(slot_row(db, &inp, id), nc@) by {
                if id == NULL_ID {
                    assert forall|i: int| 0 <= i < slot_row(db, &inp, id).len() implies
                        in_class(#[trigger] slot_row(db, &inp, id)[i], nc@[i]) by {}
                } else {
                    assert(row_in(slot_row(db, &inp, id), ic@));
                    lemma_nullable_row(slot_row(db, &inp, id), ic@);
                }
            }
            assert forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) implies
                #[trigger] row_in(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, (k + 1) as nat), cls@ + nc@) by {
                let a = svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, k as nat);
                let b = slot_row(db, &env.inputs@[k as int], tup[k as int]);
                assert(row_in(a, cls@));
                assert(tup[k as int] == NULL_ID || tup[k as int] < input_len(db, &env.inputs@[k as int]));
                assert(row_in(b, nc@));
                lemma_row_in_concat(a, cls@, b, nc@);
                assert(svals_view(env.ctx@) + tuple_row_k(db, env.inputs@, tup, (k + 1) as nat) =~= a + b);
            }
        }
        cls.append(&mut nc);
        k = k + 1;
    }
    Some(cls)
}

// ------------------------------------------------------------------------------------------- key search

pub fn find_key(p: &EPred, lo: usize, mid: usize, hi: usize) -> (r: Option<(usize, usize)>)
    ensures
        r matches Some(k) ==> lo <= k.0 && k.0 < mid && mid <= k.1 && k.1 < hi && has_key(view_pred(*p), k.0 as nat, k.1 as nat),
    decreases p,
{
    match p {
        EPred::And(a, b) => {
            proof {
                assert(view_pred(*p) == Pred::And(Box::new(view_pred(**a)), Box::new(view_pred(**b))));
            }
            match find_key(a, lo, mid, hi) {
                Some(k) => Some(k),
                None => find_key(b, lo, mid, hi),
            }
        },
        EPred::Cmp { op, a, b } => {
            match op {
                CmpOp::Eq => {},
                _ => { return None; },
            }
            let i = match a { EExpr::Col(i) => *i, _ => { return None; } };
            let j = match b { EExpr::Col(j) => *j, _ => { return None; } };
            proof {
                assert(*op is Eq);
                assert(view_expr(*a) == Expr::Col(i as nat));
                assert(view_expr(*b) == Expr::Col(j as nat));
                assert(view_pred(*p) == Pred::Cmp { op: *op, a: view_expr(*a), b: view_expr(*b) });
                assert(view_pred(*p) == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(i as nat), b: Expr::Col(j as nat) });
            }
            if lo <= i && i < mid && mid <= j && j < hi {
                Some((i, j))
            } else if lo <= j && j < mid && mid <= i && i < hi {
                Some((j, i))
            } else {
                None
            }
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- tuples and codes

fn write_tuple(buf: &mut Vec<u32>, off: usize, rs: &RowSet, r: usize)
    requires
        off + rs.ids@.len() <= old(buf)@.len(),
        forall|k: int| 0 <= k < rs.ids@.len() ==> r < (#[trigger] rs.ids@[k])@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < old(buf)@.len() ==> #[trigger] final(buf)@[k] ==
            if off <= k < off + rs.ids@.len() { rs.ids@[k - off]@[r as int] } else { old(buf)@[k] },
{
    let m = rs.ids.len();
    let ghost b0 = buf@;
    let blen = buf.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == rs.ids@.len(),
            blen == b0.len(),
            off + m <= b0.len(),
            k <= m,
            buf@.len() == b0.len(),
            forall|j: int| 0 <= j < m ==> r < (#[trigger] rs.ids@[j])@.len(),
            forall|j: int| 0 <= j < b0.len() ==> #[trigger] buf@[j] ==
                if off <= j < off + k { rs.ids@[j - off]@[r as int] } else { b0[j] },
        decreases m - k,
    {
        let id = rs.ids[k][r];
        buf.set(off + k, id);
        k = k + 1;
    }
}

fn filled_u32(n: usize, x: u32) -> (v: Vec<u32>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == x,
{
    let v: Vec<u32> = vec![x; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == x by {
            assert(vstd::pervasive::cloned::<u32>(x, v@[i]));
        }
    }
    v
}

/// A vector of `n` zero codes (every row in the one bucket).
fn zero_codes(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0,
{
    let v: Vec<u64> = vec![0u64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0 by {
            assert(vstd::pervasive::cloned::<u64>(0u64, v@[i]));
        }
    }
    v
}

/// The key code of position `pos` of every tuple's environment row (`None`: a key of a kind not hashed here).
fn key_codes<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, pos: usize, cap: u64, Ghost(db): Ghost<Database>) -> (r: Option<Vec<u64>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        cap > 0,
    ensures
        r matches Some(codes) ==> codes@.len() == rs.n && forall|q: int| 0 <= q < rs.n ==>
            pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
            && code_ok(codes@[q], env_row(db, env, src_tuple(rs, q))[pos as int], cap),
{
    let m = rs.ids.len();
    let mut tup = filled_u32(m, 0);
    let n = rs.n;
    let mut codes: Vec<u64> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            cap > 0,
            m == rs.ids@.len(),
            n == rs.n,
            tup@.len() == m,
            q <= n,
            codes@.len() == q,
            forall|x: int| 0 <= x < q ==> pos < (#[trigger] env_row(db, env, src_tuple(rs, x))).len()
                && code_ok(codes@[x], env_row(db, env, src_tuple(rs, x))[pos as int], cap),
        decreases n - q,
    {
        write_tuple(&mut tup, 0, rs, q);
        proof {
            assert(tup@ =~= src_tuple(rs, q as int));
            assert(tuple_ok(db, env.inputs@, src_tuple(rs, q as int)));
        }
        let v = match read_col(env, &tup, pos, Ghost(db)) { Some(v) => v, None => { return None; } };
        let code = match v {
            SVal::Null => NO_CODE,
            SVal::Int(_) => sval_hash(v) % cap,
            SVal::Date(_) => sval_hash(v) % cap,
            SVal::Text(_) => sval_hash(v) % cap,
            _ => { return None; },
        };
        codes.push(code);
        q = q + 1;
    }
    Some(codes)
}

// ------------------------------------------------------------------------------------------- hash chains

/// `f` is the first row at or after `lo` with code `b` (`NULL_ID`: there is none).
pub open spec fn first_from(codes: Seq<u64>, b: int, lo: int, f: u32) -> bool {
    if f == NULL_ID {
        forall|j: int| lo <= j < codes.len() ==> #[trigger] codes[j] as int != b
    } else {
        &&& lo <= f < codes.len()
        &&& codes[f as int] as int == b
        &&& forall|j: int| lo <= j < f ==> #[trigger] codes[j] as int != b
    }
}

/// Bucket chains over the rows from `lo` on: `head[b]` is the first row with code `b`, `next[j]` the next row
/// with the code of row `j`.
pub open spec fn chains_ok(codes: Seq<u64>, cap: nat, head: Seq<u32>, next: Seq<u32>, lo: int) -> bool {
    &&& head.len() == cap
    &&& next.len() == codes.len()
    &&& forall|b: int| 0 <= b < cap ==> first_from(codes, b, lo, #[trigger] head[b])
    &&& forall|j: int| lo <= j < codes.len() && (codes[j] as int) < cap ==>
            first_from(codes, codes[j] as int, j + 1, #[trigger] next[j])
}

/// The hash chains of the rows' codes, every chain in row order, and the number of rows per code (saturating; a
/// sizing hint only, no proof relies on it).
fn build_chains(codes: &Vec<u64>, cap: usize) -> (r: (Vec<u32>, Vec<u32>, Vec<u32>))
    requires
        codes@.len() < NULL_ID,
        cap > 0,
    ensures
        chains_ok(codes@, cap as nat, r.0@, r.1@, 0),
        r.2@.len() == cap,
{
    let n = codes.len();
    let mut head = filled_u32(cap, NULL_ID);
    let mut next = filled_u32(n, NULL_ID);
    let mut counts = filled_u32(cap, 0);
    let mut j: usize = n;
    while j > 0
        invariant
            n == codes@.len(),
            n < NULL_ID,
            j <= n,
            chains_ok(codes@, cap as nat, head@, next@, j as int),
            counts@.len() == cap,
        decreases j,
    {
        let jj = j - 1;
        let c = codes[jj];
        if c < cap as u64 {
            let cu = c as usize;
            let h = head[cu];
            let ghost h0 = head@;
            let ghost n0 = next@;
            next.set(jj, h);
            head.set(cu, jj as u32);
            let k = counts[cu];
            if k < u32::MAX {
                counts.set(cu, k + 1);
            }
            proof {
                assert forall|b: int| 0 <= b < cap implies first_from(codes@, b, jj as int, #[trigger] head@[b]) by {
                    if b == cu as int {
                        assert(head@[b] == jj as u32);
                    } else {
                        assert(head@[b] == h0[b]);
                        assert(first_from(codes@, b, j as int, h0[b]));
                    }
                }
                assert forall|x: int| jj <= x < codes@.len() && (codes@[x] as int) < cap implies
                    first_from(codes@, codes@[x] as int, x + 1, #[trigger] next@[x]) by {
                    if x == jj as int {
                        assert(next@[x] == h0[cu as int]);
                        assert(first_from(codes@, cu as int, j as int, h0[cu as int]));
                    } else {
                        assert(next@[x] == n0[x]);
                    }
                }
            }
        } else {
            proof {
                assert forall|b: int| 0 <= b < cap implies first_from(codes@, b, jj as int, #[trigger] head@[b]) by {
                    assert(first_from(codes@, b, j as int, head@[b]));
                }
            }
        }
        j = jj;
    }
    (head, next, counts)
}

// ------------------------------------------------------------------------------------------- probing

/// The output row of a pair of left index `li` and right index `rj` (`NULL_ID`: NULL padding of width `w`).
pub open spec fn pair_row(ls: Seq<Row>, rs: Seq<Row>, w: nat, li: u32, rj: u32) -> Row {
    ls[li as int] + if rj == NULL_ID { null_row(w) } else { rs[rj as int] }
}

pub open spec fn pair_rows(ls: Seq<Row>, rs: Seq<Row>, w: nat, lidx: Seq<u32>, ridx: Seq<u32>) -> Seq<Row> {
    Seq::new(lidx.len(), |r: int| pair_row(ls, rs, w, lidx[r], ridx[r]))
}

pub open spec fn idx_ok(lidx: Seq<u32>, ridx: Seq<u32>, nl: nat, nr: nat) -> bool {
    &&& lidx.len() == ridx.len()
    &&& forall|r: int| 0 <= r < lidx.len() ==> (#[trigger] lidx[r] as int) < nl
    &&& forall|r: int| 0 <= r < ridx.len() ==> #[trigger] ridx[r] == NULL_ID || (ridx[r] as int) < nr
}

pub open spec fn join_with(l: Row, rows: Seq<Row>) -> Seq<Row> {
    rows.map_values(|r: Row| l + r)
}

proof fn lemma_pair_rows_push(ls: Seq<Row>, rs: Seq<Row>, w: nat, lidx: Seq<u32>, ridx: Seq<u32>, a: u32, b: u32)
    requires lidx.len() == ridx.len(),
    ensures pair_rows(ls, rs, w, lidx.push(a), ridx.push(b)) == pair_rows(ls, rs, w, lidx, ridx).push(pair_row(ls, rs, w, a, b)),
{
    assert(pair_rows(ls, rs, w, lidx.push(a), ridx.push(b)) =~= pair_rows(ls, rs, w, lidx, ridx).push(pair_row(ls, rs, w, a, b)));
}

proof fn lemma_idx_push(lidx: Seq<u32>, ridx: Seq<u32>, nl: nat, nr: nat, a: u32, b: u32)
    requires idx_ok(lidx, ridx, nl, nr), (a as int) < nl, b == NULL_ID || (b as int) < nr,
    ensures idx_ok(lidx.push(a), ridx.push(b), nl, nr),
{
    assert forall|r: int| 0 <= r < lidx.len() + 1 implies (#[trigger] lidx.push(a)[r] as int) < nl by {
        if r < lidx.len() { assert(lidx.push(a)[r] == lidx[r]); }
    }
    assert forall|r: int| 0 <= r < ridx.len() + 1 implies #[trigger] ridx.push(b)[r] == NULL_ID || (ridx.push(b)[r] as int) < nr by {
        if r < ridx.len() { assert(ridx.push(b)[r] == ridx[r]); }
    }
}

pub proof fn lemma_keep_step(rows: Seq<Row>, t: Seq<Truth>, p: int)
    requires 0 <= p < rows.len(), p < t.len(),
    ensures
        keep_true(rows.take(p + 1), t.take(p + 1)) == if t[p] is True {
            keep_true(rows.take(p), t.take(p)).push(rows[p])
        } else {
            keep_true(rows.take(p), t.take(p))
        },
{
    assert(rows.take(p + 1).drop_last() =~= rows.take(p));
    assert(t.take(p + 1).drop_last() =~= t.take(p));
    assert(rows.take(p + 1).last() == rows[p]);
    assert(t.take(p + 1).last() == t[p]);
}

pub proof fn lemma_keep_skip(rows: Seq<Row>, t: Seq<Truth>, a: int, b: int)
    requires
        0 <= a <= b,
        b <= rows.len(),
        b <= t.len(),
        forall|j: int| a <= j < b ==> !(#[trigger] t[j] is True),
    ensures
        keep_true(rows.take(b), t.take(b)) == keep_true(rows.take(a), t.take(a)),
    decreases b - a,
{
    if a < b {
        lemma_keep_skip(rows, t, a, b - 1);
        lemma_keep_step(rows, t, b - 1);
    }
}

pub open spec fn on_total(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred) -> bool {
    forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() ==> #[trigger] eval_pred(db, c + lrows[i] + rrows[j], on) is Ok
}

/// The ON truth values of every pair (`truths[i][j]`: left row i with right row j).
pub open spec fn truth_matrix(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred) -> Seq<Seq<Truth>> {
    Seq::new(lrows.len(), |i: int| Seq::new(rrows.len(), |j: int| eval_pred(db, c + lrows[i] + rrows[j], on)->Ok_0))
}

/// The output pairs of left tuple `i`: its matching right tuples in right order, or one padded pair. `false`: the
/// ON condition was not evaluated on some pair.
fn probe_one<'a, 'b>(env: &Env<'a, 'b>, on: &'a EPred, rest: &Vec<&'a EPred>, lrs: &RowSet, rrs: &RowSet, i: usize, b: u64, rcodes: &Vec<u64>,
    head: &Vec<u32>, next: &Vec<u32>, tup: &mut Vec<u32>, lidx: &mut Vec<u32>, ridx: &mut Vec<u32>,
    Ghost(db): Ghost<Database>, Ghost(lin): Ghost<Seq<Input<'a>>>, Ghost(rin): Ghost<Seq<Input<'a>>>,
    Ghost(t): Ghost<Seq<Truth>>) -> (ok: bool)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rowset_wf(db, lin, lrs),
        rowset_wf(db, rin, rrs),
        i < lrs.n,
        lrs.n < NULL_ID,
        rrs.n < NULL_ID,
        rcodes@.len() == rrs.n,
        b == NO_CODE || (b as int) < head@.len(),
        chains_ok(rcodes@, head@.len(), head@, next@, 0),
        t.len() == rrs.n,
        forall|j: int| 0 <= j < rrs.n ==> eval_pred(db, svals_view(env.ctx@) + src_rows(db, lin, lrs)[i as int]
            + src_rows(db, rin, rrs)[j], view_pred(*on)) == Ok::<Truth, SqlError>(#[trigger] t[j]),
        forall|j: int| 0 <= j < rrs.n && (b == NO_CODE || rcodes@[j] != b) ==> !(#[trigger] t[j] is True),
        forall|j: int| 0 <= j < rrs.n && b != NO_CODE && rcodes@[j] == b ==> ((#[trigger] t[j] == Truth::True) == all_conj_true(db,
            svals_view(env.ctx@) + src_rows(db, lin, lrs)[i as int] + src_rows(db, rin, rrs)[j], conj_views(rest@))),
        old(tup)@.len() == lin.len() + rin.len(),
        idx_ok(old(lidx)@, old(ridx)@, lrs.n as nat, rrs.n as nat),
    ensures
        final(tup)@.len() == lin.len() + rin.len(),
        ok ==> idx_ok(final(lidx)@, final(ridx)@, lrs.n as nat, rrs.n as nat),
        ok ==> pair_rows(src_rows(db, lin, lrs), src_rows(db, rin, rrs), prefix_width(rin, rin.len()), final(lidx)@, final(ridx)@)
            == pair_rows(src_rows(db, lin, lrs), src_rows(db, rin, rrs), prefix_width(rin, rin.len()), old(lidx)@, old(ridx)@)
                + left_join_one(src_rows(db, lin, lrs)[i as int], src_rows(db, rin, rrs), t, prefix_width(rin, rin.len())),
{
    let ghost lrows = src_rows(db, lin, lrs);
    let ghost rrows = src_rows(db, rin, rrs);
    let ghost w = prefix_width(rin, rin.len());
    let ghost c = svals_view(env.ctx@);
    let ghost l = lrows[i as int];
    let ghost l0 = lidx@;
    let ghost r0 = ridx@;
    let ghost onp = view_pred(*on);
    let nr = rrs.n;
    let ml = lrs.ids.len();
    write_tuple(tup, 0, lrs, i);
    let mut any = false;
    let hl = head.len();
    if b < hl as u64 {
        let bu = b as usize;
        let mut cur = head[bu];
        let ghost mut pos: int = 0;
        proof {
            assert(rrows.take(0) =~= Seq::<Row>::empty());
            assert(t.take(0) =~= Seq::<Truth>::empty());
            assert(join_with(l, keep_true(rrows.take(0), t.take(0))) =~= Seq::<Row>::empty());
            assert(pair_rows(lrows, rrows, w, lidx@, ridx@) =~= pair_rows(lrows, rrows, w, l0, r0) + Seq::<Row>::empty());
        }
        while cur != NULL_ID
            invariant
                env_ok(env, db),
                env.inputs@ == lin + rin,
                rowset_wf(db, lin, lrs),
                rowset_wf(db, rin, rrs),
                i < lrs.n,
                lrs.n < NULL_ID,
                nr == rrs.n,
                nr < NULL_ID,
                ml == lrs.ids@.len(),
                ml == lin.len(),
                rcodes@.len() == nr,
                b != NO_CODE,
                (b as int) < head@.len(),
                bu as int == b as int,
                chains_ok(rcodes@, head@.len(), head@, next@, 0),
                t.len() == nr,
                lrows == src_rows(db, lin, lrs),
                rrows == src_rows(db, rin, rrs),
                c == svals_view(env.ctx@),
                l == lrows[i as int],
                onp == view_pred(*on),
                forall|j: int| 0 <= j < nr ==> eval_pred(db, c + l + rrows[j], onp) == Ok::<Truth, SqlError>(#[trigger] t[j]),
                forall|j: int| 0 <= j < nr && rcodes@[j] != b ==> !(#[trigger] t[j] is True),
                forall|j: int| 0 <= j < nr && rcodes@[j] == b ==> ((#[trigger] t[j] == Truth::True)
                    == all_conj_true(db, c + l + rrows[j], conj_views(rest@))),
                tup@.len() == lin.len() + rin.len(),
                forall|k: int| 0 <= k < ml ==> #[trigger] tup@[k] == lrs.ids@[k]@[i as int],
                0 <= pos <= nr,
                first_from(rcodes@, b as int, pos, cur),
                idx_ok(lidx@, ridx@, lrs.n as nat, nr as nat),
                pair_rows(lrows, rrows, w, lidx@, ridx@) == pair_rows(lrows, rrows, w, l0, r0)
                    + join_with(l, keep_true(rrows.take(pos), t.take(pos))),
                any == (keep_true(rrows.take(pos), t.take(pos)).len() > 0),
            decreases nr - pos,
        {
            let j = cur as usize;
            write_tuple(tup, ml, rrs, j);
            let ghost lt = src_tuple(lrs, i as int);
            let ghost rt = src_tuple(rrs, j as int);
            proof {
                assert(tup@ =~= lt + rt);
                assert(tuple_ok(db, lin, lt));
                assert(tuple_ok(db, rin, rt));
                lemma_tuple_concat(db, lin, rin, lt, rt);
                assert(env_row(db, env, tup@) == c + (l + rrows[j as int]));
                assert(c + (l + rrows[j as int]) =~= c + l + rrows[j as int]);
            }
            let hit = match rest_true(env, rest, tup, Ghost(db)) { Some(h) => h, None => { return false; } };
            proof {
                assert(rcodes@[j as int] as int == b as int);
                assert(hit == (t[j as int] == Truth::True));
                assert forall|x: int| pos <= x < j implies !(#[trigger] t[x] is True) by {
                    assert(rcodes@[x] as int != b as int);
                }
                lemma_keep_skip(rrows, t, pos, j as int);
                lemma_keep_step(rrows, t, j as int);
            }
            let ghost kb = keep_true(rrows.take(j as int), t.take(j as int));
            if hit {
                {
                    let ghost la = lidx@;
                    let ghost ra = ridx@;
                    lidx.push(i as u32);
                    ridx.push(j as u32);
                    any = true;
                    proof {
                        lemma_pair_rows_push(lrows, rrows, w, la, ra, i as u32, j as u32);
                        lemma_idx_push(la, ra, lrs.n as nat, nr as nat, i as u32, j as u32);
                        assert(pair_row(lrows, rrows, w, i as u32, j as u32) == l + rrows[j as int]);
                        assert(join_with(l, kb.push(rrows[j as int])) =~= join_with(l, kb).push(l + rrows[j as int]));
                        assert((pair_rows(lrows, rrows, w, l0, r0) + join_with(l, kb)).push(l + rrows[j as int])
                            =~= pair_rows(lrows, rrows, w, l0, r0) + join_with(l, kb).push(l + rrows[j as int]));
                    }
                }
            }
            proof {
                pos = j + 1;
            }
            cur = next[j];
        }
        proof {
            assert forall|x: int| pos <= x < nr implies !(#[trigger] t[x] is True) by {
                assert(rcodes@[x] as int != b as int);
            }
            lemma_keep_skip(rrows, t, pos, nr as int);
            assert(rrows.take(nr as int) =~= rrows);
            assert(t.take(nr as int) =~= t);
        }
    } else {
        proof {
            lemma_keep_skip(rrows, t, 0, nr as int);
            assert(rrows.take(nr as int) =~= rrows);
            assert(t.take(nr as int) =~= t);
            assert(rrows.take(0) =~= Seq::<Row>::empty());
            assert(t.take(0) =~= Seq::<Truth>::empty());
            assert(pair_rows(lrows, rrows, w, lidx@, ridx@) =~= pair_rows(lrows, rrows, w, l0, r0) + join_with(l, keep_true(rrows, t)));
        }
    }
    // Here: the pairs so far are the old ones and the matches of `l`, `any` tells whether there is one.
    proof {
        assert(pair_rows(lrows, rrows, w, lidx@, ridx@) == pair_rows(lrows, rrows, w, l0, r0) + join_with(l, keep_true(rrows, t)));
        assert(any == (keep_true(rrows, t).len() > 0));
    }
    if !any {
        let ghost la = lidx@;
        let ghost ra = ridx@;
        lidx.push(i as u32);
        ridx.push(NULL_ID);
        proof {
            lemma_pair_rows_push(lrows, rrows, w, la, ra, i as u32, NULL_ID);
            lemma_idx_push(la, ra, lrs.n as nat, nr as nat, i as u32, NULL_ID);
            assert(join_with(l, keep_true(rrows, t)) =~= Seq::<Row>::empty());
            assert(pair_rows(lrows, rrows, w, lidx@, ridx@) =~= pair_rows(lrows, rrows, w, l0, r0) + seq![l + null_row(w)]);
        }
    }
    true
}

fn probe_all<'a, 'b>(env: &Env<'a, 'b>, on: &'a EPred, rest: &Vec<&'a EPred>, lrs: &RowSet, rrs: &RowSet, lcodes: &Vec<u64>, rcodes: &Vec<u64>,
    head: &Vec<u32>, next: &Vec<u32>, Ghost(db): Ghost<Database>, Ghost(lin): Ghost<Seq<Input<'a>>>,
    Ghost(rin): Ghost<Seq<Input<'a>>>) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rowset_wf(db, lin, lrs),
        rowset_wf(db, rin, rrs),
        lrs.n < NULL_ID,
        rrs.n < NULL_ID,
        lcodes@.len() == lrs.n,
        rcodes@.len() == rrs.n,
        forall|i: int| 0 <= i < lrs.n ==> #[trigger] lcodes@[i] == NO_CODE || (lcodes@[i] as int) < head@.len(),
        chains_ok(rcodes@, head@.len(), head@, next@, 0),
        on_total(db, svals_view(env.ctx@), src_rows(db, lin, lrs), src_rows(db, rin, rrs), view_pred(*on)),
        codes_sound(db, svals_view(env.ctx@), src_rows(db, lin, lrs), src_rows(db, rin, rrs), view_pred(*on), lcodes@, rcodes@),
        rest_sound(db, svals_view(env.ctx@), src_rows(db, lin, lrs), src_rows(db, rin, rrs), view_pred(*on), conj_views(rest@), lcodes@, rcodes@),
    ensures
        r matches Some(p) ==> idx_ok(p.0@, p.1@, lrs.n as nat, rrs.n as nat)
            && pair_rows(src_rows(db, lin, lrs), src_rows(db, rin, rrs), prefix_width(rin, rin.len()), p.0@, p.1@)
                == left_join_rows(src_rows(db, lin, lrs), src_rows(db, rin, rrs),
                    truth_matrix(db, svals_view(env.ctx@), src_rows(db, lin, lrs), src_rows(db, rin, rrs), view_pred(*on)),
                    prefix_width(rin, rin.len())),
{
    let ghost lrows = src_rows(db, lin, lrs);
    let ghost rrows = src_rows(db, rin, rrs);
    let ghost w = prefix_width(rin, rin.len());
    let ghost c = svals_view(env.ctx@);
    let ghost onp = view_pred(*on);
    let ghost tm = truth_matrix(db, c, lrows, rrows, onp);
    let nl = lrs.n;
    let mut tup = filled_u32(env.inputs.len(), 0);
    let mut lidx: Vec<u32> = Vec::new();
    let mut ridx: Vec<u32> = Vec::new();
    proof {
        assert(lrows.take(0) =~= Seq::<Row>::empty());
        assert(tm.take(0) =~= Seq::<Seq<Truth>>::empty());
        assert(pair_rows(lrows, rrows, w, lidx@, ridx@) =~= Seq::<Row>::empty());
    }
    let mut i: usize = 0;
    while i < nl
        invariant
            env_ok(env, db),
            env.inputs@ == lin + rin,
            rowset_wf(db, lin, lrs),
            rowset_wf(db, rin, rrs),
            nl == lrs.n,
            lrs.n < NULL_ID,
            rrs.n < NULL_ID,
            lcodes@.len() == lrs.n,
            rcodes@.len() == rrs.n,
            forall|i: int| 0 <= i < lrs.n ==> #[trigger] lcodes@[i] == NO_CODE || (lcodes@[i] as int) < head@.len(),
            chains_ok(rcodes@, head@.len(), head@, next@, 0),
            lrows == src_rows(db, lin, lrs),
            rrows == src_rows(db, rin, rrs),
            c == svals_view(env.ctx@),
            onp == view_pred(*on),
            tm == truth_matrix(db, c, lrows, rrows, onp),
            w == prefix_width(rin, rin.len()),
            on_total(db, c, lrows, rrows, onp),
            codes_sound(db, c, lrows, rrows, onp, lcodes@, rcodes@),
            rest_sound(db, c, lrows, rrows, onp, conj_views(rest@), lcodes@, rcodes@),
            tup@.len() == lin.len() + rin.len(),
            i <= nl,
            idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
            pair_rows(lrows, rrows, w, lidx@, ridx@) == left_join_rows(lrows.take(i as int), rrows, tm.take(i as int), w),
        decreases nl - i,
    {
        let b = lcodes[i];
        let ghost t = tm[i as int];
        proof {
            assert forall|j: int| 0 <= j < rrs.n implies eval_pred(db, c + lrows[i as int] + rrows[j], onp)
                == Ok::<Truth, SqlError>(#[trigger] t[j]) by {
                assert(eval_pred(db, c + lrows[i as int] + rrows[j], onp) is Ok);
            }
            assert forall|j: int| 0 <= j < rrs.n && (b == NO_CODE || rcodes@[j] != b) implies !(#[trigger] t[j] is True) by {
                assert(eval_pred(db, c + lrows[i as int] + rrows[j], onp) != Ok::<Truth, SqlError>(Truth::True));
                assert(eval_pred(db, c + lrows[i as int] + rrows[j], onp) is Ok);
            }
            assert forall|j: int| 0 <= j < rrs.n && b != NO_CODE && rcodes@[j] == b implies ((#[trigger] t[j] == Truth::True)
                == all_conj_true(db, c + lrows[i as int] + rrows[j], conj_views(rest@))) by {
                assert(eval_pred(db, c + lrows[i as int] + rrows[j], onp) is Ok);
                assert(rest_pair(db, c, lrows, rrows, onp, conj_views(rest@), lcodes@, rcodes@, i as int, j));
            }
        }
        let ghost la = lidx@;
        let ghost ra = ridx@;
        let ok = probe_one(env, on, rest, lrs, rrs, i, b, rcodes, head, next, &mut tup, &mut lidx, &mut ridx, Ghost(db), Ghost(lin),
            Ghost(rin), Ghost(t));
        if !ok {
            return None;
        }
        proof {
            let li = lrows.take(i as int + 1);
            let ti = tm.take(i as int + 1);
            assert(li.drop_last() =~= lrows.take(i as int));
            assert(ti.drop_last() =~= tm.take(i as int));
            assert(li.last() == lrows[i as int]);
            assert(ti.last() == t);
            assert(li.len() > 0 && ti.len() > 0);
            assert(left_join_rows(li, rrows, ti, w) == left_join_rows(li.drop_last(), rrows, ti.drop_last(), w)
                + left_join_one(li.last(), rrows, ti.last(), w));
            assert(pair_rows(lrows, rrows, w, la, ra) == left_join_rows(lrows.take(i as int), rrows, tm.take(i as int), w));
            assert(pair_rows(lrows, rrows, w, lidx@, ridx@) == pair_rows(lrows, rrows, w, la, ra)
                + left_join_one(lrows[i as int], rrows, t, w));
        }
        i = i + 1;
    }
    proof {
        assert(lrows.take(nl as int) =~= lrows);
        assert(tm.take(nl as int) =~= tm);
    }
    Some((lidx, ridx))
}

// ------------------------------------------------------------------------------------------- probing by codes alone

/// Right rows `0 .. k` with code `b`, in row order.
pub open spec fn match_ids(rc: Seq<u64>, b: u64, k: int) -> Seq<u32>
    decreases k,
{
    if k <= 0 {
        Seq::empty()
    } else if rc[k - 1] == b {
        match_ids(rc, b, k - 1).push((k - 1) as u32)
    } else {
        match_ids(rc, b, k - 1)
    }
}

/// The right indices of left row `i`'s pairs when the codes decide the ON condition: the right rows of its code in
/// row order, or one `NULL_ID` (a NULL key, or no right row with its code).
pub open spec fn one_r(lc: Seq<u64>, rc: Seq<u64>, i: int) -> Seq<u32> {
    let m = match_ids(rc, lc[i], rc.len() as int);
    if lc[i] == NO_CODE || m.len() == 0 { seq![NULL_ID] } else { m }
}

pub open spec fn one_l(lc: Seq<u64>, rc: Seq<u64>, i: int) -> Seq<u32> {
    Seq::new(one_r(lc, rc, i).len(), |_r: int| i as u32)
}

pub open spec fn range_l(lc: Seq<u64>, rc: Seq<u64>, lo: int, hi: int) -> Seq<u32>
    decreases hi - lo,
{
    if hi <= lo { Seq::empty() } else { range_l(lc, rc, lo, hi - 1) + one_l(lc, rc, hi - 1) }
}

pub open spec fn range_r(lc: Seq<u64>, rc: Seq<u64>, lo: int, hi: int) -> Seq<u32>
    decreases hi - lo,
{
    if hi <= lo { Seq::empty() } else { range_r(lc, rc, lo, hi - 1) + one_r(lc, rc, hi - 1) }
}

/// The id emitted for pair index `x`: `x` itself, or (`mapped`) the id `col[x]` (`NULL_ID` kept).
pub open spec fn emit1(mapped: bool, col: Seq<u32>, x: u32) -> u32 {
    if mapped && x != NULL_ID { col[x as int] } else { x }
}

pub open spec fn emit(mapped: bool, col: Seq<u32>, s: Seq<u32>) -> Seq<u32> {
    Seq::new(s.len(), |r: int| emit1(mapped, col, s[r]))
}

/// What the code probe reads: left codes below the bucket count (or `NULL`), right chains over the right codes.
pub open spec fn probe_in(lc: Seq<u64>, rc: Seq<u64>, head: Seq<u32>, next: Seq<u32>) -> bool {
    &&& lc.len() < NULL_ID
    &&& rc.len() < NULL_ID
    &&& chains_ok(rc, head.len(), head, next, 0)
    &&& forall|i: int| 0 <= i < lc.len() ==> #[trigger] lc[i] == NO_CODE || (lc[i] as int) < head.len()
}

/// Emitting mapped ids: both sides are tuple lists of one input with one id per row.
pub open spec fn map_in(mapped: bool, ls: RowSet, rs: RowSet, nl: int, nr: int) -> bool {
    mapped ==> ls.ids@.len() == 1 && ls.ids@[0]@.len() == nl && rs.ids@.len() == 1 && rs.ids@[0]@.len() == nr
}

pub proof fn lemma_emit_push(mapped: bool, col: Seq<u32>, s: Seq<u32>, x: u32)
    ensures emit(mapped, col, s.push(x)) == emit(mapped, col, s).push(emit1(mapped, col, x)),
{
    assert(emit(mapped, col, s.push(x)) =~= emit(mapped, col, s).push(emit1(mapped, col, x)));
}

pub proof fn lemma_emit_add(mapped: bool, col: Seq<u32>, a: Seq<u32>, b: Seq<u32>)
    ensures emit(mapped, col, a + b) == emit(mapped, col, a) + emit(mapped, col, b),
{
    assert(emit(mapped, col, a + b) =~= emit(mapped, col, a) + emit(mapped, col, b));
}

pub proof fn lemma_emit_plain(col: Seq<u32>, s: Seq<u32>)
    ensures emit(false, col, s) == s,
{
    assert(emit(false, col, s) =~= s);
}

proof fn lemma_match_skip(rc: Seq<u64>, b: u64, a: int, k: int)
    requires
        0 <= a <= k <= rc.len(),
        forall|j: int| a <= j < k ==> #[trigger] rc[j] != b,
    ensures
        match_ids(rc, b, k) == match_ids(rc, b, a),
    decreases k - a,
{
    if a < k {
        lemma_match_skip(rc, b, a, k - 1);
    }
}

proof fn lemma_match_bound(rc: Seq<u64>, b: u64, k: int)
    requires 0 <= k <= rc.len(), rc.len() < NULL_ID,
    ensures forall|r: int| 0 <= r < match_ids(rc, b, k).len() ==> (#[trigger] match_ids(rc, b, k)[r] as int) < k,
    decreases k,
{
    if k > 0 {
        lemma_match_bound(rc, b, k - 1);
        let m = match_ids(rc, b, k - 1);
        if rc[k - 1] == b {
            assert forall|r: int| 0 <= r < m.push((k - 1) as u32).len() implies
                (#[trigger] m.push((k - 1) as u32)[r] as int) < k by {
                if r < m.len() {
                    assert(m.push((k - 1) as u32)[r] == m[r]);
                }
            }
        }
    }
}

proof fn lemma_range_ok(lc: Seq<u64>, rc: Seq<u64>, lo: int, hi: int)
    requires 0 <= lo, hi <= lc.len(), lc.len() < NULL_ID, rc.len() < NULL_ID,
    ensures
        range_l(lc, rc, lo, hi).len() == range_r(lc, rc, lo, hi).len(),
        forall|r: int| 0 <= r < range_l(lc, rc, lo, hi).len() ==> lo <= (#[trigger] range_l(lc, rc, lo, hi)[r] as int) < hi,
        forall|r: int| 0 <= r < range_r(lc, rc, lo, hi).len() ==>
            #[trigger] range_r(lc, rc, lo, hi)[r] == NULL_ID || (range_r(lc, rc, lo, hi)[r] as int) < rc.len(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_range_ok(lc, rc, lo, hi - 1);
        lemma_match_bound(rc, lc[hi - 1], rc.len() as int);
        let a = range_l(lc, rc, lo, hi - 1);
        let b = range_r(lc, rc, lo, hi - 1);
        let oa = one_l(lc, rc, hi - 1);
        let ob = one_r(lc, rc, hi - 1);
        assert forall|r: int| 0 <= r < (a + oa).len() implies lo <= (#[trigger] (a + oa)[r] as int) < hi by {
            if r >= a.len() {
                assert(oa[r - a.len()] == (hi - 1) as u32);
            }
        }
        assert forall|r: int| 0 <= r < (b + ob).len() implies
            #[trigger] (b + ob)[r] == NULL_ID || ((b + ob)[r] as int) < rc.len() by {
            if r >= b.len() {
                assert((b + ob)[r] == ob[r - b.len()]);
            }
        }
    }
}

proof fn lemma_range_split(lc: Seq<u64>, rc: Seq<u64>, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi,
    ensures
        range_l(lc, rc, lo, mid) + range_l(lc, rc, mid, hi) == range_l(lc, rc, lo, hi),
        range_r(lc, rc, lo, mid) + range_r(lc, rc, mid, hi) == range_r(lc, rc, lo, hi),
    decreases hi - mid,
{
    if mid < hi {
        lemma_range_split(lc, rc, lo, mid, hi - 1);
        let a = range_l(lc, rc, lo, mid);
        let b = range_l(lc, rc, mid, hi - 1);
        assert((a + b) + one_l(lc, rc, hi - 1) =~= a + (b + one_l(lc, rc, hi - 1)));
        let c = range_r(lc, rc, lo, mid);
        let d = range_r(lc, rc, mid, hi - 1);
        assert((c + d) + one_r(lc, rc, hi - 1) =~= c + (d + one_r(lc, rc, hi - 1)));
    } else {
        assert(range_l(lc, rc, lo, mid) + Seq::<u32>::empty() =~= range_l(lc, rc, lo, mid));
        assert(range_r(lc, rc, lo, mid) + Seq::<u32>::empty() =~= range_r(lc, rc, lo, mid));
    }
}

pub proof fn lemma_pair_rows_add(ls: Seq<Row>, rs: Seq<Row>, w: nat, a1: Seq<u32>, b1: Seq<u32>, a2: Seq<u32>, b2: Seq<u32>)
    requires a1.len() == b1.len(), a2.len() == b2.len(),
    ensures pair_rows(ls, rs, w, a1 + a2, b1 + b2) == pair_rows(ls, rs, w, a1, b1) + pair_rows(ls, rs, w, a2, b2),
{
    assert(pair_rows(ls, rs, w, a1 + a2, b1 + b2) =~= pair_rows(ls, rs, w, a1, b1) + pair_rows(ls, rs, w, a2, b2));
}

proof fn lemma_keep_match(rrows: Seq<Row>, t: Seq<Truth>, rc: Seq<u64>, b: u64, k: int)
    requires
        rrows.len() == rc.len(),
        t.len() == rc.len(),
        rc.len() < NULL_ID,
        0 <= k <= rc.len(),
        forall|j: int| 0 <= j < rc.len() ==> (#[trigger] t[j] is True) == (rc[j] == b),
    ensures
        keep_true(rrows.take(k), t.take(k)) == gather_rows(rrows, match_ids(rc, b, k)),
    decreases k,
{
    if k == 0 {
        assert(rrows.take(0) =~= Seq::<Row>::empty());
        assert(gather_rows(rrows, match_ids(rc, b, 0)) =~= Seq::<Row>::empty());
    } else {
        lemma_keep_match(rrows, t, rc, b, k - 1);
        lemma_keep_step(rrows, t, k - 1);
        let m = match_ids(rc, b, k - 1);
        if rc[k - 1] == b {
            assert(((k - 1) as u32) as int == k - 1);
            assert(gather_rows(rrows, m.push((k - 1) as u32)) =~= gather_rows(rrows, m).push(rrows[k - 1]));
        }
    }
}

proof fn lemma_one_join(lrows: Seq<Row>, rrows: Seq<Row>, w: nat, lc: Seq<u64>, rc: Seq<u64>, t: Seq<Truth>, i: int)
    requires
        0 <= i < lc.len(),
        lc.len() == lrows.len(),
        lc.len() < NULL_ID,
        rc.len() == rrows.len(),
        t.len() == rc.len(),
        rc.len() < NULL_ID,
        forall|j: int| 0 <= j < rc.len() ==> (#[trigger] t[j] is True) == (lc[i] != NO_CODE && rc[j] == lc[i]),
    ensures
        pair_rows(lrows, rrows, w, one_l(lc, rc, i), one_r(lc, rc, i)) == left_join_one(lrows[i], rrows, t, w),
{
    let n = rc.len() as int;
    let b = lc[i];
    let l = lrows[i];
    let m = match_ids(rc, b, n);
    assert(rrows.take(n) =~= rrows);
    assert(t.take(n) =~= t);
    assert((i as u32) as int == i);
    if b == NO_CODE {
        assert forall|j: int| 0 <= j < n implies !(#[trigger] t[j] is True) by {}
        lemma_keep_skip(rrows, t, 0, n);
        assert(rrows.take(0) =~= Seq::<Row>::empty());
        assert(keep_true(rrows, t).len() == 0);
        assert(pair_rows(lrows, rrows, w, one_l(lc, rc, i), one_r(lc, rc, i)) =~= seq![l + null_row(w)]);
    } else {
        lemma_keep_match(rrows, t, rc, b, n);
        lemma_match_bound(rc, b, n);
        if m.len() == 0 {
            assert(keep_true(rrows, t).len() == 0);
            assert(pair_rows(lrows, rrows, w, one_l(lc, rc, i), one_r(lc, rc, i)) =~= seq![l + null_row(w)]);
        } else {
            let kept = keep_true(rrows, t);
            assert(kept == gather_rows(rrows, m));
            assert forall|r: int| 0 <= r < m.len() implies #[trigger] m[r] != NULL_ID by {
                assert((m[r] as int) < n);
            }
            assert(pair_rows(lrows, rrows, w, one_l(lc, rc, i), one_r(lc, rc, i)) =~= kept.map_values(|r: Row| l + r));
        }
    }
}

proof fn lemma_range_join(lrows: Seq<Row>, rrows: Seq<Row>, w: nat, lc: Seq<u64>, rc: Seq<u64>, tm: Seq<Seq<Truth>>, k: int)
    requires
        lc.len() == lrows.len(),
        tm.len() == lrows.len(),
        lc.len() < NULL_ID,
        rc.len() == rrows.len(),
        rc.len() < NULL_ID,
        forall|i: int| 0 <= i < tm.len() ==> (#[trigger] tm[i]).len() == rc.len(),
        forall|i: int, j: int| 0 <= i < lc.len() && 0 <= j < rc.len() ==>
            (#[trigger] tm[i][j] is True) == (lc[i] != NO_CODE && rc[j] == lc[i]),
        0 <= k <= lc.len(),
    ensures
        pair_rows(lrows, rrows, w, range_l(lc, rc, 0, k), range_r(lc, rc, 0, k))
            == left_join_rows(lrows.take(k), rrows, tm.take(k), w),
    decreases k,
{
    if k == 0 {
        assert(lrows.take(0) =~= Seq::<Row>::empty());
        assert(pair_rows(lrows, rrows, w, range_l(lc, rc, 0, 0), range_r(lc, rc, 0, 0)) =~= Seq::<Row>::empty());
    } else {
        lemma_range_join(lrows, rrows, w, lc, rc, tm, k - 1);
        lemma_range_ok(lc, rc, 0, k - 1);
        lemma_pair_rows_add(lrows, rrows, w, range_l(lc, rc, 0, k - 1), range_r(lc, rc, 0, k - 1), one_l(lc, rc, k - 1),
            one_r(lc, rc, k - 1));
        let t = tm[k - 1];
        assert forall|j: int| 0 <= j < rc.len() implies (#[trigger] t[j] is True) == (lc[k - 1] != NO_CODE && rc[j] == lc[k - 1]) by {
            assert(tm[k - 1][j] == t[j]);
        }
        lemma_one_join(lrows, rrows, w, lc, rc, t, k - 1);
        let li = lrows.take(k);
        let ti = tm.take(k);
        assert(li.drop_last() =~= lrows.take(k - 1));
        assert(ti.drop_last() =~= tm.take(k - 1));
        assert(li.last() == lrows[k - 1]);
        assert(ti.last() == t);
    }
}

proof fn lemma_codes_decide(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, onp: Pred, rest: Seq<Pred>, lc: Seq<u64>,
    rc: Seq<u64>, tm: Seq<Seq<Truth>>)
    requires
        on_total(db, c, lrows, rrows, onp),
        codes_sound(db, c, lrows, rrows, onp, lc, rc),
        rest_sound(db, c, lrows, rrows, onp, rest, lc, rc),
        rest.len() == 0,
        lc.len() == lrows.len(),
        rc.len() == rrows.len(),
        tm == truth_matrix(db, c, lrows, rrows, onp),
    ensures
        tm.len() == lrows.len(),
        forall|i: int| 0 <= i < tm.len() ==> (#[trigger] tm[i]).len() == rc.len(),
        forall|i: int, j: int| 0 <= i < lc.len() && 0 <= j < rc.len() ==>
            (#[trigger] tm[i][j] is True) == (lc[i] != NO_CODE && rc[j] == lc[i]),
{
    assert forall|i: int, j: int| 0 <= i < lc.len() && 0 <= j < rc.len() implies
        (#[trigger] tm[i][j] is True) == (lc[i] != NO_CODE && rc[j] == lc[i]) by {
        let e = c + lrows[i] + rrows[j];
        assert(eval_pred(db, e, onp) is Ok);
        assert(tm[i][j] == eval_pred(db, e, onp)->Ok_0);
        if lc[i] != NO_CODE && rc[j] == lc[i] {
            assert(rest_pair(db, c, lrows, rrows, onp, rest, lc, rc, i, j));
            assert(all_conj_true(db, e, rest));
        } else {
            assert(eval_pred(db, e, onp) != Ok::<Truth, SqlError>(Truth::True));
        }
    }
}

pub proof fn lemma_put_prefix(a: Seq<u32>, k: int, x: u32)
    requires 0 <= k < a.len(),
    ensures a.update(k, x).subrange(0, k + 1) == a.subrange(0, k).push(x),
{
    assert(a.update(k, x).subrange(0, k + 1) =~= a.subrange(0, k).push(x));
}

/// The pairs of left rows `lo .. hi` (codes decide the ON condition) written to the slots `0 .. k` of `ol` (left ids)
/// and `orr` (right ids), emitted as indices or as the sides' ids (`mapped`); returns `(k, ok)`, `ok == false`: the
/// buffers were too small.
fn probe_range(lc: &Vec<u64>, head: &Vec<u32>, next: &Vec<u32>, Ghost(rc): Ghost<Seq<u64>>, lcol: &Vec<u32>, rcol: &Vec<u32>,
    mapped: bool, lo: usize, hi: usize, ol: &mut Vec<u32>, orr: &mut Vec<u32>) -> (r: (usize, bool))
    requires
        probe_in(lc@, rc, head@, next@),
        lo <= hi <= lc@.len(),
        mapped ==> lcol@.len() == lc@.len() && rcol@.len() == rc.len(),
        old(ol)@.len() == old(orr)@.len(),
    ensures
        final(ol)@.len() == old(ol)@.len(),
        final(orr)@.len() == old(orr)@.len(),
        r.1 ==> r.0 <= final(ol)@.len()
            && final(ol)@.subrange(0, r.0 as int) == emit(mapped, lcol@, range_l(lc@, rc, lo as int, hi as int))
            && final(orr)@.subrange(0, r.0 as int) == emit(mapped, rcol@, range_r(lc@, rc, lo as int, hi as int)),
    no_unwind
{
    let ghost lcs = lc@;
    let ghost nr = rc.len() as int;
    let hl = head.len();
    let cap = ol.len();
    let ghost mut gl: Seq<u32> = Seq::empty();
    let ghost mut gr: Seq<u32> = Seq::empty();
    let mut k: usize = 0;
    proof {
        assert(ol@.subrange(0, 0) =~= emit(mapped, lcol@, gl));
        assert(orr@.subrange(0, 0) =~= emit(mapped, rcol@, gr));
    }
    let mut i: usize = lo;
    while i < hi
        invariant
            probe_in(lc@, rc, head@, next@),
            lcs == lc@,
            nr == rc.len(),
            hl == head@.len(),
            lo <= i <= hi,
            hi <= lc@.len(),
            mapped ==> lcol@.len() == lc@.len() && rcol@.len() == rc.len(),
            ol@.len() == cap,
            orr@.len() == cap,
            cap == old(ol)@.len(),
            cap == old(orr)@.len(),
            k <= cap,
            gl == range_l(lcs, rc, lo as int, i as int),
            gr == range_r(lcs, rc, lo as int, i as int),
            ol@.subrange(0, k as int) == emit(mapped, lcol@, gl),
            orr@.subrange(0, k as int) == emit(mapped, rcol@, gr),
        decreases hi - i,
    {
        let b = lc[i];
        let xl: u32 = if mapped { lcol[i] } else { i as u32 };
        proof {
            assert(emit1(mapped, lcol@, i as u32) == xl);
        }
        let ghost gl0 = gl;
        let ghost gr0 = gr;
        let ghost mut pos: int = 0;
        let mut any = false;
        if b < hl as u64 {
            let mut cur = head[b as usize];
            proof {
                assert(gl =~= gl0 + Seq::new(match_ids(rc, b, 0).len(), |_r: int| i as u32));
                assert(gr =~= gr0 + match_ids(rc, b, 0));
            }
            while cur != NULL_ID
                invariant
                    probe_in(lc@, rc, head@, next@),
                    lcs == lc@,
                    nr == rc.len(),
                    hl == head@.len(),
                    lo <= i < hi,
                    hi <= lc@.len(),
                    mapped ==> lcol@.len() == lc@.len() && rcol@.len() == rc.len(),
                    b == lc@[i as int],
                    (b as int) < hl,
                    emit1(mapped, lcol@, i as u32) == xl,
                    ol@.len() == cap,
                    orr@.len() == cap,
                    cap == old(ol)@.len(),
                    cap == old(orr)@.len(),
                    k <= cap,
                    0 <= pos <= nr,
                    first_from(rc, b as int, pos, cur),
                    gl == gl0 + Seq::new(match_ids(rc, b, pos).len(), |_r: int| i as u32),
                    gr == gr0 + match_ids(rc, b, pos),
                    any == (match_ids(rc, b, pos).len() > 0),
                    ol@.subrange(0, k as int) == emit(mapped, lcol@, gl),
                    orr@.subrange(0, k as int) == emit(mapped, rcol@, gr),
                decreases nr - pos,
            {
                if k >= cap {
                    return (0, false);
                }
                let j = cur;
                let xr: u32 = if mapped { rcol[j as usize] } else { j };
                proof {
                    assert(emit1(mapped, rcol@, j) == xr);
                    assert forall|x: int| pos <= x < j implies #[trigger] rc[x] != b by {
                        assert(rc[x] as int != b as int);
                    }
                    lemma_match_skip(rc, b, pos, j as int);
                    assert(rc[j as int] == b);
                    assert(match_ids(rc, b, j + 1) == match_ids(rc, b, j as int).push(j));
                    lemma_emit_push(mapped, lcol@, gl, i as u32);
                    lemma_emit_push(mapped, rcol@, gr, j);
                    lemma_put_prefix(ol@, k as int, xl);
                    lemma_put_prefix(orr@, k as int, xr);
                    let m0 = match_ids(rc, b, pos);
                    assert(Seq::new(m0.push(j).len(), |_r: int| i as u32) =~= Seq::new(m0.len(), |_r: int| i as u32).push(i as u32));
                    assert(gl0 + Seq::new(m0.len(), |_r: int| i as u32).push(i as u32)
                        =~= (gl0 + Seq::new(m0.len(), |_r: int| i as u32)).push(i as u32));
                    assert(gr0 + m0.push(j) =~= (gr0 + m0).push(j));
                    gl = gl.push(i as u32);
                    gr = gr.push(j);
                    pos = j + 1;
                }
                put(ol, k, xl);
                put(orr, k, xr);
                k = k + 1;
                any = true;
                cur = next[j as usize];
            }
            proof {
                assert forall|x: int| pos <= x < nr implies #[trigger] rc[x] != b by {
                    assert(rc[x] as int != b as int);
                }
                lemma_match_skip(rc, b, pos, nr);
            }
        } else {
            proof {
                assert(b == NO_CODE);
            }
        }
        // Here: `gl`, `gr` are the old pairs and the matches of row `i`; `any` tells whether there is one.
        if !any {
            if k >= cap {
                return (0, false);
            }
            proof {
                lemma_emit_push(mapped, lcol@, gl0, i as u32);
                lemma_emit_push(mapped, rcol@, gr0, NULL_ID);
                assert(emit1(mapped, rcol@, NULL_ID) == NULL_ID);
                lemma_put_prefix(ol@, k as int, xl);
                lemma_put_prefix(orr@, k as int, NULL_ID);
                if b != NO_CODE {
                    assert(match_ids(rc, b, nr).len() == 0);
                    assert(gl =~= gl0);
                    assert(gr =~= gr0);
                } else {
                    assert(gl == gl0 && gr == gr0);
                }
                assert(one_r(lcs, rc, i as int) == seq![NULL_ID]);
                assert(one_l(lcs, rc, i as int) =~= seq![i as u32]);
                gl = gl0.push(i as u32);
                gr = gr0.push(NULL_ID);
                assert(gl =~= gl0 + one_l(lcs, rc, i as int));
                assert(gr =~= gr0 + one_r(lcs, rc, i as int));
            }
            put(ol, k, xl);
            put(orr, k, NULL_ID);
            k = k + 1;
        } else {
            proof {
                assert(b != NO_CODE);
                assert(match_ids(rc, b, nr).len() > 0);
                assert(one_r(lcs, rc, i as int) == match_ids(rc, b, nr));
                assert(one_l(lcs, rc, i as int) =~= Seq::new(match_ids(rc, b, nr).len(), |_r: int| i as u32));
            }
        }
        proof {
            assert(gl == range_l(lcs, rc, lo as int, i + 1));
            assert(gr == range_r(lcs, rc, lo as int, i + 1));
        }
        i = i + 1;
    }
    (k, true)
}

/// One probe task: the pairs of left rows `lo .. hi` into its preallocated buffers (output `(lbuf, rbuf, k, ok)`:
/// the pairs are the slots `0 .. k`).
pub struct ProbeTask {
    pub lcodes: Arc<Vec<u64>>,
    pub head: Arc<Vec<u32>>,
    pub next: Arc<Vec<u32>>,
    pub rc: Ghost<Seq<u64>>,
    pub lset: Arc<RowSet>,
    pub rset: Arc<RowSet>,
    pub mapped: bool,
    pub lo: usize,
    pub hi: usize,
    pub lbuf: Vec<u32>,
    pub rbuf: Vec<u32>,
}

impl WorkerTask for ProbeTask {
    type Output = (Vec<u32>, Vec<u32>, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& probe_in((*self.lcodes)@, self.rc@, (*self.head)@, (*self.next)@)
        &&& map_in(self.mapped, *self.lset, *self.rset, (*self.lcodes)@.len() as int, self.rc@.len() as int)
        &&& self.lo <= self.hi <= (*self.lcodes)@.len()
        &&& self.lbuf@.len() == self.rbuf@.len()
    }

    open spec fn post(&self, out: (Vec<u32>, Vec<u32>, usize, bool)) -> bool {
        out.3 ==> {
            &&& out.2 <= out.0@.len()
            &&& out.2 <= out.1@.len()
            &&& out.0@.subrange(0, out.2 as int) == emit(self.mapped, (*self.lset).ids@[0]@,
                    range_l((*self.lcodes)@, self.rc@, self.lo as int, self.hi as int))
            &&& out.1@.subrange(0, out.2 as int) == emit(self.mapped, (*self.rset).ids@[0]@,
                    range_r((*self.lcodes)@, self.rc@, self.lo as int, self.hi as int))
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u32>, Vec<u32>, usize, bool)) {
        let ProbeTask { lcodes, head, next, rc, lset, rset, mapped, lo, hi, lbuf, rbuf } = self;
        let mut lb = lbuf;
        let mut rb = rbuf;
        let lcr: &Vec<u64> = &*lcodes;
        let hr: &Vec<u32> = &*head;
        let nxr: &Vec<u32> = &*next;
        let (k, ok) = if mapped {
            let lr: &RowSet = &*lset;
            let rr: &RowSet = &*rset;
            probe_range(lcr, hr, nxr, rc, &lr.ids[0], &rr.ids[0], true, lo, hi, &mut lb, &mut rb)
        } else {
            let r = probe_range(lcr, hr, nxr, rc, hr, hr, false, lo, hi, &mut lb, &mut rb);
            proof {
                let gl = range_l((*lcodes)@, rc@, lo as int, hi as int);
                let gr = range_r((*lcodes)@, rc@, lo as int, hi as int);
                lemma_emit_plain(hr@, gl);
                lemma_emit_plain(hr@, gr);
                lemma_emit_plain((*lset).ids@[0]@, gl);
                lemma_emit_plain((*rset).ids@[0]@, gr);
            }
            r
        };
        (lb, rb, k, ok)
    }
}

/// Left rows per probe task at least.
pub const PROBE_MIN_ROWS: usize = 4096;

/// Most pairs one code probe emits.
pub const PROBE_MAX_OUT: u64 = 0x8000_0000;

/// The output slots of left rows `lo .. hi`: per row the right row count of its code, at least 1 (`None`: more than
/// `PROBE_MAX_OUT`). A sizing hint: a task whose buffer is too small fails.
fn chunk_slots(lc: &Vec<u64>, counts: &Vec<u32>, lo: usize, hi: usize) -> (r: Option<usize>)
    requires lo <= hi <= lc@.len(),
    ensures r matches Some(s) ==> s <= PROBE_MAX_OUT,
{
    let nc = counts.len();
    let mut s: u64 = 0;
    let mut i: usize = lo;
    while i < hi
        invariant lo <= i <= hi, hi <= lc@.len(), nc == counts@.len(), s <= PROBE_MAX_OUT,
        decreases hi - i,
    {
        let b = lc[i];
        let k: u64 = if b < nc as u64 {
            let c = counts[b as usize] as u64;
            if c == 0 { 1 } else { c }
        } else {
            1
        };
        if k > PROBE_MAX_OUT - s {
            return None;
        }
        s = s + k;
        i = i + 1;
    }
    Some(s as usize)
}

pub fn extend_prefix(v: &mut Vec<u32>, buf: &Vec<u32>, k: usize)
    requires k <= buf@.len(),
    ensures final(v)@ == old(v)@ + buf@.subrange(0, k as int),
{
    let chunk = slice_subrange(buf.as_slice(), 0, k);
    let ghost before = v@;
    v.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] v@[before.len() + j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<u32>(chunk@[j], v@[before.len() + j]));
        }
        assert(v@ =~= before + chunk@);
    }
}

/// The pairs of every left row (codes decide the ON condition) as emitted ids, probed in contiguous left chunks on
/// up to `workers` tasks (one chunk on the calling thread for small inputs) and concatenated in left order.
fn probe_codes(lca: &Arc<Vec<u64>>, ha: &Arc<Vec<u32>>, nxa: &Arc<Vec<u32>>, Ghost(rc): Ghost<Seq<u64>>, counts: &Vec<u32>,
    la: &Arc<RowSet>, ra: &Arc<RowSet>, mapped: bool, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<u32>, Vec<u32>)>)
    requires
        probe_in((**lca)@, rc, (**ha)@, (**nxa)@),
        map_in(mapped, **la, **ra, (**lca)@.len() as int, rc.len() as int),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(p) ==> p.0@ == emit(mapped, (**la).ids@[0]@, range_l((**lca)@, rc, 0, (**lca)@.len() as int))
            && p.1@ == emit(mapped, (**ra).ids@[0]@, range_r((**lca)@, rc, 0, (**lca)@.len() as int)),
{
    let ghost lc = (**lca)@;
    let ghost lcol = (**la).ids@[0]@;
    let ghost rcol = (**ra).ids@[0]@;
    let lcr: &Vec<u64> = &**lca;
    let nl = lcr.len();
    proof {
        assert(lcr@ == lc);
    }
    let mut nt: usize = 1;
    if workers > 1 && nl >= 2 * PROBE_MIN_ROWS {
        nt = nl / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    let size = nl / nt;
    proof {
        assert(size * nt <= nl) by (nonlinear_arith) requires size == nl / nt, nt >= 1;
    }
    let mut tasks: Vec<ProbeTask> = Vec::new();
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nl,
            nl == lc.len(),
            lc == (**lca)@,
            lcr@ == lc,
            lcol == (**la).ids@[0]@,
            rcol == (**ra).ids@[0]@,
            probe_in(lc, rc, (**ha)@, (**nxa)@),
            map_in(mapped, **la, **ra, lc.len() as int, rc.len() as int),
            total <= PROBE_MAX_OUT,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].lcodes)@ == lc
                &&& tasks@[q].rc@ == rc
                &&& (*tasks@[q].lset).ids@[0]@ == lcol
                &&& (*tasks@[q].rset).ids@[0]@ == rcol
                &&& tasks@[q].mapped == mapped
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nl as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nl as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nl as int);
            assert(i * size <= nl) by (nonlinear_arith) requires i < nt, size * nt <= nl, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nl) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nl, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nl } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nl as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nl as int));
        }
        let slots = match chunk_slots(lcr, counts, lo, hi) {
            Some(s) => s,
            None => { return None; },
        };
        if slots as u64 > PROBE_MAX_OUT - total {
            return None;
        }
        total = total + slots as u64;
        let task = ProbeTask {
            lcodes: lca.clone(),
            head: ha.clone(),
            next: nxa.clone(),
            rc: Ghost(rc),
            lset: la.clone(),
            rset: ra.clone(),
            mapped,
            lo,
            hi,
            lbuf: vec![0u32; slots],
            rbuf: vec![0u32; slots],
        };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u32>, Vec<u32>, usize, bool)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u32>, Vec<u32>, usize, bool)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let cap = total as usize;
    let mut res_l: Vec<u32> = Vec::with_capacity(cap);
    let mut res_r: Vec<u32> = Vec::with_capacity(cap);
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, nl as int) == 0);
        assert(range_l(lc, rc, 0, 0) =~= Seq::<u32>::empty());
        assert(range_r(lc, rc, 0, 0) =~= Seq::<u32>::empty());
        assert(res_l@ =~= emit(mapped, lcol, range_l(lc, rc, 0, 0)));
        assert(res_r@ =~= emit(mapped, rcol, range_r(lc, rc, 0, 0)));
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= nl,
            nl == lc.len(),
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].lcodes)@ == lc
                &&& ts[j].rc@ == rc
                &&& (*ts[j].lset).ids@[0]@ == lcol
                &&& (*ts[j].rset).ids@[0]@ == rcol
                &&& ts[j].mapped == mapped
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nl as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nl as int)
            },
            0 <= chunk_lo(q as int, size as int, nt as int, nl as int) <= nl,
            res_l@ == emit(mapped, lcol, range_l(lc, rc, 0, chunk_lo(q as int, size as int, nt as int, nl as int))),
            res_r@ == emit(mapped, rcol, range_r(lc, rc, 0, chunk_lo(q as int, size as int, nt as int, nl as int))),
        decreases nt - q,
    {
        let o = &outs[q];
        if !o.3 {
            return None;
        }
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, nl as int);
            let a = chunk_lo(q as int, size as int, nt as int, nl as int);
            let b = chunk_lo(q + 1, size as int, nt as int, nl as int);
            lemma_range_split(lc, rc, 0, a, b);
            lemma_emit_add(mapped, lcol, range_l(lc, rc, 0, a), range_l(lc, rc, a, b));
            lemma_emit_add(mapped, rcol, range_r(lc, rc, 0, a), range_r(lc, rc, a, b));
        }
        extend_prefix(&mut res_l, &o.0, o.2);
        extend_prefix(&mut res_r, &o.1, o.2);
        q = q + 1;
    }
    Some((res_l, res_r))
}

/// The LEFT JOIN tuple list when the codes decide the ON condition (no condition is left per pair): probed by codes
/// on up to `workers` tasks; with one input per side the tasks emit the output ids directly, else the pairs are
/// assembled (`None`: a buffer bound was reached; the caller probes per pair).
fn join_codes<'a>(la: &Arc<RowSet>, ra: &Arc<RowSet>, lca: &Arc<Vec<u64>>, ha: &Arc<Vec<u32>>, nxa: &Arc<Vec<u32>>,
    Ghost(rc): Ghost<Seq<u64>>, counts: &Vec<u32>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(lin): Ghost<Seq<Input<'a>>>, Ghost(rin): Ghost<Seq<Input<'a>>>, Ghost(tm): Ghost<Seq<Seq<Truth>>>) -> (r: Option<RowSet>)
    requires
        rowset_wf(db, lin, &**la),
        rowset_wf(db, rin, &**ra),
        probe_in((**lca)@, rc, (**ha)@, (**nxa)@),
        (**lca)@.len() == (**la).n,
        rc.len() == (**ra).n,
        tm.len() == (**la).n,
        forall|i: int| 0 <= i < tm.len() ==> (#[trigger] tm[i]).len() == rc.len(),
        forall|i: int, j: int| 0 <= i < (**lca)@.len() && 0 <= j < rc.len() ==>
            (#[trigger] tm[i][j] is True) == ((**lca)@[i] != NO_CODE && rc[j] == (**lca)@[i]),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(out) ==> rowset_wf(db, lin + rin, &out)
            && src_rows(db, lin + rin, &out) == left_join_rows(src_rows(db, lin, &**la), src_rows(db, rin, &**ra), tm,
                prefix_width(rin, rin.len())),
{
    let lrs: &RowSet = &**la;
    let rrs: &RowSet = &**ra;
    let ghost lc = (**lca)@;
    let ghost lrows = src_rows(db, lin, lrs);
    let ghost rrows = src_rows(db, rin, rrs);
    let ghost w = prefix_width(rin, rin.len());
    let nl = lrs.n;
    let mapped = lrs.ids.len() == 1 && rrs.ids.len() == 1;
    let (v0, v1) = probe_codes(lca, ha, nxa, Ghost(rc), counts, la, ra, mapped, workers, dispatch)?;
    let ghost gl = range_l(lc, rc, 0, nl as int);
    let ghost gr = range_r(lc, rc, 0, nl as int);
    proof {
        lemma_range_ok(lc, rc, 0, nl as int);
        assert(idx_ok(gl, gr, lrs.n as nat, rrs.n as nat));
        lemma_range_join(lrows, rrows, w, lc, rc, tm, nl as int);
        assert(lrows.take(nl as int) =~= lrows);
        assert(tm.take(nl as int) =~= tm);
        assert(pair_rows(lrows, rrows, w, gl, gr) == left_join_rows(lrows, rrows, tm, w));
    }
    let out = if mapped {
        let n = v0.len();
        let mut ids: Vec<Vec<u32>> = Vec::new();
        ids.push(v0);
        ids.push(v1);
        let out = RowSet { n, ids };
        proof {
            let lcol = lrs.ids@[0]@;
            let rcol = rrs.ids@[0]@;
            assert(out.ids@[0]@ == emit(true, lcol, gl));
            assert(out.ids@[1]@ == emit(true, rcol, gr));
            assert forall|r: int| 0 <= r < out.n implies #[trigger] src_tuple(&out, r)
                == src_tuple(lrs, gl[r] as int) + right_tuple(rrs, gr[r], rin.len()) by {
                assert((gl[r] as int) < nl);
                assert(src_tuple(lrs, gl[r] as int) =~= seq![lcol[gl[r] as int]]);
                assert(out.ids@[0]@[r] == lcol[gl[r] as int]);
                if gr[r] == NULL_ID {
                    assert(right_tuple(rrs, gr[r], rin.len()) =~= seq![NULL_ID]);
                } else {
                    assert(right_tuple(rrs, gr[r], rin.len()) =~= seq![rcol[gr[r] as int]]);
                }
                assert(src_tuple(&out, r) =~= src_tuple(lrs, gl[r] as int) + right_tuple(rrs, gr[r], rin.len()));
            }
        }
        out
    } else {
        proof {
            lemma_emit_plain(lrs.ids@[0]@, gl);
            lemma_emit_plain(rrs.ids@[0]@, gr);
        }
        assemble(lrs, rrs, &v0, &v1, Ghost(db), Ghost(lin), Ghost(rin))
    };
    proof {
        lemma_out_rows(db, lin, rin, lrs, rrs, gl, gr, &out);
    }
    Some(out)
}

// ------------------------------------------------------------------------------------------- output

/// The right tuple of right index `rj` (`NULL_ID`: all NULL ids).
pub open spec fn right_tuple(rrs: &RowSet, rj: u32, m: nat) -> Seq<u32> {
    if rj == NULL_ID { null_tuple(m) } else { src_tuple(rrs, rj as int) }
}

fn assemble<'a>(lrs: &RowSet, rrs: &RowSet, lidx: &Vec<u32>, ridx: &Vec<u32>, Ghost(db): Ghost<Database>,
    Ghost(lin): Ghost<Seq<Input<'a>>>, Ghost(rin): Ghost<Seq<Input<'a>>>) -> (out: RowSet)
    requires
        rowset_wf(db, lin, lrs),
        rowset_wf(db, rin, rrs),
        idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
    ensures
        out.n == lidx@.len(),
        out.ids@.len() == lin.len() + rin.len(),
        forall|k: int| 0 <= k < out.ids@.len() ==> (#[trigger] out.ids@[k])@.len() == out.n,
        forall|r: int| 0 <= r < out.n ==> #[trigger] src_tuple(&out, r)
            == src_tuple(lrs, lidx@[r] as int) + right_tuple(rrs, ridx@[r], rin.len()),
{
    let n = lidx.len();
    let ml = lrs.ids.len();
    let mr = rrs.ids.len();
    let mut ids: Vec<Vec<u32>> = Vec::new();
    let mut k: usize = 0;
    while k < ml
        invariant
            rowset_wf(db, lin, lrs),
            idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
            n == lidx@.len(),
            ml == lrs.ids@.len(),
            k <= ml,
            ids@.len() == k,
            forall|x: int| 0 <= x < k ==> (#[trigger] ids@[x])@.len() == n,
            forall|x: int, r: int| 0 <= x < k && 0 <= r < n ==> (#[trigger] ids@[x]@[r]) == lrs.ids@[x]@[lidx@[r] as int],
        decreases ml - k,
    {
        let mut col: Vec<u32> = Vec::with_capacity(n);
        let mut r: usize = 0;
        while r < n
            invariant
                rowset_wf(db, lin, lrs),
                idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
                n == lidx@.len(),
                ml == lrs.ids@.len(),
                k < ml,
                r <= n,
                col@.len() == r,
                forall|y: int| 0 <= y < r ==> #[trigger] col@[y] == lrs.ids@[k as int]@[lidx@[y] as int],
            decreases n - r,
        {
            let li = lidx[r] as usize;
            proof { assert((lidx@[r as int] as int) < lrs.n); }
            col.push(lrs.ids[k][li]);
            r = r + 1;
        }
        ids.push(col);
        k = k + 1;
    }
    let mut k: usize = 0;
    while k < mr
        invariant
            rowset_wf(db, lin, lrs),
            rowset_wf(db, rin, rrs),
            idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
            n == lidx@.len(),
            ml == lrs.ids@.len(),
            mr == rrs.ids@.len(),
            k <= mr,
            ids@.len() == ml + k,
            forall|x: int| 0 <= x < ml + k ==> (#[trigger] ids@[x])@.len() == n,
            forall|x: int, r: int| 0 <= x < ml && 0 <= r < n ==> (#[trigger] ids@[x]@[r]) == lrs.ids@[x]@[lidx@[r] as int],
            forall|x: int, r: int| 0 <= x < k && 0 <= r < n ==> (#[trigger] ids@[ml + x]@[r]) ==
                if ridx@[r] == NULL_ID { NULL_ID } else { rrs.ids@[x]@[ridx@[r] as int] },
        decreases mr - k,
    {
        let mut col: Vec<u32> = Vec::with_capacity(n);
        let mut r: usize = 0;
        while r < n
            invariant
                rowset_wf(db, rin, rrs),
                idx_ok(lidx@, ridx@, lrs.n as nat, rrs.n as nat),
                n == lidx@.len(),
                mr == rrs.ids@.len(),
                k < mr,
                r <= n,
                col@.len() == r,
                forall|y: int| 0 <= y < r ==> #[trigger] col@[y] ==
                    if ridx@[y] == NULL_ID { NULL_ID } else { rrs.ids@[k as int]@[ridx@[y] as int] },
            decreases n - r,
        {
            let rj = ridx[r];
            if rj == NULL_ID {
                col.push(NULL_ID);
            } else {
                proof { assert((ridx@[r as int] as int) < rrs.n); }
                col.push(rrs.ids[k][rj as usize]);
            }
            r = r + 1;
        }
        let ghost before = ids@;
        ids.push(col);
        proof {
            assert forall|x: int, r: int| 0 <= x < ml && 0 <= r < n implies (#[trigger] ids@[x]@[r]) == lrs.ids@[x]@[lidx@[r] as int] by {
                assert(ids@[x] == before[x]);
            }
            assert forall|x: int, r: int| 0 <= x < k + 1 && 0 <= r < n implies (#[trigger] ids@[ml + x]@[r]) ==
                if ridx@[r] == NULL_ID { NULL_ID } else { rrs.ids@[x]@[ridx@[r] as int] } by {
                if x < k { assert(ids@[ml + x] == before[ml + x]); }
            }
        }
        k = k + 1;
    }
    let out = RowSet { n, ids };
    proof {
        assert forall|r: int| 0 <= r < out.n implies #[trigger] src_tuple(&out, r)
            == src_tuple(lrs, lidx@[r] as int) + right_tuple(rrs, ridx@[r], rin.len()) by {
            let a = src_tuple(lrs, lidx@[r] as int);
            let b = right_tuple(rrs, ridx@[r], rin.len());
            assert forall|x: int| 0 <= x < ml + mr implies #[trigger] src_tuple(&out, r)[x] == (a + b)[x] by {
                if x < ml {
                    assert(out.ids@[x]@[r] == lrs.ids@[x]@[lidx@[r] as int]);
                } else {
                    assert(out.ids@[ml + (x - ml)]@[r] == if ridx@[r] == NULL_ID { NULL_ID } else { rrs.ids@[x - ml]@[ridx@[r] as int] });
                }
            }
            assert(src_tuple(&out, r) =~= a + b);
        }
    }
    out
}

proof fn lemma_out_rows<'a>(db: Database, lin: Seq<Input<'a>>, rin: Seq<Input<'a>>, lrs: &RowSet, rrs: &RowSet,
    lidx: Seq<u32>, ridx: Seq<u32>, out: &RowSet)
    requires
        rowset_wf(db, lin, lrs),
        rowset_wf(db, rin, rrs),
        idx_ok(lidx, ridx, lrs.n as nat, rrs.n as nat),
        out.n == lidx.len(),
        out.ids@.len() == lin.len() + rin.len(),
        forall|k: int| 0 <= k < out.ids@.len() ==> (#[trigger] out.ids@[k])@.len() == out.n,
        forall|r: int| 0 <= r < out.n ==> #[trigger] src_tuple(out, r)
            == src_tuple(lrs, lidx[r] as int) + right_tuple(rrs, ridx[r], rin.len()),
    ensures
        rowset_wf(db, lin + rin, out),
        src_rows(db, lin + rin, out) == pair_rows(src_rows(db, lin, lrs), src_rows(db, rin, rrs), prefix_width(rin, rin.len()), lidx, ridx),
{
    let lrows = src_rows(db, lin, lrs);
    let rrows = src_rows(db, rin, rrs);
    let w = prefix_width(rin, rin.len());
    lemma_null_tuple(db, rin);
    assert forall|r: int| 0 <= r < out.n implies tuple_ok(db, lin + rin, #[trigger] src_tuple(out, r))
        && tuple_row(db, lin + rin, src_tuple(out, r)) == pair_row(lrows, rrows, w, lidx[r], ridx[r]) by {
        let a = src_tuple(lrs, lidx[r] as int);
        let b = right_tuple(rrs, ridx[r], rin.len());
        assert((lidx[r] as int) < lrs.n);
        assert(tuple_ok(db, lin, a));
        if ridx[r] != NULL_ID {
            assert((ridx[r] as int) < rrs.n);
            assert(tuple_ok(db, rin, src_tuple(rrs, ridx[r] as int)));
        }
        assert(tuple_ok(db, rin, b));
        lemma_tuple_concat(db, lin, rin, a, b);
    }
    assert(src_rows(db, lin + rin, out) =~= pair_rows(lrows, rrows, w, lidx, ridx));
}

// ------------------------------------------------------------------------------------------- the outcome

pub proof fn lemma_left_join_link(db: Database, c: Row, lq: Query, rq: Query, onp: Pred, lrows: Seq<Row>, rrows: Seq<Row>,
    out: Seq<Row>)
    requires
        bag_ok(db, c, lq, lrows),
        bag_ok(db, c, rq, rrows),
        on_total(db, c, lrows, rrows, onp),
        out == left_join_rows(lrows, rrows, truth_matrix(db, c, lrows, rrows, onp), query_arity(db.schema, rq)),
    ensures
        bag_ok(db, c, Query::LeftJoin { left: Box::new(lq), right: Box::new(rq), on: onp }, out),
{
    let w = query_arity(db.schema, rq);
    let tm = truth_matrix(db, c, lrows, rrows, onp);
    let lres = left_join_results(db, c, lrows, rrows, onp);
    assert forall|i: int| 0 <= i < lres.len() implies #[trigger] lres[i] == Ok::<Seq<Truth>, SqlError>(tm[i]) by {
        let inner = Seq::new(rrows.len(), |j: int| eval_pred(db, c + lrows[i] + rrows[j], onp));
        assert forall|j: int| 0 <= j < inner.len() implies #[trigger] inner[j] == Ok::<Truth, SqlError>(tm[i][j]) by {
            assert(eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok);
        }
        lemma_collect_all(inner, tm[i]);
        assert(lres[i] == collect(inner));
    }
    lemma_collect_all(lres, tm);
    assert(left_join_op(db, c, lrows, rrows, onp, w) == Ok::<Relation, SqlError>(out));
    let lc = eval_query(db, c, lq)->Ok_0;
    let rc = eval_query(db, c, rq)->Ok_0;
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        #[trigger] eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok
            || eval_pred(db, c + lrows[i] + rrows[j], onp) == Err::<Truth, SqlError>(SqlError::TypeError) by {}
    assert(on_uniform(db, c, lrows, rrows, onp, SqlError::TypeError));
    lemma_left_join_bag(db, c, lrows, lc, rrows, rc, onp, w, SqlError::TypeError);
    lemma_eval_op(db, c, Query::LeftJoin { left: Box::new(lq), right: Box::new(rq), on: onp });
}

/// The key codes of both sides: a hash bucket per row of the key of a conjunct `#x = #y` (x left, y right), or one
/// bucket for every row when the ON condition has no such conjunct.
fn plan_codes<'a>(ls: &Src<'a>, rsrc: &Src<'a>, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables, Ghost(db): Ghost<Database>)
    -> (r: Option<(usize, Vec<u64>, Vec<u64>)>)
    requires
        tables_ok(tabs, db),
        svals_ok(ctx@),
        inputs_wf(db, ls.inputs@),
        inputs_wf(db, rsrc.inputs@),
        posmap_ok(ls.posmap@, ls.inputs@),
        posmap_ok(rsrc.posmap@, rsrc.inputs@),
        rowset_wf(db, ls.inputs@, &ls.rs),
        rowset_wf(db, rsrc.inputs@, &rsrc.rs),
        rsrc.rs.n <= (usize::MAX - 1) / 2,
        ctx@.len() + ls.posmap@.len() + rsrc.posmap@.len() <= usize::MAX,
    ensures
        r matches Some(p) ==> p.0 > 0 && p.1@.len() == ls.rs.n && p.2@.len() == rsrc.rs.n
            && (forall|i: int| 0 <= i < ls.rs.n ==> #[trigger] p.1@[i] == NO_CODE || (p.1@[i] as int) < p.0)
            && (forall|j: int| 0 <= j < rsrc.rs.n ==> #[trigger] p.2@[j] == NO_CODE || (p.2@[j] as int) < p.0)
            && codes_sound(db, svals_view(ctx@), src_rows(db, ls.inputs@, &ls.rs), src_rows(db, rsrc.inputs@, &rsrc.rs),
                view_pred(*on), p.1@, p.2@),
{
    let ghost c = svals_view(ctx@);
    let ghost lrows = src_rows(db, ls.inputs@, &ls.rs);
    let ghost rrows = src_rows(db, rsrc.inputs@, &rsrc.rs);
    let ghost onp = view_pred(*on);
    let nl = ls.rs.n;
    let nr = rsrc.rs.n;
    let nctx = ctx.len();
    let wl = ls.posmap.len();
    let wr = rsrc.posmap.len();
    proof {
        lemma_rows_width(db, ls.inputs@, &ls.rs, ls.posmap@);
        assert(c.len() == nctx);
    }
    match find_key(on, nctx, nctx + wl, nctx + wl + wr) {
        Some((x, y)) => {
            let cap = 2 * nr + 1;
            let lenv = Env { ctx, tabs, inputs: &ls.inputs, posmap: &ls.posmap };
            let lc = key_codes(&lenv, &ls.rs, x, cap as u64, Ghost(db))?;
            let renv = Env { ctx, tabs, inputs: &rsrc.inputs, posmap: &rsrc.posmap };
            let rc = key_codes(&renv, &rsrc.rs, y - wl, cap as u64, Ghost(db))?;
            proof {
                assert forall|i: int| 0 <= i < lrows.len() implies x < (c + #[trigger] lrows[i]).len()
                    && code_ok(lc@[i], (c + lrows[i])[x as int], cap as u64) by {
                    assert(env_row(db, &lenv, src_tuple(&ls.rs, i)) == c + lrows[i]);
                }
                assert forall|j: int| 0 <= j < rrows.len() implies (y - wl) < (c + #[trigger] rrows[j]).len()
                    && code_ok(rc@[j], (c + rrows[j])[y - wl], cap as u64) by {
                    assert(env_row(db, &renv, src_tuple(&rsrc.rs, j)) == c + rrows[j]);
                }
                lemma_codes_sound(db, c, lrows, rrows, onp, x as nat, y as nat, wl as nat, lc@, rc@, cap as u64);
                assert forall|i: int| 0 <= i < nl implies #[trigger] lc@[i] == NO_CODE || (lc@[i] as int) < cap by {
                    assert(x < (c + lrows[i]).len());
                    assert(code_ok(lc@[i], (c + lrows[i])[x as int], cap as u64));
                }
                assert forall|j: int| 0 <= j < nr implies #[trigger] rc@[j] == NO_CODE || (rc@[j] as int) < cap by {
                    assert((y - wl) < (c + rrows[j]).len());
                    assert(code_ok(rc@[j], (c + rrows[j])[y - wl], cap as u64));
                }
            }
            Some((cap, lc, rc))
        },
        None => {
            let lc = zero_codes(nl);
            let rc = zero_codes(nr);
            Some((1, lc, rc))
        },
    }
}

// ------------------------------------------------------------------------------------------- ON conjuncts

pub open spec fn all_conj_true(db: Database, e: Row, cs: Seq<Pred>) -> bool {
    forall|q: int| 0 <= q < cs.len() ==> eval_pred(db, e, #[trigger] cs[q]) == Ok::<Truth, SqlError>(Truth::True)
}

pub proof fn lemma_all_push(db: Database, e: Row, cs: Seq<Pred>, p: Pred)
    ensures all_conj_true(db, e, cs.push(p)) == (all_conj_true(db, e, cs) && eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True)),
{
    if all_conj_true(db, e, cs) && eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True) {
        assert forall|q: int| 0 <= q < cs.push(p).len() implies eval_pred(db, e, #[trigger] cs.push(p)[q]) == Ok::<Truth, SqlError>(Truth::True) by {
            if q < cs.len() { assert(cs.push(p)[q] == cs[q]); }
        }
    }
    if all_conj_true(db, e, cs.push(p)) {
        assert(cs.push(p)[cs.len() as int] == p);
        assert forall|q: int| 0 <= q < cs.len() implies eval_pred(db, e, #[trigger] cs[q]) == Ok::<Truth, SqlError>(Truth::True) by {
            assert(cs.push(p)[q] == cs[q]);
        }
    }
}

pub proof fn lemma_and_ok(db: Database, e: Row, p: Pred)
    requires eval_pred(db, e, p) is Ok,
    ensures forall|c: int| 0 <= c < and_conjs(p).len() ==> #[trigger] eval_pred(db, e, and_conjs(p)[c]) is Ok,
    decreases p,
{
    match p {
        Pred::And(a, b) => {
            lemma_and_ok(db, e, *a);
            lemma_and_ok(db, e, *b);
            let ca = and_conjs(*a);
            let cb = and_conjs(*b);
            assert(and_conjs(p) == ca + cb);
            assert forall|c: int| 0 <= c < and_conjs(p).len() implies #[trigger] eval_pred(db, e, and_conjs(p)[c]) is Ok by {
                if c < ca.len() {
                    assert(and_conjs(p)[c] == ca[c]);
                } else {
                    assert(and_conjs(p)[c] == cb[c - ca.len()]);
                }
            }
        },
        _ => {
            assert(and_conjs(p) == seq![p]);
        },
    }
}

pub proof fn lemma_on_conjs(db: Database, e: Row, p: Pred)
    requires eval_pred(db, e, p) is Ok,
    ensures (eval_pred(db, e, p) == Ok::<Truth, SqlError>(Truth::True)) == all_conj_true(db, e, and_conjs(p)),
{
    lemma_and_ok(db, e, p);
    crate::agent::relations::inputs_and_tuples::lemma_and_conjs(db, e, p);
}

/// Whether every condition of `cs` is `True` on the tuple (`None`: one could not be evaluated here).
fn rest_true<'a, 'b>(env: &Env<'a, 'b>, cs: &Vec<&'a EPred>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(b) ==> b == all_conj_true(db, env_row(db, env, tup@), conj_views(cs@)),
{
    let ghost e = env_row(db, env, tup@);
    let ghost cv = conj_views(cs@);
    let n = cs.len();
    let mut q: usize = 0;
    while q < n
        invariant
            n == cs@.len(),
            q <= n,
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            e == env_row(db, env, tup@),
            cv == conj_views(cs@),
            forall|x: int| 0 <= x < q ==> eval_pred(db, e, #[trigger] cv[x]) == Ok::<Truth, SqlError>(Truth::True),
        decreases n - q,
    {
        let t = ev_pred(cs[q], env, tup, Ghost(db))?;
        proof {
            assert(cv[q as int] == view_pred(*cs@[q as int]));
        }
        match t {
            Truth::True => {},
            _ => {
                return Some(false);
            },
        }
        q = q + 1;
    }
    Some(true)
}

fn id_flags(ids: &Vec<u32>, n: usize) -> (f: Vec<bool>)
    requires
        n <= u32::MAX,
        forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n,
    ensures
        f@.len() == n,
        forall|id: int| 0 <= id < n ==> #[trigger] f@[id] == ids@.contains(id as u32),
{
    let mut f: Vec<bool> = vec![false; n];
    proof {
        assert forall|x: int| 0 <= x < n implies !#[trigger] f@[x] by {
            assert(vstd::pervasive::cloned::<bool>(false, f@[x]));
        }
    }
    let m = ids.len();
    let mut x: usize = 0;
    while x < m
        invariant
            m == ids@.len(),
            x <= m,
            n <= u32::MAX,
            f@.len() == n,
            forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < n,
            forall|id: int| 0 <= id < n ==> #[trigger] f@[id] == ids@.take(x as int).contains(id as u32),
        decreases m - x,
    {
        let id = ids[x];
        let ghost f0 = f@;
        f.set(id as usize, true);
        proof {
            assert(ids@.take(x + 1) =~= ids@.take(x as int).push(id));
            assert forall|y: int| 0 <= y < n implies #[trigger] f@[y] == ids@.take(x + 1).contains(y as u32) by {
                assert(f0[y] == ids@.take(x as int).contains(y as u32));
                assert(f@[y] == if y == id as int { true } else { f0[y] });
                if ids@.take(x + 1).contains(y as u32) {
                    let w = choose|w: int| 0 <= w < x + 1 && #[trigger] ids@.take(x + 1)[w] == y as u32;
                    if w < x {
                        assert(ids@.take(x as int)[w] == y as u32);
                    }
                }
                if ids@.take(x as int).contains(y as u32) {
                    let w = choose|w: int| 0 <= w < x && #[trigger] ids@.take(x as int)[w] == y as u32;
                    assert(ids@.take(x + 1)[w] == y as u32);
                }
                if y == id as int {
                    assert(ids@.take(x + 1)[x as int] == id);
                }
            }
        }
        x = x + 1;
    }
    proof {
        assert(ids@.take(m as int) =~= ids@);
    }
    f
}

proof fn lemma_single_agree<'a, 'b>(db: Database, env: &Env<'a, 'b>, lin: Seq<Input<'a>>, rin: Seq<Input<'a>>, rrs: &RowSet,
    j: int, lrow: Row)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rin.len() == 1,
        rowset_wf(db, rin, rrs),
        0 <= j < rrs.n,
        lrow.len() == prefix_width(lin, lin.len()),
    ensures ({
        let c = svals_view(env.ctx@);
        let wl = prefix_width(lin, lin.len());
        let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, rrs.ids@[0]@[j]);
        &&& tuple_ok(db, env.inputs@, st)
        &&& env_agree(c + lrow + src_rows(db, rin, rrs)[j], env_row(db, env, st), skip_range(c.len(), c.len() + wl))
    }),
{
    let c = svals_view(env.ctx@);
    let wl = prefix_width(lin, lin.len());
    let id = rrs.ids@[0]@[j];
    let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, id);
    let rt = src_tuple(rrs, j);
    assert(tuple_ok(db, rin, rt));
    assert(rt =~= seq![id]);
    let nt = null_tuple(lin.len());
    assert(st =~= nt + rt);
    lemma_null_tuple(db, lin);
    lemma_tuple_concat(db, lin, rin, nt, rt);
    assert(tuple_ok(db, env.inputs@, st));
    let rrow = src_rows(db, rin, rrs)[j];
    assert(rrow == tuple_row(db, rin, rt));
    let x = c + lrow + rrow;
    let y = env_row(db, env, st);
    assert(y == c + (null_row(wl) + rrow));
    let rd = skip_range(c.len(), c.len() + wl);
    assert(null_row(wl).len() == wl);
    assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rd) implies #[trigger] x[i] == y[i] by {
        if i < c.len() {
            assert(x[i] == c[i]);
            assert(y[i] == c[i]);
        } else {
            assert(i >= c.len() + wl);
            assert(x[i] == rrow[i - c.len() - wl]);
            assert(y[i] == rrow[i - c.len() - wl]);
        }
    }
}

/// The conjuncts `conjs` of the ON condition split for the probe: those reading only the context and the one base
/// input of the right side become filter kernels applied once per right row (a right row on which one is not `True`
/// gets `NO_CODE`: it matches no left row); the others (`rest`) are evaluated on every candidate pair.
fn split_on<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, rrs: &RowSet, rcodes: &mut Vec<u64>, ml: usize, wl: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(lin): Ghost<Seq<Input<'a>>>,
    Ghost(rin): Ghost<Seq<Input<'a>>>) -> (rest: Vec<&'a EPred>)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        ml == lin.len(),
        wl == prefix_width(lin, lin.len()),
        env.ctx@.len() + wl <= usize::MAX,
        rowset_wf(db, rin, rrs),
        old(rcodes)@.len() == rrs.n,
        1 <= workers <= MAX_WORKERS,
    ensures
        final(rcodes)@.len() == rrs.n,
        forall|j: int| 0 <= j < rrs.n ==> #[trigger] final(rcodes)@[j] == old(rcodes)@[j] || final(rcodes)@[j] == NO_CODE,
        forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl && final(rcodes)@[j] != old(rcodes)@[j] ==>
            !#[trigger] all_conj_true(db, svals_view(env.ctx@) + lrow + src_rows(db, rin, rrs)[j], conj_views(conjs@)),
        forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl && final(rcodes)@[j] != NO_CODE ==>
            #[trigger] all_conj_true(db, svals_view(env.ctx@) + lrow + src_rows(db, rin, rrs)[j], conj_views(conjs@))
                == all_conj_true(db, svals_view(env.ctx@) + lrow + src_rows(db, rin, rrs)[j], conj_views(rest@)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rrows = src_rows(db, rin, rrs);
    let ghost cv = conj_views(conjs@);
    let n = conjs.len();
    let mut rest: Vec<&'a EPred> = Vec::new();
    // Only a right side of one base input whose ids are all rows of it.
    let t = if env.inputs.len() > ml && env.inputs.len() - ml == 1 && rrs.ids.len() == 1 {
        match &env.inputs[ml] {
            Input::Base(t) => *t,
            Input::Mat(_) => { usize::MAX },
        }
    } else {
        usize::MAX
    };
    let nr = rrs.n;
    let mut ok = t != usize::MAX;
    let mut rows: usize = 0;
    if ok {
        proof {
            assert(env.inputs@[ml as int] == rin[0]);
            assert(input_wf(db, &env.inputs@[ml as int]));
            assert(table_ok(env.tabs, db, t as int));
        }
        rows = env.tabs.rows[t];
        let ids0 = &rrs.ids[0];
        let mut j: usize = 0;
        while j < nr
            invariant
                j <= nr,
                nr == rrs.n,
                rrs.ids@.len() == 1,
                rrs.ids@[0]@.len() == nr,
                ids0@ == rrs.ids@[0]@,
                rows == db.tables[t as int].len(),
                ok ==> forall|x: int| 0 <= x < j ==> (#[trigger] ids0@[x] as int) < rows,
            decreases nr - j,
        {
            if ids0[j] as usize >= rows {
                ok = false;
            }
            j = j + 1;
        }
    }
    if !ok {
        let mut q: usize = 0;
        while q < n
            invariant
                n == conjs@.len(),
                q <= n,
                rest@ == conjs@.take(q as int),
            decreases n - q,
        {
            rest.push(conjs[q]);
            proof {
                assert(conjs@.take(q + 1) =~= conjs@.take(q as int).push(conjs@[q as int]));
            }
            q = q + 1;
        }
        proof {
            assert(rest@ =~= conjs@);
        }
        return rest;
    }
    proof {
        assert(env.inputs@[ml as int] == rin[0]);
        assert(rin[0] == Input::Base(t));
        assert(rrs.ids@.len() == 1 && rin.len() == 1);
        assert(rows == db.tables[t as int].len());
    }
    let nctx = env.ctx.len();
    let lo = nctx;
    let hi = nctx + wl;
    let ghost rd = skip_range(lo as nat, hi as nat);
    // `cur`: the right table rows on which every kernel conjunct so far is `True` (`None`: no kernel conjunct yet).
    let mut cur: Option<Vec<u32>> = None;
    let mut q: usize = 0;
    while q < n
        invariant
            env_ok(env, db),
            env.inputs@ == lin + rin,
            rin.len() == 1,
            rin[0] == Input::Base(t),
            rows == db.tables[t as int].len(),
            ml == lin.len(),
            env.inputs@.len() == ml + 1,
            rowset_wf(db, rin, rrs),
            rrs.ids@.len() == 1,
            forall|x: int| 0 <= x < rrs.n ==> (#[trigger] rrs.ids@[0]@[x] as int) < db.tables[t as int].len(),
            n == conjs@.len(),
            q <= n,
            1 <= workers <= MAX_WORKERS,
            c == svals_view(env.ctx@),
            lo == c.len(),
            hi == lo + wl,
            wl == prefix_width(lin, lin.len()),
            rd == skip_range(lo as nat, hi as nat),
            rrows == src_rows(db, rin, rrs),
            cv == conj_views(conjs@),
            cur matches Some(ids) ==> {
                &&& forall|i: int, k: int| 0 <= i < k < ids@.len() ==> ids@[i] < ids@[k]
                &&& forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < db.tables[t as int].len()
            },
            forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl ==>
                #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q as int))
                    == ((cur matches Some(ids) ==> ids@.contains(rrs.ids@[0]@[j]))
                        && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))),
        decreases n - q,
    {
        let p = conjs[q];
        let ghost rest0 = rest@;
        let ghost cur0 = cur;
        proof {
            assert(cv.take(q + 1) =~= cv.take(q as int).push(cv[q as int]));
            assert(cv[q as int] == view_pred(*p));
        }
        let mut used = false;
        if crate::agent::planning::column_references::pred_avoids(p, lo, hi) {
            proof {
                assert(env.inputs@[ml as int] == Input::Base(t));
            }
            let r = match &cur {
                Some(ids) => crate::agent::filters::scan_kernels::kernel_filter(env, ml, p, Some(ids), workers, dispatch, Ghost(db)),
                None => crate::agent::filters::scan_kernels::kernel_filter(env, ml, p, None, workers, dispatch, Ghost(db)),
            };
            match r {
                Some(nids) => {
                    proof {
                        assert forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl implies
                            #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q + 1))
                                == ((Some(nids) matches Some(ids) ==> ids@.contains(rrs.ids@[0]@[j]))
                                    && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))) by {
                            let e = c + lrow + rrows[j];
                            let id = rrs.ids@[0]@[j];
                            lemma_all_push(db, e, cv.take(q as int), cv[q as int]);
                            assert(all_conj_true(db, e, cv.take(q as int))
                                == ((cur0 matches Some(ids) ==> ids@.contains(id)) && all_conj_true(db, e, conj_views(rest@))));
                            lemma_single_agree(db, env, lin, rin, rrs, j, lrow);
                            let st = crate::agent::relations::tuple_lists::single_tuple((lin.len() + 1) as nat, lin.len() as int, id);
                            assert(db_agree(db, db, rd));
                            crate::engine_link::locality::lemma_pred_local(db, db, e, env_row(db, env, st), view_pred(*p), rd);
                            assert((id as int) < input_len(db, &env.inputs@[ml as int]));
                            match cur0 {
                                Some(ids) => {
                                    if nids@.contains(id) {
                                        assert(ids@.contains(id));
                                    }
                                },
                                None => {},
                            }
                        }
                    }
                    cur = Some(nids);
                    used = true;
                },
                None => {},
            }
        }
        if !used {
            rest.push(p);
            proof {
                assert(conj_views(rest@) =~= conj_views(rest0).push(view_pred(*p)));
                assert forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl implies
                    #[trigger] all_conj_true(db, c + lrow + rrows[j], cv.take(q + 1))
                        == ((cur matches Some(ids) ==> ids@.contains(rrs.ids@[0]@[j]))
                            && all_conj_true(db, c + lrow + rrows[j], conj_views(rest@))) by {
                    let e = c + lrow + rrows[j];
                    lemma_all_push(db, e, cv.take(q as int), cv[q as int]);
                    lemma_all_push(db, e, conj_views(rest0), view_pred(*p));
                    assert(all_conj_true(db, e, cv.take(q as int))
                        == ((cur matches Some(ids) ==> ids@.contains(rrs.ids@[0]@[j])) && all_conj_true(db, e, conj_views(rest0))));
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert(cv.take(n as int) =~= cv);
    }
    match cur {
        None => {},
        Some(ids) => {
            let f = id_flags(&ids, rows);
            let ids0 = &rrs.ids[0];
            let ghost r0 = rcodes@;
            let mut j: usize = 0;
            while j < nr
                invariant
                    j <= nr,
                    nr == rrs.n,
                    rrs.ids@.len() == 1,
                    rrs.ids@[0]@.len() == nr,
                    ids0@ == rrs.ids@[0]@,
                    rows == db.tables[t as int].len(),
                    forall|x: int| 0 <= x < rrs.n ==> (#[trigger] rrs.ids@[0]@[x] as int) < rows,
                    f@.len() == rows,
                    forall|id: int| 0 <= id < rows ==> #[trigger] f@[id] == ids@.contains(id as u32),
                    rcodes@.len() == nr,
                    r0.len() == nr,
                    forall|x: int| 0 <= x < nr ==> #[trigger] rcodes@[x] == if x < j && !ids@.contains(rrs.ids@[0]@[x]) { NO_CODE } else { r0[x] },
                decreases nr - j,
            {
                let id = ids0[j];
                if !f[id as usize] {
                    rcodes.set(j, NO_CODE);
                }
                j = j + 1;
            }
            proof {
                assert forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl && rcodes@[j] != r0[j] implies
                    !#[trigger] all_conj_true(db, c + lrow + rrows[j], cv) by {
                    assert(!ids@.contains(rrs.ids@[0]@[j]));
                }
                assert forall|j: int, lrow: Row| 0 <= j < rrs.n && lrow.len() == wl && rcodes@[j] != NO_CODE implies
                    #[trigger] all_conj_true(db, c + lrow + rrows[j], cv) == all_conj_true(db, c + lrow + rrows[j], conj_views(rest@)) by {
                    assert(ids@.contains(rrs.ids@[0]@[j]));
                }
            }
        },
    }
    rest
}

// ------------------------------------------------------------------------------------------- exact integer codes

/// `code` is the exact code of key `v`: `v - lo` for an integer (below `cap`), `NO_CODE` for NULL.
pub open spec fn code_x(code: u64, v: Val, lo: int, cap: int) -> bool {
    ||| v is Null && code == NO_CODE
    ||| v is Int && code as int == v->Int_0 - lo && (code as int) < cap
}

/// The integer keys at position `pos` of a tuple list's rows (`true` flags: NULL), or `None` for another value.
pub fn int_keys<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<(Vec<i64>, Vec<bool>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
    ensures
        r matches Some((vs, nul)) ==> vs@.len() == rs.n && nul@.len() == rs.n && forall|q: int| 0 <= q < rs.n ==>
            pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
            && (if nul@[q] { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(vs@[q] as int) }),
{
    let m = rs.ids.len();
    let mut tup = filled_u32(m, 0);
    let n = rs.n;
    let mut vs: Vec<i64> = Vec::with_capacity(n);
    let mut nul: Vec<bool> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            m == rs.ids@.len(),
            n == rs.n,
            tup@.len() == m,
            q <= n,
            vs@.len() == q,
            nul@.len() == q,
            forall|x: int| 0 <= x < q ==> pos < (#[trigger] env_row(db, env, src_tuple(rs, x))).len()
                && (if nul@[x] { env_row(db, env, src_tuple(rs, x))[pos as int] is Null }
                    else { env_row(db, env, src_tuple(rs, x))[pos as int] == Val::Int(vs@[x] as int) }),
        decreases n - q,
    {
        write_tuple(&mut tup, 0, rs, q);
        proof {
            assert(tup@ =~= src_tuple(rs, q as int));
            assert(tuple_ok(db, env.inputs@, src_tuple(rs, q as int)));
        }
        let v = match read_col(env, &tup, pos, Ghost(db)) { Some(v) => v, None => { return None; } };
        match v {
            SVal::Null => { vs.push(0); nul.push(true); },
            SVal::Int(x) => { vs.push(x); nul.push(false); },
            _ => { return None; },
        }
        q = q + 1;
    }
    Some((vs, nul))
}

/// The keys `v[id]` of a list of ids of a 32-bit integer column (`true` flags: `NULL_ID`).
fn keys_i32(v: &[i32], ids: &Vec<u32>) -> (r: (Vec<i64>, Vec<bool>))
    requires
        forall|q: int| 0 <= q < ids@.len() ==> #[trigger] ids@[q] == NULL_ID || (ids@[q] as int) < v@.len(),
    ensures
        r.0@.len() == ids@.len(),
        r.1@.len() == ids@.len(),
        forall|q: int| 0 <= q < ids@.len() ==> (#[trigger] r.1@[q]) == (ids@[q] == NULL_ID),
        forall|q: int| 0 <= q < ids@.len() && ids@[q] != NULL_ID ==> (#[trigger] r.0@[q]) as int == v@[ids@[q] as int] as int,
{
    let n = ids.len();
    let nv = v.len();
    let mut vs: Vec<i64> = Vec::with_capacity(n);
    let mut nul: Vec<bool> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            n == ids@.len(),
            nv == v@.len(),
            q <= n,
            vs@.len() == q,
            nul@.len() == q,
            forall|x: int| 0 <= x < ids@.len() ==> #[trigger] ids@[x] == NULL_ID || (ids@[x] as int) < v@.len(),
            forall|x: int| 0 <= x < q ==> (#[trigger] nul@[x]) == (ids@[x] == NULL_ID),
            forall|x: int| 0 <= x < q && ids@[x] != NULL_ID ==> (#[trigger] vs@[x]) as int == v@[ids@[x] as int] as int,
        decreases n - q,
    {
        let id = ids[q];
        if id == NULL_ID {
            vs.push(0);
            nul.push(true);
        } else {
            proof { assert((ids@[q as int] as int) < v@.len()); }
            let val: i32 = v[id as usize];
            vs.push(val as i64);
            nul.push(false);
            proof {
                assert(vs@[q as int] as int == val as int);
                assert(val == v@[ids@[q as int] as int]);
            }
        }
        q = q + 1;
    }
    (vs, nul)
}

/// The keys `v[id]` of a list of ids of a 64-bit integer column (`true` flags: `NULL_ID`).
fn keys_i64(v: &[i64], ids: &Vec<u32>) -> (r: (Vec<i64>, Vec<bool>))
    requires
        forall|q: int| 0 <= q < ids@.len() ==> #[trigger] ids@[q] == NULL_ID || (ids@[q] as int) < v@.len(),
    ensures
        r.0@.len() == ids@.len(),
        r.1@.len() == ids@.len(),
        forall|q: int| 0 <= q < ids@.len() ==> (#[trigger] r.1@[q]) == (ids@[q] == NULL_ID),
        forall|q: int| 0 <= q < ids@.len() && ids@[q] != NULL_ID ==> (#[trigger] r.0@[q]) as int == v@[ids@[q] as int] as int,
{
    let n = ids.len();
    let nv = v.len();
    let mut vs: Vec<i64> = Vec::with_capacity(n);
    let mut nul: Vec<bool> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            n == ids@.len(),
            nv == v@.len(),
            q <= n,
            vs@.len() == q,
            nul@.len() == q,
            forall|x: int| 0 <= x < ids@.len() ==> #[trigger] ids@[x] == NULL_ID || (ids@[x] as int) < v@.len(),
            forall|x: int| 0 <= x < q ==> (#[trigger] nul@[x]) == (ids@[x] == NULL_ID),
            forall|x: int| 0 <= x < q && ids@[x] != NULL_ID ==> (#[trigger] vs@[x]) as int == v@[ids@[x] as int] as int,
        decreases n - q,
    {
        let id = ids[q];
        if id == NULL_ID {
            vs.push(0);
            nul.push(true);
        } else {
            proof { assert((ids@[q as int] as int) < v@.len()); }
            vs.push(v[id as usize]);
            nul.push(false);
        }
        q = q + 1;
    }
    (vs, nul)
}

pub proof fn lemma_base_key<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, t: usize, c: usize, q: int)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        env.inputs@.len() == 1,
        env.inputs@[0] == Input::<'a>::Base(t),
        c < table_width(t as int),
        0 <= q < rs.n,
    ensures ({
        let e = env_row(db, env, src_tuple(rs, q));
        let id = rs.ids@[0]@[q];
        &&& env.ctx@.len() + c < e.len()
        &&& id == NULL_ID ==> e[env.ctx@.len() + c] is Null
        &&& id != NULL_ID ==> (id as int) < db.tables[t as int].len() && e[env.ctx@.len() + c] == db.tables[t as int][id as int][c as int]
    }),
{
    let inputs = env.inputs@;
    let tup = src_tuple(rs, q);
    assert(tuple_ok(db, inputs, tup));
    lemma_tuple_row_k(db, inputs, tup, 1);
    assert(prefix_width(inputs, 0) == 0);
    assert(input_width(&inputs[0]) == table_width(t as int));
    assert(prefix_width(inputs, 1) == table_width(t as int));
    let row = tuple_row_k(db, inputs, tup, 1);
    assert(row[prefix_width(inputs, 0nat) + (c as int)] == slot_row(db, &inputs[0], tup[0])[c as int]);
    assert(tup[0] == rs.ids@[0]@[q]);
    assert(tuple_row(db, inputs, tup) == row);
    let e = env_row(db, env, tup);
    assert(e[env.ctx@.len() + c] == row[c as int]);
}

/// The integer keys at position `pos` of a tuple list over one base input whose key column is stored as integers,
/// read from the column slice (`None`: another shape; the caller reads them per row).
pub fn int_keys_base<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<(Vec<i64>, Vec<bool>)>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
    ensures
        r matches Some((vs, nul)) ==> vs@.len() == rs.n && nul@.len() == rs.n && forall|q: int| 0 <= q < rs.n ==>
            pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
            && (if nul@[q] { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(vs@[q] as int) }),
{
    if env.inputs.len() != 1 || rs.ids.len() != 1 {
        return None;
    }
    let t = match &env.inputs[0] {
        Input::Base(t) => *t,
        Input::Mat(_) => { return None; },
    };
    let nctx = env.ctx.len();
    if pos < nctx || pos - nctx >= env.posmap.len() {
        return None;
    }
    let p = pos - nctx;
    let (k, c) = env.posmap[p];
    proof {
        assert(env.posmap@[p as int] == (k, c));
        assert(k < 1);
        assert(p == prefix_width(env.inputs@, k as nat) + c);
        assert(prefix_width(env.inputs@, 0) == 0);
        assert(p == c);
        assert(input_wf(db, &env.inputs@[0]));
        assert(table_ok(env.tabs, db, t as int));
        assert(c < table_width(t as int));
    }
    let rows = env.tabs.rows[t];
    if rows == 0 {
        return None;
    }
    let ids0 = &rs.ids[0];
    proof {
        assert(tcol_wf(env.tabs.cols@[t as int][c as int], rows as int));
        assert forall|q: int| 0 <= q < ids0@.len() implies #[trigger] ids0@[q] == NULL_ID || (ids0@[q] as int) < rows by {
            lemma_base_key(db, env, rs, t, c, q);
        }
    }
    let (vs, nul) = match &env.tabs.cols[t][c] {
        TCol::I32(v) => keys_i32(v, ids0),
        TCol::I64(v) => keys_i64(v, ids0),
        _ => { return None; },
    };
    proof {
        assert forall|q: int| 0 <= q < rs.n implies pos < (#[trigger] env_row(db, env, src_tuple(rs, q))).len()
            && (if nul@[q] { env_row(db, env, src_tuple(rs, q))[pos as int] is Null }
                else { env_row(db, env, src_tuple(rs, q))[pos as int] == Val::Int(vs@[q] as int) }) by {
            lemma_base_key(db, env, rs, t, c, q);
            let id = ids0@[q];
            if id != NULL_ID {
                assert(db.tables[t as int][id as int][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], id as int));
            }
        }
    }
    Some((vs, nul))
}

/// The smallest and largest non-NULL key (`(0, 0)` when there is none).
fn key_span(vs: &Vec<i64>, nul: &Vec<bool>) -> (r: (i64, i64))
    requires vs@.len() == nul@.len(),
    ensures
        r.0 <= r.1,
        forall|q: int| 0 <= q < vs@.len() && !nul@[q] ==> r.0 <= #[trigger] vs@[q] <= r.1,
{
    let n = vs.len();
    let mut lo: i64 = 0;
    let mut hi: i64 = 0;
    let mut any = false;
    let mut q: usize = 0;
    while q < n
        invariant
            n == vs@.len(), n == nul@.len(), q <= n,
            lo <= hi,
            any ==> forall|x: int| 0 <= x < q && !nul@[x] ==> lo <= #[trigger] vs@[x] <= hi,
            !any ==> forall|x: int| 0 <= x < q ==> #[trigger] nul@[x],
        decreases n - q,
    {
        if !nul[q] {
            let v = vs[q];
            if !any {
                lo = v;
                hi = v;
                any = true;
            } else {
                if v < lo { lo = v; }
                if v > hi { hi = v; }
            }
        }
        q = q + 1;
    }
    (lo, hi)
}

/// The codes `v - lo` (`NO_CODE` for NULL) of keys inside `[lo, lo + cap)`.
fn codes_from(vs: &Vec<i64>, nul: &Vec<bool>, lo: i64, cap: usize) -> (r: Vec<u64>)
    requires
        vs@.len() == nul@.len(),
        forall|q: int| 0 <= q < vs@.len() && !nul@[q] ==> lo <= #[trigger] vs@[q] && vs@[q] - lo < cap,
        cap < NO_CODE,
    ensures
        r@.len() == vs@.len(),
        forall|q: int| 0 <= q < vs@.len() ==> if nul@[q] { #[trigger] r@[q] == NO_CODE }
            else { r@[q] as int == vs@[q] - lo && (r@[q] as int) < cap },
{
    let n = vs.len();
    let mut r: Vec<u64> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            n == vs@.len(), n == nul@.len(), q <= n, r@.len() == q, cap < NO_CODE,
            forall|x: int| 0 <= x < vs@.len() && !nul@[x] ==> lo <= #[trigger] vs@[x] && vs@[x] - lo < cap,
            forall|x: int| 0 <= x < q ==> if nul@[x] { #[trigger] r@[x] == NO_CODE }
                else { r@[x] as int == vs@[x] - lo && (r@[x] as int) < cap },
        decreases n - q,
    {
        if nul[q] {
            r.push(NO_CODE);
        } else {
            let d = (vs[q] as i128 - lo as i128) as u64;
            r.push(d);
        }
        q = q + 1;
    }
    r
}

/// Exact codes of the key conjunct `#x = #y` (x left, y right): every key an integer or NULL, spanning at most
/// `4 * (left rows + right rows) + 1024` values.
fn exact_codes<'a>(ls: &Src<'a>, rsrc: &Src<'a>, ctx: &Vec<SVal<'a>>, tabs: &Tables, x: usize, yr: usize,
    Ghost(db): Ghost<Database>) -> (r: Option<(usize, i64, Vec<u64>, Vec<u64>)>)
    requires
        tables_ok(tabs, db),
        svals_ok(ctx@),
        inputs_wf(db, ls.inputs@),
        inputs_wf(db, rsrc.inputs@),
        posmap_ok(ls.posmap@, ls.inputs@),
        posmap_ok(rsrc.posmap@, rsrc.inputs@),
        rowset_wf(db, ls.inputs@, &ls.rs),
        rowset_wf(db, rsrc.inputs@, &rsrc.rs),
    ensures
        r matches Some(p) ==> p.0 > 0 && p.0 < NO_CODE && p.2@.len() == ls.rs.n && p.3@.len() == rsrc.rs.n
            && (forall|i: int| 0 <= i < ls.rs.n ==> x < (svals_view(ctx@) + #[trigger] src_rows(db, ls.inputs@, &ls.rs)[i]).len()
                && code_x(p.2@[i], (svals_view(ctx@) + src_rows(db, ls.inputs@, &ls.rs)[i])[x as int], p.1 as int, p.0 as int))
            && (forall|j: int| 0 <= j < rsrc.rs.n ==> yr < (svals_view(ctx@) + #[trigger] src_rows(db, rsrc.inputs@, &rsrc.rs)[j]).len()
                && code_x(p.3@[j], (svals_view(ctx@) + src_rows(db, rsrc.inputs@, &rsrc.rs)[j])[yr as int], p.1 as int, p.0 as int)),
{
    let lenv = Env { ctx, tabs, inputs: &ls.inputs, posmap: &ls.posmap };
    let renv = Env { ctx, tabs, inputs: &rsrc.inputs, posmap: &rsrc.posmap };
    let (lv, ln) = match int_keys_base(&lenv, &ls.rs, x, Ghost(db)) {
        Some(p) => p,
        None => int_keys(&lenv, &ls.rs, x, Ghost(db))?,
    };
    let (rv, rn) = match int_keys_base(&renv, &rsrc.rs, yr, Ghost(db)) {
        Some(p) => p,
        None => int_keys(&renv, &rsrc.rs, yr, Ghost(db))?,
    };
    let (a0, a1) = key_span(&lv, &ln);
    let (b0, b1) = key_span(&rv, &rn);
    let lo = if a0 < b0 { a0 } else { b0 };
    let hi = if a1 > b1 { a1 } else { b1 };
    let nl = ls.rs.n;
    let nr = rsrc.rs.n;
    if nl > 0x1000_0000 || nr > 0x1000_0000 {
        return None;
    }
    let lim: i128 = 4 * (nl as i128 + nr as i128) + 1024;
    if hi as i128 - lo as i128 + 1 > lim {
        return None;
    }
    let cap = (hi as i128 - lo as i128 + 1) as usize;
    proof {
        assert(cap as int <= lim);
        assert(lim <= 4 * 0x2000_0000 + 1024);
        assert forall|q: int| 0 <= q < lv@.len() && !ln@[q] implies lo <= #[trigger] lv@[q] && lv@[q] - lo < cap by {
            assert(a0 <= lv@[q] <= a1);
        }
        assert forall|q: int| 0 <= q < rv@.len() && !rn@[q] implies lo <= #[trigger] rv@[q] && rv@[q] - lo < cap by {
            assert(b0 <= rv@[q] <= b1);
        }
    }
    let lc = codes_from(&lv, &ln, lo, cap);
    let rc = codes_from(&rv, &rn, lo, cap);
    proof {
        let c = svals_view(ctx@);
        assert forall|i: int| 0 <= i < nl implies x < (c + #[trigger] src_rows(db, ls.inputs@, &ls.rs)[i]).len()
            && code_x(lc@[i], (c + src_rows(db, ls.inputs@, &ls.rs)[i])[x as int], lo as int, cap as int) by {
            assert(env_row(db, &lenv, src_tuple(&ls.rs, i)) == c + src_rows(db, ls.inputs@, &ls.rs)[i]);
        }
        assert forall|j: int| 0 <= j < nr implies yr < (c + #[trigger] src_rows(db, rsrc.inputs@, &rsrc.rs)[j]).len()
            && code_x(rc@[j], (c + src_rows(db, rsrc.inputs@, &rsrc.rs)[j])[yr as int], lo as int, cap as int) by {
            assert(env_row(db, &renv, src_tuple(&rsrc.rs, j)) == c + src_rows(db, rsrc.inputs@, &rsrc.rs)[j]);
        }
    }
    Some((cap, lo, lc, rc))
}

proof fn lemma_codes_sound_x(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, on: Pred, x: nat, y: nat, wl: nat,
    lcodes: Seq<u64>, rcodes: Seq<u64>, lo: int, cap: int)
    requires
        cap < NO_CODE,
        has_key(on, x, y),
        c.len() <= x,
        x < c.len() + wl,
        c.len() + wl <= y,
        lcodes.len() == lrows.len(),
        rcodes.len() == rrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl,
        forall|i: int| 0 <= i < lrows.len() ==> x < (c + #[trigger] lrows[i]).len()
            && code_x(lcodes[i], (c + lrows[i])[x as int], lo, cap),
        forall|j: int| 0 <= j < rrows.len() ==> y - wl < (c + #[trigger] rrows[j]).len()
            && code_x(rcodes[j], (c + rrows[j])[y - wl], lo, cap),
    ensures
        codes_sound(db, c, lrows, rrows, on, lcodes, rcodes),
{
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len()
        && (lcodes[i] == NO_CODE || lcodes[i] != rcodes[j]) implies
        #[trigger] eval_pred(db, c + lrows[i] + rrows[j], on) != Ok::<Truth, SqlError>(Truth::True) by {
        let e = c + lrows[i] + rrows[j];
        if eval_pred(db, e, on) == Ok::<Truth, SqlError>(Truth::True) {
            lemma_has_key(db, e, on, x, y);
            let u = (c + lrows[i])[x as int];
            let v = (c + rrows[j])[y - wl];
            assert(lrows[i].len() == wl);
            assert(e[x as int] == u);
            assert(e[y as int] == rrows[j][y - c.len() - wl]);
            assert(e[y as int] == v);
            assert(code_x(lcodes[i], u, lo, cap));
            assert(code_x(rcodes[j], v, lo, cap));
            if u is Null || v is Null {
                assert(!eq_true(u, v));
            } else {
                assert(u is Int && v is Int);
                lemma_key_eq(u, v);
            }
        }
    }
}

pub open spec fn key_eq_pred(p: Pred, x: nat, y: nat) -> bool {
    ||| p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(x), b: Expr::Col(y) }
    ||| p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(y), b: Expr::Col(x) }
}

pub fn is_key_eq(p: &EPred, x: usize, y: usize) -> (r: bool)
    ensures r ==> key_eq_pred(view_pred(*p), x as nat, y as nat),
{
    match p {
        EPred::Cmp { op, a, b } => {
            match op { CmpOp::Eq => {}, _ => { return false; } }
            let i = match a { EExpr::Col(i) => *i, _ => { return false; } };
            let j = match b { EExpr::Col(j) => *j, _ => { return false; } };
            proof {
                assert(view_expr(*a) == Expr::Col(i as nat));
                assert(view_expr(*b) == Expr::Col(j as nat));
            }
            (i == x && j == y) || (i == y && j == x)
        },
        _ => false,
    }
}

/// `rest` without the key equalities `#x = #y`: on a row whose positions `x` and `y` hold one integer, both lists are
/// all `True` together.
fn drop_keys<'a>(rest: &Vec<&'a EPred>, x: usize, y: usize) -> (r: Vec<&'a EPred>)
    ensures
        forall|db: Database, e: Row| x < e.len() && y < e.len() && #[trigger] e[x as int] == e[y as int] && e[x as int] is Int ==>
            all_conj_true(db, e, conj_views(rest@)) == #[trigger] all_conj_true(db, e, conj_views(r@)),
{
    let n = rest.len();
    let mut r: Vec<&'a EPred> = Vec::new();
    let ghost mut keep: Seq<int> = Seq::empty();
    let mut q: usize = 0;
    while q < n
        invariant
            n == rest@.len(),
            q <= n,
            keep.len() == r@.len(),
            forall|k: int| 0 <= k < keep.len() ==> 0 <= #[trigger] keep[k] < q && r@[k] == rest@[keep[k]],
            forall|w: int| 0 <= w < q ==> (exists|k: int| 0 <= k < keep.len() && #[trigger] keep[k] == w)
                || key_eq_pred(view_pred(*rest@[w]), x as nat, y as nat),
        decreases n - q,
    {
        let p = rest[q];
        if !is_key_eq(p, x, y) {
            let ghost k0 = keep;
            r.push(p);
            proof {
                keep = keep.push(q as int);
                assert forall|w: int| 0 <= w < q + 1 implies (exists|k: int| 0 <= k < keep.len() && #[trigger] keep[k] == w)
                    || key_eq_pred(view_pred(*rest@[w]), x as nat, y as nat) by {
                    if w == q {
                        assert(keep[k0.len() as int] == w);
                    } else if exists|k: int| 0 <= k < k0.len() && #[trigger] k0[k] == w {
                        let k = choose|k: int| 0 <= k < k0.len() && #[trigger] k0[k] == w;
                        assert(keep[k] == w);
                    }
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|db: Database, e: Row| x < e.len() && y < e.len() && #[trigger] e[x as int] == e[y as int] && e[x as int] is Int implies
            all_conj_true(db, e, conj_views(rest@)) == #[trigger] all_conj_true(db, e, conj_views(r@)) by {
            let cr = conj_views(rest@);
            let cq = conj_views(r@);
            if all_conj_true(db, e, cr) {
                assert forall|k: int| 0 <= k < cq.len() implies eval_pred(db, e, #[trigger] cq[k]) == Ok::<Truth, SqlError>(Truth::True) by {
                    assert(cq[k] == cr[keep[k]]);
                }
            }
            if all_conj_true(db, e, cq) {
                assert forall|w: int| 0 <= w < cr.len() implies eval_pred(db, e, #[trigger] cr[w]) == Ok::<Truth, SqlError>(Truth::True) by {
                    if exists|k: int| 0 <= k < keep.len() && #[trigger] keep[k] == w {
                        let k = choose|k: int| 0 <= k < keep.len() && #[trigger] keep[k] == w;
                        assert(cq[k] == cr[w]);
                    } else {
                        let v = e[x as int];
                        assert(eval_expr(db, e, Expr::Col(x as nat)) == Ok::<Val, SqlError>(v));
                        assert(eval_expr(db, e, Expr::Col(y as nat)) == Ok::<Val, SqlError>(v));
                        assert(compare(v, v) == Some(0int));
                    }
                }
            }
        }
    }
    r
}

proof fn lemma_on_total<'a, 'b>(db: Database, env: &Env<'a, 'b>, cls: Seq<VClass>, lin: Seq<Input<'a>>, rin: Seq<Input<'a>>,
    lrs: &RowSet, rrs: &RowSet, onp: Pred)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rowset_wf(db, lin, lrs),
        rowset_wf(db, rin, rrs),
        forall|tup: Seq<u32>| tuple_ok(db, env.inputs@, tup) ==> #[trigger] row_in(env_row(db, env, tup), cls),
        pred_total(schema_spec(), cls, onp),
    ensures
        on_total(db, svals_view(env.ctx@), src_rows(db, lin, lrs), src_rows(db, rin, rrs), onp),
{
    let c = svals_view(env.ctx@);
    let lrows = src_rows(db, lin, lrs);
    let rrows = src_rows(db, rin, rrs);
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        #[trigger] eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok by {
        let lt = src_tuple(lrs, i);
        let rt = src_tuple(rrs, j);
        assert(tuple_ok(db, lin, lt));
        assert(tuple_ok(db, rin, rt));
        lemma_tuple_concat(db, lin, rin, lt, rt);
        assert(row_in(env_row(db, env, lt + rt), cls));
        assert(env_row(db, env, lt + rt) =~= c + lrows[i] + rrows[j]);
        lemma_pred_total(db, c + lrows[i] + rrows[j], cls, onp);
    }
}

proof fn lemma_split_codes(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, onp: Pred, cv: Seq<Pred>, lc: Seq<u64>,
    rc0: Seq<u64>, rc: Seq<u64>, wl: nat)
    requires
        on_total(db, c, lrows, rrows, onp),
        codes_sound(db, c, lrows, rrows, onp, lc, rc0),
        cv == and_conjs(onp),
        lc.len() == lrows.len(),
        rc0.len() == rrows.len(),
        rc.len() == rrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl,
        forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl && rc[j] != rc0[j] ==>
            !#[trigger] all_conj_true(db, c + lrow + rrows[j], cv),
    ensures
        codes_sound(db, c, lrows, rrows, onp, lc, rc),
{
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() && (lc[i] == NO_CODE || lc[i] != rc[j])
        implies #[trigger] eval_pred(db, c + lrows[i] + rrows[j], onp) != Ok::<Truth, SqlError>(Truth::True) by {
        assert(eval_pred(db, c + lrows[i] + rrows[j], onp) is Ok);
        if rc[j] != rc0[j] {
            assert(lrows[i].len() == wl);
            lemma_on_conjs(db, c + lrows[i] + rrows[j], onp);
            assert(!all_conj_true(db, c + lrows[i] + rrows[j], cv));
        } else {
            assert(lc[i] == NO_CODE || lc[i] != rc0[j]);
        }
    }
}

proof fn lemma_split_rest(db: Database, c: Row, lrows: Seq<Row>, rrows: Seq<Row>, onp: Pred, cv: Seq<Pred>, r1: Seq<Pred>,
    rv: Seq<Pred>, lc: Seq<u64>, rc0: Seq<u64>, rc: Seq<u64>, wl: nat, exact: bool, kx: nat, ky: nat, xlo: int, cap: int)
    requires
        on_total(db, c, lrows, rrows, onp),
        cv == and_conjs(onp),
        lc.len() == lrows.len(),
        rc0.len() == rrows.len(),
        rc.len() == rrows.len(),
        forall|i: int| 0 <= i < lrows.len() ==> (#[trigger] lrows[i]).len() == wl,
        forall|j: int| 0 <= j < rrows.len() ==> #[trigger] rc[j] == rc0[j] || rc[j] == NO_CODE,
        forall|j: int, lrow: Row| 0 <= j < rrows.len() && lrow.len() == wl && rc[j] != NO_CODE ==>
            #[trigger] all_conj_true(db, c + lrow + rrows[j], cv) == all_conj_true(db, c + lrow + rrows[j], r1),
        !exact ==> rv == r1,
        exact ==> forall|e: Row| kx < e.len() && ky < e.len() && e[kx as int] == e[ky as int] && e[kx as int] is Int ==>
            #[trigger] all_conj_true(db, e, r1) == all_conj_true(db, e, rv),
        exact ==> c.len() <= kx && kx < c.len() + wl && c.len() + wl <= ky,
        exact ==> forall|i: int| 0 <= i < lrows.len() ==> kx < (c + #[trigger] lrows[i]).len()
            && code_x(lc[i], (c + lrows[i])[kx as int], xlo, cap),
        exact ==> forall|j: int| 0 <= j < rrows.len() ==> ky - wl < (c + #[trigger] rrows[j]).len()
            && code_x(rc0[j], (c + rrows[j])[ky - wl], xlo, cap),
    ensures
        rest_sound(db, c, lrows, rrows, onp, rv, lc, rc),
{
    assert forall|i: int, j: int| 0 <= i < lrows.len() && 0 <= j < rrows.len() implies
        #[trigger] rest_pair(db, c, lrows, rrows, onp, rv, lc, rc, i, j) by {
        if lc[i] != NO_CODE && rc[j] == lc[i] {
            let e = c + lrows[i] + rrows[j];
            assert(eval_pred(db, e, onp) is Ok);
            assert(lrows[i].len() == wl);
            lemma_on_conjs(db, e, onp);
            assert(all_conj_true(db, e, cv) == all_conj_true(db, e, r1));
            if exact {
                assert(rc[j] == rc0[j]);
                let u = (c + lrows[i])[kx as int];
                let v = (c + rrows[j])[ky - wl];
                assert(code_x(lc[i], u, xlo, cap));
                assert(code_x(rc0[j], v, xlo, cap));
                assert(e[kx as int] == u);
                assert(e[ky as int] == rrows[j][ky - c.len() - wl]);
                assert(e[ky as int] == v);
                assert(e[kx as int] == e[ky as int] && e[kx as int] is Int);
                assert(all_conj_true(db, e, r1) == all_conj_true(db, e, rv));
            }
        }
    }
}

/// The LEFT JOIN tuple list of both sides' tuple lists from their key codes: hash chains over the right codes, probed
/// by codes alone (in parallel) when no condition is left per pair, else per pair on the calling thread.
pub fn probe_join<'a, 'b>(env: &Env<'a, 'b>, on: &'a EPred, rest: &Vec<&'a EPred>, lrs: RowSet, rrs: RowSet, lcodes: Vec<u64>,
    rcodes: &Vec<u64>, cap: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(lin): Ghost<Seq<Input<'a>>>, Ghost(rin): Ghost<Seq<Input<'a>>>) -> (r: Option<RowSet>)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rowset_wf(db, lin, &lrs),
        rowset_wf(db, rin, &rrs),
        lrs.n < NULL_ID,
        rrs.n < NULL_ID,
        cap > 0,
        lcodes@.len() == lrs.n,
        rcodes@.len() == rrs.n,
        forall|i: int| 0 <= i < lrs.n ==> #[trigger] lcodes@[i] == NO_CODE || (lcodes@[i] as int) < cap,
        on_total(db, svals_view(env.ctx@), src_rows(db, lin, &lrs), src_rows(db, rin, &rrs), view_pred(*on)),
        codes_sound(db, svals_view(env.ctx@), src_rows(db, lin, &lrs), src_rows(db, rin, &rrs), view_pred(*on), lcodes@, rcodes@),
        rest_sound(db, svals_view(env.ctx@), src_rows(db, lin, &lrs), src_rows(db, rin, &rrs), view_pred(*on), conj_views(rest@),
            lcodes@, rcodes@),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(out) ==> rowset_wf(db, lin + rin, &out)
            && src_rows(db, lin + rin, &out) == left_join_rows(src_rows(db, lin, &lrs), src_rows(db, rin, &rrs),
                truth_matrix(db, svals_view(env.ctx@), src_rows(db, lin, &lrs), src_rows(db, rin, &rrs), view_pred(*on)),
                prefix_width(rin, rin.len())),
{
    let la = Arc::new(lrs);
    proof {
        assert(*la == lrs);
    }
    probe_join_a(env, on, rest, la, rrs, lcodes, rcodes, cap, workers, dispatch, Ghost(db), Ghost(lin), Ghost(rin))
}

/// `probe_join` with the left tuple list shared already.
pub fn probe_join_a<'a, 'b>(env: &Env<'a, 'b>, on: &'a EPred, rest: &Vec<&'a EPred>, la: Arc<RowSet>, rrs: RowSet, lcodes: Vec<u64>,
    rcodes: &Vec<u64>, cap: usize, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(lin): Ghost<Seq<Input<'a>>>, Ghost(rin): Ghost<Seq<Input<'a>>>) -> (r: Option<RowSet>)
    requires
        env_ok(env, db),
        env.inputs@ == lin + rin,
        rowset_wf(db, lin, &*la),
        rowset_wf(db, rin, &rrs),
        (*la).n < NULL_ID,
        rrs.n < NULL_ID,
        cap > 0,
        lcodes@.len() == (*la).n,
        rcodes@.len() == rrs.n,
        forall|i: int| 0 <= i < (*la).n ==> #[trigger] lcodes@[i] == NO_CODE || (lcodes@[i] as int) < cap,
        on_total(db, svals_view(env.ctx@), src_rows(db, lin, &*la), src_rows(db, rin, &rrs), view_pred(*on)),
        codes_sound(db, svals_view(env.ctx@), src_rows(db, lin, &*la), src_rows(db, rin, &rrs), view_pred(*on), lcodes@, rcodes@),
        rest_sound(db, svals_view(env.ctx@), src_rows(db, lin, &*la), src_rows(db, rin, &rrs), view_pred(*on), conj_views(rest@),
            lcodes@, rcodes@),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(out) ==> rowset_wf(db, lin + rin, &out)
            && src_rows(db, lin + rin, &out) == left_join_rows(src_rows(db, lin, &*la), src_rows(db, rin, &rrs),
                truth_matrix(db, svals_view(env.ctx@), src_rows(db, lin, &*la), src_rows(db, rin, &rrs), view_pred(*on)),
                prefix_width(rin, rin.len())),
{
    let ghost c = svals_view(env.ctx@);
    let ghost lrows = src_rows(db, lin, &*la);
    let ghost rrows = src_rows(db, rin, &rrs);
    let ghost onp = view_pred(*on);
    let ghost tm = truth_matrix(db, c, lrows, rrows, onp);
    let (head, next, counts) = build_chains(rcodes, cap);
    let ra = Arc::new(rrs);
    let lca = Arc::new(lcodes);
    let ha = Arc::new(head);
    let nxa = Arc::new(next);
    proof {
        assert(*ra == rrs);
        assert(src_rows(db, lin, &*la) == lrows);
        assert(src_rows(db, rin, &*ra) == rrows);
    }
    // No condition left per pair: every chain member matches, probe by codes alone (in parallel).
    let fast = if rest.len() == 0 {
        proof {
            lemma_codes_decide(db, c, lrows, rrows, onp, conj_views(rest@), (*lca)@, rcodes@, tm);
        }
        join_codes(&la, &ra, &lca, &ha, &nxa, Ghost(rcodes@), &counts, workers, dispatch, Ghost(db), Ghost(lin), Ghost(rin), Ghost(tm))
    } else {
        None
    };
    match fast {
        Some(o) => Some(o),
        None => {
            let (lidx, ridx) = probe_all(env, on, rest, &*la, &*ra, &*lca, rcodes, &*ha, &*nxa, Ghost(db), Ghost(lin), Ghost(rin))?;
            let o = assemble(&*la, &*ra, &lidx, &ridx, Ghost(db), Ghost(lin), Ghost(rin));
            proof {
                lemma_out_rows(db, lin, rin, &*la, &*ra, lidx@, ridx@, &o);
            }
            Some(o)
        },
    }
}

pub fn eval_left_join<'a>(fuel: u64, left: &'a EQuery, right: &'a EQuery, on: &'a EPred, ctx: &Vec<SVal<'a>>, tabs: &Tables,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<Src<'a>>)
    requires
        1 <= workers <= MAX_WORKERS,
        tables_ok(tabs, db),
        svals_ok(ctx@),
        fuel > 0,
    ensures
        r matches Some(s) ==> src_ok(db, tabs, ctx@, &s,
            Query::LeftJoin { left: Box::new(view_query(*left)), right: Box::new(view_query(*right)), on: view_pred(*on) })
            && s.posmap@.len() == query_arity(db.schema, view_query(*left)) + query_arity(db.schema, view_query(*right)),
    decreases fuel, 0nat,
{
    let ls = eval_src(fuel - 1, left, ctx, tabs, workers, dispatch, Ghost(db))?;
    // A base-table right side with a key index on the key column: the index LEFT JOIN (the right side is not
    // evaluated as a tuple list); when it does not apply, the left source comes back unchanged.
    let ls = match crate::agent::joins::left::index_left_join::index_left_join(ls, left, right, on, ctx, tabs, workers, dispatch, Ghost(db)) {
        crate::agent::joins::left::index_left_join::IxOut::Done(r) => { return r; },
        crate::agent::joins::left::index_left_join::IxOut::Back(b) => b,
    };
    // A base-table right side on dictionary-coded text keys: dense ids of exact composite codes (dictionary_key_left_join); when it
    // does not apply, the left source comes back unchanged.
    let ls = match crate::agent::joins::left::dictionary_key_left_join::dk_left_join(ls, left, right, on, ctx, tabs, workers, dispatch, Ghost(db)) {
        crate::agent::joins::left::dictionary_key_left_join::DkOut::Done(r) => { return r; },
        crate::agent::joins::left::dictionary_key_left_join::DkOut::Back(b) => b,
    };
    let rsrc = eval_src(fuel - 1, right, ctx, tabs, workers, dispatch, Ghost(db))?;
    let ghost c = svals_view(ctx@);
    let ghost lin = ls.inputs@;
    let ghost rin = rsrc.inputs@;
    let ghost lrows = src_rows(db, lin, &ls.rs);
    let ghost rrows = src_rows(db, rin, &rsrc.rs);
    let ghost onp = view_pred(*on);
    let nl = ls.rs.n;
    let nr = rsrc.rs.n;
    let nctx = ctx.len();
    let wl = ls.posmap.len();
    let wr = rsrc.posmap.len();
    if nl >= NULL_ID as usize || nr >= NULL_ID as usize || nctx > usize::MAX - wl || nctx + wl > usize::MAX - wr
        || nr > (usize::MAX - 1) / 2 || ls.inputs.len() > usize::MAX - rsrc.inputs.len() {
        return None;
    }
    // Exact integer codes (key minus the smallest key) when the keys allow it, else hash codes.
    proof {
        lemma_rows_width(db, ls.inputs@, &ls.rs, ls.posmap@);
        assert(c.len() == nctx);
    }
    let key = find_key(on, nctx, nctx + wl, nctx + wl + wr);
    let (kx, ky) = match key { Some(k) => k, None => (0, 0) };
    let ex = match key {
        Some((x, y)) => exact_codes(&ls, &rsrc, ctx, tabs, x, y - wl, Ghost(db)),
        None => None,
    };
    let ghost mut xlo: int = 0;
    let (cap, lcodes, rcodes0, exact) = match ex {
        Some((cap, lo, lc, rc)) => {
            proof {
                xlo = lo as int;
                lemma_codes_sound_x(db, c, lrows, rrows, onp, kx as nat, ky as nat, wl as nat, lc@, rc@, lo as int, cap as int);
                assert forall|i: int| 0 <= i < nl implies #[trigger] lc@[i] == NO_CODE || (lc@[i] as int) < cap by {
                    assert(code_x(lc@[i], (c + lrows[i])[kx as int], lo as int, cap as int));
                }
                assert forall|j: int| 0 <= j < nr implies #[trigger] rc@[j] == NO_CODE || (rc@[j] as int) < cap by {
                    assert(code_x(rc@[j], (c + rrows[j])[ky - wl], lo as int, cap as int));
                }
            }
            (cap, lc, rc, true)
        },
        None => {
            let (cap, lc, rc) = plan_codes(&ls, &rsrc, on, ctx, tabs, Ghost(db))?;
            (cap, lc, rc, false)
        },
    };
    let mut rcodes = rcodes0;
    let Src { inputs: linputs, posmap: lpm, rs: lrs } = ls;
    let Src { inputs: rinputs, posmap: rpm, rs: rrs } = rsrc;
    let ml = linputs.len();
    let mut inputs = linputs;
    let mut moved = rinputs;
    inputs.append(&mut moved);
    let pm = concat_posmap(&lpm, &rpm, ml, Ghost(lin), Ghost(rin));
    proof {
        assert(inputs@ == lin + rin);
        assert forall|k: int| 0 <= k < inputs@.len() implies input_wf(db, #[trigger] &inputs@[k]) by {
            if k < lin.len() {
                assert(inputs@[k] == lin[k]);
            } else {
                assert(inputs@[k] == rin[k - lin.len()]);
            }
        }
    }
    let env = Env { ctx, tabs, inputs: &inputs, posmap: &pm };
    // Totality of the ON condition on every pair.
    let cls = tuple_classes(&env, Ghost(db))?;
    let sch = schema_exec();
    if !pred_total_exec(&sch, &cls, on) {
        return None;
    }
    proof {
        lemma_on_total(db, &env, cls@, lin, rin, &lrs, &rrs, onp);
        lemma_rows_width(db, lin, &lrs, lpm@);
    }
    // ON conjuncts over the right side alone: kernels once per right row; the rest per candidate pair.
    let mut conjs: Vec<&'a EPred> = Vec::new();
    crate::agent::relations::from_block_shape::collect_conjs(on, &mut conjs);
    proof {
        assert(conj_views(Seq::<&'a EPred>::empty()) =~= Seq::<Pred>::empty());
        assert(conj_views(conjs@) =~= and_conjs(onp));
    }
    let ghost rc0 = rcodes@;
    let rest1 = split_on(&env, &conjs, &rrs, &mut rcodes, ml, wl, workers, dispatch, Ghost(db), Ghost(lin), Ghost(rin));
    // With exact codes, pairs of one code have one integer key: the key equality needs no evaluation.
    let rest = if exact { drop_keys(&rest1, kx, ky) } else { rest1 };
    proof {
        let cv = conj_views(conjs@);
        lemma_split_codes(db, c, lrows, rrows, onp, cv, lcodes@, rc0, rcodes@, wl as nat);
        if exact {
            assert forall|i: int| 0 <= i < lrows.len() implies kx < (c + #[trigger] lrows[i]).len()
                && code_x(lcodes@[i], (c + lrows[i])[kx as int], xlo, cap as int) by {}
            assert forall|j: int| 0 <= j < rrows.len() implies ky - wl < (c + #[trigger] rrows[j]).len()
                && code_x(rc0[j], (c + rrows[j])[ky - wl], xlo, cap as int) by {}
        }
        lemma_split_rest(db, c, lrows, rrows, onp, cv, conj_views(rest1@), conj_views(rest@), lcodes@, rc0, rcodes@, wl as nat, exact,
            kx as nat, ky as nat, xlo, cap as int);
        assert forall|i: int| 0 <= i < nl implies #[trigger] lcodes@[i] == NO_CODE || (lcodes@[i] as int) < cap by {}
        assert forall|j: int| 0 <= j < nr implies #[trigger] rcodes@[j] == NO_CODE || (rcodes@[j] as int) < cap by {
            assert(rcodes@[j] == rc0[j] || rcodes@[j] == NO_CODE);
        }
    }
    let out = probe_join(&env, on, &rest, lrs, rrs, lcodes, &rcodes, cap, workers, dispatch, Ghost(db), Ghost(lin), Ghost(rin))?;
    proof {
        let tm = truth_matrix(db, c, lrows, rrows, onp);
        let w = prefix_width(rin, rin.len());
        assert(src_rows(db, lin + rin, &out) == left_join_rows(lrows, rrows, tm, w));
        assert(rpm@.len() == prefix_width(rin, rin.len()));
        lemma_left_join_link(db, c, view_query(*left), view_query(*right), onp, lrows, rrows, src_rows(db, lin + rin, &out));
        lemma_prefix_right(lin, rin, rin.len());
        assert(pm@.len() == wl + wr);
    }
    Some(Src { inputs, posmap: pm, rs: out })
}

} // verus!
