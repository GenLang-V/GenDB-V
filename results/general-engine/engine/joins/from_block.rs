//! FROM-block evaluation: the tuples of the inputs' product on which every conjunct is `True`, each once
//! (single-input conjuncts filter their input first, column equalities between two inputs are hash joins or index
//! joins through the key indexes of base tables, the rest is checked on joined tuples).
//!
//! Plan: every conjunct gets the set of inputs it reads (`conj_mask`, proved through the locality theorem
//! `engine_link::locality`); conjuncts reading no input are evaluated once; each input is filtered by the conjuncts
//! reading it alone (its candidates); then the inputs are joined left-deep, greedily: the first input is the one whose
//! simulated greedy plan has the lowest estimated cost (`plan_first`), then each step adds the connected input of the
//! cheapest estimated step (`step_est`; a cross product when none is connected). A step adding input `y` joins on
//! every column equality connecting it to the joined inputs (a composite key, `JKey` list): when the key columns are
//! integer or date columns of base inputs on both sides, the keys are read as integers from the typed column slices;
//! then, when `y` has a key index on one integer key column and probing it is estimated cheaper than hashing the
//! candidates of `y`, every listed tuple takes the bucket of its key and keeps the flagged candidates whose other keys
//! are equal (`XProbe`, `xprobe_rows`, an index nested-loop join), else the joined list is probed into a hash table of
//! the integer build keys (`IProbe`, `probe_rows`), both on `fork_join` workers whose output buffers are kept as
//! `Piece`s (unmerged); the new list is gathered from the pieces by one worker task per column (`ColTask`,
//! `gather_pieces`); otherwise the build values are borrowed values (`probe_multi`). After each step every other
//! conjunct whose inputs are all joined is checked on the new padded tuples (non-joined inputs are `NULL_ID`). The
//! invariant of the join (`list_exact`): the
//! list holds exactly, once each, the padded tuples over the joined set on which every conjunct reading only joined
//! inputs is `True` (`good`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::subqueries::subquery_plans::ev_conj;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use std::sync::Arc;
use crate::agent::expressions::row_evaluation::*;
use crate::engine_link::locality::*;
use crate::agent::storage_access::base_tables::{TCol, tcol_value, tcol_wf, table_width};
use crate::flat_tables::TABLE_COUNT;
use vstd::slice::slice_subrange;
use crate::agent::storage_access::key_indexes::*;
use crate::agent::planning::column_references::{query_avoids, skip_range};
use crate::agent::filters::scan_kernels::{Kern, kv, kern_wf, has_like, kern_true, null_ids};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};
use crate::agent::support::hash_mixing::mix64;
use crate::agent::relations::tuple_lists::{
    bools, input_len_exec, inputs_nonempty, lemma_input_len_bound, null_tuple, single_tuple
};
use crate::agent::relations::conjunct_reads::{
    agree_on, conj_local, lemma_env_agree, lemma_env_col, lemma_env_same_col, lemma_reads_local, reads_of
};
use crate::agent::planning::subquery_conjunct_plans::{
    IntSet, SubEntry, Subs, cmp_const_ok, in_set_ok, key_val, lemma_cmpc_plan, set_has, sub_entry_ok, subs_ok
};

verus! {

// ------------------------------------------------------------------------------------------- sets of inputs

pub open spec fn unit_set(n: nat, k: int) -> Seq<bool> {
    Seq::new(n, |i: int| i == k)
}

pub open spec fn subset_of(s: Seq<bool>, big: Seq<bool>) -> bool {
    forall|k: int| 0 <= k < s.len() && #[trigger] s[k] ==> big[k]
}

pub open spec fn none_set(s: Seq<bool>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> !#[trigger] s[k]
}

// ------------------------------------------------------------------------------------------- locality

pub proof fn lemma_full_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, mask: Seq<bool>)
    requires
        mask.len() == env.inputs@.len(),
        forall|k: int| 0 <= k < mask.len() ==> #[trigger] mask[k],
    ensures
        conj_local(db, env, p, mask),
{
    reveal(conj_local);
    assert forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, mask) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) implies
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p) by {
        assert forall|k: int| 0 <= k < t1.len() implies t1[k] == t2[k] by {
            assert(mask[k]);
        }
        assert(t1 =~= t2);
    }
}

pub proof fn lemma_use_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, s: Seq<bool>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        conj_local(db, env, p, s),
        tuple_ok(db, env.inputs@, t1),
        tuple_ok(db, env.inputs@, t2),
        agree_on(t1, t2, s),
    ensures
        eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p),
{
    reveal(conj_local);
}

pub proof fn lemma_exprs_reads_all(es: Seq<Expr>, r: Reads)
    requires forall|i: int| 0 <= i < es.len() ==> expr_reads(#[trigger] es[i], r),
    ensures exprs_reads(es, r),
    decreases es.len(),
{
    if es.len() > 0 {
        let d = es.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies expr_reads(#[trigger] d[i], r) by {
            assert(d[i] == es[i]);
        }
        lemma_exprs_reads_all(d, r);
        assert(expr_reads(es[es.len() - 1], r));
    }
}

// ------------------------------------------------------------------------------------------- read sets

/// Marks in `mask` every input whose column the expression references (subqueries are not walked).
pub fn collect_expr<'a, 'b>(e: &EExpr, env: &Env<'a, 'b>, mask: &mut Vec<bool>)
    ensures final(mask)@.len() == old(mask)@.len(),
    decreases e, 1nat,
{
    match e {
        EExpr::Col(i) => {
            let c0 = env.ctx.len();
            let i = *i;
            if i >= c0 && i - c0 < env.posmap.len() {
                let k = env.posmap[i - c0].0;
                if k < mask.len() {
                    mask.set(k, true);
                }
            }
        },
        EExpr::Lit(_) => {},
        EExpr::Neg { kind, arg } => collect_expr(arg, env, mask),
        EExpr::Arith { op, kind, a, b } => {
            collect_expr(a, env, mask);
            collect_expr(b, env, mask);
        },
        EExpr::Cast { cast, arg } => collect_expr(arg, env, mask),
        EExpr::AddInterval { arg, months, days, micros } => collect_expr(arg, env, mask),
        EExpr::Call { f, args } => collect_exprs(args, env, mask),
        EExpr::If { cond, then_e, else_e } => {
            collect_pred(cond, env, mask);
            collect_expr(then_e, env, mask);
            collect_expr(else_e, env, mask);
        },
        EExpr::Subquery(_) => {},
    }
}

pub fn collect_exprs<'a, 'b>(es: &Vec<EExpr>, env: &Env<'a, 'b>, mask: &mut Vec<bool>)
    ensures final(mask)@.len() == old(mask)@.len(),
    decreases es, 2nat,
{
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant n == es@.len(), i <= n, mask@.len() == old(mask)@.len(),
        decreases n - i,
    {
        collect_expr(&es[i], env, mask);
        i = i + 1;
    }
}

pub fn collect_pred<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, mask: &mut Vec<bool>)
    ensures final(mask)@.len() == old(mask)@.len(),
    decreases p, 1nat,
{
    match p {
        EPred::Cmp { op, a, b } => {
            collect_expr(a, env, mask);
            collect_expr(b, env, mask);
        },
        EPred::And(a, b) => {
            collect_pred(a, env, mask);
            collect_pred(b, env, mask);
        },
        EPred::Or(a, b) => {
            collect_pred(a, env, mask);
            collect_pred(b, env, mask);
        },
        EPred::Not(a) => collect_pred(a, env, mask),
        EPred::IsNull(e) => collect_expr(e, env, mask),
        EPred::OfBool(e) => collect_expr(e, env, mask),
        EPred::AnyCmp { op, e, q } => collect_expr(e, env, mask),
        EPred::Exists(_) => {},
    }
}

pub fn check_expr<'a, 'b>(e: &EExpr, env: &Env<'a, 'b>, mask: &Vec<bool>) -> (r: bool)
    ensures r ==> expr_reads(view_expr(*e), reads_of(env, mask@)),
    decreases e, 1nat,
{
    match e {
        EExpr::Col(i) => {
            let c0 = env.ctx.len();
            let i = *i;
            if i < c0 {
                true
            } else if i - c0 >= env.posmap.len() {
                true
            } else {
                let k = env.posmap[i - c0].0;
                k < mask.len() && mask[k]
            }
        },
        EExpr::Lit(_) => true,
        EExpr::Neg { kind, arg } => check_expr(arg, env, mask),
        EExpr::Arith { op, kind, a, b } => check_expr(a, env, mask) && check_expr(b, env, mask),
        EExpr::Cast { cast, arg } => check_expr(arg, env, mask),
        EExpr::AddInterval { arg, months, days, micros } => check_expr(arg, env, mask),
        EExpr::Call { f, args } => check_exprs(args, env, mask),
        EExpr::If { cond, then_e, else_e } =>
            check_pred(cond, env, mask) && check_expr(then_e, env, mask) && check_expr(else_e, env, mask),
        EExpr::Subquery(_) => false,
    }
}

pub fn check_exprs<'a, 'b>(es: &Vec<EExpr>, env: &Env<'a, 'b>, mask: &Vec<bool>) -> (r: bool)
    ensures r ==> exprs_reads(view_exprs(es@), reads_of(env, mask@)),
    decreases es, 2nat,
{
    let ghost r = reads_of(env, mask@);
    let n = es.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == es@.len(),
            i <= n,
            r == reads_of(env, mask@),
            forall|j: int| 0 <= j < i ==> expr_reads(view_expr(#[trigger] es@[j]), r),
        decreases n - i,
    {
        if !check_expr(&es[i], env, mask) {
            return false;
        }
        i = i + 1;
    }
    proof {
        lemma_view_exprs_index(es@);
        let v = view_exprs(es@);
        assert forall|j: int| 0 <= j < v.len() implies expr_reads(#[trigger] v[j], r) by {
            assert(v[j] == view_expr(es@[j]));
        }
        lemma_exprs_reads_all(v, r);
    }
    true
}

pub fn check_pred<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, mask: &Vec<bool>) -> (r: bool)
    ensures r ==> pred_reads(view_pred(*p), reads_of(env, mask@)),
    decreases p, 1nat,
{
    match p {
        EPred::Cmp { op, a, b } => check_expr(a, env, mask) && check_expr(b, env, mask),
        EPred::And(a, b) => check_pred(a, env, mask) && check_pred(b, env, mask),
        EPred::Or(a, b) => check_pred(a, env, mask) && check_pred(b, env, mask),
        EPred::Not(a) => check_pred(a, env, mask),
        EPred::IsNull(e) => check_expr(e, env, mask),
        EPred::OfBool(e) => check_expr(e, env, mask),
        EPred::Exists(_) | EPred::AnyCmp { .. } => false,
    }
}

/// `e IN (q)` (any comparison) whose `e` references only the context and inputs of `mask` and whose subquery reads
/// no position of the block's inputs.
pub open spec fn any_shape<'a, 'b>(p: Pred, env: &Env<'a, 'b>, mask: Seq<bool>) -> bool {
    p matches Pred::AnyCmp { op, e, q } && expr_reads(e, reads_of(env, mask))
        && query_reads(*q, skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat))
}

/// An `any_shape` conjunct (`e IN (q)`), or its negation (`e NOT IN (q)`).
pub fn any_local<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, mask: &Vec<bool>) -> (r: bool)
    ensures
        r ==> (any_shape(view_pred(*p), env, mask@)
            || (view_pred(*p) matches Pred::Not(inner) && any_shape(*inner, env, mask@))),
{
    match p {
        EPred::AnyCmp { op, e, q } => {
            let c0 = env.ctx.len();
            let w = env.posmap.len();
            if c0 > usize::MAX - w {
                return false;
            }
            check_expr(e, env, mask) && query_avoids(q, c0, c0 + w)
        },
        EPred::Not(inner) => match &**inner {
            EPred::AnyCmp { op, e, q } => {
                proof { assert(view_pred(*p) == Pred::Not(Box::new(view_pred(**inner)))); }
                let c0 = env.ctx.len();
                let w = env.posmap.len();
                if c0 > usize::MAX - w {
                    return false;
                }
                check_expr(e, env, mask) && query_avoids(q, c0, c0 + w)
            },
            _ => false,
        },
        _ => false,
    }
}

/// The expression is a column of a base input of the block.
pub fn base_col<'a, 'b>(env: &Env<'a, 'b>, e: &EExpr, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    match e {
        EExpr::Col(i) => {
            let c0 = env.ctx.len();
            if *i < c0 || *i - c0 >= env.posmap.len() {
                return false;
            }
            let k = env.posmap[*i - c0].0;
            proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
            match &env.inputs[k] {
                Input::Base(_) => true,
                Input::Mat(_) => false,
            }
        },
        _ => false,
    }
}

/// The expression is a column of a materialized input of the block.
pub fn mat_col<'a, 'b>(env: &Env<'a, 'b>, e: &EExpr, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    match e {
        EExpr::Col(i) => {
            let c0 = env.ctx.len();
            if *i < c0 || *i - c0 >= env.posmap.len() {
                return false;
            }
            let k = env.posmap[*i - c0].0;
            proof { assert(posmap_ok(env.posmap@, env.inputs@)); }
            match &env.inputs[k] {
                Input::Base(_) => false,
                Input::Mat(_) => true,
            }
        },
        _ => false,
    }
}

/// An `any_local` conjunct is local to `mask` (its subquery has one outcome on every tuple's environment row).
pub proof fn lemma_any_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, mask: Seq<bool>)
    requires
        env_ok(env, db),
        mask.len() == env.inputs@.len(),
        any_shape(p, env, mask),
    ensures
        conj_local(db, env, p, mask),
{
    reveal(conj_local);
    let r = reads_of(env, mask);
    let rq = skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat);
    assert forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, mask) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) implies
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p) by {
        let x = env_row(db, env, t1);
        let y = env_row(db, env, t2);
        lemma_env_agree(db, env, mask, t1, t2);
        assert(env_agree(x, y, rq)) by {
            assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rq) implies #[trigger] x[i] == y[i] by {
                assert(col_read_ok(i as nat, r));
            }
        }
        assert(db_agree(db, db, r));
        assert(db_agree(db, db, rq));
        match p {
            Pred::AnyCmp { op, e, q } => {
                lemma_expr_local(db, db, x, y, e, r);
                lemma_query_local(db, db, x, y, *q, rq);
            },
            _ => {},
        }
    }
}

pub proof fn lemma_not_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, mask: Seq<bool>)
    requires
        p matches Pred::Not(inner) && conj_local(db, env, *inner, mask),
    ensures
        conj_local(db, env, p, mask),
{
    reveal(conj_local);
    let inner = p->Not_0;
    assert forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, mask) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) implies
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p) by {
        assert(eval_pred(db, env_row(db, env, t1), *inner) == eval_pred(db, env_row(db, env, t2), *inner));
    }
}

/// `a op b` where one side references only the context and inputs of `mask` and the other reads no position of
/// the block's inputs (an uncorrelated scalar subquery).
pub open spec fn cmp_sub_shape<'a, 'b>(p: Pred, env: &Env<'a, 'b>, mask: Seq<bool>) -> bool {
    let r = reads_of(env, mask);
    let rq = skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat);
    p matches Pred::Cmp { op, a, b } && ((expr_reads(a, r) && expr_reads(b, rq)) || (expr_reads(b, r) && expr_reads(a, rq)))
}

pub fn cmp_sub_local<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, mask: &Vec<bool>) -> (r: bool)
    ensures r ==> cmp_sub_shape(view_pred(*p), env, mask@),
{
    match p {
        EPred::Cmp { op, a, b } => {
            let c0 = env.ctx.len();
            let w = env.posmap.len();
            if c0 > usize::MAX - w {
                return false;
            }
            match b {
                EExpr::Subquery(q) => {
                    if check_expr(a, env, mask) && query_avoids(q, c0, c0 + w) {
                        proof { assert(view_expr(*b) == Expr::Subquery(Box::new(view_query(**q)))); }
                        return true;
                    }
                },
                _ => {},
            }
            match a {
                EExpr::Subquery(q) => {
                    if check_expr(b, env, mask) && query_avoids(q, c0, c0 + w) {
                        proof { assert(view_expr(*a) == Expr::Subquery(Box::new(view_query(**q)))); }
                        return true;
                    }
                },
                _ => {},
            }
            false
        },
        _ => false,
    }
}

/// A `cmp_sub_shape` conjunct is local to `mask` (the subquery side has one value on every tuple's environment row).
pub proof fn lemma_cmp_sub_local<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, mask: Seq<bool>)
    requires
        env_ok(env, db),
        mask.len() == env.inputs@.len(),
        cmp_sub_shape(p, env, mask),
    ensures
        conj_local(db, env, p, mask),
{
    reveal(conj_local);
    let r = reads_of(env, mask);
    let rq = skip_range(env.ctx@.len() as nat, (env.ctx@.len() + env.posmap@.len()) as nat);
    assert forall|t1: Seq<u32>, t2: Seq<u32>|
        #[trigger] agree_on(t1, t2, mask) && tuple_ok(db, env.inputs@, t1) && tuple_ok(db, env.inputs@, t2) implies
            eval_pred(db, env_row(db, env, t1), p) == eval_pred(db, env_row(db, env, t2), p) by {
        let x = env_row(db, env, t1);
        let y = env_row(db, env, t2);
        lemma_env_agree(db, env, mask, t1, t2);
        assert(env_agree(x, y, rq)) by {
            assert forall|i: int| 0 <= i < x.len() && col_read_ok(i as nat, rq) implies #[trigger] x[i] == y[i] by {
                assert(col_read_ok(i as nat, r));
            }
        }
        assert(db_agree(db, db, r));
        assert(db_agree(db, db, rq));
        match p {
            Pred::Cmp { op, a, b } => {
                if expr_reads(a, r) && expr_reads(b, rq) {
                    lemma_expr_local(db, db, x, y, a, r);
                    lemma_expr_local(db, db, x, y, b, rq);
                } else {
                    lemma_expr_local(db, db, x, y, b, r);
                    lemma_expr_local(db, db, x, y, a, rq);
                }
            },
            _ => {},
        }
    }
}

/// The inputs a conjunct reads: the inputs of its column references, or every input when it has a subquery (except,
/// when `any`, an IN or NOT IN conjunct whose subquery reads no input of the block, and, when `cmpc`, a comparison
/// with an uncorrelated subquery).
pub fn conj_mask<'a, 'b>(p: &EPred, env: &Env<'a, 'b>, any: bool, cmpc: bool, Ghost(db): Ghost<Database>) -> (m: Vec<bool>)
    requires env_ok(env, db),
    ensures m@.len() == env.inputs@.len(), conj_local(db, env, view_pred(*p), m@),
{
    let n = env.inputs.len();
    let mut m = bools(n, false);
    collect_pred(p, env, &mut m);
    if check_pred(p, env, &m) {
        proof { lemma_reads_local(db, env, view_pred(*p), m@); }
        m
    } else if any && any_local(p, env, &m) {
        proof {
            if any_shape(view_pred(*p), env, m@) {
                lemma_any_local(db, env, view_pred(*p), m@);
            } else {
                let inner = view_pred(*p)->Not_0;
                lemma_any_local(db, env, *inner, m@);
                lemma_not_local(db, env, view_pred(*p), m@);
            }
        }
        m
    } else if cmpc && cmp_sub_local(p, env, &m) {
        proof { lemma_cmp_sub_local(db, env, view_pred(*p), m@); }
        m
    } else {
        let all = bools(n, true);
        proof { lemma_full_local(db, env, view_pred(*p), all@); }
        all
    }
}

// ------------------------------------------------------------------------------------------- padded tuples

/// Ids of the tuple: a row for every input of `jset`, `NULL_ID` for the others.
pub open spec fn shaped<'a>(db: Database, inputs: Seq<Input<'a>>, jset: Seq<bool>, t: Seq<u32>) -> bool {
    &&& t.len() == inputs.len()
    &&& jset.len() == inputs.len()
    &&& forall|k: int| #![trigger t[k]] 0 <= k < inputs.len() ==>
            if jset[k] { t[k] < input_len(db, &inputs[k]) } else { t[k] == NULL_ID }
}

/// A padded tuple over `jset` on which every conjunct reading only inputs of `jset` is `True`.
#[verifier::opaque]
pub open spec fn good<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, t: Seq<u32>) -> bool {
    &&& shaped(db, env.inputs@, jset, t)
    &&& forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset) ==> #[trigger] conj_true(db, env, t, pv[j])
}

/// The masks of the conjuncts (one per conjunct, each local) and the context-only conjuncts hold.
pub open spec fn setup_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>) -> bool {
    &&& env_ok(env, db)
    &&& ms.len() == pv.len()
    &&& forall|j: int| 0 <= j < ms.len() ==> (#[trigger] ms[j]).len() == env.inputs@.len()
    &&& forall|j: int| 0 <= j < ms.len() ==> conj_local(db, env, pv[j], #[trigger] ms[j])
    &&& forall|j: int| 0 <= j < ms.len() && none_set(#[trigger] ms[j]) ==>
            conj_true(db, env, null_tuple(env.inputs@.len()), pv[j])
}

pub open spec fn mview(masks: Seq<Vec<bool>>) -> Seq<Seq<bool>> {
    Seq::new(masks.len(), |j: int| masks[j]@)
}

/// Id `id` is a candidate of input `k`: a row on which every conjunct reading only `k` is `True`.
pub open spec fn cand_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, id: u32) -> bool {
    good(db, env, pv, ms, unit_set(env.inputs@.len(), k), single_tuple(env.inputs@.len(), k, id))
}

pub open spec fn cands_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, c: Seq<u32>) -> bool {
    &&& c.len() <= input_len(db, &env.inputs@[k])
    &&& forall|i: int| 0 <= i < c.len() ==> cand_ok(db, env, pv, ms, k, #[trigger] c[i])
    &&& forall|i1: int, i2: int| 0 <= i1 < i2 < c.len() ==> #[trigger] c[i1] < #[trigger] c[i2]
    &&& forall|id: u32| #[trigger] cand_ok(db, env, pv, ms, k, id) ==> exists|i: int| 0 <= i < c.len() && c[i] == id
}

/// The kernel `kn` tests the candidates of input `k`: on every row of `k` it is `True` exactly on the candidates
/// (a deferred filter: the candidates are never listed, the kernel is evaluated on the rows a join finds).
pub open spec fn lazy_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, kn: Kern) -> bool {
    &&& kern_wf(kn, input_len(db, &env.inputs@[k]))
    &&& !has_like(kn)
    &&& forall|id: u32| (id as int) < input_len(db, &env.inputs@[k]) ==>
            (#[trigger] kv(kn, id as int) == Truth::True) == cand_ok(db, env, pv, ms, k, id)
}

pub open spec fn ids_lt<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, c: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < c.len() ==> (#[trigger] c[i] as int) < input_len(db, &env.inputs@[k])
}

/// The candidates of an input, or its deferred filter (`lz`), as the join loop keeps them.
pub open spec fn input_cands_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, c: Seq<u32>,
    full: bool, lz: Option<Kern>) -> bool {
    match lz {
        Some(kn) => lazy_ok(db, env, pv, ms, k, kn),
        None => cands_ok(db, env, pv, ms, k, cview(c, full, input_len(db, &env.inputs@[k]))),
    }
}

/// The filter list of input `k`: the conjuncts that read exactly input `k`.
pub open spec fn flist_ok(ms: Seq<Seq<bool>>, n: nat, k: int, fl: Seq<usize>) -> bool {
    &&& forall|q: int| 0 <= q < fl.len() ==> (#[trigger] fl[q]) < ms.len() && subset_of(ms[fl[q] as int], unit_set(n, k))
    &&& forall|j: int| 0 <= j < ms.len() && subset_of(#[trigger] ms[j], unit_set(n, k)) && ms[j][k] ==>
            exists|q: int| 0 <= q < fl.len() && fl[q] == j
}

pub proof fn lemma_shaped_ok<'a>(db: Database, inputs: Seq<Input<'a>>, jset: Seq<bool>, t: Seq<u32>)
    requires shaped(db, inputs, jset, t),
    ensures tuple_ok(db, inputs, t),
{
    assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] t[k] == NULL_ID || t[k] < input_len(db, &inputs[k])) by {
        if jset[k] {} else {}
    }
}

pub proof fn lemma_good_shaped<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, t: Seq<u32>)
    requires good(db, env, pv, ms, jset, t),
    ensures shaped(db, env.inputs@, jset, t), tuple_ok(db, env.inputs@, t),
{
    reveal(good);
    lemma_shaped_ok(db, env.inputs@, jset, t);
}

pub proof fn lemma_good_conj<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, t: Seq<u32>, j: int)
    requires good(db, env, pv, ms, jset, t), 0 <= j < pv.len(), subset_of(ms[j], jset),
    ensures conj_true(db, env, t, pv[j]),
{
    reveal(good);
}

pub proof fn lemma_cand_iff<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, id: u32, fl: Seq<usize>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= k < env.inputs@.len(),
        id < input_len(db, &env.inputs@[k]),
        flist_ok(ms, env.inputs@.len(), k, fl),
    ensures
        cand_ok(db, env, pv, ms, k, id)
            == (forall|q: int| 0 <= q < fl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len(), k, id), pv[fl[q] as int])),
{
    reveal(good);
    let n = env.inputs@.len();
    let u = unit_set(n, k);
    let st = single_tuple(n, k, id);
    let nt = null_tuple(n);
    assert(shaped(db, env.inputs@, u, st));
    lemma_shaped_ok(db, env.inputs@, u, st);
    assert(shaped(db, env.inputs@, Seq::new(n, |i: int| false), nt));
    lemma_shaped_ok(db, env.inputs@, Seq::new(n, |i: int| false), nt);
    if forall|q: int| 0 <= q < fl.len() ==> #[trigger] conj_true(db, env, st, pv[fl[q] as int]) {
        assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], u) implies #[trigger] conj_true(db, env, st, pv[j]) by {
            if ms[j][k] {
                let q = choose|q: int| 0 <= q < fl.len() && fl[q] == j;
                assert(conj_true(db, env, st, pv[fl[q] as int]));
            } else {
                assert(none_set(ms[j])) by {
                    assert forall|i: int| 0 <= i < ms[j].len() implies !#[trigger] ms[j][i] by {
                        if ms[j][i] { assert(u[i]); }
                    }
                }
                assert(conj_true(db, env, nt, pv[j]));
                assert(agree_on(st, nt, ms[j]));
                lemma_use_local(db, env, pv[j], ms[j], st, nt);
            }
        }
    }
}

pub fn all_true_at<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, list: &Vec<usize>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        tuple_ok(db, env.inputs@, tup@),
        forall|q: int| 0 <= q < list@.len() ==> (#[trigger] list@[q]) < conjs@.len(),
    ensures
        r matches Some(b) ==> (b == (forall|q: int| 0 <= q < list@.len() ==>
            #[trigger] conj_true(db, env, tup@, conj_views(conjs@)[list@[q] as int]))),
{
    let ghost pv = conj_views(conjs@);
    let n = list.len();
    let mut q: usize = 0;
    while q < n
        invariant
            subs_ok(db, env, conjs@, subs),
            n == list@.len(),
            q <= n,
            pv == conj_views(conjs@),
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            tuple_ok(db, env.inputs@, tup@),
            forall|q: int| 0 <= q < list@.len() ==> (#[trigger] list@[q]) < conjs@.len(),
            forall|q2: int| 0 <= q2 < q ==> #[trigger] conj_true(db, env, tup@, pv[list@[q2] as int]),
        decreases n - q,
    {
        let j = list[q];
        let p = conjs[j];
        proof { assert(pv[j as int] == view_pred(*p)); }
        match ev_conj(env, conjs, subs, j, tup, Ghost(db)) {
            None => { return None; },
            Some(t) => match t {
                Truth::True => {},
                _ => {
                    proof { assert(!conj_true(db, env, tup@, pv[list@[q as int] as int])); }
                    return Some(false);
                },
            },
        }
        q = q + 1;
    }
    Some(true)
}

/// Locality of a planned comparison with a constant: when it reads only input `k` (and the context), its operand is
/// a column of input `k` and every input has a row, its plan (stated on full tuples) also answers it on the single
/// tuple of row `id` of input `k` (a full tuple extending that single tuple has the same outcome and operand value).
pub proof fn lemma_cmpc_single<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, s: Seq<bool>, k: int, op: CmpOp, e: EExpr,
    c: SVal<'a>, flip: bool, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        s.len() == env.inputs@.len(),
        conj_local(db, env, p, s),
        subset_of(s, unit_set(env.inputs@.len(), k)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, e, c, flip),
        forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        (id as int) < input_len(db, &env.inputs@[k]),
        e matches EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i - env.ctx@.len()].0 == k,
    ensures
        cmp_const_ok(db, env_row(db, env, single_tuple(env.inputs@.len(), k, id)), p, op, e, c, flip),
{
    let inputs = env.inputs@;
    let n = inputs.len();
    let st = single_tuple(n, k, id);
    let ft = Seq::new(n, |x: int| if x == k { id } else { 0u32 });
    assert forall|x: int| 0 <= x < n implies #[trigger] ft[x] < input_len(db, &inputs[x]) by {
        assert(input_len(db, &inputs[x]) > 0);
    }
    assert(full_tuple(db, inputs, ft));
    assert(tuple_ok(db, inputs, ft)) by {
        assert forall|x: int| 0 <= x < n implies (#[trigger] ft[x] == NULL_ID || ft[x] < input_len(db, &inputs[x])) by {
            assert(ft[x] < input_len(db, &inputs[x]));
        }
    }
    assert(shaped(db, inputs, unit_set(n, k), st));
    lemma_shaped_ok(db, inputs, unit_set(n, k), st);
    assert(agree_on(st, ft, s)) by {
        assert forall|x: int| 0 <= x < s.len() && #[trigger] s[x] implies st[x] == ft[x] by {
            assert(unit_set(n, k)[x]);
        }
    }
    lemma_use_local(db, env, p, s, st, ft);
    assert(cmp_const_ok(db, env_row(db, env, ft), p, op, e, c, flip));
    match e {
        EExpr::Col(i) => {
            lemma_env_same_col(db, env, st, ft, i as int);
            assert(eval_expr(db, env_row(db, env, st), view_expr(e)) == eval_expr(db, env_row(db, env, ft), view_expr(e)));
        },
        _ => {},
    }
    reveal(cmp_const_ok);
}

/// Conjunct `j` on the single tuple `tup` of row `id` of input `k`, when it reads only input `k`: a comparison
/// planned against a constant whose operand is a column of `k` is answered from the operand's value (when every
/// input has a row, `rows`); any other conjunct by `ev_conj`.
pub fn ev_single<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, tup: &Vec<u32>, k: usize,
    id: u32, rows: bool, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        j < conjs@.len(),
        k < env.inputs@.len(),
        (id as int) < input_len(db, &env.inputs@[k as int]),
        tup@ == single_tuple(env.inputs@.len(), k as int, id),
        rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        subset_of(ms[j as int], unit_set(env.inputs@.len(), k as int)),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), view_pred(*conjs@[j as int])) == Ok::<Truth, SqlError>(t),
{
    let ghost n = env.inputs@.len();
    proof {
        assert(shaped(db, env.inputs@, unit_set(n, k as int), tup@));
        lemma_shaped_ok(db, env.inputs@, unit_set(n, k as int), tup@);
    }
    if rows {
        match &subs.entries[j] {
            SubEntry::CmpConst { op, e, c, flip } => {
                let e: &'a EExpr = *e;
                match e {
                    EExpr::Col(i) => {
                        let c0 = env.ctx.len();
                        if *i >= c0 && *i - c0 < env.posmap.len() && env.posmap[*i - c0].0 == k {
                            proof {
                                let p = view_pred(*conjs@[j as int]);
                                assert(conj_views(conjs@)[j as int] == p);
                                assert(conj_local(db, env, p, ms[j as int]));
                                lemma_cmpc_plan(db, env, conjs@, subs, j as int, *op, e, *c, *flip);
                                lemma_cmpc_single(db, env, p, ms[j as int], k as int, *op, *e, *c, *flip, id);
                                reveal(cmp_const_ok);
                            }
                            let v = ev_expr(e, env, tup, Ghost(db))?;
                            let r = if *flip { cmp_truth_sval(*op, *c, v) } else { cmp_truth_sval(*op, v, *c) };
                            return match r {
                                Ok(t) => Some(t),
                                Err(_) => None,
                            };
                        }
                    },
                    _ => {},
                }
            },
            _ => {},
        }
        match &subs.entries[j] {
            SubEntry::Plain => {},
            _ => {
                // A planned conjunct: answered on the full tuple of row `id` of `k` and row 0 of every other input
                // (one outcome on every tuple agreeing on `k`).
                let ft = ext_tuple(env.inputs.len(), k, id);
                proof {
                    let p = view_pred(*conjs@[j as int]);
                    assert(conj_views(conjs@)[j as int] == p);
                    assert(conj_local(db, env, p, ms[j as int]));
                    lemma_ext_full(db, env, k as int, id, ft@);
                    assert(agree_on(tup@, ft@, ms[j as int])) by {
                        assert forall|x: int| 0 <= x < ms[j as int].len() && #[trigger] ms[j as int][x] implies tup@[x] == ft@[x] by {
                            assert(unit_set(n, k as int)[x]);
                        }
                    }
                    lemma_use_local(db, env, p, ms[j as int], tup@, ft@);
                }
                return ev_conj(env, conjs, subs, j, &ft, Ghost(db));
            },
        }
    }
    ev_conj(env, conjs, subs, j, tup, Ghost(db))
}

pub fn ext_tuple(n: usize, k: usize, id: u32) -> (r: Vec<u32>)
    ensures r@ == Seq::new(n as nat, |x: int| if x == k { id } else { 0u32 }),
{
    let mut r: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|x: int| 0 <= x < i ==> #[trigger] r@[x] == (if x == k { id } else { 0u32 }),
        decreases n - i,
    {
        r.push(if i == k { id } else { 0u32 });
        i = i + 1;
    }
    assert(r@ =~= Seq::new(n as nat, |x: int| if x == k { id } else { 0u32 }));
    r
}

pub proof fn lemma_ext_full<'a, 'b>(db: Database, env: &Env<'a, 'b>, k: int, id: u32, ft: Seq<u32>)
    requires
        0 <= k < env.inputs@.len(),
        (id as int) < input_len(db, &env.inputs@[k]),
        forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        ft == Seq::new(env.inputs@.len() as nat, |x: int| if x == k { id } else { 0u32 }),
    ensures
        full_tuple(db, env.inputs@, ft),
        tuple_ok(db, env.inputs@, ft),
{
    let inputs = env.inputs@;
    assert forall|x: int| 0 <= x < inputs.len() implies #[trigger] ft[x] < input_len(db, &inputs[x]) by {
        assert(input_len(db, &inputs[x]) > 0);
    }
    assert forall|x: int| 0 <= x < inputs.len() implies (#[trigger] ft[x] == NULL_ID || ft[x] < input_len(db, &inputs[x])) by {
        assert(ft[x] < input_len(db, &inputs[x]));
    }
}

/// `all_true_at` on the single tuple of row `id` of input `k`, for conjuncts reading only input `k` (`ev_single`).
pub fn all_true_single<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, list: &Vec<usize>, tup: &Vec<u32>,
    k: usize, id: u32, rows: bool, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<bool>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        k < env.inputs@.len(),
        (id as int) < input_len(db, &env.inputs@[k as int]),
        tup@ == single_tuple(env.inputs@.len(), k as int, id),
        rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        forall|q: int| 0 <= q < list@.len() ==> (#[trigger] list@[q]) < conjs@.len()
            && subset_of(ms[list@[q] as int], unit_set(env.inputs@.len(), k as int)),
    ensures
        r matches Some(b) ==> (b == (forall|q: int| 0 <= q < list@.len() ==>
            #[trigger] conj_true(db, env, tup@, conj_views(conjs@)[list@[q] as int]))),
{
    let ghost pv = conj_views(conjs@);
    let n = list.len();
    let mut q: usize = 0;
    while q < n
        invariant
            n == list@.len(),
            q <= n,
            pv == conj_views(conjs@),
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            setup_ok(db, env, pv, ms),
            k < env.inputs@.len(),
            (id as int) < input_len(db, &env.inputs@[k as int]),
            tup@ == single_tuple(env.inputs@.len(), k as int, id),
            rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
            forall|q: int| 0 <= q < list@.len() ==> (#[trigger] list@[q]) < conjs@.len()
                && subset_of(ms[list@[q] as int], unit_set(env.inputs@.len(), k as int)),
            forall|q2: int| 0 <= q2 < q ==> #[trigger] conj_true(db, env, tup@, pv[list@[q2] as int]),
        decreases n - q,
    {
        let j = list[q];
        let p = conjs[j];
        proof {
            assert(pv[j as int] == view_pred(*p));
            assert(list@[q as int] < conjs@.len() && subset_of(ms[list@[q as int] as int], unit_set(env.inputs@.len(), k as int)));
        }
        match ev_single(env, conjs, subs, j, tup, k, id, rows, Ghost(db), Ghost(ms)) {
            None => { return None; },
            Some(t) => match t {
                Truth::True => {},
                _ => {
                    proof { assert(!conj_true(db, env, tup@, pv[list@[q as int] as int])); }
                    return Some(false);
                },
            },
        }
        q = q + 1;
    }
    Some(true)
}

pub fn mask_within(mask: &Vec<bool>, allowed: &Vec<bool>) -> (r: bool)
    requires mask@.len() == allowed@.len(),
    ensures r == subset_of(mask@, allowed@),
{
    let n = mask.len();
    let mut i: usize = 0;
    while i < n
        invariant n == mask@.len(), n == allowed@.len(), i <= n,
            forall|k: int| 0 <= k < i && #[trigger] mask@[k] ==> allowed@[k],
        decreases n - i,
    {
        if mask[i] && !allowed[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn unit_vec(n: usize, k: usize) -> (r: Vec<bool>)
    ensures r@ == unit_set(n as nat, k as int),
{
    let mut r: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == (j == k),
        decreases n - i,
    {
        r.push(i == k);
        i = i + 1;
    }
    assert(r@ =~= unit_set(n as nat, k as int));
    r
}

pub fn filter_input<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, masks: &Vec<Vec<bool>>, k: usize, len: usize,
    Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Vec<u32>>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        k < env.inputs@.len(),
        len == input_len(db, &env.inputs@[k as int]),
    ensures
        r matches Some(c) ==> cands_ok(db, env, conj_views(conjs@), ms, k as int, c@),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nc = conjs.len();
    let unit = unit_vec(n, k);
    let mut fl: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            subs_ok(db, env, conjs@, subs),
            nc == conjs@.len(),
            nc == ms.len(),
            n == env.inputs@.len(),
            k < n,
            ms == mview(masks@),
            unit@ == unit_set(n as nat, k as int),
            j <= nc,
            setup_ok(db, env, pv, ms),
            pv == conj_views(conjs@),
            forall|q: int| 0 <= q < fl@.len() ==> (#[trigger] fl@[q]) < j && subset_of(ms[fl@[q] as int], unit_set(n as nat, k as int)),
            forall|j2: int| 0 <= j2 < j && subset_of(#[trigger] ms[j2], unit_set(n as nat, k as int)) && ms[j2][k as int] ==>
                exists|q: int| 0 <= q < fl@.len() && fl@[q] == j2,
        decreases nc - j,
    {
        proof { assert(ms[j as int] == masks@[j as int]@); assert(ms[j as int].len() == n); }
        if mask_within(&masks[j], &unit) && masks[j][k] {
            let ghost fl0 = fl@;
            fl.push(j);
            proof {
                assert forall|j2: int| 0 <= j2 < j + 1 && subset_of(#[trigger] ms[j2], unit_set(n as nat, k as int)) && ms[j2][k as int] implies
                    exists|q: int| 0 <= q < fl@.len() && fl@[q] == j2 by {
                    if j2 < j {
                        let q = choose|q: int| 0 <= q < fl0.len() && fl0[q] == j2;
                        assert(fl@[q] == j2);
                    } else {
                        assert(fl@[fl0.len() as int] == j2);
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert(flist_ok(ms, n as nat, k as int, fl@));
        lemma_input_len_bound(db, env, k as int);
    }
    // one comparison of a column with a constant on the only input: a typed pass (materialized_input_filter)
    if n == 1 && fl.len() == 1 {
        match crate::agent::filters::materialized_input_filter::mat_cmp_rows(env, conjs, subs, fl[0], k, len, Ghost(db)) {
            Some(out) => {
                proof {
                    assert(pv[fl@[0] as int] == view_pred(*conjs@[fl@[0] as int]));
                    assert forall|i: int| 0 <= i < out@.len() implies cand_ok(db, env, pv, ms, k as int, #[trigger] out@[i]) by {
                        lemma_cand_iff(db, env, pv, ms, k as int, out@[i], fl@);
                        assert(out@.contains(out@[i]));
                    }
                    assert forall|id2: u32| #[trigger] cand_ok(db, env, pv, ms, k as int, id2) implies
                        exists|i: int| 0 <= i < out@.len() && out@[i] == id2 by {
                        lemma_good_shaped(db, env, pv, ms, unit_set(n as nat, k as int), single_tuple(n as nat, k as int, id2));
                        assert(single_tuple(n as nat, k as int, id2)[k as int] == id2);
                        lemma_cand_iff(db, env, pv, ms, k as int, id2, fl@);
                        assert(conj_true(db, env, single_tuple(n as nat, k as int, id2), pv[fl@[0] as int]));
                        assert(out@.contains(id2));
                    }
                }
                return Some(out);
            },
            None => {},
        }
    }
    let rows = inputs_nonempty(env, Ghost(db));
    let mut scratch = null_ids(n);
    let mut out: Vec<u32> = Vec::new();
    let mut id: usize = 0;
    while id < len
        invariant
            rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
            subs_ok(db, env, conjs@, subs),
            n == env.inputs@.len(),
            k < n,
            len == input_len(db, &env.inputs@[k as int]),
            len < NULL_ID,
            id <= len,
            setup_ok(db, env, pv, ms),
            pv == conj_views(conjs@),
            flist_ok(ms, n as nat, k as int, fl@),
            forall|q: int| 0 <= q < fl@.len() ==> (#[trigger] fl@[q]) < conjs@.len(),
            scratch@.len() == n,
            forall|i: int| 0 <= i < n && i != k ==> #[trigger] scratch@[i] == NULL_ID,
            out@.len() <= id,
            forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i]) < id,
            forall|i: int| 0 <= i < out@.len() ==> cand_ok(db, env, pv, ms, k as int, #[trigger] out@[i]),
            forall|i1: int, i2: int| 0 <= i1 < i2 < out@.len() ==> #[trigger] out@[i1] < #[trigger] out@[i2],
            forall|id2: u32| id2 < id && #[trigger] cand_ok(db, env, pv, ms, k as int, id2) ==>
                exists|i: int| 0 <= i < out@.len() && out@[i] == id2,
        decreases len - id,
    {
        scratch.set(k, id as u32);
        let ghost st = single_tuple(n as nat, k as int, id as u32);
        proof {
            assert(scratch@ =~= st);
            assert(shaped(db, env.inputs@, unit_set(n as nat, k as int), st));
            lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, k as int), st);
        }
        match all_true_single(env, conjs, subs, &fl, &scratch, k, id as u32, rows, Ghost(db), Ghost(ms)) {
            None => { return None; },
            Some(b) => {
                proof { lemma_cand_iff(db, env, pv, ms, k as int, id as u32, fl@); }
                let ghost out0 = out@;
                if b {
                    out.push(id as u32);
                }
                proof {
                    assert forall|id2: u32| id2 < id + 1 && #[trigger] cand_ok(db, env, pv, ms, k as int, id2) implies
                        exists|i: int| 0 <= i < out@.len() && out@[i] == id2 by {
                        if id2 < id {
                            let i = choose|i: int| 0 <= i < out0.len() && out0[i] == id2;
                            assert(out@[i] == id2);
                        } else {
                            assert(id2 == id as u32);
                            assert(b);
                            assert(out@[out0.len() as int] == id2);
                        }
                    }
                }
            },
        }
        id = id + 1;
    }
    proof {
        assert forall|id2: u32| #[trigger] cand_ok(db, env, pv, ms, k as int, id2) implies
            exists|i: int| 0 <= i < out@.len() && out@[i] == id2 by {
            lemma_good_shaped(db, env, pv, ms, unit_set(n as nat, k as int), single_tuple(n as nat, k as int, id2));
            assert(single_tuple(n as nat, k as int, id2)[k as int] == id2);
        }
    }
    Some(out)
}

pub fn filter_list<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, masks: &Vec<Vec<bool>>, k: usize, len: usize,
    Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (fl: Vec<usize>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        k < env.inputs@.len(),
        len == input_len(db, &env.inputs@[k as int]),
    ensures
        flist_ok(ms, env.inputs@.len() as nat, k as int, fl@),
        forall|q: int| 0 <= q < fl@.len() ==> (#[trigger] fl@[q]) < conjs@.len(),
        len < NULL_ID,
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nc = conjs.len();
    let unit = unit_vec(n, k);
    let mut fl: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            subs_ok(db, env, conjs@, subs),
            nc == conjs@.len(),
            nc == ms.len(),
            n == env.inputs@.len(),
            k < n,
            ms == mview(masks@),
            unit@ == unit_set(n as nat, k as int),
            j <= nc,
            setup_ok(db, env, pv, ms),
            pv == conj_views(conjs@),
            forall|q: int| 0 <= q < fl@.len() ==> (#[trigger] fl@[q]) < j && subset_of(ms[fl@[q] as int], unit_set(n as nat, k as int)),
            forall|j2: int| 0 <= j2 < j && subset_of(#[trigger] ms[j2], unit_set(n as nat, k as int)) && ms[j2][k as int] ==>
                exists|q: int| 0 <= q < fl@.len() && fl@[q] == j2,
        decreases nc - j,
    {
        proof { assert(ms[j as int] == masks@[j as int]@); assert(ms[j as int].len() == n); }
        if mask_within(&masks[j], &unit) && masks[j][k] {
            let ghost fl0 = fl@;
            fl.push(j);
            proof {
                assert forall|j2: int| 0 <= j2 < j + 1 && subset_of(#[trigger] ms[j2], unit_set(n as nat, k as int)) && ms[j2][k as int] implies
                    exists|q: int| 0 <= q < fl@.len() && fl@[q] == j2 by {
                    if j2 < j {
                        let q = choose|q: int| 0 <= q < fl0.len() && fl0[q] == j2;
                        assert(fl@[q] == j2);
                    } else {
                        assert(fl@[fl0.len() as int] == j2);
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert(flist_ok(ms, n as nat, k as int, fl@));
        lemma_input_len_bound(db, env, k as int);
    }
    fl
}

pub open spec fn kern_cands<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, k: int, len: int, kl: Seq<usize>, ids: Seq<u32>) -> bool {
    &&& forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i] as int) < len
    &&& forall|i1: int, i2: int| 0 <= i1 < i2 < ids.len() ==> #[trigger] ids[i1] < #[trigger] ids[i2]
    &&& forall|id: u32| (id as int) < len ==> (#[trigger] ids.contains(id) <==>
            forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[kl[x] as int]))
}

pub open spec fn in_prefix(l: Seq<usize>, n: int, v: usize) -> bool {
    exists|y: int| 0 <= y < n && y < l.len() && l[y] == v
}

pub open spec fn kept_by<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, k: int, kl: Seq<usize>, rl: Seq<usize>, id: u32) -> bool {
    &&& forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[kl[x] as int])
    &&& forall|x: int| 0 <= x < rl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[rl[x] as int])
}

/// The first row id not yet covered after `i` scan steps.
pub open spec fn scan_pos(cands: Option<Vec<u32>>, i: int, len: int) -> int {
    match cands {
        Some(c) => if i < c@.len() { c@[i] as int } else { len },
        None => i,
    }
}

pub proof fn lemma_scan_pos<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, k: int, len: int, kl: Seq<usize>,
    cands: Option<Vec<u32>>, i: int, id: u32)
    requires
        len < NULL_ID,
        match cands {
            Some(c) => kern_cands(db, env, pv, k, len, kl, c@) && 0 <= i < c@.len() && id == c@[i],
            None => kl.len() == 0 && 0 <= i < len && id == i as u32,
        },
    ensures
        (id as int) == scan_pos(cands, i, len),
        (id as int) < len,
        forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[kl[x] as int]),
{
    match cands {
        Some(c) => {
            assert(c@.contains(c@[i]));
        },
        None => {},
    }
}

pub proof fn lemma_scan_step<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, k: int, len: int, kl: Seq<usize>, rl: Seq<usize>,
    cands: Option<Vec<u32>>, i: int, id: u32, b: bool, out0: Seq<u32>, out: Seq<u32>)
    requires
        match cands {
            Some(c) => kern_cands(db, env, pv, k, len, kl, c@) && 0 <= i < c@.len() && id == c@[i],
            None => kl.len() == 0 && 0 <= i < len && id == i as u32,
        },
        (id as int) == scan_pos(cands, i, len),
        (id as int) < len,
        forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[kl[x] as int]),
        b == (forall|x: int| 0 <= x < rl.len() ==> #[trigger] conj_true(db, env, single_tuple(env.inputs@.len() as nat, k, id), pv[rl[x] as int])),
        out == (if b { out0.push(id) } else { out0 }),
        forall|x: int| 0 <= x < out0.len() ==> (#[trigger] out0[x] as int) < len,
        forall|x1: int, x2: int| 0 <= x1 < x2 < out0.len() ==> #[trigger] out0[x1] < #[trigger] out0[x2],
        forall|x: int| 0 <= x < out0.len() ==> kept_by(db, env, pv, k, kl, rl, #[trigger] out0[x]),
        forall|id2: u32| (id2 as int) < len && #[trigger] kept_by(db, env, pv, k, kl, rl, id2) && (id2 as int) < scan_pos(cands, i, len) ==>
            out0.contains(id2),
        out0.len() > 0 ==> (out0.last() as int) < scan_pos(cands, i, len),
    ensures
        forall|x: int| 0 <= x < out.len() ==> (#[trigger] out[x] as int) < len,
        forall|x1: int, x2: int| 0 <= x1 < x2 < out.len() ==> #[trigger] out[x1] < #[trigger] out[x2],
        forall|x: int| 0 <= x < out.len() ==> kept_by(db, env, pv, k, kl, rl, #[trigger] out[x]),
        forall|id2: u32| (id2 as int) < len && #[trigger] kept_by(db, env, pv, k, kl, rl, id2) && (id2 as int) < scan_pos(cands, i + 1, len) ==>
            out.contains(id2),
        out.len() > 0 ==> (out.last() as int) < scan_pos(cands, i + 1, len),
{
    let n = env.inputs@.len() as nat;
    // The next scan position is past `id`.
    match cands {
        Some(c) => {
            if i + 1 < c@.len() {
                assert(c@[i] < c@[i + 1]);
            }
        },
        None => {},
    }
    assert(scan_pos(cands, i + 1, len) > id as int);
    if b {
        assert(kept_by(db, env, pv, k, kl, rl, id));
    }
    assert forall|x: int| 0 <= x < out.len() implies kept_by(db, env, pv, k, kl, rl, #[trigger] out[x]) by {
        if x < out0.len() { assert(out[x] == out0[x]); }
    }
    assert forall|x1: int, x2: int| 0 <= x1 < x2 < out.len() implies #[trigger] out[x1] < #[trigger] out[x2] by {
        if x2 < out0.len() {
        } else {
            assert(out[x1] == out0[x1]);
            assert(out0[x1] <= out0.last());
            if x1 < out0.len() - 1 { assert(out0[x1] < out0[out0.len() - 1]); }
        }
    }
    assert forall|id2: u32| (id2 as int) < len && #[trigger] kept_by(db, env, pv, k, kl, rl, id2) && (id2 as int) < scan_pos(cands, i + 1, len) implies
        out.contains(id2) by {
        if (id2 as int) < scan_pos(cands, i, len) {
            assert(out0.contains(id2));
            let x = choose|x: int| 0 <= x < out0.len() && out0[x] == id2;
            assert(out[x] == id2);
        } else {
            // scan_pos(i) <= id2 < scan_pos(i + 1): id2 is the row of this step.
            match cands {
                Some(c) => {
                    assert(c@.contains(id2));
                    let j = choose|j: int| 0 <= j < c@.len() && c@[j] == id2;
                    if j < i { assert(c@[j] < c@[i]); }
                    if j > i { assert(c@[i + 1] <= c@[j]) by { if j > i + 1 { assert(c@[i + 1] < c@[j]); } } }
                    assert(j == i);
                },
                None => {},
            }
            assert(id2 == id);
            assert(b);
            assert(out[out0.len() as int] == id2);
        }
    }
}

pub proof fn lemma_increasing_len(v: Seq<u32>, len: int)
    requires
        len >= 0,
        forall|x: int| 0 <= x < v.len() ==> (#[trigger] v[x] as int) < len,
        forall|x1: int, x2: int| 0 <= x1 < x2 < v.len() ==> #[trigger] v[x1] < #[trigger] v[x2],
    ensures v.len() <= len,
    decreases v.len(),
{
    if v.len() > 0 {
        let w = v.drop_last();
        assert forall|x: int| 0 <= x < w.len() implies (#[trigger] w[x] as int) < v.last() as int by {
            assert(w[x] == v[x]);
            assert(v[x] < v[v.len() - 1]);
        }
        assert forall|x1: int, x2: int| 0 <= x1 < x2 < w.len() implies #[trigger] w[x1] < #[trigger] w[x2] by {
            assert(w[x1] == v[x1] && w[x2] == v[x2]);
        }
        assert(v.last() == v[v.len() - 1]);
        assert((v[v.len() - 1] as int) < len);
        lemma_increasing_len(w, v.last() as int);
    }
}

pub proof fn lemma_kern_final<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, len: int,
    fl: Seq<usize>, kl: Seq<usize>, rl: Seq<usize>, cands: Option<Vec<u32>>, m: int, out: Seq<u32>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= k < env.inputs@.len(),
        len == input_len(db, &env.inputs@[k]),
        flist_ok(ms, env.inputs@.len() as nat, k, fl),
        forall|x: int| 0 <= x < kl.len() ==> #[trigger] in_prefix(fl, fl.len() as int, kl[x]),
        forall|x: int| 0 <= x < rl.len() ==> #[trigger] in_prefix(fl, fl.len() as int, rl[x]),
        forall|y: int| 0 <= y < fl.len() ==> #[trigger] in_prefix(kl, kl.len() as int, fl[y]) || in_prefix(rl, rl.len() as int, fl[y]),
        match cands {
            Some(c) => m == c@.len(),
            None => m == len,
        },
        forall|x: int| 0 <= x < out.len() ==> (#[trigger] out[x] as int) < len,
        forall|x1: int, x2: int| 0 <= x1 < x2 < out.len() ==> #[trigger] out[x1] < #[trigger] out[x2],
        forall|x: int| 0 <= x < out.len() ==> kept_by(db, env, pv, k, kl, rl, #[trigger] out[x]),
        forall|id2: u32| (id2 as int) < len && #[trigger] kept_by(db, env, pv, k, kl, rl, id2) && (id2 as int) < scan_pos(cands, m, len) ==>
            out.contains(id2),
    ensures
        cands_ok(db, env, pv, ms, k, out),
{
    let n = env.inputs@.len() as nat;
    assert(scan_pos(cands, m, len) == len);
    assert forall|id: u32| (id as int) < len implies (#[trigger] kept_by(db, env, pv, k, kl, rl, id) == #[trigger] cand_ok(db, env, pv, ms, k, id)) by {
        if kept_by(db, env, pv, k, kl, rl, id) {
            assert forall|q: int| 0 <= q < fl.len() implies #[trigger] conj_true(db, env, single_tuple(n, k, id), pv[fl[q] as int]) by {
                assert(in_prefix(kl, kl.len() as int, fl[q]) || in_prefix(rl, rl.len() as int, fl[q]));
                if in_prefix(kl, kl.len() as int, fl[q]) {
                    let x = choose|x: int| 0 <= x < kl.len() as int && x < kl.len() && kl[x] == fl[q];
                    assert(conj_true(db, env, single_tuple(n, k, id), pv[kl[x] as int]));
                } else {
                    let x = choose|x: int| 0 <= x < rl.len() as int && x < rl.len() && rl[x] == fl[q];
                    assert(conj_true(db, env, single_tuple(n, k, id), pv[rl[x] as int]));
                }
            }
        }
        if forall|q: int| 0 <= q < fl.len() ==> #[trigger] conj_true(db, env, single_tuple(n, k, id), pv[fl[q] as int]) {
            assert forall|x: int| 0 <= x < kl.len() implies #[trigger] conj_true(db, env, single_tuple(n, k, id), pv[kl[x] as int]) by {
                assert(in_prefix(fl, fl.len() as int, kl[x]));
                let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && fl[y] == kl[x];
                assert(conj_true(db, env, single_tuple(n, k, id), pv[fl[y] as int]));
            }
            assert forall|x: int| 0 <= x < rl.len() implies #[trigger] conj_true(db, env, single_tuple(n, k, id), pv[rl[x] as int]) by {
                assert(in_prefix(fl, fl.len() as int, rl[x]));
                let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && fl[y] == rl[x];
                assert(conj_true(db, env, single_tuple(n, k, id), pv[fl[y] as int]));
            }
        }
        lemma_cand_iff(db, env, pv, ms, k, id, fl);
    }
    lemma_increasing_len(out, len);
    assert forall|i: int| 0 <= i < out.len() implies cand_ok(db, env, pv, ms, k, #[trigger] out[i]) by {
        assert(kept_by(db, env, pv, k, kl, rl, out[i]));
    }
    assert forall|id: u32| #[trigger] cand_ok(db, env, pv, ms, k, id) implies exists|i: int| 0 <= i < out.len() && out[i] == id by {
        lemma_good_shaped(db, env, pv, ms, unit_set(n, k), single_tuple(n, k, id));
        assert(single_tuple(n, k, id)[k] == id);
        assert(unit_set(n, k)[k]);
        assert((id as int) < len);
        assert(kept_by(db, env, pv, k, kl, rl, id));
        assert(out.contains(id));
    }
}

pub open spec fn split_ok(fl: Seq<usize>, kl: Seq<usize>, rl: Seq<usize>, nc: int) -> bool {
    &&& forall|x: int| 0 <= x < kl.len() ==> #[trigger] in_prefix(fl, fl.len() as int, kl[x])
    &&& forall|x: int| 0 <= x < rl.len() ==> #[trigger] in_prefix(fl, fl.len() as int, rl[x])
    &&& forall|y: int| 0 <= y < fl.len() ==> #[trigger] in_prefix(kl, kl.len() as int, fl[y]) || in_prefix(rl, rl.len() as int, fl[y])
    &&& forall|x: int| 0 <= x < rl.len() ==> (#[trigger] rl[x]) < nc
    &&& forall|x: int| 0 <= x < kl.len() ==> (#[trigger] kl[x]) < nc
}

/// The kernel phase's outcome: the split, and the candidates list exactly the rows passing the kernel conjuncts `kl`
/// (`None`: no kernel conjunct, every row).
pub open spec fn phase_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, k: int, len: int, fl: Seq<usize>, kl: Seq<usize>,
    rl: Seq<usize>, cands: Option<Vec<u32>>, nc: int) -> bool {
    &&& split_ok(fl, kl, rl, nc)
    &&& match cands {
        Some(c) => kern_cands(db, env, pv, k, len, kl, c@),
        None => kl.len() == 0,
    }
}

pub open spec fn marked_in(l: Seq<usize>, hm: Seq<bool>, n: int, v: usize) -> bool {
    exists|y: int| 0 <= y < n && y < l.len() && hm[y] && #[trigger] l[y] == v
}

pub fn split_handled(fl: &Vec<usize>, hm: &Vec<bool>) -> (r: (Vec<usize>, Vec<usize>))
    requires hm@.len() == fl@.len(),
    ensures
        forall|x: int| 0 <= x < r.0@.len() ==> #[trigger] marked_in(fl@, hm@, fl@.len() as int, r.0@[x]),
        forall|x: int| 0 <= x < r.1@.len() ==> #[trigger] in_prefix(fl@, fl@.len() as int, r.1@[x]),
        forall|y: int| 0 <= y < fl@.len() && hm@[y] ==> #[trigger] in_prefix(r.0@, r.0@.len() as int, fl@[y]),
        forall|y: int| 0 <= y < fl@.len() && !hm@[y] ==> #[trigger] in_prefix(r.1@, r.1@.len() as int, fl@[y]),
{
    let mut kl: Vec<usize> = Vec::new();
    let mut rl: Vec<usize> = Vec::new();
    let nf = fl.len();
    let mut q: usize = 0;
    while q < nf
        invariant
            nf == fl@.len(),
            hm@.len() == nf,
            q <= nf,
            forall|x: int| 0 <= x < kl@.len() ==> #[trigger] marked_in(fl@, hm@, q as int, kl@[x]),
            forall|x: int| 0 <= x < rl@.len() ==> #[trigger] in_prefix(fl@, q as int, rl@[x]),
            forall|y: int| 0 <= y < q && hm@[y] ==> #[trigger] in_prefix(kl@, kl@.len() as int, fl@[y]),
            forall|y: int| 0 <= y < q && !hm@[y] ==> #[trigger] in_prefix(rl@, rl@.len() as int, fl@[y]),
        decreases nf - q,
    {
        let ghost kl0 = kl@;
        let ghost rl0 = rl@;
        let j = fl[q];
        if hm[q] {
            kl.push(j);
        } else {
            rl.push(j);
        }
        proof {
            assert forall|x: int| 0 <= x < kl@.len() implies #[trigger] marked_in(fl@, hm@, q as int + 1, kl@[x]) by {
                if x < kl0.len() {
                    assert(kl@[x] == kl0[x]);
                    assert(marked_in(fl@, hm@, q as int, kl0[x]));
                    let y = choose|y: int| 0 <= y < q as int && y < fl@.len() && hm@[y] && #[trigger] fl@[y] == kl0[x];
                } else {
                    assert(kl@[x] == fl@[q as int]);
                }
            }
            assert forall|x: int| 0 <= x < rl@.len() implies #[trigger] in_prefix(fl@, q as int + 1, rl@[x]) by {
                if x < rl0.len() {
                    assert(rl@[x] == rl0[x]);
                    assert(in_prefix(fl@, q as int, rl0[x]));
                    let y = choose|y: int| 0 <= y < q as int && y < fl@.len() && fl@[y] == rl0[x];
                } else {
                    assert(rl@[x] == fl@[q as int]);
                }
            }
            assert forall|y: int| 0 <= y < q + 1 && hm@[y] implies #[trigger] in_prefix(kl@, kl@.len() as int, fl@[y]) by {
                if y < q {
                    assert(in_prefix(kl0, kl0.len() as int, fl@[y]));
                    let x = choose|x: int| 0 <= x < kl0.len() as int && x < kl0.len() && kl0[x] == fl@[y];
                    assert(kl@[x] == fl@[y]);
                } else {
                    assert(kl@[kl0.len() as int] == fl@[y]);
                }
            }
            assert forall|y: int| 0 <= y < q + 1 && !hm@[y] implies #[trigger] in_prefix(rl@, rl@.len() as int, fl@[y]) by {
                if y < q {
                    assert(in_prefix(rl0, rl0.len() as int, fl@[y]));
                    let x = choose|x: int| 0 <= x < rl0.len() as int && x < rl0.len() && rl0[x] == fl@[y];
                    assert(rl@[x] == fl@[y]);
                } else {
                    assert(rl@[rl0.len() as int] == fl@[y]);
                }
            }
        }
        q = q + 1;
    }
    (kl, rl)
}

pub proof fn lemma_handled_phase<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, k: int, len: int,
    fl: Seq<usize>, hm: Seq<bool>, kl: Seq<usize>, rl: Seq<usize>, ids: Seq<u32>)
    requires
        0 <= k < env.inputs@.len(),
        len == input_len(db, &env.inputs@[k]),
        hm.len() == fl.len(),
        forall|y: int| 0 <= y < fl.len() ==> (#[trigger] fl[y]) < conjs.len(),
        forall|x: int| 0 <= x < kl.len() ==> #[trigger] marked_in(fl, hm, fl.len() as int, kl[x]),
        forall|x: int| 0 <= x < rl.len() ==> #[trigger] in_prefix(fl, fl.len() as int, rl[x]),
        forall|y: int| 0 <= y < fl.len() && hm[y] ==> #[trigger] in_prefix(kl, kl.len() as int, fl[y]),
        forall|y: int| 0 <= y < fl.len() && !hm[y] ==> #[trigger] in_prefix(rl, rl.len() as int, fl[y]),
        forall|i: int, j: int| 0 <= i < j < ids.len() ==> ids[i] < ids[j],
        forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i] as int) < len,
        forall|id: u32|
            #![trigger ids.contains(id)]
            (id as int) < len ==> (ids.contains(id) <==> crate::agent::filters::scan_kernels::handled_true(db, env, k, conjs, fl, hm, id)),
    ensures
        split_ok(fl, kl, rl, conjs.len() as int),
        kern_cands(db, env, conj_views(conjs), k, len, kl, ids),
{
    let pv = conj_views(conjs);
    let n = env.inputs@.len() as nat;
    assert forall|x: int| 0 <= x < kl.len() implies #[trigger] in_prefix(fl, fl.len() as int, kl[x]) by {
        assert(marked_in(fl, hm, fl.len() as int, kl[x]));
        let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && hm[y] && #[trigger] fl[y] == kl[x];
        assert(fl[y] == kl[x]);
    }
    assert forall|x: int| 0 <= x < kl.len() implies (#[trigger] kl[x]) < conjs.len() by {
        assert(marked_in(fl, hm, fl.len() as int, kl[x]));
        let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && hm[y] && #[trigger] fl[y] == kl[x];
        assert(fl[y] == kl[x]);
    }
    assert forall|x: int| 0 <= x < rl.len() implies (#[trigger] rl[x]) < conjs.len() by {
        assert(in_prefix(fl, fl.len() as int, rl[x]));
        let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && fl[y] == rl[x];
        assert(fl[y] == rl[x]);
    }
    assert forall|y: int| 0 <= y < fl.len() implies #[trigger] in_prefix(kl, kl.len() as int, fl[y]) || in_prefix(rl, rl.len() as int, fl[y]) by {
        if hm[y] {} else {}
    }
    assert forall|i1: int, i2: int| 0 <= i1 < i2 < ids.len() implies #[trigger] ids[i1] < #[trigger] ids[i2] by {}
    assert forall|id: u32| (id as int) < len implies (#[trigger] ids.contains(id) <==>
        forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, single_tuple(n, k, id), pv[kl[x] as int])) by {
        let st = single_tuple(n, k, id);
        if crate::agent::filters::scan_kernels::handled_true(db, env, k, conjs, fl, hm, id) {
            assert forall|x: int| 0 <= x < kl.len() implies #[trigger] conj_true(db, env, st, pv[kl[x] as int]) by {
                assert(marked_in(fl, hm, fl.len() as int, kl[x]));
                let y = choose|y: int| 0 <= y < fl.len() as int && y < fl.len() && hm[y] && #[trigger] fl[y] == kl[x];
                assert(crate::agent::filters::scan_kernels::wconj_true(db, env, k, conjs, fl, y, id));
                assert(pv[kl[x] as int] == view_pred(*conjs[kl[x] as int]));
            }
        }
        if forall|x: int| 0 <= x < kl.len() ==> #[trigger] conj_true(db, env, st, pv[kl[x] as int]) {
            assert forall|y: int| 0 <= y < fl.len() && hm[y] implies #[trigger] crate::agent::filters::scan_kernels::wconj_true(db, env, k, conjs, fl, y, id) by {
                assert(in_prefix(kl, kl.len() as int, fl[y]));
                let x = choose|x: int| 0 <= x < kl.len() as int && x < kl.len() && kl[x] == fl[y];
                assert(conj_true(db, env, st, pv[kl[x] as int]));
                assert(pv[kl[x] as int] == view_pred(*conjs[kl[x] as int]));
            }
        }
    }
}

/// The kernel phase one conjunct at a time: each conjunct with a kernel filters the candidates of the previous ones.
pub fn kern_each<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, fl: &Vec<usize>, k: usize, len: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: (Vec<usize>, Vec<usize>, Option<Vec<u32>>))
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        len == input_len(db, &env.inputs@[k as int]),
        len < NULL_ID,
        1 <= workers <= MAX_WORKERS,
        forall|x: int| 0 <= x < fl@.len() ==> (#[trigger] fl@[x]) < conjs@.len(),
    ensures
        phase_ok(db, env, conj_views(conjs@), k as int, len as int, fl@, r.0@, r.1@, r.2, conjs@.len() as int),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let mut kl: Vec<usize> = Vec::new();
    let mut rl: Vec<usize> = Vec::new();
    let mut cands: Option<Vec<u32>> = None;
    let nf = fl.len();
    let mut q: usize = 0;
    while q < nf
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            n == env.inputs@.len(),
            k < n,
            env.inputs@[k as int] is Base,
            len == input_len(db, &env.inputs@[k as int]),
            len < NULL_ID,
            1 <= workers <= MAX_WORKERS,
            nf == fl@.len(),
            q <= nf,
            forall|x: int| 0 <= x < fl@.len() ==> (#[trigger] fl@[x]) < conjs@.len(),
            forall|x: int| 0 <= x < kl@.len() ==> #[trigger] in_prefix(fl@, q as int, kl@[x]),
            forall|x: int| 0 <= x < rl@.len() ==> #[trigger] in_prefix(fl@, q as int, rl@[x]),
            forall|y: int| 0 <= y < q ==> #[trigger] in_prefix(kl@, kl@.len() as int, fl@[y]) || in_prefix(rl@, rl@.len() as int, fl@[y]),
            forall|x: int| 0 <= x < rl@.len() ==> (#[trigger] rl@[x]) < conjs@.len(),
            forall|x: int| 0 <= x < kl@.len() ==> (#[trigger] kl@[x]) < conjs@.len(),
            match cands {
                Some(c) => kern_cands(db, env, pv, k as int, len as int, kl@, c@),
                None => kl@.len() == 0,
            },
        decreases nf - q,
    {
        let j = fl[q];
        let plain = match &subs.entries[j] { SubEntry::Plain => true, _ => false };
        let res = if plain {
            match &cands {
                Some(c) => {
                    proof { assert(kern_cands(db, env, pv, k as int, len as int, kl@, c@)); }
                    crate::agent::filters::scan_kernels::kernel_filter(env, k, conjs[j], Some(c), workers, dispatch, Ghost(db))
                },
                None => crate::agent::filters::scan_kernels::kernel_filter(env, k, conjs[j], None, workers, dispatch, Ghost(db)),
            }
        } else {
            None
        };
        let ghost kl0 = kl@;
        let ghost rl0 = rl@;
        match res {
            Some(ids) => {
                proof {
                    let p = view_pred(*conjs@[j as int]);
                    assert(pv[j as int] == p);
                    let kl1 = kl0.push(j);
                    match cands {
                        Some(c) => {
                            assert forall|id: u32| (id as int) < len implies (#[trigger] ids@.contains(id) <==>
                                forall|x: int| 0 <= x < kl1.len() ==> #[trigger] conj_true(db, env, single_tuple(n as nat, k as int, id), pv[kl1[x] as int])) by {
                                if ids@.contains(id) {
                                    let i = choose|i: int| 0 <= i < ids@.len() && ids@[i] == id;
                                    assert(c@.contains(id));
                                }
                                if forall|x: int| 0 <= x < kl1.len() ==> #[trigger] conj_true(db, env, single_tuple(n as nat, k as int, id), pv[kl1[x] as int]) {
                                    assert forall|x: int| 0 <= x < kl0.len() implies #[trigger] conj_true(db, env, single_tuple(n as nat, k as int, id), pv[kl0[x] as int]) by {
                                        assert(kl1[x] == kl0[x]);
                                    }
                                    assert(c@.contains(id));
                                    assert(kl1[kl0.len() as int] == j);
                                }
                            }
                        },
                        None => {
                            assert forall|id: u32| (id as int) < len implies (#[trigger] ids@.contains(id) <==>
                                forall|x: int| 0 <= x < kl1.len() ==> #[trigger] conj_true(db, env, single_tuple(n as nat, k as int, id), pv[kl1[x] as int])) by {
                                assert(kl1.len() == 1 && kl1[0] == j);
                            }
                        },
                    }
                }
                kl.push(j);
                cands = Some(ids);
            },
            None => {
                rl.push(j);
            },
        }
        proof {
            assert forall|x: int| 0 <= x < kl@.len() implies #[trigger] in_prefix(fl@, q as int + 1, kl@[x]) by {
                if x < kl0.len() {
                    assert(kl@[x] == kl0[x]);
                    assert(in_prefix(fl@, q as int, kl0[x]));
                    let y = choose|y: int| 0 <= y < q as int && y < fl@.len() && fl@[y] == kl0[x];
                } else {
                    assert(kl@[x] == fl@[q as int]);
                }
            }
            assert forall|x: int| 0 <= x < rl@.len() implies #[trigger] in_prefix(fl@, q as int + 1, rl@[x]) by {
                if x < rl0.len() {
                    assert(rl@[x] == rl0[x]);
                    assert(in_prefix(fl@, q as int, rl0[x]));
                    let y = choose|y: int| 0 <= y < q as int && y < fl@.len() && fl@[y] == rl0[x];
                } else {
                    assert(rl@[x] == fl@[q as int]);
                }
            }
            assert forall|y: int| 0 <= y < q + 1 implies #[trigger] in_prefix(kl@, kl@.len() as int, fl@[y]) || in_prefix(rl@, rl@.len() as int, fl@[y]) by {
                if y < q {
                    assert(in_prefix(kl0, kl0.len() as int, fl@[y]) || in_prefix(rl0, rl0.len() as int, fl@[y]));
                    if in_prefix(kl0, kl0.len() as int, fl@[y]) {
                        let x = choose|x: int| 0 <= x < kl0.len() as int && x < kl0.len() && kl0[x] == fl@[y];
                        assert(kl@[x] == fl@[y]);
                    } else {
                        let x = choose|x: int| 0 <= x < rl0.len() as int && x < rl0.len() && rl0[x] == fl@[y];
                        assert(rl@[x] == fl@[y]);
                    }
                } else {
                    if kl@.len() > kl0.len() { assert(kl@[kl0.len() as int] == fl@[y]); } else { assert(rl@[rl0.len() as int] == fl@[y]); }
                }
            }
        }
        q = q + 1;
    }
    (kl, rl, cands)
}

/// Locality of a planned IN conjunct: when it reads only input `k` (and the context), its key is a column of input
/// `k` and every input has a row, its plan (stated on full tuples) also answers it on the single tuple of row `id`
/// of input `k` (a full tuple extending that single tuple has the same outcome and the same key value).
pub proof fn lemma_inset_single<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, s: Seq<bool>, k: int, key: EExpr,
    set: IntSet, neg: bool, id: u32)
    requires
        env_ok(env, db),
        0 <= k < env.inputs@.len(),
        s.len() == env.inputs@.len(),
        conj_local(db, env, p, s),
        subset_of(s, unit_set(env.inputs@.len(), k)),
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==>
            #[trigger] in_set_ok(db, env_row(db, env, tup), p, key, set, neg),
        forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        (id as int) < input_len(db, &env.inputs@[k]),
        key matches EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i - env.ctx@.len()].0 == k,
    ensures
        in_set_ok(db, env_row(db, env, single_tuple(env.inputs@.len(), k, id)), p, key, set, neg),
{
    let inputs = env.inputs@;
    let n = inputs.len();
    let st = single_tuple(n, k, id);
    let ft = Seq::new(n, |x: int| if x == k { id } else { 0u32 });
    assert forall|x: int| 0 <= x < n implies #[trigger] ft[x] < input_len(db, &inputs[x]) by {
        assert(input_len(db, &inputs[x]) > 0);
    }
    assert(full_tuple(db, inputs, ft));
    assert(tuple_ok(db, inputs, ft)) by {
        assert forall|x: int| 0 <= x < n implies (#[trigger] ft[x] == NULL_ID || ft[x] < input_len(db, &inputs[x])) by {
            assert(ft[x] < input_len(db, &inputs[x]));
        }
    }
    assert(shaped(db, inputs, unit_set(n, k), st));
    lemma_shaped_ok(db, inputs, unit_set(n, k), st);
    assert(agree_on(st, ft, s)) by {
        assert forall|x: int| 0 <= x < s.len() && #[trigger] s[x] implies st[x] == ft[x] by {
            assert(unit_set(n, k)[x]);
        }
    }
    lemma_use_local(db, env, p, s, st, ft);
    assert(in_set_ok(db, env_row(db, env, ft), p, key, set, neg));
    match key {
        EExpr::Col(i) => {
            lemma_env_same_col(db, env, st, ft, i as int);
            assert(eval_expr(db, env_row(db, env, st), view_expr(key)) == eval_expr(db, env_row(db, env, ft), view_expr(key)));
        },
        _ => {},
    }
}

pub proof fn lemma_inset_pre<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, subs: &Subs<'a>, ms: Seq<Seq<bool>>,
    k: int, fl: Seq<usize>, q: int, kn: crate::agent::filters::scan_kernels::Kern, key: EExpr, set: IntSet, neg: bool)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs, subs),
        setup_ok(db, env, conj_views(conjs), ms),
        flist_ok(ms, env.inputs@.len(), k, fl),
        0 <= k < env.inputs@.len(),
        0 <= q < fl.len(),
        forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
        subs.entries@[fl[q] as int] matches SubEntry::InSet { key: kk, set: ss, neg: nn } && *kk == key && ss == set && nn == neg,
        crate::agent::filters::scan_kernels::kern_wf(kn, input_len(db, &env.inputs@[k])),
        key matches EExpr::Col(i) && env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len()
            && env.posmap@[i - env.ctx@.len()].0 == k,
        forall|id: u32| (id as int) < input_len(db, &env.inputs@[k]) ==>
            #[trigger] crate::agent::filters::scan_kernels::kv(kn, id as int) == truth_of(set_has(set,
                key_val(db, env_row(db, env, single_tuple(env.inputs@.len() as nat, k, id)), key)) != neg),
    ensures
        crate::agent::filters::scan_kernels::pre_exact(db, env, k, conjs, fl, q, kn),
{
    let n = env.inputs@.len();
    let j = fl[q] as int;
    let pv = conj_views(conjs);
    let p = view_pred(*conjs[j]);
    assert(j < ms.len() && subset_of(ms[j], unit_set(n, k)));
    assert(pv[j] == p);
    assert(sub_entry_ok(db, env, p, subs.entries@[j]));
    assert(conj_local(db, env, pv[j], ms[j]));
    assert forall|id: u32| (id as int) < input_len(db, &env.inputs@[k]) implies
        #[trigger] crate::agent::filters::scan_kernels::acc_true(Some(kn), id) == crate::agent::filters::scan_kernels::wconj_true(db, env, k, conjs, fl, q, id) by {
        lemma_inset_single(db, env, p, ms[j], k, key, set, neg, id);
        assert(crate::agent::filters::scan_kernels::kv(kn, id as int) == truth_of(set_has(set,
            key_val(db, env_row(db, env, single_tuple(n, k, id)), key)) != neg));
    }
}

/// The candidates of base input `k`: the conjuncts the scan kernels support filter first (all in one parallel scan,
/// or one at a time when that scan fails), the generic evaluator checks the rest on the remaining rows. The scan
/// kernels support the plain conjuncts of their forms and the planned IN conjuncts on an integer column of `k`.
pub fn filter_kern<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, masks: &Vec<Vec<bool>>, k: usize, len: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Vec<u32>>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        k < env.inputs@.len(),
        env.inputs@[k as int] is Base,
        len == input_len(db, &env.inputs@[k as int]),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(c) ==> cands_ok(db, env, conj_views(conjs@), ms, k as int, c@),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let fl = filter_list(env, conjs, subs, masks, k, len, Ghost(db), Ghost(ms));
    let ghost flv = fl@;
    proof { lemma_input_len_bound(db, env, k as int); }
    // The conjuncts the kernels may take: the plain ones, and the IN conjuncts planned as integer sets (their
    // membership kernels are built here; when every input has a row they answer the conjunct on single tuples).
    let rows = inputs_nonempty(env, Ghost(db));
    let nf = fl.len();
    let mut elig: Vec<bool> = Vec::with_capacity(nf);
    let mut pre: Vec<Option<crate::agent::filters::scan_kernels::Kern>> = Vec::with_capacity(nf);
    let mut q: usize = 0;
    while q < nf
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            setup_ok(db, env, pv, ms),
            pv == conj_views(conjs@),
            flist_ok(ms, n as nat, k as int, fl@),
            n == env.inputs@.len(),
            k < n,
            env.inputs@[k as int] is Base,
            rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
            nf == fl@.len(),
            q <= nf,
            elig@.len() == q,
            pre@.len() == q,
            subs.entries@.len() == conjs@.len(),
            forall|x: int| 0 <= x < fl@.len() ==> (#[trigger] fl@[x]) < conjs@.len(),
            forall|x: int| 0 <= x < q && (#[trigger] pre@[x]) is Some ==>
                elig@[x] && crate::agent::filters::scan_kernels::pre_exact(db, env, k as int, conjs@, fl@, x, pre@[x]->Some_0),
        decreases nf - q,
    {
        let j = fl[q];
        let (e, g) = match &subs.entries[j] {
            SubEntry::Plain => (true, None),
            SubEntry::InSet { key, set, neg } => {
                let b = if rows { crate::agent::filters::scan_kernels::bits_kern(env, k, key, set, *neg, Ghost(db)) } else { None };
                match b {
                    Some(kn) => {
                        proof { lemma_inset_pre(db, env, conjs@, subs, ms, k as int, fl@, q as int, kn, **key, *set, *neg); }
                        (true, Some(kn))
                    },
                    None => (false, None),
                }
            },
            _ => (false, None),
        };
        elig.push(e);
        pre.push(g);
        q = q + 1;
    }
    // Kernel phase.
    let res = crate::agent::filters::scan_kernels::kernel_filter_pre(env, k, conjs, &fl, &elig, pre, None, workers, dispatch, Ghost(db));
    let (kl, rl, cands) = match res {
        crate::agent::filters::scan_kernels::FilterAll::Done(ids, hm) => {
            let (kl, rl) = split_handled(&fl, &hm);
            proof {
                lemma_handled_phase(db, env, conjs@, k as int, len as int, fl@, hm@, kl@, rl@, ids@);
            }
            let c = Some(ids);
            proof {
                assert(phase_ok(db, env, pv, k as int, len as int, flv, kl@, rl@, c, conjs@.len() as int));
            }
            (kl, rl, c)
        },
        crate::agent::filters::scan_kernels::FilterAll::NoKernel => {
            let kl: Vec<usize> = Vec::new();
            proof {
                assert forall|y: int| 0 <= y < flv.len() implies #[trigger] in_prefix(flv, flv.len() as int, flv[y]) by {}
                assert(split_ok(flv, kl@, fl@, conjs@.len() as int));
            }
            (kl, fl, None)
        },
        crate::agent::filters::scan_kernels::FilterAll::Failed => {
            kern_each(env, conjs, subs, &fl, k, len, workers, dispatch, Ghost(db))
        },
    };
    proof {
        assert(phase_ok(db, env, pv, k as int, len as int, flv, kl@, rl@, cands, conjs@.len() as int));
    }
    let (kl, rl, cands) = crate::agent::subqueries::batched::batched_scan_subqueries::batch_phase(env, conjs, subs, Ghost(flv), k, len, kl, rl, cands, workers, dispatch, Ghost(db));
    // Every conjunct has a kernel: the kernel ids are the candidates.
    if rl.len() == 0 {
        match cands {
            Some(c) => {
                proof {
                    assert(kern_cands(db, env, pv, k as int, len as int, kl@, c@));
                    assert forall|x: int| 0 <= x < c@.len() implies kept_by(db, env, pv, k as int, kl@, rl@, #[trigger] c@[x]) by {
                        assert(c@.contains(c@[x]));
                    }
                    assert forall|id2: u32| (id2 as int) < len && #[trigger] kept_by(db, env, pv, k as int, kl@, rl@, id2)
                        && (id2 as int) < scan_pos(Some(c), c@.len() as int, len as int) implies c@.contains(id2) by {}
                    assert forall|x1: int, x2: int| 0 <= x1 < x2 < c@.len() implies #[trigger] c@[x1] < #[trigger] c@[x2] by {}
                    lemma_kern_final(db, env, pv, ms, k as int, len as int, flv, kl@, rl@, Some(c), c@.len() as int, c@);
                }
                return Some(c);
            },
            None => {},
        }
    }
    // Scan phase: the remaining conjuncts on the kernel candidates (or every row).
    let mut scratch = null_ids(n);
    let mut out: Vec<u32> = Vec::new();
    let m: usize = match &cands { Some(c) => c.len(), None => len };
    proof {
        assert forall|id: u32| (id as int) < len && #[trigger] kept_by(db, env, pv, k as int, kl@, rl@, id)
            && (id as int) < scan_pos(cands, 0, len as int) implies out@.contains(id) by {
            match cands {
                Some(c) => {
                    assert(kern_cands(db, env, pv, k as int, len as int, kl@, c@));
                    assert(c@.contains(id));
                    let j = choose|j: int| 0 <= j < c@.len() && c@[j] == id;
                    if j > 0 { assert(c@[0] < c@[j]); }
                    assert(false);
                },
                None => {},
            }
        }
    }
    proof {
        assert(phase_ok(db, env, pv, k as int, len as int, flv, kl@, rl@, cands, conjs@.len() as int));
        assert(flist_ok(ms, n as nat, k as int, flv));
        assert forall|q: int| 0 <= q < rl@.len() implies (#[trigger] rl@[q]) < conjs@.len()
            && subset_of(ms[rl@[q] as int], unit_set(env.inputs@.len(), k as int)) by {
            assert(in_prefix(flv, flv.len() as int, rl@[q]));
            let y = choose|y: int| 0 <= y < flv.len() && y < flv.len() && flv[y] == rl@[q];
            assert(flv[y] < ms.len() && subset_of(ms[flv[y] as int], unit_set(env.inputs@.len(), k as int)));
        }
    }
    let mut i: usize = 0;
    while i < m
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            setup_ok(db, env, pv, ms),
            rows ==> forall|i: int| 0 <= i < env.inputs@.len() ==> input_len(db, &#[trigger] env.inputs@[i]) > 0,
            forall|q: int| 0 <= q < rl@.len() ==> (#[trigger] rl@[q]) < conjs@.len()
                && subset_of(ms[rl@[q] as int], unit_set(env.inputs@.len(), k as int)),
            pv == conj_views(conjs@),
            n == env.inputs@.len(),
            k < n,
            len == input_len(db, &env.inputs@[k as int]),
            len < NULL_ID,
            forall|x: int| 0 <= x < rl@.len() ==> (#[trigger] rl@[x]) < conjs@.len(),
            match cands {
                Some(c) => kern_cands(db, env, pv, k as int, len as int, kl@, c@) && m == c@.len(),
                None => kl@.len() == 0 && m == len,
            },
            i <= m,
            scratch@.len() == n,
            forall|x: int| 0 <= x < n && x != k ==> #[trigger] scratch@[x] == NULL_ID,
            forall|x: int| 0 <= x < out@.len() ==> (#[trigger] out@[x] as int) < len,
            forall|x1: int, x2: int| 0 <= x1 < x2 < out@.len() ==> #[trigger] out@[x1] < #[trigger] out@[x2],
            forall|x: int| 0 <= x < out@.len() ==> kept_by(db, env, pv, k as int, kl@, rl@, #[trigger] out@[x]),
            forall|id: u32| (id as int) < len && #[trigger] kept_by(db, env, pv, k as int, kl@, rl@, id) && (id as int) < scan_pos(cands, i as int, len as int) ==>
                out@.contains(id),
            out@.len() > 0 ==> (out@.last() as int) < scan_pos(cands, i as int, len as int),
        decreases m - i,
    {
        let id: u32 = match &cands { Some(c) => c[i], None => i as u32 };
        scratch.set(k, id);
        let ghost st = single_tuple(n as nat, k as int, id);
        proof {
            assert(scratch@ =~= st);
            assert(shaped(db, env.inputs@, unit_set(n as nat, k as int), st));
            lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, k as int), st);
            lemma_scan_pos(db, env, pv, k as int, len as int, kl@, cands, i as int, id);
        }
        let ghost out0 = out@;
        let res = if rl.len() == 0 { Some(true) } else { all_true_single(env, conjs, subs, &rl, &scratch, k, id, rows, Ghost(db), Ghost(ms)) };
        match res {
            None => { return None; },
            Some(b) => {
                if b {
                    out.push(id);
                }
                proof {
                    lemma_scan_step(db, env, pv, k as int, len as int, kl@, rl@, cands, i as int, id, b, out0, out@);
                }
            },
        }
        i = i + 1;
    }
    proof {
        lemma_kern_final(db, env, pv, ms, k as int, len as int, flv, kl@, rl@, cands, m as int, out@);
    }
    Some(out)
}

/// The candidate list of an input: the stored list `c`, or (`full`: no conjunct filters the input, nothing is stored)
/// every row `0 .. len`.
pub open spec fn cview(c: Seq<u32>, full: bool, len: nat) -> Seq<u32> {
    if full { Seq::new(len, |i: int| i as u32) } else { c }
}

pub fn materialize(c: Vec<u32>, full: bool, len: usize) -> (r: Vec<u32>)
    requires len < NULL_ID,
    ensures r@ == cview(c@, full, len as nat),
{
    if full {
        let r = iota_ids(len);
        proof {
            assert forall|i: int| 0 <= i < len implies #[trigger] r@[i] == cview(c@, full, len as nat)[i] by {
                assert(r@[i] as int == i);
            }
            assert(r@ =~= cview(c@, full, len as nat));
        }
        r
    } else {
        c
    }
}

/// Rows of an unfiltered first input from which its ids are filled by worker tasks as blocks (`unfiltered_first_input`).
pub const IOTA_PAR: usize = 0x0010_0000;

pub fn iota_ids(len: usize) -> (c: Vec<u32>)
    requires len < NULL_ID,
    ensures c@.len() == len, forall|i: int| 0 <= i < len ==> #[trigger] c@[i] as int == i,
{
    let mut c: Vec<u32> = vec![0u32; len];
    let mut i: usize = 0;
    while i < len
        invariant len < NULL_ID, i <= len, c@.len() == len, forall|j: int| 0 <= j < i ==> #[trigger] c@[j] as int == j,
        decreases len - i,
    {
        c[i] = i as u32;
        i = i + 1;
    }
    c
}

pub proof fn lemma_iota_cands<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, fl: Seq<usize>,
    c: Seq<u32>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= k < env.inputs@.len(),
        flist_ok(ms, env.inputs@.len(), k, fl),
        fl.len() == 0,
        c.len() == input_len(db, &env.inputs@[k]),
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] as int == i,
    ensures
        cands_ok(db, env, pv, ms, k, c),
{
    assert forall|i: int| 0 <= i < c.len() implies cand_ok(db, env, pv, ms, k, #[trigger] c[i]) by {
        assert(c[i] as int == i);
        lemma_cand_iff(db, env, pv, ms, k, c[i], fl);
    }
    assert forall|i1: int, i2: int| 0 <= i1 < i2 < c.len() implies #[trigger] c[i1] < #[trigger] c[i2] by {
        assert(c[i1] as int == i1);
        assert(c[i2] as int == i2);
    }
    assert forall|id: u32| #[trigger] cand_ok(db, env, pv, ms, k, id) implies exists|i: int| 0 <= i < c.len() && c[i] == id by {
        lemma_cand_lt(db, env, pv, ms, k, id);
        assert(c[id as int] as int == id as int);
    }
}

// ------------------------------------------------------------------------------------------- tuple lists

/// Tuple `r` of a column-major list over `jset` (`NULL_ID` for the inputs outside `jset`).
pub open spec fn ltup(ids: Seq<Vec<u32>>, jset: Seq<bool>, r: int) -> Seq<u32> {
    Seq::new(jset.len(), |k: int| if jset[k] { ids[k]@[r] } else { NULL_ID })
}

/// The list holds exactly the `good` tuples over `jset`, each once.
pub open spec fn list_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat) -> bool {
    &&& ids.len() == env.inputs@.len()
    &&& jset.len() == env.inputs@.len()
    &&& forall|k: int| 0 <= k < ids.len() && jset[k] ==> (#[trigger] ids[k])@.len() == cnt
    &&& forall|r: int| 0 <= r < cnt ==> good(db, env, pv, ms, jset, #[trigger] ltup(ids, jset, r))
    &&& forall|r1: int, r2: int| 0 <= r1 < cnt && 0 <= r2 < cnt && r1 != r2 ==>
            #[trigger] ltup(ids, jset, r1) != #[trigger] ltup(ids, jset, r2)
    &&& forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset, t) ==> exists|r: int| 0 <= r < cnt && ltup(ids, jset, r) == t
}

/// The residual list of a join step adding `y` with key list `ks`: every conjunct that the step makes applicable
/// and that is neither applied before, nor a filter of `y`, nor a key of the step.
pub open spec fn resid_ok(ms: Seq<Seq<bool>>, n: nat, jset: Seq<bool>, y: int, ks: Seq<JKey>, resid: Seq<usize>) -> bool {
    &&& forall|q: int| 0 <= q < resid.len() ==>
            (#[trigger] resid[q]) < ms.len() && subset_of(ms[resid[q] as int], jset.update(y, true))
    &&& forall|j: int| 0 <= j < ms.len() && subset_of(#[trigger] ms[j], jset.update(y, true)) && !subset_of(ms[j], jset)
            && !subset_of(ms[j], unit_set(n, y)) && !is_key(ks, j) ==> exists|q: int| 0 <= q < resid.len() && resid[q] == j
}

pub proof fn lemma_cand_lt<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, y: int, id: u32)
    requires cand_ok(db, env, pv, ms, y, id), 0 <= y < env.inputs@.len(),
    ensures id < input_len(db, &env.inputs@[y]),
{
    lemma_good_shaped(db, env, pv, ms, unit_set(env.inputs@.len(), y), single_tuple(env.inputs@.len(), y, id));
    assert(single_tuple(env.inputs@.len(), y, id)[y] == id);
}

pub proof fn lemma_cands_lt<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, y: int, c: Seq<u32>)
    requires cands_ok(db, env, pv, ms, y, c), 0 <= y < env.inputs@.len(),
    ensures ids_lt(db, env, y, c),
{
    assert forall|i: int| 0 <= i < c.len() implies (#[trigger] c[i] as int) < input_len(db, &env.inputs@[y]) by {
        lemma_cand_lt(db, env, pv, ms, y, c[i]);
    }
}

pub proof fn lemma_input_ids_lt<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, c: Seq<u32>,
    full: bool, lz: Option<Kern>)
    requires input_cands_ok(db, env, pv, ms, k, c, full, lz), 0 <= k < env.inputs@.len(),
    ensures ids_lt(db, env, k, cview(c, full || lz is Some, input_len(db, &env.inputs@[k]))),
{
    let cv = cview(c, full || lz is Some, input_len(db, &env.inputs@[k]));
    if full || lz is Some {
        assert forall|i: int| 0 <= i < cv.len() implies (#[trigger] cv[i] as int) < input_len(db, &env.inputs@[k]) by {}
    } else {
        lemma_cands_lt(db, env, pv, ms, k, c);
    }
}

pub proof fn lemma_extend_good<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, t: Seq<u32>, id: u32, ks: Seq<JKey>, resid: Seq<usize>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= y < env.inputs@.len(),
        jset.len() == env.inputs@.len(),
        !jset[y],
        good(db, env, pv, ms, jset, t),
        cand_ok(db, env, pv, ms, y, id),
        keys_true(db, env, pv, ks, t.update(y, id)),
        forall|q: int| 0 <= q < resid.len() ==> #[trigger] conj_true(db, env, t.update(y, id), pv[resid[q] as int]),
        resid_ok(ms, env.inputs@.len(), jset, y, ks, resid),
    ensures
        good(db, env, pv, ms, jset.update(y, true), t.update(y, id)),
{
    reveal(good);
    let n = env.inputs@.len();
    let t2 = t.update(y, id);
    let j2 = jset.update(y, true);
    let st = single_tuple(n, y, id);
    let u = unit_set(n, y);
    assert(st[y] == id);
    assert(shaped(db, env.inputs@, j2, t2));
    lemma_shaped_ok(db, env.inputs@, j2, t2);
    lemma_shaped_ok(db, env.inputs@, jset, t);
    lemma_shaped_ok(db, env.inputs@, u, st);
    assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], j2) implies #[trigger] conj_true(db, env, t2, pv[j]) by {
        if subset_of(ms[j], jset) {
            assert(conj_true(db, env, t, pv[j]));
            assert(agree_on(t2, t, ms[j])) by {
                assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies t2[k] == t[k] by {
                    assert(jset[k]);
                }
            }
            lemma_use_local(db, env, pv[j], ms[j], t2, t);
        } else if subset_of(ms[j], u) {
            assert(conj_true(db, env, st, pv[j]));
            assert(agree_on(t2, st, ms[j])) by {
                assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies t2[k] == st[k] by {
                    assert(u[k]);
                }
            }
            lemma_use_local(db, env, pv[j], ms[j], t2, st);
        } else if is_key(ks, j) {
            let k = choose|k: int| 0 <= k < ks.len() && ks[k].h == j;
            assert(conj_true(db, env, t2, pv[ks[k].h as int]));
        } else {
            let q = choose|q: int| 0 <= q < resid.len() && resid[q] == j;
            assert(conj_true(db, env, t2, pv[resid[q] as int]));
        }
    }
}

pub proof fn lemma_restrict_good<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, t2: Seq<u32>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= y < env.inputs@.len(),
        jset.len() == env.inputs@.len(),
        !jset[y],
        good(db, env, pv, ms, jset.update(y, true), t2),
    ensures
        good(db, env, pv, ms, jset, t2.update(y, NULL_ID)),
        cand_ok(db, env, pv, ms, y, t2[y]),
        t2.update(y, NULL_ID).update(y, t2[y]) == t2,
        tuple_ok(db, env.inputs@, t2),
{
    reveal(good);
    let n = env.inputs@.len();
    let t = t2.update(y, NULL_ID);
    let j2 = jset.update(y, true);
    let id = t2[y];
    let st = single_tuple(n, y, id);
    let u = unit_set(n, y);
    assert(shaped(db, env.inputs@, jset, t));
    assert(shaped(db, env.inputs@, u, st));
    lemma_shaped_ok(db, env.inputs@, j2, t2);
    lemma_shaped_ok(db, env.inputs@, jset, t);
    lemma_shaped_ok(db, env.inputs@, u, st);
    assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset) implies #[trigger] conj_true(db, env, t, pv[j]) by {
        assert(subset_of(ms[j], j2));
        assert(conj_true(db, env, t2, pv[j]));
        assert(agree_on(t, t2, ms[j])) by {
            assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies t[k] == t2[k] by {
                assert(jset[k]);
            }
        }
        lemma_use_local(db, env, pv[j], ms[j], t, t2);
    }
    assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], u) implies #[trigger] conj_true(db, env, st, pv[j]) by {
        assert(subset_of(ms[j], j2)) by {
            assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies j2[k] by {
                assert(u[k]);
            }
        }
        assert(conj_true(db, env, t2, pv[j]));
        assert(agree_on(st, t2, ms[j])) by {
            assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies st[k] == t2[k] by {
                assert(u[k]);
            }
        }
        lemma_use_local(db, env, pv[j], ms[j], st, t2);
    }
    assert(t.update(y, id) =~= t2);
}

// ------------------------------------------------------------------------------------------- hash joins

/// The value kinds whose SQL equality is structural equality (and NULL, which equals nothing).
pub open spec fn hkind(v: Val) -> bool {
    v is Null || v is Int || v is Date || v is Text
}

pub proof fn lemma_eq_truth(a: Val, b: Val)
    requires hkind(a), hkind(b),
    ensures
        (cmp_truth(CmpOp::Eq, a, b) == Ok::<Truth, SqlError>(Truth::True)) == (a == b && !(a is Null)),
        (cmp_truth(CmpOp::Eq, b, a) == Ok::<Truth, SqlError>(Truth::True)) == (a == b && !(a is Null)),
{
    match (a, b) {
        (Val::Text(x), Val::Text(y)) => {
            crate::bridge::equality::lemma_lex_cmp_zero(x, y);
            crate::bridge::equality::lemma_lex_cmp_zero(y, x);
        },
        _ => {},
    }
}

/// A key conjunct of a step: `pv[h]` is `Col(pp) = Col(bp)` (either order), `pp` a column of the joined input
/// `x`, `bp` a column of the new input `y`, and `h` reads only inputs joined after the step.
pub open spec fn hash_conj<'a, 'b>(env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int, h: int,
    pp: int, bp: int, x: int) -> bool {
    let c0 = env.ctx@.len();
    let w = env.posmap@.len();
    &&& 0 <= h < pv.len()
    &&& (pv[h] == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(pp as nat), b: Expr::Col(bp as nat) }
        || pv[h] == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(bp as nat), b: Expr::Col(pp as nat) })
    &&& c0 <= pp < c0 + w
    &&& env.posmap@[pp - c0].0 == x
    &&& c0 <= bp < c0 + w
    &&& env.posmap@[bp - c0].0 == y
    &&& 0 <= x < jset.len()
    &&& jset[x]
    &&& x != y
    &&& subset_of(ms[h], jset.update(y, true))
}

/// One key of a join step adding input `y`: conjunct `h` is `Col(pp) = Col(bp)` (either order), `pp` a column of
/// the joined input `x`, `bp` a column of `y`.
#[derive(Clone, Copy)]
pub struct JKey {
    pub h: usize,
    pub pp: usize,
    pub bp: usize,
    pub x: usize,
}

pub open spec fn keys_conj<'a, 'b>(env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int, ks: Seq<JKey>) -> bool {
    forall|k: int| 0 <= k < ks.len() ==>
        #[trigger] hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int)
}

pub open spec fn is_key(ks: Seq<JKey>, j: int) -> bool {
    exists|k: int| 0 <= k < ks.len() && ks[k].h == j
}

pub open spec fn keys_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ks: Seq<JKey>, t: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < ks.len() ==> #[trigger] conj_true(db, env, t, pv[ks[k].h as int])
}

pub open spec fn probe_vals<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, ks: Seq<JKey>) -> Seq<Val> {
    Seq::new(ks.len(), |k: int| env_row(db, env, t)[ks[k].pp as int])
}

pub open spec fn build_vals<'a, 'b>(db: Database, env: &Env<'a, 'b>, y: int, id: u32, ks: Seq<JKey>) -> Seq<Val> {
    Seq::new(ks.len(), |k: int| env_row(db, env, single_tuple(env.inputs@.len(), y, id))[ks[k].bp as int])
}

pub open spec fn all_hkind(vs: Seq<Val>) -> bool {
    forall|k: int| 0 <= k < vs.len() ==> hkind(#[trigger] vs[k])
}

pub open spec fn no_null(vs: Seq<Val>) -> bool {
    forall|k: int| 0 <= k < vs.len() ==> !(#[trigger] vs[k] is Null)
}

pub proof fn lemma_key_cand<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, kq: JKey, t: Seq<u32>, id: u32)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        cand_ok(db, env, pv, ms, y, id),
        shaped(db, env.inputs@, jset, t),
        hkind(env_row(db, env, t)[kq.pp as int]),
        hkind(env_row(db, env, single_tuple(env.inputs@.len(), y, id))[kq.bp as int]),
    ensures
        conj_true(db, env, t.update(y, id), pv[kq.h as int]) == (env_row(db, env, t)[kq.pp as int]
            == env_row(db, env, single_tuple(env.inputs@.len(), y, id))[kq.bp as int] && !(env_row(db, env, t)[kq.pp as int] is Null)),
        shaped(db, env.inputs@, jset.update(y, true), t.update(y, id)),
{
    let n = env.inputs@.len();
    let t2 = t.update(y, id);
    let st = single_tuple(n, y, id);
    let pp = kq.pp as int;
    let bp = kq.bp as int;
    let h = kq.h as int;
    lemma_cand_lt(db, env, pv, ms, y, id);
    assert(shaped(db, env.inputs@, jset.update(y, true), t2));
    lemma_shaped_ok(db, env.inputs@, jset.update(y, true), t2);
    lemma_shaped_ok(db, env.inputs@, jset, t);
    assert(shaped(db, env.inputs@, unit_set(n, y), st));
    lemma_shaped_ok(db, env.inputs@, unit_set(n, y), st);
    lemma_env_same_col(db, env, t2, st, bp);
    lemma_env_same_col(db, env, t2, t, pp);
    let e = env_row(db, env, t2);
    let v = env_row(db, env, t)[pp];
    let kv = env_row(db, env, st)[bp];
    assert(e[bp] == kv);
    assert(e[pp] == v);
    lemma_eq_truth(v, kv);
    assert(eval_expr(db, e, Expr::Col(pp as nat)) == Ok::<Val, SqlError>(v));
    assert(eval_expr(db, e, Expr::Col(bp as nat)) == Ok::<Val, SqlError>(kv));
    if pv[h] == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(pp as nat), b: Expr::Col(bp as nat) }) {
        assert(eval_pred(db, e, pv[h]) == cmp_truth(CmpOp::Eq, v, kv));
    } else {
        assert(eval_pred(db, e, pv[h]) == cmp_truth(CmpOp::Eq, kv, v));
    }
}

pub proof fn lemma_keys_iff<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, t: Seq<u32>, id: u32)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        keys_conj(env, pv, ms, jset, y, ks),
        cand_ok(db, env, pv, ms, y, id),
        shaped(db, env.inputs@, jset, t),
        all_hkind(probe_vals(db, env, t, ks)),
        all_hkind(build_vals(db, env, y, id, ks)),
    ensures
        keys_true(db, env, pv, ks, t.update(y, id))
            == (probe_vals(db, env, t, ks) == build_vals(db, env, y, id, ks) && no_null(probe_vals(db, env, t, ks))),
        shaped(db, env.inputs@, jset.update(y, true), t.update(y, id)),
{
    let n = env.inputs@.len();
    let pvs = probe_vals(db, env, t, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let t2 = t.update(y, id);
    lemma_cand_lt(db, env, pv, ms, y, id);
    assert(shaped(db, env.inputs@, jset.update(y, true), t2));
    assert forall|k: int| 0 <= k < ks.len() implies
        (#[trigger] conj_true(db, env, t2, pv[ks[k].h as int])) == (pvs[k] == bvs[k] && !(pvs[k] is Null)) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        assert(hkind(pvs[k]));
        assert(hkind(bvs[k]));
        lemma_key_cand(db, env, pv, ms, jset, y, ks[k], t, id);
    }
    if keys_true(db, env, pv, ks, t2) {
        assert forall|k: int| 0 <= k < ks.len() implies pvs[k] == bvs[k] by {
            assert(conj_true(db, env, t2, pv[ks[k].h as int]));
        }
        assert forall|k: int| 0 <= k < ks.len() implies !(#[trigger] pvs[k] is Null) by {
            assert(conj_true(db, env, t2, pv[ks[k].h as int]));
        }
        assert(pvs =~= bvs);
    }
    if pvs == bvs && no_null(pvs) {
        assert forall|k: int| 0 <= k < ks.len() implies #[trigger] conj_true(db, env, t2, pv[ks[k].h as int]) by {
            assert(pvs[k] == bvs[k]);
            assert(!(pvs[k] is Null));
        }
    }
}

pub proof fn lemma_good_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, t2: Seq<u32>)
    requires
        keys_conj(env, pv, ms, jset, y, ks),
        good(db, env, pv, ms, jset.update(y, true), t2),
    ensures
        keys_true(db, env, pv, ks, t2),
{
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] conj_true(db, env, t2, pv[ks[k].h as int]) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        lemma_good_conj(db, env, pv, ms, jset.update(y, true), t2, ks[k].h as int);
    }
}

pub open spec fn keys_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, y: int, c: Seq<u32>, keys: Seq<SVal<'a>>, bp: int) -> bool {
    &&& keys.len() == c.len()
    &&& forall|i: int| 0 <= i < c.len() ==>
            (#[trigger] keys[i])@ == env_row(db, env, single_tuple(env.inputs@.len(), y, c[i]))[bp] && hkind(keys[i]@)
}

pub open spec fn skv<'a>(keys: Seq<Vec<SVal<'a>>>, i: int) -> Seq<Val> {
    Seq::new(keys.len(), |k: int| keys[k]@[i]@)
}

pub open spec fn skeys_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, y: int, c: Seq<u32>, ks: Seq<JKey>, keys: Seq<Vec<SVal<'a>>>) -> bool {
    &&& keys.len() == ks.len()
    &&& forall|k: int| 0 <= k < keys.len() ==> (#[trigger] keys[k])@.len() == c.len()
    &&& forall|i: int| 0 <= i < c.len() ==> #[trigger] skv(keys, i) == build_vals(db, env, y, c[i], ks) && all_hkind(skv(keys, i))
}

pub proof fn lemma_skeys<'a, 'b>(db: Database, env: &Env<'a, 'b>, y: int, c: Seq<u32>, ks: Seq<JKey>, keys: Seq<Vec<SVal<'a>>>)
    requires
        keys.len() == ks.len(),
        forall|k: int| 0 <= k < keys.len() ==> #[trigger] keys_ok(db, env, y, c, keys[k]@, ks[k].bp as int),
    ensures
        skeys_ok(db, env, y, c, ks, keys),
{
    assert forall|k: int| 0 <= k < keys.len() implies (#[trigger] keys[k])@.len() == c.len() by {
        assert(keys_ok(db, env, y, c, keys[k]@, ks[k].bp as int));
    }
    assert forall|i: int| 0 <= i < c.len() implies #[trigger] skv(keys, i) == build_vals(db, env, y, c[i], ks) && all_hkind(skv(keys, i)) by {
        assert forall|k: int| 0 <= k < keys.len() implies skv(keys, i)[k] == build_vals(db, env, y, c[i], ks)[k]
            && hkind(skv(keys, i)[k]) by {
            assert(keys_ok(db, env, y, c, keys[k]@, ks[k].bp as int));
            assert(keys[k]@[i]@ == env_row(db, env, single_tuple(env.inputs@.len(), y, c[i]))[ks[k].bp as int]);
        }
        assert(skv(keys, i) =~= build_vals(db, env, y, c[i], ks));
    }
}

// ------------------------------------------------------------------------------------------- hashing

pub const HSEED: u64 = 0x243f_6a88_85a3_08d3;

/// The final mix of a composite hash (folds the high bits into the low ones the bucket mask keeps).
pub open spec fn fin64(h: u64) -> u64 {
    h ^ (h >> 29u64)
}

pub open spec fn key_tuple_hash(vs: Seq<Val>) -> u64
    decreases vs.len(),
{
    if vs.len() == 0 { HSEED } else { mix64(key_tuple_hash(vs.drop_last()), val_hash(vs.last())) }
}

pub open spec fn hbucket(h: u64, bmask: u64) -> u32 {
    (fin64(h) & bmask) as u32
}

pub proof fn lemma_and_le(a: u64, b: u64)
    ensures a & b <= b,
{
    assert(a & b <= b) by (bit_vector);
}

#[inline(always)]
pub fn mix_exec(h: u64, v: u64) -> (r: u64)
    ensures r == mix64(h, v),
    no_unwind
{
    (h ^ v).wrapping_mul(0x9e37_79b9_7f4a_7c15u64)
}

#[inline(always)]
pub fn bucket_of(h: u64, bmask: u64) -> (b: u32)
    requires bmask < 0x4000_0000,
    ensures b == hbucket(h, bmask), b as int <= bmask,
    no_unwind
{
    let f = h ^ (h >> 29u64);
    proof { lemma_and_le(f, bmask); }
    (f & bmask) as u32
}

pub fn hash_svals<'a>(vs: &Vec<SVal<'a>>) -> (r: u64)
    ensures r == key_tuple_hash(svals_view(vs@)),
{
    let ghost s = svals_view(vs@);
    let n = vs.len();
    let mut h: u64 = HSEED;
    let mut k: usize = 0;
    proof { assert(s.subrange(0, 0) =~= Seq::<Val>::empty()); }
    while k < n
        invariant n == vs@.len(), s == svals_view(vs@), k <= n, h == key_tuple_hash(s.subrange(0, k as int)),
        decreases n - k,
    {
        let v = sval_hash(vs[k]);
        proof {
            assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
            assert(s.subrange(0, k + 1).last() == vs@[k as int]@);
        }
        h = mix_exec(h, v);
        k = k + 1;
    }
    proof { assert(s.subrange(0, n as int) =~= s); }
    h
}

// ------------------------------------------------------------------------------------------- chained hash tables

pub const CHAIN_END: u32 = 0xffff_ffff;

/// Chained hash table over the first `upto` entries of bucket list `bk`: `head[b]` is the last entry of bucket `b`
/// (or `CHAIN_END`), and `next[i]` the previous entry of `i`'s bucket.
pub open spec fn table_upto(bk: Seq<u32>, bmask: u64, head: Seq<u32>, next: Seq<u32>, upto: int) -> bool {
    &&& head.len() == bmask as int + 1
    &&& next.len() == upto
    &&& forall|b: int| 0 <= b < head.len() && #[trigger] head[b] == CHAIN_END ==>
            forall|i: int| 0 <= i < upto ==> #[trigger] bk[i] as int != b
    &&& forall|b: int| 0 <= b < head.len() && #[trigger] head[b] != CHAIN_END ==> {
            &&& head[b] < upto
            &&& bk[head[b] as int] as int == b
            &&& forall|i: int| head[b] < i < upto ==> #[trigger] bk[i] as int != b
        }
    &&& forall|i: int| 0 <= i < upto && #[trigger] next[i] == CHAIN_END ==>
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk[i2] != bk[i]
    &&& forall|i: int| 0 <= i < upto && #[trigger] next[i] != CHAIN_END ==> {
            &&& next[i] < i
            &&& bk[next[i] as int] == bk[i]
            &&& forall|i2: int| next[i] < i2 < i ==> #[trigger] bk[i2] != bk[i]
        }
}

pub open spec fn table_ok(bk: Seq<u32>, bmask: u64, head: Seq<u32>, next: Seq<u32>) -> bool {
    &&& bk.len() < CHAIN_END
    &&& bmask < 0x4000_0000
    &&& forall|i: int| 0 <= i < bk.len() ==> (#[trigger] bk[i]) as int <= bmask
    &&& table_upto(bk, bmask, head, next, bk.len() as int)
}

/// The bucket mask for `m` entries: a power of two minus one, at least `m - 1` when possible.
pub fn mask_for(m: usize) -> (bmask: u64)
    ensures bmask < 0x4000_0000,
{
    let mut nb: usize = 1;
    while nb < m && nb < 0x2000_0000
        invariant 1 <= nb <= 0x4000_0000,
        decreases 0x4000_0000 - nb,
    {
        nb = nb + nb;
    }
    (nb - 1) as u64
}

pub fn build_table(bk: &Vec<u32>, bmask: u64) -> (r: (Vec<u32>, Vec<u32>))
    requires
        bk@.len() < CHAIN_END,
        bmask < 0x4000_0000,
        forall|i: int| 0 <= i < bk@.len() ==> (#[trigger] bk@[i]) as int <= bmask,
    ensures table_ok(bk@, bmask, r.0@, r.1@),
{
    let m = bk.len();
    let nb = (bmask + 1) as usize;
    let mut head: Vec<u32> = vec![CHAIN_END; nb];
    proof {
        assert forall|b2: int| 0 <= b2 < nb implies #[trigger] head@[b2] == CHAIN_END by {}
    }
    let mut next: Vec<u32> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            m == bk@.len(),
            m < CHAIN_END,
            i <= m,
            bmask as int + 1 == nb,
            forall|i2: int| 0 <= i2 < bk@.len() ==> (#[trigger] bk@[i2]) as int <= bmask,
            table_upto(bk@, bmask, head@, next@, i as int),
        decreases m - i,
    {
        let bi = bk[i] as usize;
        let ghost h0 = head@;
        let ghost n0 = next@;
        next.push(head[bi]);
        head.set(bi, i as u32);
        proof {
            let ks = bk@;
            let iu = (i + 1) as int;
            assert(ks[i as int] as int == bi);
            assert forall|b2: int| 0 <= b2 < head@.len() && #[trigger] head@[b2] == CHAIN_END implies
                forall|i2: int| 0 <= i2 < iu ==> #[trigger] ks[i2] as int != b2 by {
                assert(b2 != bi);
                assert(h0[b2] == CHAIN_END);
            }
            assert forall|b2: int| 0 <= b2 < head@.len() && #[trigger] head@[b2] != CHAIN_END implies {
                &&& head@[b2] < iu
                &&& ks[head@[b2] as int] as int == b2
                &&& forall|i2: int| head@[b2] < i2 < iu ==> #[trigger] ks[i2] as int != b2
            } by {
                if b2 != bi {
                    assert(h0[b2] == head@[b2]);
                    assert(h0[b2] != CHAIN_END);
                }
            }
            assert forall|i1: int| 0 <= i1 < iu && #[trigger] next@[i1] == CHAIN_END implies
                forall|i2: int| 0 <= i2 < i1 ==> #[trigger] ks[i2] != ks[i1] by {
                if i1 < i {
                    assert(n0[i1] == next@[i1]);
                } else {
                    assert(h0[bi as int] == CHAIN_END);
                    assert forall|i2: int| 0 <= i2 < i1 implies #[trigger] ks[i2] != ks[i1] by {
                        assert(ks[i2] as int != bi as int);
                    }
                }
            }
            assert forall|i1: int| 0 <= i1 < iu && #[trigger] next@[i1] != CHAIN_END implies {
                &&& next@[i1] < i1
                &&& ks[next@[i1] as int] == ks[i1]
                &&& forall|i2: int| next@[i1] < i2 < i1 ==> #[trigger] ks[i2] != ks[i1]
            } by {
                if i1 < i {
                    assert(n0[i1] == next@[i1]);
                } else {
                    assert(h0[bi as int] != CHAIN_END);
                    assert forall|i2: int| next@[i1] < i2 < i1 implies #[trigger] ks[i2] != ks[i1] by {
                        assert(ks[i2] as int != bi as int);
                    }
                }
            }
        }
        i = i + 1;
    }
    (head, next)
}

pub fn skey_buckets<'a>(keys: &Vec<Vec<SVal<'a>>>, m: usize, bmask: u64) -> (bk: Vec<u32>)
    requires
        bmask < 0x4000_0000,
        forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k])@.len() == m,
    ensures
        bk@.len() == m,
        forall|i: int| 0 <= i < m ==> #[trigger] bk@[i] == hbucket(key_tuple_hash(skv(keys@, i)), bmask),
        forall|i: int| 0 <= i < m ==> (#[trigger] bk@[i]) as int <= bmask,
{
    let nk = keys.len();
    let mut row: Vec<SVal<'a>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant k <= nk, row@.len() == k,
        decreases nk - k,
    {
        row.push(SVal::Null);
        k = k + 1;
    }
    let mut bk: Vec<u32> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            nk == keys@.len(),
            row@.len() == nk,
            bmask < 0x4000_0000,
            forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k])@.len() == m,
            i <= m,
            bk@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk@[i2] == hbucket(key_tuple_hash(skv(keys@, i2)), bmask),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] bk@[i2]) as int <= bmask,
        decreases m - i,
    {
        let mut k: usize = 0;
        while k < nk
            invariant
                nk == keys@.len(),
                row@.len() == nk,
                forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k])@.len() == m,
                i < m,
                k <= nk,
                forall|k2: int| 0 <= k2 < k ==> (#[trigger] row@[k2])@ == keys@[k2]@[i as int]@,
            decreases nk - k,
        {
            row.set(k, keys[k][i]);
            k = k + 1;
        }
        proof { assert(svals_view(row@) =~= skv(keys@, i as int)); }
        let h = hash_svals(&row);
        let b = bucket_of(h, bmask);
        bk.push(b);
        i = i + 1;
    }
    bk
}

// ------------------------------------------------------------------------------------------- join steps

pub open spec fn step_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>) -> bool {
    &&& setup_ok(db, env, pv, ms)
    &&& list_exact(db, env, pv, ms, jset, ids, cnt)
    &&& 0 <= y < env.inputs@.len()
    &&& !jset[y]
    &&& cands_ok(db, env, pv, ms, y, cy)
    &&& keys_conj(env, pv, ms, jset, y, ks)
    &&& resid_ok(ms, env.inputs@.len(), jset, y, ks, resid)
}

/// Output pair `r` of a step: listed tuple `src[r]` extended by id `nid[r]` for `y`.
pub open spec fn ext(ids: Seq<Vec<u32>>, jset: Seq<bool>, y: int, src: Seq<usize>, nid: Seq<u32>, r: int) -> Seq<u32> {
    ltup(ids, jset, src[r] as int).update(y, nid[r])
}

pub open spec fn listed(ids: Seq<Vec<u32>>, jset: Seq<bool>, y: int, src: Seq<usize>, nid: Seq<u32>, t: Seq<u32>) -> bool {
    exists|r: int| 0 <= r < src.len() && ext(ids, jset, y, src, nid, r) == t
}

pub open spec fn pairs_sound<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, src: Seq<usize>, nid: Seq<u32>) -> bool {
    &&& src.len() == nid.len()
    &&& forall|r: int| 0 <= r < src.len() ==> good(db, env, pv, ms, jset.update(y, true), #[trigger] ext(ids, jset, y, src, nid, r))
    &&& forall|r1: int, r2: int| 0 <= r1 < r2 < src.len() ==> (#[trigger] src[r1] != #[trigger] src[r2] || nid[r1] != nid[r2])
}

pub open spec fn pairs_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, src: Seq<usize>, nid: Seq<u32>) -> bool {
    &&& pairs_sound(db, env, pv, ms, jset, ids, y, src, nid)
    &&& forall|r: int| 0 <= r < src.len() ==> (#[trigger] src[r]) < cnt
    &&& forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset.update(y, true), t) ==> listed(ids, jset, y, src, nid, t)
}

pub open spec fn id_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, src: Seq<usize>, nid: Seq<u32>, r: int, id: u32) -> bool {
    good(db, env, pv, ms, jset.update(y, true), ltup(ids, jset, r).update(y, id))
        ==> listed(ids, jset, y, src, nid, ltup(ids, jset, r).update(y, id))
}

pub open spec fn row_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, src: Seq<usize>, nid: Seq<u32>, r: int) -> bool {
    forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset, ids, y, src, nid, r, id)
}

pub open spec fn prefix_of<T>(a: Seq<T>, b: Seq<T>) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
}

pub open spec fn scratch_ok(s: Seq<u32>, jset: Seq<bool>) -> bool {
    &&& s.len() == jset.len()
    &&& forall|k: int| 0 <= k < jset.len() && !jset[k] ==> #[trigger] s[k] == NULL_ID
}

pub open spec fn probe_post<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, s0: Seq<usize>, n0: Seq<u32>, s1: Seq<usize>, n1: Seq<u32>, r: int) -> bool {
    &&& pairs_sound(db, env, pv, ms, jset, ids, y, s1, n1)
    &&& prefix_of(s0, s1)
    &&& prefix_of(n0, n1)
    &&& forall|i: int| s0.len() <= i < s1.len() ==> #[trigger] s1[i] == r
    &&& row_done(db, env, pv, ms, jset, ids, y, s1, n1, r)
}

pub proof fn lemma_listed_ext(ids: Seq<Vec<u32>>, jset: Seq<bool>, y: int, s1: Seq<usize>, n1: Seq<u32>, s2: Seq<usize>,
    n2: Seq<u32>, t: Seq<u32>)
    requires prefix_of(s1, s2), prefix_of(n1, n2), s1.len() == n1.len(), listed(ids, jset, y, s1, n1, t),
    ensures listed(ids, jset, y, s2, n2, t),
{
    let r = choose|r: int| 0 <= r < s1.len() && ext(ids, jset, y, s1, n1, r) == t;
    assert(s2[r] == s1[r] && n2[r] == n1[r]);
    assert(ext(ids, jset, y, s2, n2, r) == t);
}

pub proof fn lemma_row_done_ext<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, s1: Seq<usize>, n1: Seq<u32>, s2: Seq<usize>, n2: Seq<u32>, r: int)
    requires prefix_of(s1, s2), prefix_of(n1, n2), s1.len() == n1.len(), row_done(db, env, pv, ms, jset, ids, y, s1, n1, r),
    ensures row_done(db, env, pv, ms, jset, ids, y, s2, n2, r),
{
    assert forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset, ids, y, s2, n2, r, id) by {
        assert(id_done(db, env, pv, ms, jset, ids, y, s1, n1, r, id));
        let t = ltup(ids, jset, r).update(y, id);
        if good(db, env, pv, ms, jset.update(y, true), t) {
            lemma_listed_ext(ids, jset, y, s1, n1, s2, n2, t);
        }
    }
}

pub proof fn lemma_push_sound<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, y: int, s1: Seq<usize>, n1: Seq<u32>, r: usize, id: u32)
    requires
        pairs_sound(db, env, pv, ms, jset, ids, y, s1, n1),
        good(db, env, pv, ms, jset.update(y, true), ltup(ids, jset, r as int).update(y, id)),
        forall|i: int| 0 <= i < s1.len() ==> s1[i] != r || n1[i] != id,
    ensures
        pairs_sound(db, env, pv, ms, jset, ids, y, s1.push(r), n1.push(id)),
        listed(ids, jset, y, s1.push(r), n1.push(id), ltup(ids, jset, r as int).update(y, id)),
        prefix_of(s1, s1.push(r)),
        prefix_of(n1, n1.push(id)),
{
    let s2 = s1.push(r);
    let n2 = n1.push(id);
    assert forall|i: int| 0 <= i < s2.len() implies good(db, env, pv, ms, jset.update(y, true), #[trigger] ext(ids, jset, y, s2, n2, i)) by {
        if i < s1.len() {
            assert(ext(ids, jset, y, s2, n2, i) == ext(ids, jset, y, s1, n1, i));
        }
    }
    assert forall|r1: int, r2: int| 0 <= r1 < r2 < s2.len() implies (#[trigger] s2[r1] != #[trigger] s2[r2] || n2[r1] != n2[r2]) by {
        if r2 < s1.len() {
            assert(s1[r1] != s1[r2] || n1[r1] != n1[r2]);
        } else {
            assert(s1[r1] != r || n1[r1] != id);
        }
    }
    assert(ext(ids, jset, y, s2, n2, s1.len() as int) == ltup(ids, jset, r as int).update(y, id));
}

pub fn fill_scratch(jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, r: usize, scratch: &mut Vec<u32>)
    requires
        ids@.len() == jset@.len(),
        forall|k: int| 0 <= k < ids@.len() && jset@[k] ==> (#[trigger] ids@[k])@.len() == cnt,
        r < cnt,
        scratch_ok(old(scratch)@, jset@),
    ensures
        final(scratch)@ == ltup(ids@, jset@, r as int),
        scratch_ok(final(scratch)@, jset@),
{
    let n = jset.len();
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            k <= n,
            ids@.len() == n,
            forall|k: int| 0 <= k < ids@.len() && jset@[k] ==> (#[trigger] ids@[k])@.len() == cnt,
            r < cnt,
            scratch_ok(scratch@, jset@),
            forall|k2: int| 0 <= k2 < k && jset@[k2] ==> #[trigger] scratch@[k2] == ids@[k2]@[r as int],
        decreases n - k,
    {
        if jset[k] {
            let v = ids[k][r];
            scratch.set(k, v);
        }
        k = k + 1;
    }
    assert(scratch@ =~= ltup(ids@, jset@, r as int));
}

pub proof fn lemma_keys_row_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, src: Seq<usize>, nid: Seq<u32>, r: int)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        0 <= r < cnt,
        forall|i: int| 0 <= i < cy.len() && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])) ==>
            id_done(db, env, pv, ms, jset, ids, y, src, nid, r, cy[i]),
    ensures
        row_done(db, env, pv, ms, jset, ids, y, src, nid, r),
{
    let t = ltup(ids, jset, r);
    assert forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset, ids, y, src, nid, r, id) by {
        let t2 = t.update(y, id);
        if good(db, env, pv, ms, jset.update(y, true), t2) {
            lemma_restrict_good(db, env, pv, ms, jset, y, t2);
            assert(t2[y] == id);
            assert(cand_ok(db, env, pv, ms, y, id));
            let i = choose|i: int| 0 <= i < cy.len() && cy[i] == id;
            lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
            assert(keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])));
        }
    }
}

pub proof fn lemma_skeys_iff<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, cy: Seq<u32>, keys: Seq<Vec<SVal<'a>>>, t: Seq<u32>, pvs: Seq<Val>, i: int)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        keys_conj(env, pv, ms, jset, y, ks),
        skeys_ok(db, env, y, cy, ks, keys),
        forall|i2: int| 0 <= i2 < cy.len() ==> cand_ok(db, env, pv, ms, y, #[trigger] cy[i2]),
        shaped(db, env.inputs@, jset, t),
        pvs == probe_vals(db, env, t, ks),
        all_hkind(pvs),
        no_null(pvs),
        0 <= i < cy.len(),
    ensures
        keys_true(db, env, pv, ks, t.update(y, cy[i])) == (skv(keys, i) == pvs),
        shaped(db, env.inputs@, jset.update(y, true), t.update(y, cy[i])),
{
    assert(cand_ok(db, env, pv, ms, y, cy[i]));
    assert(skv(keys, i) == build_vals(db, env, y, cy[i], ks) && all_hkind(skv(keys, i)));
    lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, cy[i]);
}

pub proof fn lemma_null_row_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, keys: Seq<Vec<SVal<'a>>>,
    src: Seq<usize>, nid: Seq<u32>, r: int, k: int)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        skeys_ok(db, env, y, cy, ks, keys),
        0 <= r < cnt,
        0 <= k < ks.len(),
        shaped(db, env.inputs@, jset, ltup(ids, jset, r)),
        env_row(db, env, ltup(ids, jset, r))[ks[k].pp as int] is Null,
    ensures
        row_done(db, env, pv, ms, jset, ids, y, src, nid, r),
{
    let t = ltup(ids, jset, r);
    let n = env.inputs@.len();
    assert forall|i: int| 0 <= i < cy.len() implies !#[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])) by {
        assert(cand_ok(db, env, pv, ms, y, cy[i]));
        assert(skv(keys, i) == build_vals(db, env, y, cy[i], ks) && all_hkind(skv(keys, i)));
        assert(hkind(skv(keys, i)[k]));
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        lemma_key_cand(db, env, pv, ms, jset, y, ks[k], t, cy[i]);
        assert(!conj_true(db, env, t.update(y, cy[i]), pv[ks[k].h as int]));
    }
    lemma_keys_row_done(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, src, nid, r);
}

pub fn skeys_match<'a>(keys: &Vec<Vec<SVal<'a>>>, i: usize, vs: &Vec<SVal<'a>>) -> (r: bool)
    requires
        keys@.len() == vs@.len(),
        forall|k: int| 0 <= k < keys@.len() ==> i < (#[trigger] keys@[k])@.len(),
    ensures r == (skv(keys@, i as int) == svals_view(vs@)),
{
    let nk = keys.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == keys@.len(),
            nk == vs@.len(),
            forall|k: int| 0 <= k < keys@.len() ==> i < (#[trigger] keys@[k])@.len(),
            k <= nk,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] keys@[k2]@[i as int]@ == vs@[k2]@,
        decreases nk - k,
    {
        if !sval_same(keys[k][i], vs[k]) {
            proof {
                assert(skv(keys@, i as int)[k as int] != svals_view(vs@)[k as int]);
            }
            return false;
        }
        k = k + 1;
    }
    proof { assert(skv(keys@, i as int) =~= svals_view(vs@)); }
    true
}

/// Probes the hash table with listed tuple `r`: outputs its good extensions by candidates of `y` (`false`: a
/// residual could not be evaluated, or a probe value is not of a hashable kind).
#[verifier::spinoff_prover]
pub fn probe_multi<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, r: usize, y: usize, cy: &Vec<u32>, resid: &Vec<usize>,
    ks: &Vec<JKey>, keys: &Vec<Vec<SVal<'a>>>, bk: &Vec<u32>, bmask: u64, head: &Vec<u32>, next: &Vec<u32>,
    pvals: &mut Vec<SVal<'a>>, scratch: &mut Vec<u32>, src: &mut Vec<usize>, nid: &mut Vec<u32>) -> (ok: bool)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@),
        skeys_ok(db, env, y as int, cy@, ks@, keys@),
        bk@.len() == cy@.len(),
        forall|i: int| 0 <= i < cy@.len() ==> #[trigger] bk@[i] == hbucket(key_tuple_hash(skv(keys@, i)), bmask),
        table_ok(bk@, bmask, head@, next@),
        old(pvals)@.len() == ks@.len(),
        r < cnt,
        scratch_ok(old(scratch)@, jset@),
        pairs_sound(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@),
        forall|i: int| 0 <= i < old(src)@.len() ==> (#[trigger] old(src)@[i]) < r,
    ensures
        scratch_ok(final(scratch)@, jset@),
        final(pvals)@.len() == ks@.len(),
        ok ==> probe_post(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@, final(src)@,
            final(nid)@, r as int),
{
    let ghost pv = conj_views(conjs@);
    let ghost t = ltup(ids@, jset@, r as int);
    fill_scratch(jset, ids, cnt, r, scratch);
    proof {
        assert(good(db, env, pv, ms, jset@, t));
        lemma_good_shaped(db, env, pv, ms, jset@, t);
    }
    let ghost s0 = src@;
    let ghost n0 = nid@;
    let ghost pvs = probe_vals(db, env, t, ks@);
    let nk = ks.len();
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            k <= nk,
            pvals@.len() == nk,
            env_ok(env, db),
            scratch@ == t,
            scratch_ok(scratch@, jset@),
            tuple_ok(db, env.inputs@, t),
            t == ltup(ids@, jset@, r as int),
            shaped(db, env.inputs@, jset@, t),
            r < cnt,
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@),
            skeys_ok(db, env, y as int, cy@, ks@, keys@),
            src@ == s0,
            nid@ == n0,
            s0 == old(src)@,
            n0 == old(nid)@,
            pv == conj_views(conjs@),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            pvs == probe_vals(db, env, t, ks@),
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] pvals@[k2])@ == pvs[k2] && hkind(pvs[k2]) && !(pvs[k2] is Null),
        decreases nk - k,
    {
        let v = match read_col(env, scratch, ks[k].pp, Ghost(db)) {
            Some(v) => v,
            None => { return false; },
        };
        match v {
            SVal::Null => {
                proof {
                    lemma_null_row_done(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@, keys@,
                        src@, nid@, r as int, k as int);
                    assert(prefix_of(s0, src@));
                    assert(prefix_of(n0, nid@));
                }
                return true;
            },
            SVal::Int(_) => {},
            SVal::Date(_) => {},
            SVal::Text(_) => {},
            _ => { return false; },
        }
        let ghost pv0 = pvals@;
        pvals.set(k, v);
        proof {
            assert(v@ == pvs[k as int]);
            assert(hkind(pvs[k as int]) && !(pvs[k as int] is Null));
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] pvals@[k2])@ == pvs[k2] && hkind(pvs[k2]) && !(pvs[k2] is Null) by {
                if k2 < k {
                    assert(pvals@[k2] == pv0[k2]);
                } else {
                    assert(pvals@[k2] == v);
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert(svals_view(pvals@) =~= pvs);
        assert(all_hkind(pvs));
        assert(no_null(pvs));
    }
    let hv = hash_svals(pvals);
    let b = bucket_of(hv, bmask) as usize;
    let ghost bi = b as int;
    proof {
        // A candidate whose keys are `True` lies in the probe bucket.
        assert forall|i: int| 0 <= i < cy@.len() && #[trigger] keys_true(db, env, pv, ks@, t.update(y as int, cy@[i]))
            implies bk@[i] as int == bi by {
            lemma_skeys_iff(db, env, pv, ms, jset@, y as int, ks@, cy@, keys@, t, pvs, i);
        }
    }
    let mut cur: u32 = head[b];
    let m = cy.len();
    while cur != CHAIN_END
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@),
            skeys_ok(db, env, y as int, cy@, ks@, keys@),
            bk@.len() == m,
            table_ok(bk@, bmask, head@, next@),
            m == cy@.len(),
            r < cnt,
            t == ltup(ids@, jset@, r as int),
            shaped(db, env.inputs@, jset@, t),
            scratch@ == t,
            scratch_ok(scratch@, jset@),
            pvals@.len() == ks@.len(),
            pvs == probe_vals(db, env, t, ks@),
            svals_view(pvals@) == pvs,
            all_hkind(pvs),
            no_null(pvs),
            0 <= bi <= bmask,
            cur != CHAIN_END ==> cur < m && bk@[cur as int] as int == bi,
            forall|i: int| 0 <= i < m && #[trigger] bk@[i] as int == bi && (cur == CHAIN_END || i > cur) ==>
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, cy@[i]),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            prefix_of(s0, src@),
            prefix_of(n0, nid@),
            forall|i: int| 0 <= i < s0.len() ==> (#[trigger] s0[i]) < r,
            forall|i: int| s0.len() <= i < src@.len() ==> #[trigger] src@[i] == r,
            src@.len() == nid@.len(),
            cur != CHAIN_END ==> forall|i: int| s0.len() <= i < nid@.len() ==> #[trigger] nid@[i] > cy@[cur as int],
        decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
    {
        let i = cur as usize;
        let ghost s1 = src@;
        let ghost n1 = nid@;
        let id = cy[i];
        let ghost t2 = t.update(y as int, id);
        proof {
            lemma_skeys_iff(db, env, pv, ms, jset@, y as int, ks@, cy@, keys@, t, pvs, i as int);
            lemma_shaped_ok(db, env.inputs@, jset@.update(y as int, true), t2);
            assert(cand_ok(db, env, pv, ms, y as int, id));
        }
        if skeys_match(keys, i, pvals) {
            scratch.set(y, id);
            proof { assert(scratch@ =~= t2); }
            let res = all_true_at(env, conjs, subs, resid, scratch, Ghost(db));
            scratch.set(y, NULL_ID);
            proof { assert(scratch@ =~= t); }
            match res {
                None => { return false; },
                Some(all) => {
                    if all {
                        proof {
                            lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks@, resid@);
                            assert forall|i2: int| 0 <= i2 < s1.len() implies s1[i2] != r || n1[i2] != id by {
                                if i2 >= s0.len() {
                                    assert(s1[i2] == r && (cur != CHAIN_END ==> n1[i2] > cy@[cur as int]));
                                } else {
                                    assert(s1[i2] == s0[i2]);
                                }
                            }
                            lemma_push_sound(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r, id);
                        }
                        src.push(r);
                        nid.push(id);
                    } else {
                        proof {
                            if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                                assert forall|q: int| 0 <= q < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[q] as int]) by {
                                    lemma_good_conj(db, env, pv, ms, jset@.update(y as int, true), t2, resid@[q] as int);
                                }
                            }
                        }
                    }
                },
            }
        } else {
            proof {
                if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                    lemma_good_keys(db, env, pv, ms, jset@, y as int, ks@, t2);
                }
            }
        }
        proof {
            assert(id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id));
            assert(prefix_of(s1, src@) && prefix_of(n1, nid@));
            assert forall|i2: int| 0 <= i2 < m && #[trigger] bk@[i2] as int == bi && i2 > cur implies
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, cy@[i2]) by {
                assert(id_done(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r as int, cy@[i2]));
                let tt = ltup(ids@, jset@, r as int).update(y as int, cy@[i2]);
                if good(db, env, pv, ms, jset@.update(y as int, true), tt) {
                    lemma_listed_ext(ids@, jset@, y as int, s1, n1, src@, nid@, tt);
                }
            }
        }
        let nx = next[i];
        proof {
            if nx != CHAIN_END {
                assert(nx < i);
                assert(cy@[nx as int] < cy@[i as int]);
            }
            assert forall|i2: int| 0 <= i2 < m && #[trigger] bk@[i2] as int == bi && (nx == CHAIN_END || i2 > nx) implies
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, cy@[i2]) by {
                if i2 > i {
                } else if i2 == i {
                } else {
                    assert(bk@[i2] != bk@[i as int]);
                }
            }
            assert forall|i2: int| s0.len() <= i2 < src@.len() implies #[trigger] src@[i2] == r by {
                if i2 < s1.len() {
                    assert(prefix_of(s1, src@));
                    assert(src@[i2] == s1[i2]);
                }
            }
            if nx != CHAIN_END {
                assert forall|i2: int| s0.len() <= i2 < nid@.len() implies #[trigger] nid@[i2] > cy@[nx as int] by {
                    if i2 < n1.len() {
                        assert(prefix_of(n1, nid@));
                        assert(nid@[i2] == n1[i2]);
                        assert(n1[i2] > cy@[i as int]);
                    } else {
                        assert(nid@[i2] == id);
                    }
                }
            }
        }
        cur = nx;
    }
    proof {
        assert forall|i: int| 0 <= i < cy@.len() && #[trigger] keys_true(db, env, pv, ks@, ltup(ids@, jset@, r as int).update(y as int, cy@[i]))
            implies id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, cy@[i]) by {
            assert(bk@[i] as int == bi);
        }
        lemma_keys_row_done(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@, src@, nid@, r as int);
    }
    true
}

/// Cross step for listed tuple `r`: outputs its good extensions by every candidate of `y` (`false`: a residual
/// could not be evaluated).
pub fn probe_cross<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, r: usize, y: usize, cy: &Vec<u32>, resid: &Vec<usize>,
    Ghost(ks): Ghost<Seq<JKey>>, scratch: &mut Vec<u32>, src: &mut Vec<usize>, nid: &mut Vec<u32>) -> (ok: bool)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@),
        ks.len() == 0,
        r < cnt,
        scratch_ok(old(scratch)@, jset@),
        pairs_sound(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@),
        forall|i: int| 0 <= i < old(src)@.len() ==> (#[trigger] old(src)@[i]) < r,
    ensures
        scratch_ok(final(scratch)@, jset@),
        ok ==> probe_post(db, env, conj_views(conjs@), ms, jset@, ids@, y as int, old(src)@, old(nid)@, final(src)@,
            final(nid)@, r as int),
{
    let ghost pv = conj_views(conjs@);
    let ghost t = ltup(ids@, jset@, r as int);
    fill_scratch(jset, ids, cnt, r, scratch);
    proof {
        assert(good(db, env, pv, ms, jset@, t));
        lemma_good_shaped(db, env, pv, ms, jset@, t);
    }
    let ghost s0 = src@;
    let ghost n0 = nid@;
    let m = cy.len();
    let mut i: usize = 0;
    while i < m
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@),
            ks.len() == 0,
            m == cy@.len(),
            i <= m,
            r < cnt,
            t == ltup(ids@, jset@, r as int),
            shaped(db, env.inputs@, jset@, t),
            scratch@ == t,
            scratch_ok(scratch@, jset@),
            forall|i2: int| 0 <= i2 < i ==> id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, #[trigger] cy@[i2]),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            prefix_of(s0, src@),
            prefix_of(n0, nid@),
            forall|i: int| 0 <= i < s0.len() ==> (#[trigger] s0[i]) < r,
            forall|i2: int| s0.len() <= i2 < src@.len() ==> #[trigger] src@[i2] == r,
            src@.len() == nid@.len(),
            i < m ==> forall|i2: int| s0.len() <= i2 < nid@.len() ==> #[trigger] nid@[i2] < cy@[i as int],
        decreases m - i,
    {
        let ghost s1 = src@;
        let ghost n1 = nid@;
        let id = cy[i];
        let ghost t2 = t.update(y as int, id);
        proof {
            assert(cand_ok(db, env, pv, ms, y as int, id));
            lemma_cand_lt(db, env, pv, ms, y as int, id);
            assert(shaped(db, env.inputs@, jset@.update(y as int, true), t2));
            lemma_shaped_ok(db, env.inputs@, jset@.update(y as int, true), t2);
        }
        scratch.set(y, id);
        proof { assert(scratch@ =~= t2); }
        let res = all_true_at(env, conjs, subs, resid, scratch, Ghost(db));
        scratch.set(y, NULL_ID);
        proof { assert(scratch@ =~= t); }
        match res {
            None => { return false; },
            Some(all) => {
                if all {
                    proof {
                        assert(keys_true(db, env, pv, ks, t.update(y as int, id)));
                        lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks, resid@);
                        assert forall|i2: int| 0 <= i2 < s1.len() implies s1[i2] != r || n1[i2] != id by {
                            if i2 >= s0.len() {
                                assert(s1[i2] == r);
                                assert(n1[i2] < cy@[i as int]);
                            } else {
                                assert(s1[i2] == s0[i2]);
                            }
                        }
                        lemma_push_sound(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r, id);
                    }
                    src.push(r);
                    nid.push(id);
                } else {
                    proof {
                        if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                            assert forall|q: int| 0 <= q < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[q] as int]) by {
                                lemma_good_conj(db, env, pv, ms, jset@.update(y as int, true), t2, resid@[q] as int);
                            }
                        }
                    }
                }
            },
        }
        proof {
            assert(id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id));
            assert(prefix_of(s1, src@) && prefix_of(n1, nid@));
            assert forall|i2: int| 0 <= i2 < i + 1 implies
                id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, #[trigger] cy@[i2]) by {
                if i2 < i {
                    assert(id_done(db, env, pv, ms, jset@, ids@, y as int, s1, n1, r as int, cy@[i2]));
                    let tt = ltup(ids@, jset@, r as int).update(y as int, cy@[i2]);
                    if good(db, env, pv, ms, jset@.update(y as int, true), tt) {
                        lemma_listed_ext(ids@, jset@, y as int, s1, n1, src@, nid@, tt);
                    }
                }
            }
            if i + 1 < m {
                assert(cy@[i as int] < cy@[i + 1]);
            }
            assert forall|i2: int| s0.len() <= i2 < src@.len() implies #[trigger] src@[i2] == r by {
                if i2 < s1.len() {
                    assert(prefix_of(s1, src@));
                    assert(src@[i2] == s1[i2]);
                }
            }
            if i + 1 < m {
                assert forall|i2: int| s0.len() <= i2 < nid@.len() implies #[trigger] nid@[i2] < cy@[i + 1] by {
                    if i2 < n1.len() {
                        assert(prefix_of(n1, nid@));
                        assert(nid@[i2] == n1[i2]);
                        assert(n1[i2] < cy@[i as int]);
                    } else {
                        assert(nid@[i2] == id);
                    }
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|id: u32| #[trigger] id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, id) by {
            let t2 = t.update(y as int, id);
            if good(db, env, pv, ms, jset@.update(y as int, true), t2) {
                lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
                assert(t2[y as int] == id);
                assert(cand_ok(db, env, pv, ms, y as int, id));
                let i2 = choose|i2: int| 0 <= i2 < cy@.len() && cy@[i2] == id;
                assert(id_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r as int, cy@[i2]));
            }
        }
    }
    true
}

pub proof fn lemma_step_complete<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, src: Seq<usize>, nid: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        forall|r0: int| 0 <= r0 < cnt ==> row_done(db, env, pv, ms, jset, ids, y, src, nid, r0),
    ensures
        forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset.update(y, true), t) ==> listed(ids, jset, y, src, nid, t),
{
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset.update(y, true), t) implies listed(ids, jset, y, src, nid, t) by {
        lemma_restrict_good(db, env, pv, ms, jset, y, t);
        let t0 = t.update(y, NULL_ID);
        assert(good(db, env, pv, ms, jset, t0));
        let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids, jset, r0) == t0;
        assert(row_done(db, env, pv, ms, jset, ids, y, src, nid, r0));
        assert(id_done(db, env, pv, ms, jset, ids, y, src, nid, r0, t[y]));
    }
}

/// One join step adding input `y`: a hash join on the keys `ks` (none: a cross product), keeping the pairs on which
/// the residuals are `True`.
pub fn join_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, cy: &Vec<u32>, resid: &Vec<usize>,
    ks: &Vec<JKey>, keys: &Vec<Vec<SVal<'a>>>, bk: &Vec<u32>, bmask: u64, head: &Vec<u32>, next: &Vec<u32>)
    -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@),
        ks@.len() > 0 ==> skeys_ok(db, env, y as int, cy@, ks@, keys@),
        ks@.len() > 0 ==> bk@.len() == cy@.len(),
        ks@.len() > 0 ==> forall|i: int| 0 <= i < cy@.len() ==> #[trigger] bk@[i] == hbucket(key_tuple_hash(skv(keys@, i)), bmask),
        ks@.len() > 0 ==> table_ok(bk@, bmask, head@, next@),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    let ghost pv = conj_views(conjs@);
    let n = jset.len();
    let hashed = ks.len() > 0;
    let mut scratch = null_ids(n);
    let mut pvals: Vec<SVal<'a>> = Vec::with_capacity(ks.len());
    let mut k: usize = 0;
    while k < ks.len()
        invariant k <= ks@.len(), pvals@.len() == k,
        decreases ks@.len() - k,
    {
        pvals.push(SVal::Null);
        k = k + 1;
    }
    let mut src: Vec<usize> = Vec::new();
    let mut nid: Vec<u32> = Vec::new();
    let mut r: usize = 0;
    while r < cnt
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@),
            hashed == (ks@.len() > 0),
            hashed ==> skeys_ok(db, env, y as int, cy@, ks@, keys@),
            hashed ==> bk@.len() == cy@.len(),
            hashed ==> forall|i: int| 0 <= i < cy@.len() ==> #[trigger] bk@[i] == hbucket(key_tuple_hash(skv(keys@, i)), bmask),
            hashed ==> table_ok(bk@, bmask, head@, next@),
            pvals@.len() == ks@.len(),
            r <= cnt,
            scratch_ok(scratch@, jset@),
            pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src@, nid@),
            forall|i: int| 0 <= i < src@.len() ==> (#[trigger] src@[i]) < r,
            forall|r0: int| 0 <= r0 < r ==> #[trigger] row_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r0),
        decreases cnt - r,
    {
        let ghost s0 = src@;
        let ghost n0 = nid@;
        let ok = if hashed {
            probe_multi(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, r, y, cy, resid, ks, keys, bk, bmask, head, next,
                &mut pvals, &mut scratch, &mut src, &mut nid)
        } else {
            probe_cross(env, conjs, subs, Ghost(db), Ghost(ms), jset, ids, cnt, r, y, cy, resid, Ghost(ks@), &mut scratch, &mut src, &mut nid)
        };
        if !ok {
            return None;
        }
        proof {
            assert forall|r0: int| 0 <= r0 < r + 1 implies #[trigger] row_done(db, env, pv, ms, jset@, ids@, y as int, src@, nid@, r0) by {
                if r0 < r {
                    lemma_row_done_ext(db, env, pv, ms, jset@, ids@, y as int, s0, n0, src@, nid@, r0);
                }
            }
            assert forall|i: int| 0 <= i < src@.len() implies (#[trigger] src@[i]) < r + 1 by {
                if i < s0.len() {
                    assert(src@[i] == s0[i]);
                }
            }
        }
        r = r + 1;
    }
    proof {
        lemma_step_complete(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks@, resid@, src@, nid@);
    }
    Some((src, nid))
}

pub proof fn lemma_gather_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, src: Seq<usize>, nid: Seq<u32>, out: Seq<Vec<u32>>)
    requires
        list_exact(db, env, pv, ms, jset, ids, cnt),
        0 <= y < jset.len(),
        !jset[y],
        pairs_exact(db, env, pv, ms, jset, ids, cnt, y, src, nid),
        out.len() == jset.len(),
        forall|k: int| 0 <= k < out.len() && jset.update(y, true)[k] ==> (#[trigger] out[k])@.len() == src.len(),
        forall|r: int| 0 <= r < src.len() ==> #[trigger] ltup(out, jset.update(y, true), r) == ext(ids, jset, y, src, nid, r),
    ensures
        list_exact(db, env, pv, ms, jset.update(y, true), out, src.len()),
{
    let j2 = jset.update(y, true);
    assert forall|r: int| 0 <= r < src.len() implies good(db, env, pv, ms, j2, #[trigger] ltup(out, j2, r)) by {
        assert(good(db, env, pv, ms, j2, ext(ids, jset, y, src, nid, r)));
    }
    assert forall|r1: int, r2: int| 0 <= r1 < src.len() && 0 <= r2 < src.len() && r1 != r2 implies
        #[trigger] ltup(out, j2, r1) != #[trigger] ltup(out, j2, r2) by {
        let e1 = ext(ids, jset, y, src, nid, r1);
        let e2 = ext(ids, jset, y, src, nid, r2);
        if r1 < r2 {
            assert(src[r1] != src[r2] || nid[r1] != nid[r2]);
        } else {
            assert(src[r2] != src[r1] || nid[r2] != nid[r1]);
        }
        if e1 == e2 {
            assert(e1[y] == nid[r1] && e2[y] == nid[r2]);
            let a = ltup(ids, jset, src[r1] as int);
            let b = ltup(ids, jset, src[r2] as int);
            assert(a =~= b) by {
                assert forall|k: int| 0 <= k < a.len() implies a[k] == b[k] by {
                    if k != y {
                        assert(e1[k] == a[k] && e2[k] == b[k]);
                    }
                }
            }
            assert(src[r1] < cnt && src[r2] < cnt);
        }
    }
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t) implies
        exists|r: int| 0 <= r < src.len() && ltup(out, j2, r) == t by {
        assert(listed(ids, jset, y, src, nid, t));
        let r = choose|r: int| 0 <= r < src.len() && ext(ids, jset, y, src, nid, r) == t;
        assert(ltup(out, j2, r) == t);
    }
}

// ------------------------------------------------------------------------------------------- integer keys

/// An integer key column of a base table (a date column as its stored day numbers), or the codes of a sorted
/// dictionary column with its dictionary (`offs`, `bytes`): code `d` below the entry count is entry `d`, the entry
/// count is NULL. Codes of two dictionaries are different integer spaces: a hash step translates the build side's
/// codes into the probe side's (`agent::joins::hash_join_keys`), an index step takes integer columns only (`kc_int`). `N32`: a
/// nullable 32-bit integer (or date) column with its validity bytes, a NULL row read as `i64::MIN`.
#[derive(Clone, Copy)]
pub enum KCol {
    I32(&'static [i32]),
    I64(&'static [i64]),
    D8(&'static [u8], &'static [u64], &'static [u8]),
    D16(&'static [u16], &'static [u64], &'static [u8]),
    D32(&'static [u32], &'static [u64], &'static [u8]),
    N32(&'static [i32], &'static [u8]),
}

pub open spec fn kcol_len(c: KCol) -> int {
    match c {
        KCol::I32(v) => v@.len() as int,
        KCol::I64(v) => v@.len() as int,
        KCol::D8(v, _, _) => v@.len() as int,
        KCol::D16(v, _, _) => v@.len() as int,
        KCol::D32(v, _, _) => v@.len() as int,
        KCol::N32(v, f) => if v@.len() <= f@.len() { v@.len() as int } else { f@.len() as int },
    }
}

pub open spec fn kcol_at(c: KCol, j: int) -> i64 {
    match c {
        KCol::I32(v) => v@[j] as i64,
        KCol::I64(v) => v@[j],
        KCol::D8(v, _, _) => v@[j] as i64,
        KCol::D16(v, _, _) => v@[j] as i64,
        KCol::D32(v, _, _) => v@[j] as i64,
        KCol::N32(v, f) => if f@[j] == 0 { i64::MIN } else { v@[j] as i64 },
    }
}

#[inline(always)]
pub fn kcol_get(c: &KCol, j: usize) -> (r: i64)
    requires j < kcol_len(*c),
    ensures r == kcol_at(*c, j as int),
    no_unwind
{
    match c {
        KCol::I32(v) => v[j] as i64,
        KCol::I64(v) => v[j],
        KCol::D8(v, _, _) => v[j] as i64,
        KCol::D16(v, _, _) => v[j] as i64,
        KCol::D32(v, _, _) => v[j] as i64,
        KCol::N32(v, f) => if f[j] == 0 { i64::MIN } else { v[j] as i64 },
    }
}

pub fn kcol_len_exec(c: &KCol) -> (r: usize)
    ensures r == kcol_len(*c),
{
    match c {
        KCol::I32(v) => v.len(),
        KCol::I64(v) => v.len(),
        KCol::D8(v, _, _) => v.len(),
        KCol::D16(v, _, _) => v.len(),
        KCol::D32(v, _, _) => v.len(),
        KCol::N32(v, f) => if v.len() <= f.len() { v.len() } else { f.len() },
    }
}

pub open spec fn kc_int(c: KCol) -> bool {
    c is I32 || c is I64
}

pub fn kc_is_int(c: &KCol) -> (r: bool)
    ensures r == kc_int(*c),
{
    match c {
        KCol::I32(_) => true,
        KCol::I64(_) => true,
        _ => false,
    }
}

pub open spec fn kc_dk(c: KCol) -> bool {
    c is D8 || c is D16 || c is D32
}

pub fn kc_is_dk(c: &KCol) -> (r: bool)
    ensures r == kc_dk(*c),
{
    match c {
        KCol::D8(..) => true,
        KCol::D16(..) => true,
        KCol::D32(..) => true,
        _ => false,
    }
}

pub open spec fn kc_n32(c: KCol) -> bool {
    c is I32 || c is N32
}

/// Two key columns whose keys a hash step can compare: integer columns, code columns, or 32-bit integer columns at
/// least one of which is nullable.
pub open spec fn kc_compat(pc: KCol, bc: KCol) -> bool {
    (kc_int(pc) && kc_int(bc)) || (kc_dk(pc) && kc_dk(bc)) || (kc_n32(pc) && kc_n32(bc))
}

pub fn kc_compat_exec(pc: &KCol, bc: &KCol) -> (r: bool)
    ensures r == kc_compat(*pc, *bc),
{
    let n1 = match pc { KCol::I32(_) => true, KCol::N32(..) => true, _ => false };
    let n2 = match bc { KCol::I32(_) => true, KCol::N32(..) => true, _ => false };
    (kc_is_int(pc) && kc_is_int(bc)) || (kc_is_dk(pc) && kc_is_dk(bc)) || (n1 && n2)
}

pub open spec fn kc_offs(c: KCol) -> Seq<u64> {
    match c {
        KCol::D8(_, o, _) => o@,
        KCol::D16(_, o, _) => o@,
        KCol::D32(_, o, _) => o@,
        _ => Seq::empty(),
    }
}

pub open spec fn kc_bytes(c: KCol) -> Seq<u8> {
    match c {
        KCol::D8(_, _, b) => b@,
        KCol::D16(_, _, b) => b@,
        KCol::D32(_, _, b) => b@,
        _ => Seq::empty(),
    }
}

/// The entry count of a code column's dictionary (its NULL code).
pub open spec fn kc_count(c: KCol) -> int {
    kc_offs(c).len() - 1
}

/// The SQL value of an integer key: the integer, or (a date column) the date of the stored day number.
pub open spec fn fam_val(date: bool, x: i64) -> Val {
    if date { Val::Date(x as int - 10957) } else { Val::Int(x as int) }
}

/// The SQL value of key `x` of column `c`: `fam_val` for integer columns; for code columns entry `x` of the
/// dictionary, NULL for any other code.
pub open spec fn kc_val(c: KCol, date: bool, x: i64) -> Val {
    if kc_int(c) {
        fam_val(date, x)
    } else if kc_dk(c) {
        if 0 <= x < kc_count(c) {
            Val::Text(crate::agent::storage_access::base_tables::dk_entry(kc_offs(c), kc_bytes(c), x as int))
        } else {
            Val::Null
        }
    } else if x == i64::MIN {
        Val::Null
    } else {
        fam_val(date, x)
    }
}

/// The keys a column can hold: a 32-bit integer (or `i64::MIN`, NULL, when nullable), any 64-bit integer, or a code
/// up to the entry count.
pub open spec fn kc_range(c: KCol, x: i64) -> bool {
    match c {
        KCol::I32(_) => i32::MIN <= x <= i32::MAX,
        KCol::N32(..) => x == i64::MIN || i32::MIN <= x <= i32::MAX,
        KCol::I64(_) => true,
        _ => 0 <= x <= kc_count(c),
    }
}

pub open spec fn kc_dict(c: KCol) -> bool {
    kc_dk(c) ==> crate::agent::storage_access::base_tables::dk_dict_wf(kc_offs(c), kc_bytes(c)) && kc_offs(c).len() <= 0xffff_ffff
}

/// `kc` reads the stored column `tc` as integer keys (`date`: a date column), or as dictionary codes.
pub open spec fn kcol_of(tc: TCol, kc: KCol, date: bool) -> bool {
    match tc {
        TCol::I32(a) => !date && kc == KCol::I32(a),
        TCol::I64(a) => !date && kc == KCol::I64(a),
        TCol::Date(a) => date && kc == KCol::I32(a),
        TCol::Dk { codes, offs, bytes } => !date && offs@.len() <= 0xffff_ffff && match codes {
            crate::agent::storage_access::base_tables::Codes::U8(v) => kc == KCol::D8(v, offs, bytes),
            crate::agent::storage_access::base_tables::Codes::U16(v) => kc == KCol::D16(v, offs, bytes),
            crate::agent::storage_access::base_tables::Codes::U32(v) => kc == KCol::D32(v, offs, bytes),
            crate::agent::storage_access::base_tables::Codes::U64(_) => false,
        },
        TCol::Nul(s, valid) => match s {
            crate::flat_tables::ColumnSlice::Int32(v) => !date && kc == KCol::N32(v, valid),
            crate::flat_tables::ColumnSlice::Date(v) => date && kc == KCol::N32(v, valid),
            _ => false,
        },
        _ => false,
    }
}

pub proof fn lemma_kcol_val(tc: TCol, kc: KCol, date: bool, n: int, j: int)
    requires kcol_of(tc, kc, date), tcol_wf(tc, n), 0 <= j < n,
    ensures
        kcol_len(kc) == n,
        tcol_value(tc, j) == kc_val(kc, date, kcol_at(kc, j)),
        kc_int(kc) ==> tcol_value(tc, j) == fam_val(date, kcol_at(kc, j)),
        kc_range(kc, kcol_at(kc, j)),
        kc_dict(kc),
        kc_dk(kc) ==> !date,
{
    match tc {
        TCol::Dk { codes, offs, bytes } => {
            crate::agent::storage_access::base_tables::lemma_dk_wf(codes, offs@, bytes@, n);
            crate::agent::storage_access::base_tables::lemma_dk_value(codes, offs@, bytes@, j);
            assert(crate::agent::storage_access::base_tables::codes_at(codes, j) <= offs@.len() - 1);
            assert(crate::agent::storage_access::base_tables::codes_at(codes, j) == kcol_at(kc, j) as int);
        },
        TCol::Nul(s, valid) => {
            crate::agent::storage_access::base_tables::lemma_nul_wf(s, valid@, n);
            crate::agent::storage_access::base_tables::lemma_nul_value(s, valid@, j);
        },
        _ => {},
    }
}

/// Position `pos` of the environment row is a column of a base input that `kc` reads as integer keys.
pub open spec fn tpos_ok<'a, 'b>(env: &Env<'a, 'b>, pos: int, kc: KCol, date: bool) -> bool {
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    &&& c0 <= pos < c0 + env.posmap@.len()
    &&& env.inputs@[xi] is Base
    &&& env.tabs.rows@[env.inputs@[xi]->Base_0 as int] > 0
    &&& kcol_of(env.tabs.cols@[env.inputs@[xi]->Base_0 as int][c], kc, date)
}

pub proof fn lemma_tpos_dict<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, kc: KCol, date: bool)
    requires
        env_ok(env, db),
        tpos_ok(env, pos, kc, date),
    ensures
        kc_dict(kc),
        kc_dk(kc) ==> !date,
        kcol_len(kc) == input_len(db, &env.inputs@[env.posmap@[pos - env.ctx@.len()].0 as int]),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    let tt = env.inputs@[xi]->Base_0 as int;
    assert(tt < TABLE_COUNT);
    assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
    assert(env.tabs.rows@[tt] > 0);
    assert(c < table_width(tt));
    let col = env.tabs.cols@[tt][c];
    assert(tcol_wf(col, env.tabs.rows@[tt] as int));
    lemma_kcol_val(col, kc, date, env.tabs.rows@[tt] as int, 0);
}

pub proof fn lemma_tpos_val<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, pos: int, kc: KCol, date: bool)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t),
        tpos_ok(env, pos, kc, date),
        t[env.posmap@[pos - env.ctx@.len()].0 as int] != NULL_ID,
    ensures
        kcol_len(kc) == input_len(db, &env.inputs@[env.posmap@[pos - env.ctx@.len()].0 as int]),
        env_row(db, env, t)[pos] == kc_val(kc, date, kcol_at(kc, t[env.posmap@[pos - env.ctx@.len()].0 as int] as int)),
        kc_int(kc) ==> env_row(db, env, t)[pos] == fam_val(date, kcol_at(kc, t[env.posmap@[pos - env.ctx@.len()].0 as int] as int)),
        kc_range(kc, kcol_at(kc, t[env.posmap@[pos - env.ctx@.len()].0 as int] as int)),
        kc_dict(kc),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    lemma_env_col(db, env, t, pos);
    let id = t[xi];
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    let tt = env.inputs@[xi]->Base_0 as int;
    assert(tt < TABLE_COUNT);
    assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
    assert(id < input_len(db, &env.inputs@[xi]));
    assert(env.tabs.rows@[tt] > 0);
    assert(c < table_width(tt));
    let col = env.tabs.cols@[tt][c];
    assert(tcol_wf(col, env.tabs.rows@[tt] as int));
    assert(db.tables[tt][id as int][c] == tcol_value(col, id as int));
    lemma_kcol_val(col, kc, date, env.tabs.rows@[tt] as int, id as int);
    assert(slot_row(db, &env.inputs@[xi], id) == db.tables[tt][id as int]);
}

/// The key column of position `pos`, if it is an integer or date column of a non-empty base input.
pub fn typed_pos<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<(KCol, bool)>)
    requires env_ok(env, db),
    ensures r matches Some(p) ==> tpos_ok(env, pos as int, p.0, p.1) && kc_int(p.0),
{
    match key_pos(env, pos, Ghost(db)) {
        Some((kc, d)) => if kc_is_int(&kc) { Some((kc, d)) } else { None },
        None => None,
    }
}

/// The key column of position `pos`, if it is an integer, date or dictionary-code column of a non-empty base input.
pub fn key_pos<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<(KCol, bool)>)
    requires env_ok(env, db),
    ensures r matches Some(p) ==> tpos_ok(env, pos as int, p.0, p.1),
{
    let c0 = env.ctx.len();
    if pos < c0 || pos - c0 >= env.posmap.len() {
        return None;
    }
    let (xi, c) = env.posmap[pos - c0];
    proof {
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(env.posmap@[pos - c0] == (xi, c));
        assert(xi < env.inputs@.len());
        assert(c < input_width(&env.inputs@[xi as int]));
        assert(input_wf(db, &env.inputs@[xi as int]));
    }
    match &env.inputs[xi] {
        Input::Base(t) => {
            let t = *t;
            proof {
                assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, t as int));
            }
            if env.tabs.rows[t] == 0 {
                return None;
            }
            match &env.tabs.cols[t][c] {
                TCol::I32(v) => Some((KCol::I32(*v), false)),
                TCol::I64(v) => Some((KCol::I64(*v), false)),
                TCol::Date(v) => Some((KCol::I32(*v), true)),
                TCol::Dk { codes, offs, bytes } => if offs.len() > 0xffff_ffff {
                    None
                } else {
                    match codes {
                        crate::agent::storage_access::base_tables::Codes::U8(v) => Some((KCol::D8(*v, *offs, *bytes), false)),
                        crate::agent::storage_access::base_tables::Codes::U16(v) => Some((KCol::D16(*v, *offs, *bytes), false)),
                        crate::agent::storage_access::base_tables::Codes::U32(v) => Some((KCol::D32(*v, *offs, *bytes), false)),
                        crate::agent::storage_access::base_tables::Codes::U64(_) => None,
                    }
                },
                TCol::Nul(s, valid) => match s {
                    crate::flat_tables::ColumnSlice::Int32(v) => Some((KCol::N32(*v, *valid), false)),
                    crate::flat_tables::ColumnSlice::Date(v) => Some((KCol::N32(*v, *valid), true)),
                    _ => None,
                },
                _ => None,
            }
        },
        Input::Mat(_) => None,
    }
}

/// The read-only state of an integer-key probe (shared by the probe tasks): the chained hash table over the build
/// keys and, per key, the probe column and the joined input whose ids index it.
pub struct IProbe {
    pub nk: usize,
    pub m: usize,
    pub cnt: usize,
    pub bmask: u64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    /// `bkeys[k][i]`: key `k` of build entry `i`.
    pub bkeys: Vec<Vec<i64>>,
    pub pcols: Vec<KCol>,
    /// `plens[k]`: the length of `pcols[k]` (slice lengths are not `no_unwind`).
    pub plens: Vec<usize>,
    /// `px[k]`: the joined input whose ids index `pcols[k]`.
    pub px: Vec<usize>,
}

pub open spec fn ikv(p: IProbe, i: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| p.bkeys@[k]@[i])
}

pub open spec fn ipk(p: IProbe, ids: Seq<Vec<u32>>, r: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.pcols@[k], ids[p.px@[k] as int]@[r] as int))
}

pub open spec fn ihash(xs: Seq<i64>) -> u64
    decreases xs.len(),
{
    if xs.len() == 0 { HSEED } else { mix64(ihash(xs.drop_last()), xs.last() as u64) }
}

pub open spec fn ibk(p: IProbe) -> Seq<u32> {
    Seq::new(p.m as nat, |i: int| hbucket(ihash(ikv(p, i)), p.bmask))
}

pub open spec fn imatch(p: IProbe, ids: Seq<Vec<u32>>, r: int, i: int) -> bool {
    ipk(p, ids, r) == ikv(p, i)
}

pub open spec fn iprobe_wf(p: IProbe, ids: Seq<Vec<u32>>) -> bool {
    &&& p.bkeys@.len() == p.nk
    &&& p.pcols@.len() == p.nk
    &&& p.plens@.len() == p.nk
    &&& p.px@.len() == p.nk
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.bkeys@[k])@.len() == p.m
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.plens@[k] as int == kcol_len(p.pcols@[k])
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.px@[k]) < ids.len() && ids[p.px@[k] as int]@.len() == p.cnt
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < p.cnt ==> (#[trigger] ids[p.px@[k] as int]@[r]) < p.plens@[k]
    &&& table_ok(ibk(p), p.bmask, p.head@, p.next@)
}

#[inline(always)]
pub fn ikey_hash(p: &IProbe, ids: &Vec<Vec<u32>>, r: usize) -> (h: u64)
    requires iprobe_wf(*p, ids@), r < p.cnt,
    ensures h == ihash(ipk(*p, ids@, r as int)),
    no_unwind
{
    let ghost s = ipk(*p, ids@, r as int);
    let nk = p.nk;
    let mut h: u64 = HSEED;
    let mut k: usize = 0;
    proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
    while k < nk
        invariant
            iprobe_wf(*p, ids@),
            r < p.cnt,
            nk == p.nk,
            k <= nk,
            s == ipk(*p, ids@, r as int),
            h == ihash(s.subrange(0, k as int)),
        decreases nk - k,
    {
        let x = ids[p.px[k]][r];
        proof { assert(x < p.plens@[k as int]); }
        let v = kcol_get(&p.pcols[k], x as usize);
        proof {
            assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
            assert(s.subrange(0, k + 1).last() == v);
        }
        h = mix_exec(h, v as u64);
        k = k + 1;
    }
    proof { assert(s.subrange(0, nk as int) =~= s); }
    h
}

#[inline(always)]
pub fn ikey_eq(p: &IProbe, ids: &Vec<Vec<u32>>, r: usize, i: usize) -> (b: bool)
    requires iprobe_wf(*p, ids@), r < p.cnt, i < p.m,
    ensures b == imatch(*p, ids@, r as int, i as int),
    no_unwind
{
    let nk = p.nk;
    let mut k: usize = 0;
    while k < nk
        invariant
            iprobe_wf(*p, ids@),
            r < p.cnt,
            i < p.m,
            nk == p.nk,
            k <= nk,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] ipk(*p, ids@, r as int)[k2] == ikv(*p, i as int)[k2],
        decreases nk - k,
    {
        let x = ids[p.px[k]][r];
        proof { assert(x < p.plens@[k as int]); }
        let v = kcol_get(&p.pcols[k], x as usize);
        if v != p.bkeys[k][i] {
            proof { assert(ipk(*p, ids@, r as int)[k as int] != ikv(*p, i as int)[k as int]); }
            return false;
        }
        k = k + 1;
    }
    proof { assert(ipk(*p, ids@, r as int) =~= ikv(*p, i as int)); }
    true
}

/// The first `n` entries of `s, c` are exactly the pairs (listed tuple, build entry) with equal keys of the
/// listed tuples `lo .. hi`, ordered by tuple and then by decreasing entry.
pub open spec fn iout_pre(p: IProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, c: Seq<u32>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& n <= c.len()
    &&& forall|q: int| 0 <= q < n ==> lo <= #[trigger] s[q] < hi && (c[q] as int) < p.m && imatch(p, ids, s[q] as int, c[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < n ==> #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2])
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < p.m && #[trigger] imatch(p, ids, r, i) ==>
            exists|q: int| 0 <= q < n && s[q] == r && c[q] == i
}

pub open spec fn iout_ok(p: IProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, c: Seq<u32>) -> bool {
    &&& s.len() == c.len()
    &&& iout_pre(p, ids, lo, hi, s, c, s.len() as int)
}

pub proof fn lemma_iout_same(p: IProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s0: Seq<usize>, c0: Seq<u32>, s: Seq<usize>,
    c: Seq<u32>, n: int)
    requires
        iout_pre(p, ids, lo, hi, s0, c0, n),
        n <= s.len(),
        n <= c.len(),
        forall|q: int| 0 <= q < n ==> s[q] == s0[q] && c[q] == c0[q],
    ensures
        iout_pre(p, ids, lo, hi, s, c, n),
{
    assert forall|q: int| 0 <= q < n implies lo <= #[trigger] s[q] < hi && (c[q] as int) < p.m && imatch(p, ids, s[q] as int, c[q] as int) by {
        assert(s[q] == s0[q]);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < n implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        assert(s0[q1] < s0[q2] || (s0[q1] == s0[q2] && c0[q1] > c0[q2]));
    }
    assert forall|r: int, i: int| lo <= r < hi && 0 <= i < p.m && #[trigger] imatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < n && s[q] == r && c[q] == i by {
        let q = choose|q: int| 0 <= q < n && s0[q] == r && c0[q] == i;
        assert(s[q] == r && c[q] == i);
    }
}

pub proof fn lemma_iout_row(p: IProbe, ids: Seq<Vec<u32>>, lo: int, r: int, s: Seq<usize>, c: Seq<u32>, used: int, u: int)
    requires
        lo <= r,
        iout_pre(p, ids, lo, r, s, c, used),
        used <= u <= s.len(),
        u <= c.len(),
        forall|q: int| used <= q < u ==> #[trigger] s[q] == r && (c[q] as int) < p.m && imatch(p, ids, r, c[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] c[q1] > #[trigger] c[q2],
        forall|i: int| 0 <= i < p.m && imatch(p, ids, r, i) ==> exists|q: int| used <= q < u && c[q] == i,
    ensures
        iout_pre(p, ids, lo, r + 1, s, c, u),
{
    assert forall|q: int| 0 <= q < u implies lo <= #[trigger] s[q] < r + 1 && (c[q] as int) < p.m && imatch(p, ids, s[q] as int, c[q] as int) by {
        if q >= used {
            assert(s[q] == r);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < u implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        if q2 < used {
        } else if q1 < used {
            assert(s[q1] < r);
            assert(s[q2] == r);
        } else {
            assert(s[q1] == r && s[q2] == r);
            assert(c[q1] > c[q2]);
        }
    }
    assert forall|r2: int, i: int| lo <= r2 < r + 1 && 0 <= i < p.m && #[trigger] imatch(p, ids, r2, i) implies
        exists|q: int| 0 <= q < u && s[q] == r2 && c[q] == i by {
        if r2 < r {
            let q = choose|q: int| 0 <= q < used && s[q] == r2 && c[q] == i;
        } else {
            let q = choose|q: int| used <= q < u && c[q] == i;
            assert(s[q] == r2);
        }
    }
}

pub proof fn lemma_iout_concat(p: IProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, s1: Seq<usize>, c1: Seq<u32>,
    s2: Seq<usize>, c2: Seq<u32>, n2: int)
    requires
        a <= b <= d,
        iout_ok(p, ids, a, b, s1, c1),
        iout_pre(p, ids, b, d, s2, c2, n2),
    ensures
        iout_ok(p, ids, a, d, s1 + s2.subrange(0, n2), c1 + c2.subrange(0, n2)),
{
    let s = s1 + s2.subrange(0, n2);
    let c = c1 + c2.subrange(0, n2);
    let l1 = s1.len() as int;
    assert(s.len() == l1 + n2);
    assert(c.len() == l1 + n2);
    assert forall|q: int| 0 <= q < s.len() implies (q < l1 ==> s[q] == s1[q] && c[q] == c1[q])
        && (q >= l1 ==> s[q] == s2[q - l1] && c[q] == c2[q - l1]) by {}
    assert forall|q: int| 0 <= q < s.len() implies a <= #[trigger] s[q] < d && (c[q] as int) < p.m && imatch(p, ids, s[q] as int, c[q] as int) by {
        if q < l1 {
            assert(s[q] == s1[q] && c[q] == c1[q]);
        } else {
            assert(s[q] == s2[q - l1] && c[q] == c2[q - l1]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        if q2 < l1 {
            assert(s[q1] == s1[q1] && c[q1] == c1[q1]);
            assert(s[q2] == s1[q2] && c[q2] == c1[q2]);
        } else if q1 < l1 {
            assert(s[q1] == s1[q1]);
            assert(s[q2] == s2[q2 - l1]);
            assert(s1[q1] < b);
            assert(b <= s2[q2 - l1]);
        } else {
            assert(s[q1] == s2[q1 - l1] && c[q1] == c2[q1 - l1]);
            assert(s[q2] == s2[q2 - l1] && c[q2] == c2[q2 - l1]);
            assert(s2[q1 - l1] < s2[q2 - l1] || (s2[q1 - l1] == s2[q2 - l1] && c2[q1 - l1] > c2[q2 - l1]));
        }
    }
    assert forall|r: int, i: int| a <= r < d && 0 <= i < p.m && #[trigger] imatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i by {
        if r < b {
            let q = choose|q: int| 0 <= q < s1.len() && s1[q] == r && c1[q] == i;
            assert(s[q] == r && c[q] == i);
        } else {
            let q = choose|q: int| 0 <= q < n2 && s2[q] == r && c2[q] == i;
            assert(s[q + l1] == r && c[q + l1] == i);
        }
    }
}

/// Probes listed tuples `lo, lo + 1, ...` into the buffers `src, cix` (`no_unwind`: usable in worker bodies):
/// returns `(used, stop)` with the first `used` entries exactly the pairs of tuples `lo .. stop`; `stop < hi` when the
/// buffers are full.
pub fn probe_rows(p: &IProbe, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, src: &mut Vec<usize>, cix: &mut Vec<u32>) -> (res: (usize, usize))
    requires
        iprobe_wf(*p, ids@),
        lo <= hi <= p.cnt,
        old(src)@.len() == old(cix)@.len(),
    ensures
        final(src)@.len() == old(src)@.len(),
        final(cix)@.len() == old(cix)@.len(),
        res.0 <= final(src)@.len(),
        lo <= res.1 <= hi,
        iout_pre(*p, ids@, lo as int, res.1 as int, final(src)@, final(cix)@, res.0 as int),
    no_unwind
{
    let cap = src.len();
    let mut used: usize = 0;
    let mut r: usize = lo;
    while r < hi
        invariant
            iprobe_wf(*p, ids@),
            lo <= r <= hi,
            hi <= p.cnt,
            cap == old(src)@.len(),
            cap == old(cix)@.len(),
            src@.len() == cap,
            cix@.len() == cap,
            used <= cap,
            iout_pre(*p, ids@, lo as int, r as int, src@, cix@, used as int),
        decreases hi - r,
    {
        let hv = ikey_hash(p, ids, r);
        let b = bucket_of(hv, p.bmask) as usize;
        let ghost bi = b as int;
        let ghost bks = ibk(*p);
        let ghost s0 = src@;
        let ghost c0 = cix@;
        let mut cur: u32 = p.head[b];
        let mut u: usize = used;
        while cur != CHAIN_END
            invariant
                iprobe_wf(*p, ids@),
                bks == ibk(*p),
                lo <= r < hi,
                hi <= p.cnt,
                cap == old(src)@.len(),
                cap == old(cix)@.len(),
                src@.len() == cap,
                cix@.len() == cap,
                used <= u <= cap,
                0 <= bi <= p.bmask,
                bi == hbucket(ihash(ipk(*p, ids@, r as int)), p.bmask) as int,
                iout_pre(*p, ids@, lo as int, r as int, s0, c0, used as int),
                forall|q: int| 0 <= q < used ==> src@[q] == s0[q] && cix@[q] == c0[q],
                cur != CHAIN_END ==> cur < p.m && bks[cur as int] as int == bi,
                forall|q: int| used <= q < u ==> #[trigger] src@[q] == r && (cix@[q] as int) < p.m
                    && imatch(*p, ids@, r as int, cix@[q] as int) && (cur != CHAIN_END ==> cix@[q] > cur),
                forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] cix@[q1] > #[trigger] cix@[q2],
                forall|i: int| 0 <= i < p.m && #[trigger] bks[i] as int == bi && (cur == CHAIN_END || i > cur)
                    && imatch(*p, ids@, r as int, i) ==> exists|q: int| used <= q < u && cix@[q] == i,
            decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
        {
            let i = cur;
            let ghost u0 = u;
            let ghost sp = src@;
            let ghost cp = cix@;
            let hit = ikey_eq(p, ids, r, i as usize);
            if hit {
                if u >= cap {
                    proof { lemma_iout_same(*p, ids@, lo as int, r as int, s0, c0, src@, cix@, used as int); }
                    return (used, r);
                }
                src[u] = r;
                cix[u] = i;
                u = u + 1;
            }
            let nx = p.next[i as usize];
            proof {
                assert(forall|q: int| 0 <= q < u0 ==> src@[q] == sp[q] && cix@[q] == cp[q]);
                if nx != CHAIN_END {
                    assert(nx < i);
                    assert(bks[nx as int] == bks[i as int]);
                }
                assert forall|q: int| used <= q < u implies #[trigger] src@[q] == r && (cix@[q] as int) < p.m
                    && imatch(*p, ids@, r as int, cix@[q] as int) && (nx != CHAIN_END ==> cix@[q] > nx) by {
                    if q < u0 {
                        assert(sp[q] == r && cp[q] > i);
                    }
                }
                assert forall|q1: int, q2: int| used <= q1 < q2 < u implies #[trigger] cix@[q1] > #[trigger] cix@[q2] by {
                    if q2 < u0 {
                        assert(cp[q1] > cp[q2]);
                    } else {
                        assert(cp[q1] > i);
                    }
                }
                assert forall|i2: int| 0 <= i2 < p.m && #[trigger] bks[i2] as int == bi && (nx == CHAIN_END || i2 > nx)
                    && imatch(*p, ids@, r as int, i2) implies exists|q: int| used <= q < u && cix@[q] == i2 by {
                    if i2 > i {
                        let q = choose|q: int| used <= q < u0 && cp[q] == i2;
                        assert(cix@[q] == i2);
                    } else if i2 == i {
                        assert(hit);
                        assert(cix@[u0 as int] == i2);
                    } else {
                        assert(bks[i2] != bks[i as int]);
                    }
                }
            }
            cur = nx;
        }
        proof {
            assert forall|i: int| 0 <= i < p.m && imatch(*p, ids@, r as int, i) implies exists|q: int| used <= q < u && cix@[q] == i by {
                assert(ipk(*p, ids@, r as int) == ikv(*p, i));
                assert(bks[i] as int == bi);
            }
            lemma_iout_same(*p, ids@, lo as int, r as int, s0, c0, src@, cix@, used as int);
            lemma_iout_row(*p, ids@, lo as int, r as int, src@, cix@, used as int, u as int);
        }
        used = u;
        r = r + 1;
    }
    (used, hi)
}

pub fn append_usize(a: &mut Vec<usize>, b: &Vec<usize>, n: usize)
    requires n <= b@.len(),
    ensures final(a)@ == old(a)@ + b@.subrange(0, n as int),
{
    let chunk = slice_subrange(b.as_slice(), 0, n);
    let ghost before = a@;
    a.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] a@[before.len() + j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<usize>(chunk@[j], a@[before.len() + j]));
        }
        assert(a@ =~= before + b@.subrange(0, n as int));
    }
}

pub fn append_u32(a: &mut Vec<u32>, b: &Vec<u32>, n: usize)
    requires n <= b@.len(),
    ensures final(a)@ == old(a)@ + b@.subrange(0, n as int),
{
    let chunk = slice_subrange(b.as_slice(), 0, n);
    let ghost before = a@;
    a.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] a@[before.len() + j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<u32>(chunk@[j], a@[before.len() + j]));
        }
        assert(a@ =~= before + b@.subrange(0, n as int));
    }
}

/// Appends the first `n` entries of `b` to `a` (moving `b` when `a` is empty).
pub fn take_usize(a: &mut Vec<usize>, b: Vec<usize>, n: usize)
    requires n <= b@.len(),
    ensures final(a)@ == old(a)@ + b@.subrange(0, n as int),
{
    if a.len() == 0 {
        let mut b = b;
        let ghost bv = b@;
        b.truncate(n);
        proof { assert(old(a)@ + bv.subrange(0, n as int) =~= b@); }
        *a = b;
    } else {
        append_usize(a, &b, n);
    }
}

/// Appends the first `n` entries of `b` to `a` (moving `b` when `a` is empty).
pub fn take_u32(a: &mut Vec<u32>, b: Vec<u32>, n: usize)
    requires n <= b@.len(),
    ensures final(a)@ == old(a)@ + b@.subrange(0, n as int),
{
    if a.len() == 0 {
        let mut b = b;
        let ghost bv = b@;
        b.truncate(n);
        proof { assert(old(a)@ + bv.subrange(0, n as int) =~= b@); }
        *a = b;
    } else {
        append_u32(a, &b, n);
    }
}

/// Appends to `s, c` the pairs of listed tuples `lo .. hi` (calling thread), probing into buffers of growing size
/// (`false`: out of rounds).
pub fn probe_append(p: &IProbe, ids: &Vec<Vec<u32>>, a: usize, lo: usize, hi: usize, cap0: usize, s: &mut Vec<usize>, c: &mut Vec<u32>) -> (ok: bool)
    requires
        iprobe_wf(*p, ids@),
        a <= lo <= hi <= p.cnt,
        iout_ok(*p, ids@, a as int, lo as int, old(s)@, old(c)@),
    ensures
        ok ==> iout_ok(*p, ids@, a as int, hi as int, final(s)@, final(c)@),
{
    let mut at = lo;
    let mut cap: usize = if cap0 < 1024 { 1024 } else if cap0 > 0x1000_0000 { 0x1000_0000 } else { cap0 };
    let mut fuel: usize = 64;
    while at < hi && fuel > 0
        invariant
            iprobe_wf(*p, ids@),
            a <= lo <= at <= hi,
            hi <= p.cnt,
            1024 <= cap <= 0x1000_0000,
            iout_ok(*p, ids@, a as int, at as int, s@, c@),
        decreases fuel,
    {
        let mut bs: Vec<usize> = vec![0usize; cap];
        let mut bc: Vec<u32> = vec![0u32; cap];
        let (used, stop) = probe_rows(p, ids, at, hi, &mut bs, &mut bc);
        let ghost s1 = s@;
        let ghost c1 = c@;
        let ghost bsv = bs@;
        let ghost bcv = bc@;
        take_usize(s, bs, used);
        take_u32(c, bc, used);
        proof {
            lemma_iout_concat(*p, ids@, a as int, at as int, stop as int, s1, c1, bsv, bcv, used as int);
        }
        at = stop;
        if cap < 0x0800_0000 {
            cap = cap * 2;
        }
        fuel = fuel - 1;
    }
    at == hi
}

// ------------------------------------------------------------------------------------------- integer-key steps

pub open spec fn tkeys_ok<'a, 'b>(env: &Env<'a, 'b>, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>) -> bool {
    &&& pcs.len() == ks.len()
    &&& bcs.len() == ks.len()
    &&& dates.len() == ks.len()
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k])
}

pub open spec fn tkey_ok<'a, 'b>(env: &Env<'a, 'b>, kq: JKey, pc: KCol, bc: KCol, date: bool) -> bool {
    &&& tpos_ok(env, kq.pp as int, pc, date)
    &&& tpos_ok(env, kq.bp as int, bc, date)
    &&& kc_compat(pc, bc)
}

/// Every key column of a step is an integer column (index steps compare stored keys directly).
pub open spec fn kcols_int(pcs: Seq<KCol>, bcs: Seq<KCol>) -> bool {
    forall|k: int| 0 <= k < pcs.len() ==> kc_int(#[trigger] pcs[k]) && kc_int(bcs[k])
}

#[verifier::spinoff_prover]
pub fn kcols_all_int(pcs: &Vec<KCol>, bcs: &Vec<KCol>) -> (r: bool)
    requires pcs@.len() == bcs@.len(),
    ensures r ==> kcols_int(pcs@, bcs@),
{
    let mut k: usize = 0;
    while k < pcs.len()
        invariant
            pcs@.len() == bcs@.len(),
            k <= pcs@.len(),
            forall|k2: int| 0 <= k2 < k ==> kc_int(#[trigger] pcs@[k2]) && kc_int(bcs@[k2]),
        decreases pcs@.len() - k,
    {
        if !kc_is_int(&pcs[k]) || !kc_is_int(&bcs[k]) {
            return false;
        }
        proof {
            assert forall|k2: int| 0 <= k2 < k + 1 implies kc_int(#[trigger] pcs@[k2]) && kc_int(bcs@[k2]) by {
                if k2 == k { assert(kc_int(pcs@[k as int]) && kc_int(bcs@[k as int])); }
            }
        }
        k = k + 1;
    }
    true
}

/// Build key `b` stands for the build value `bv` in the key space of probe column `pc`: a probe key equals `b`
/// exactly when its value equals `bv` and is not NULL.
pub open spec fn bkey_rel(pc: KCol, date: bool, bv: Val, b: i64) -> bool {
    forall|x: i64| kc_range(pc, x) ==> ((#[trigger] kc_val(pc, date, x) == bv && !(bv is Null)) == (x == b))
}

pub proof fn lemma_bkey_int(pc: KCol, bc: KCol, date: bool, b: i64)
    requires kc_int(pc), kc_int(bc),
    ensures bkey_rel(pc, date, kc_val(bc, date, b), b),
{
    assert forall|x: i64| kc_range(pc, x) implies ((#[trigger] kc_val(pc, date, x) == kc_val(bc, date, b)
        && !(kc_val(bc, date, b) is Null)) == (x == b)) by {
        if kc_val(pc, date, x) == kc_val(bc, date, b) {
            if date {
                assert(x as int - 10957 == b as int - 10957);
            } else {
                assert(x as int == b as int);
            }
        }
    }
}

pub open spec fn iprobe_for(p: IProbe, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, cy: Seq<u32>, cnt: nat, dates: Seq<bool>) -> bool {
    &&& p.nk == ks.len()
    &&& p.m == cy.len()
    &&& p.cnt == cnt
    &&& p.pcols@ == pcs
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.px@[k] == ks[k].x
    &&& forall|k: int, i: int| 0 <= k < ks.len() && 0 <= i < cy.len() ==>
            bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], cy[i] as int)), #[trigger] p.bkeys@[k]@[i])
}

pub proof fn lemma_list_id<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, kq: JKey, pc: KCol, date: bool, r: int)
    requires
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset, ids, cnt),
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        tpos_ok(env, kq.pp as int, pc, date),
        0 <= r < cnt,
    ensures
        ids[kq.x as int]@.len() == cnt,
        ltup(ids, jset, r)[kq.x as int] == ids[kq.x as int]@[r],
        (ids[kq.x as int]@[r] as int) < kcol_len(pc),
        env_row(db, env, ltup(ids, jset, r))[kq.pp as int] == kc_val(pc, date, kcol_at(pc, ids[kq.x as int]@[r] as int)),
        kc_int(pc) ==> env_row(db, env, ltup(ids, jset, r))[kq.pp as int] == fam_val(date, kcol_at(pc, ids[kq.x as int]@[r] as int)),
        kc_range(pc, kcol_at(pc, ids[kq.x as int]@[r] as int)),
        kc_dict(pc),
        shaped(db, env.inputs@, jset, ltup(ids, jset, r)),
{
    let t = ltup(ids, jset, r);
    let x = kq.x as int;
    assert(good(db, env, pv, ms, jset, t));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert(jset[x]);
    assert(t[x] == ids[x]@[r]);
    lemma_input_len_bound(db, env, x);
    lemma_tpos_val(db, env, t, kq.pp as int, pc, date);
}

pub proof fn lemma_build_id<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, kq: JKey, bc: KCol, date: bool, id: u32)
    requires
        setup_ok(db, env, pv, ms),
        0 <= y < env.inputs@.len(),
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        tpos_ok(env, kq.bp as int, bc, date),
        cand_ok(db, env, pv, ms, y, id),
    ensures
        (id as int) < kcol_len(bc),
        env_row(db, env, single_tuple(env.inputs@.len(), y, id))[kq.bp as int] == kc_val(bc, date, kcol_at(bc, id as int)),
        kc_int(bc) ==> env_row(db, env, single_tuple(env.inputs@.len(), y, id))[kq.bp as int] == fam_val(date, kcol_at(bc, id as int)),
        kc_range(bc, kcol_at(bc, id as int)),
        kc_dict(bc),
        tuple_ok(db, env.inputs@, single_tuple(env.inputs@.len(), y, id)),
{
    let n = env.inputs@.len();
    let st = single_tuple(n, y, id);
    lemma_cand_lt(db, env, pv, ms, y, id);
    lemma_input_len_bound(db, env, y);
    assert(shaped(db, env.inputs@, unit_set(n, y), st));
    lemma_shaped_ok(db, env.inputs@, unit_set(n, y), st);
    assert(st[y] == id);
    lemma_tpos_val(db, env, st, kq.bp as int, bc, date);
}

pub proof fn lemma_key_vals(pvs: Seq<Val>, bvs: Seq<Val>, a: Seq<i64>, b: Seq<i64>, pcs: Seq<KCol>, dates: Seq<bool>)
    requires
        pvs.len() == bvs.len(),
        a.len() == pvs.len(),
        b.len() == pvs.len(),
        forall|k: int| 0 <= k < pvs.len() ==> #[trigger] pvs[k] == kc_val(pcs[k], dates[k], a[k]) && kc_range(pcs[k], a[k])
            && bkey_rel(pcs[k], dates[k], bvs[k], b[k]) && hkind(bvs[k]),
    ensures
        all_hkind(pvs),
        all_hkind(bvs),
        (a == b) == (pvs == bvs && no_null(pvs)),
{
    assert forall|k: int| 0 <= k < pvs.len() implies hkind(#[trigger] pvs[k]) && hkind(bvs[k])
        && ((a[k] == b[k]) == (pvs[k] == bvs[k] && !(bvs[k] is Null))) by {
        assert(pvs[k] == kc_val(pcs[k], dates[k], a[k]));
        assert(bkey_rel(pcs[k], dates[k], bvs[k], b[k]));
        assert(kc_range(pcs[k], a[k]));
    }
    if a == b {
        assert forall|k: int| 0 <= k < pvs.len() implies pvs[k] == bvs[k] && !(#[trigger] pvs[k] is Null) by {
            assert(a[k] == b[k]);
        }
        assert(pvs =~= bvs);
    }
    if pvs == bvs && no_null(pvs) {
        assert forall|k: int| 0 <= k < pvs.len() implies a[k] == b[k] by {
            assert(pvs[k] == bvs[k] && !(pvs[k] is Null));
        }
        assert(a =~= b);
    }
}

pub proof fn lemma_imatch_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: IProbe, pcs: Seq<KCol>,
    bcs: Seq<KCol>, dates: Seq<bool>, r: int, i: int)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        tkeys_ok(env, ks, pcs, bcs, dates),
        iprobe_for(p, ks, pcs, bcs, cy, cnt, dates),
        0 <= r < cnt,
        0 <= i < cy.len(),
    ensures
        imatch(p, ids, r, i) == keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])),
{
    let t = ltup(ids, jset, r);
    let id = cy[i];
    assert(cand_ok(db, env, pv, ms, y, id));
    let pvs = probe_vals(db, env, t, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let a = ipk(p, ids, r);
    let b = ikv(p, i);
    assert(good(db, env, pv, ms, jset, t));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] pvs[k] == kc_val(pcs[k], dates[k], a[k]) && kc_range(pcs[k], a[k])
        && bkey_rel(pcs[k], dates[k], bvs[k], b[k]) && hkind(bvs[k]) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
        lemma_list_id(db, env, pv, ms, jset, ids, cnt, y, ks[k], pcs[k], dates[k], r);
        lemma_build_id(db, env, pv, ms, jset, y, ks[k], bcs[k], dates[k], id);
        assert(p.px@[k] == ks[k].x);
        assert(p.pcols@[k] == pcs[k]);
        assert(bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], cy[i] as int)), p.bkeys@[k]@[i]));
    }
    lemma_key_vals(pvs, bvs, a, b, pcs, dates);
    lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, id);
}

/// The key pairs of a step: exactly the pairs (listed tuple `s[q]`, candidate `c[q]`) on which the keys are `True`,
/// each once.
pub open spec fn kpairs_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, jset: Seq<bool>, ids: Seq<Vec<u32>>,
    cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, s: Seq<usize>, c: Seq<u32>) -> bool {
    &&& s.len() == c.len()
    &&& forall|q: int| 0 <= q < s.len() ==> (#[trigger] s[q]) < cnt && (c[q] as int) < cy.len()
            && keys_true(db, env, pv, ks, ltup(ids, jset, s[q] as int).update(y, cy[c[q] as int]))
    &&& forall|q1: int, q2: int| 0 <= q1 < s.len() && 0 <= q2 < s.len() && q1 != q2 ==>
            #[trigger] s[q1] != #[trigger] s[q2] || c[q1] != c[q2]
    &&& forall|r: int, i: int| 0 <= r < cnt && 0 <= i < cy.len()
            && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])) ==>
            exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i
}

pub proof fn lemma_kpairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: IProbe, pcs: Seq<KCol>,
    bcs: Seq<KCol>, dates: Seq<bool>, s: Seq<usize>, c: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        tkeys_ok(env, ks, pcs, bcs, dates),
        iprobe_for(p, ks, pcs, bcs, cy, cnt, dates),
        iout_ok(p, ids, 0, cnt as int, s, c),
    ensures
        kpairs_exact(db, env, pv, jset, ids, cnt, y, cy, ks, s, c),
{
    assert forall|q: int| 0 <= q < s.len() implies (#[trigger] s[q]) < cnt && (c[q] as int) < cy.len()
        && keys_true(db, env, pv, ks, ltup(ids, jset, s[q] as int).update(y, cy[c[q] as int])) by {
        lemma_imatch_keys(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, pcs, bcs, dates, s[q] as int, c[q] as int);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < s.len() && 0 <= q2 < s.len() && q1 != q2 implies
        #[trigger] s[q1] != #[trigger] s[q2] || c[q1] != c[q2] by {
        if q1 < q2 {
            assert(s[q1] < s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]));
        } else {
            assert(s[q2] < s[q1] || (s[q2] == s[q1] && c[q2] > c[q1]));
        }
    }
    assert forall|r: int, i: int| 0 <= r < cnt && 0 <= i < cy.len()
        && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i by {
        lemma_imatch_keys(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, pcs, bcs, dates, r, i);
        assert(imatch(p, ids, r, i));
    }
}

pub open spec fn resid_true<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, resid: Seq<usize>, t: Seq<u32>) -> bool {
    forall|x: int| 0 <= x < resid.len() ==> #[trigger] conj_true(db, env, t, pv[resid[x] as int])
}

pub open spec fn kpair_tup(ids: Seq<Vec<u32>>, jset: Seq<bool>, y: int, cy: Seq<u32>, s: Seq<usize>, c: Seq<u32>, q: int) -> Seq<u32> {
    ltup(ids, jset, s[q] as int).update(y, cy[c[q] as int])
}

/// The outputs of a step from its key pairs: the pairs on which the residuals are `True`.
#[verifier::spinoff_prover]
pub fn finish_pairs<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, cy: &Vec<u32>, resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>,
    s: &Vec<usize>, c: &Vec<u32>) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@),
        kpairs_exact(db, env, conj_views(conjs@), jset@, ids@, cnt as nat, y as int, cy@, ks, s@, c@),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    let ghost pv = conj_views(conjs@);
    let n = jset.len();
    let len = s.len();
    let nr = resid.len();
    let mut scratch = null_ids(n);
    let mut os: Vec<usize> = Vec::with_capacity(len);
    let mut on: Vec<u32> = Vec::with_capacity(len);
    let ghost mut from: Seq<int> = Seq::empty();
    let ghost j2 = jset@.update(y as int, true);
    let mut q: usize = 0;
    while q < len
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            j2 == jset@.update(y as int, true),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy@, ks, resid@),
            kpairs_exact(db, env, pv, jset@, ids@, cnt as nat, y as int, cy@, ks, s@, c@),
            len == s@.len(),
            nr == resid@.len(),
            n == jset@.len(),
            q <= len,
            scratch_ok(scratch@, jset@),
            os@.len() == from.len(),
            on@.len() == from.len(),
            forall|j: int| 0 <= j < from.len() ==> 0 <= #[trigger] from[j] < q,
            forall|j1: int, j3: int| 0 <= j1 < j3 < from.len() ==> #[trigger] from[j1] < #[trigger] from[j3],
            forall|j: int| 0 <= j < from.len() ==> #[trigger] os@[j] == s@[from[j]] && on@[j] == cy@[c@[from[j]] as int],
            forall|j: int| 0 <= j < from.len() ==> (#[trigger] os@[j]) < cnt,
            forall|j: int| 0 <= j < from.len() ==> good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)),
            forall|q2: int| 0 <= q2 < q && resid_true(db, env, pv, resid@, #[trigger] kpair_tup(ids@, jset@, y as int, cy@, s@, c@, q2)) ==>
                exists|j: int| 0 <= j < from.len() && from[j] == q2,
        decreases len - q,
    {
        let r = s[q];
        let i = c[q] as usize;
        let id = cy[i];
        let ghost t = ltup(ids@, jset@, r as int);
        let ghost t2 = t.update(y as int, id);
        proof {
            assert(r < cnt && (i as int) < cy@.len());
            assert(keys_true(db, env, pv, ks, t2));
            assert(good(db, env, pv, ms, jset@, t));
            lemma_good_shaped(db, env, pv, ms, jset@, t);
            assert(cand_ok(db, env, pv, ms, y as int, id));
            lemma_cand_lt(db, env, pv, ms, y as int, id);
            assert(shaped(db, env.inputs@, j2, t2));
            lemma_shaped_ok(db, env.inputs@, j2, t2);
            assert(kpair_tup(ids@, jset@, y as int, cy@, s@, c@, q as int) == t2);
        }
        let keep = if nr == 0 {
            true
        } else {
            fill_scratch(jset, ids, cnt, r, &mut scratch);
            scratch.set(y, id);
            proof { assert(scratch@ =~= t2); }
            let res = all_true_at(env, conjs, subs, resid, &scratch, Ghost(db));
            scratch.set(y, NULL_ID);
            proof { assert(scratch@ =~= t); }
            match res {
                None => { return None; },
                Some(b) => b,
            }
        };
        proof {
            assert(keep == resid_true(db, env, pv, resid@, t2));
        }
        let ghost from_b = from;
        if keep {
            let ghost os0 = os@;
            let ghost on0 = on@;
            let ghost from0 = from;
            os.push(r);
            on.push(id);
            proof {
                from = from.push(q as int);
                lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks, resid@);
                assert forall|j: int| 0 <= j < from.len() implies #[trigger] os@[j] == s@[from[j]] && on@[j] == cy@[c@[from[j]] as int] by {
                    if j < from0.len() { assert(os@[j] == os0[j] && on@[j] == on0[j] && from[j] == from0[j]); }
                }
                assert forall|j: int| 0 <= j < from.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)) by {
                    if j < from0.len() {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == ext(ids@, jset@, y as int, os0, on0, j));
                    } else {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == t2);
                    }
                }
                assert forall|j: int| 0 <= j < from.len() implies (#[trigger] os@[j]) < cnt by {
                    if j < from0.len() { assert(os@[j] == os0[j]); }
                }
            }
        }
        proof {
            assert forall|q2: int| 0 <= q2 < q + 1 && resid_true(db, env, pv, resid@, #[trigger] kpair_tup(ids@, jset@, y as int, cy@, s@, c@, q2)) implies
                exists|j: int| 0 <= j < from.len() && from[j] == q2 by {
                if q2 == q {
                    assert(keep);
                    assert(from[from.len() - 1] == q2);
                } else {
                    let j = choose|j: int| 0 <= j < from_b.len() && from_b[j] == q2;
                    assert(from[j] == q2);
                }
            }
        }
        q = q + 1;
    }
    proof {
        let src = os@;
        let nid = on@;
        // Distinct outputs.
        assert forall|r1: int, r2: int| 0 <= r1 < r2 < src.len() implies (#[trigger] src[r1] != #[trigger] src[r2] || nid[r1] != nid[r2]) by {
            let q1 = from[r1];
            let q2 = from[r2];
            assert(q1 < q2);
            assert(s@[q1] != s@[q2] || c@[q1] != c@[q2]);
            if s@[q1] == s@[q2] {
                let i1 = c@[q1] as int;
                let i2 = c@[q2] as int;
                assert(i1 < cy@.len() && i2 < cy@.len());
                if i1 < i2 { assert(cy@[i1] < cy@[i2]); } else { assert(cy@[i2] < cy@[i1]); }
            }
        }
        assert(pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src, nid));
        // Every good tuple is output.
        assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids@, jset@, y as int, src, nid, t2) by {
            lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
            let t0 = t2.update(y as int, NULL_ID);
            let id = t2[y as int];
            let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids@, jset@, r0) == t0;
            let i = choose|i: int| 0 <= i < cy@.len() && cy@[i] == id;
            lemma_good_keys(db, env, pv, ms, jset@, y as int, ks, t2);
            assert(ltup(ids@, jset@, r0).update(y as int, cy@[i]) == t2);
            assert(keys_true(db, env, pv, ks, ltup(ids@, jset@, r0).update(y as int, cy@[i])));
            let q0 = choose|q0: int| 0 <= q0 < s@.len() && s@[q0] == r0 && c@[q0] == i;
            assert(kpair_tup(ids@, jset@, y as int, cy@, s@, c@, q0) == t2);
            assert forall|x: int| 0 <= x < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[x] as int]) by {
                lemma_good_conj(db, env, pv, ms, j2, t2, resid@[x] as int);
            }
            assert(resid_true(db, env, pv, resid@, kpair_tup(ids@, jset@, y as int, cy@, s@, c@, q0)));
            let j = choose|j: int| 0 <= j < from.len() && from[j] == q0;
            assert(ext(ids@, jset@, y as int, src, nid, j) == t2);
        }
    }
    Some((os, on))
}

pub fn ikey_buckets(bkeys: &Vec<Vec<i64>>, m: usize, bmask: u64) -> (bk: Vec<u32>)
    requires
        bmask < 0x4000_0000,
        forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
    ensures
        bk@.len() == m,
        forall|i: int| 0 <= i < m ==> #[trigger] bk@[i] == hbucket(ihash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i])), bmask),
        forall|i: int| 0 <= i < m ==> (#[trigger] bk@[i]) as int <= bmask,
{
    let nk = bkeys.len();
    let mut bk: Vec<u32> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            nk == bkeys@.len(),
            bmask < 0x4000_0000,
            forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
            i <= m,
            bk@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk@[i2] == hbucket(ihash(Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i2])), bmask),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] bk@[i2]) as int <= bmask,
        decreases m - i,
    {
        let ghost s = Seq::new(nk as nat, |k: int| bkeys@[k]@[i as int]);
        let mut h: u64 = HSEED;
        let mut k: usize = 0;
        proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
        while k < nk
            invariant
                nk == bkeys@.len(),
                forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
                i < m,
                k <= nk,
                s == Seq::new(nk as nat, |k: int| bkeys@[k]@[i as int]),
                h == ihash(s.subrange(0, k as int)),
            decreases nk - k,
        {
            let v = bkeys[k][i];
            proof {
                assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
                assert(s.subrange(0, k + 1).last() == v);
            }
            h = mix_exec(h, v as u64);
            k = k + 1;
        }
        proof { assert(s.subrange(0, nk as int) =~= s); }
        let b = bucket_of(h, bmask);
        bk.push(b);
        i = i + 1;
    }
    bk
}

pub fn build_iprobe<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, cy: &Vec<u32>, ks: &Vec<JKey>,
    pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, workers: usize, dispatch: &mut Dispatch) -> (p: IProbe)
    requires
        1 <= workers <= MAX_WORKERS,
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset, ids@, cnt as nat),
        y < env.inputs@.len(),
        keys_conj(env, pv, ms, jset, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        cands_ok(db, env, pv, ms, y as int, cy@),
    ensures
        iprobe_wf(p, ids@),
        iprobe_for(p, ks@, pcs@, bcs@, cy@, cnt as nat, dates),
{
    let nk = ks.len();
    let m = cy.len();
    proof { lemma_input_len_bound(db, env, y as int); }
    let mut bkeys: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            setup_ok(db, env, pv, ms),
            y < env.inputs@.len(),
            nk == ks@.len(),
            m == cy@.len(),
            keys_conj(env, pv, ms, jset, y as int, ks@),
            tkeys_ok(env, ks@, pcs@, bcs@, dates),
            cands_ok(db, env, pv, ms, y as int, cy@),
            1 <= workers <= MAX_WORKERS,
            k <= nk,
            bkeys@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] bkeys@[k2])@.len() == m,
            forall|k2: int, i: int| 0 <= k2 < k && 0 <= i < m ==>
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] bkeys@[k2]@[i]),
        decreases nk - k,
    {
        let bc = bcs[k];
        let pc = pcs[k];
        let kq = ks[k];
        proof {
            assert(hash_conj(env, pv, ms, jset, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dates[k as int]));
            lemma_tpos_dict(db, env, kq.pp as int, pc, dates[k as int]);
            lemma_tpos_dict(db, env, kq.bp as int, bc, dates[k as int]);
            assert forall|i: int| 0 <= i < cy@.len() implies (#[trigger] cy@[i] as int) < kcol_len(bc) && kc_range(bc, kcol_at(bc, cy@[i] as int)) by {
                assert(cand_ok(db, env, pv, ms, y as int, cy@[i]));
                lemma_build_id(db, env, pv, ms, jset, y as int, kq, bc, dates[k as int], cy@[i]);
            }
        }
        let col = crate::agent::joins::hash_join_keys::bkey_col(&pc, &bc, Ghost(dates[k as int]), cy, workers, dispatch);
        let ghost b0 = bkeys@;
        bkeys.push(col);
        proof {
            assert forall|k2: int, i: int| 0 <= k2 < k + 1 && 0 <= i < m implies
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] bkeys@[k2]@[i]) by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] bkeys@[k2])@.len() == m by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
        }
        k = k + 1;
    }
    let bmask = mask_for(m);
    let bk = ikey_buckets(&bkeys, m, bmask);
    let ghost bkv = bk@;
    let bka: Arc<Vec<u32>> = Arc::new(bk);
    let (head, next) = crate::agent::joins::parallel_hash_table::build_table_par(&bka, bmask, workers, dispatch);
    let mut pcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut plens: Vec<usize> = Vec::with_capacity(nk);
    let mut px: Vec<usize> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            pcs@.len() == nk,
            k <= nk,
            pcols@ == pcs@.subrange(0, k as int),
            plens@.len() == k,
            px@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] plens@[k2] as int == kcol_len(pcs@[k2]),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] px@[k2] == ks@[k2].x,
        decreases nk - k,
    {
        let pc = pcs[k];
        pcols.push(pc);
        plens.push(kcol_len_exec(&pc));
        px.push(ks[k].x);
        proof { assert(pcols@ =~= pcs@.subrange(0, k + 1)); }
        k = k + 1;
    }
    proof { assert(pcols@ =~= pcs@); }
    let p = IProbe { nk, m, cnt, bmask, head, next, bkeys, pcols, plens, px };
    proof {
        assert(ibk(p) =~= bkv) by {
            assert forall|i: int| 0 <= i < m implies ibk(p)[i] == bkv[i] by {
                assert(ikv(p, i) =~= Seq::new(p.bkeys@.len() as nat, |k: int| p.bkeys@[k]@[i]));
            }
        }
        assert forall|k: int| 0 <= k < nk implies (#[trigger] p.px@[k]) < ids@.len() && ids@[p.px@[k] as int]@.len() == cnt by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(jset[ks@[k].x as int]);
        }
        assert forall|k: int, r: int| 0 <= k < nk && 0 <= r < cnt implies (#[trigger] ids@[p.px@[k] as int]@[r]) < p.plens@[k] by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_list_id(db, env, pv, ms, jset, ids@, cnt as nat, y as int, ks@[k], pcs@[k], dates[k], r);
        }
    }
    p
}

// ------------------------------------------------------------------------------------------- parallel probe

pub proof fn lemma_iout_empty(p: IProbe, ids: Seq<Vec<u32>>, a: int, s: Seq<usize>, c: Seq<u32>)
    requires s.len() == 0, c.len() == 0,
    ensures iout_ok(p, ids, a, a, s, c),
{
}

/// One worker task: the pairs of listed tuples `lo .. hi`, into the preallocated buffers `src, cix`.
pub struct ProbeTask {
    pub p: Arc<IProbe>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub src: Vec<usize>,
    pub cix: Vec<u32>,
}

impl WorkerTask for ProbeTask {
    type Output = (Vec<usize>, Vec<u32>, usize, usize);

    open spec fn pre(&self) -> bool {
        &&& iprobe_wf(*self.p, (*self.ids)@)
        &&& self.lo <= self.hi <= (*self.p).cnt
        &&& self.src@.len() == self.cix@.len()
    }

    open spec fn post(&self, o: (Vec<usize>, Vec<u32>, usize, usize)) -> bool {
        &&& self.lo <= o.3 <= self.hi
        &&& iout_pre(*self.p, (*self.ids)@, self.lo as int, o.3 as int, o.0@, o.1@, o.2 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<usize>, Vec<u32>, usize, usize)) {
        let ProbeTask { p, ids, lo, hi, src, cix } = self;
        let mut src = src;
        let mut cix = cix;
        let pr: &IProbe = &*p;
        let ir: &Vec<Vec<u32>> = &*ids;
        let (used, stop) = probe_rows(pr, ir, lo, hi, &mut src, &mut cix);
        (src, cix, used, stop)
    }
}

/// A buffer capacity for `rows` tuples at `est` pairs per tuple (at most 2^28).
pub fn chunk_cap(rows: usize, est: usize) -> (r: usize)
    ensures r <= 0x1000_0400,
{
    let e = if est == 0 { 1 } else if est > 64 { 64 } else { est };
    if rows <= 0x1000_0000 / e {
        proof { assert(rows * e <= 0x1000_0000) by (nonlinear_arith) requires rows <= 0x1000_0000usize / e, e >= 1; }
        rows * e + 1024
    } else {
        0x1000_0000
    }
}

// ------------------------------------------------------------------------------------------- index joins

pub open spec fn xfacts(ix: KIx, bc: KCol, len: int, v: int) -> bool {
    let (b, e) = kbounds(ix, v);
    &&& 0 <= b <= e <= len
    &&& (ix.sorted || e <= ix.perm@.len())
    &&& forall|p: int| b <= p < e ==> 0 <= #[trigger] kix_row(ix, p) < len && kcol_at(bc, kix_row(ix, p)) as int == v
    &&& forall|p: int, q: int| b <= p < q < e ==> #[trigger] kix_row(ix, p) < #[trigger] kix_row(ix, q)
    &&& forall|i: int| #![trigger kcol_at(bc, i)] 0 <= i < len && kcol_at(bc, i) as int == v ==>
            exists|p: int| b <= p < e && #[trigger] kix_row(ix, p) == i
}

pub open spec fn xcol_ok(ix: KIx, bc: KCol, len: int) -> bool {
    &&& 1 <= ix.starts@.len() <= u32::MAX
    &&& ix.ns == ix.starts@.len()
    &&& kcol_len(bc) == len
    &&& forall|v: int| #[trigger] xfacts(ix, bc, len, v)
}

pub proof fn lemma_xcol(ix: KIx, rows: Seq<Row>, c: int, bc: KCol)
    requires
        kix_ok(ix, rows, c),
        kcol_len(bc) == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] rows[i][c] == Val::Int(kcol_at(bc, i) as int),
    ensures
        xcol_ok(ix, bc, rows.len() as int),
{
    let len = rows.len() as int;
    assert forall|v: int| #[trigger] xfacts(ix, bc, len, v) by {
        assert(kix_facts(ix, rows, c, v));
        let b = kbounds(ix, v).0;
        let e = kbounds(ix, v).1;
        assert forall|p: int| b <= p < e implies 0 <= #[trigger] kix_row(ix, p) < len && kcol_at(bc, kix_row(ix, p)) as int == v by {
            assert(rows[kix_row(ix, p)][c] == Val::Int(v));
            assert(rows[kix_row(ix, p)][c] == Val::Int(kcol_at(bc, kix_row(ix, p)) as int));
        }
        assert forall|i: int| #![trigger kcol_at(bc, i)] 0 <= i < len && kcol_at(bc, i) as int == v implies
            exists|p: int| b <= p < e && #[trigger] kix_row(ix, p) == i by {
            assert(rows[i][c] == Val::Int(kcol_at(bc, i) as int));
            assert(rows[i][c] == Val::Int(v));
        }
    }
}

pub open spec fn ixpos_ok<'a, 'b>(env: &Env<'a, 'b>, pos: int, ix: KIx) -> bool {
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    let t = env.inputs@[xi]->Base_0 as int;
    &&& c0 <= pos < c0 + env.posmap@.len()
    &&& env.inputs@[xi] is Base
    &&& env.tabs.rows@[t] > 0
    &&& env.tabs.ix@[t][c] == Some(ix)
}

pub fn col_index<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<KIx>)
    requires env_ok(env, db),
    ensures r matches Some(ix) ==> ixpos_ok(env, pos as int, ix),
{
    let c0 = env.ctx.len();
    if pos < c0 || pos - c0 >= env.posmap.len() {
        return None;
    }
    let (xi, c) = env.posmap[pos - c0];
    proof {
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(env.posmap@[pos - c0] == (xi, c));
        assert(xi < env.inputs@.len());
        assert(c < input_width(&env.inputs@[xi as int]));
        assert(input_wf(db, &env.inputs@[xi as int]));
    }
    match &env.inputs[xi] {
        Input::Base(t) => {
            let t = *t;
            proof {
                assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, t as int));
            }
            if env.tabs.rows[t] == 0 {
                return None;
            }
            let r: Option<KIx> = env.tabs.ix[t][c];
            r
        },
        Input::Mat(_) => None,
    }
}

pub proof fn lemma_ix_col<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, bc: KCol, ix: KIx)
    requires
        kc_int(bc),
        env_ok(env, db),
        tpos_ok(env, pos, bc, false),
        ixpos_ok(env, pos, ix),
    ensures
        xcol_ok(ix, bc, input_len(db, &env.inputs@[env.posmap@[pos - env.ctx@.len()].0 as int]) as int),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    let tt = env.inputs@[xi]->Base_0 as int;
    assert(tt < TABLE_COUNT);
    assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
    assert(c < table_width(tt));
    let col = env.tabs.cols@[tt][c];
    let nr = env.tabs.rows@[tt] as int;
    assert(tcol_wf(col, nr));
    assert(env.tabs.ix@[tt][c] matches Some(k) ==> kix_ok(k, db.tables[tt], c));
    assert(kix_ok(ix, db.tables[tt], c));
    let rows = db.tables[tt];
    assert(rows.len() == nr);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] rows[i][c] == Val::Int(kcol_at(bc, i) as int) by {
        assert(db.tables[tt][i][c] == tcol_value(col, i));
        lemma_kcol_val(col, bc, false, nr, i);
    }
    lemma_kcol_val(col, bc, false, nr, 0);
    lemma_xcol(ix, rows, c, bc);
    assert(input_len(db, &env.inputs@[xi]) == rows.len());
}

pub fn xrange(ix: &KIx, v: i64) -> (r: (usize, usize))
    requires
        1 <= ix.starts@.len() <= u32::MAX,
        ix.ns == ix.starts@.len(),
    ensures
        (r.0 as int, r.1 as int) == kbounds(*ix, v as int),
    no_unwind
{
    let d = v as i128 - ix.lo as i128;
    if d < 0 || d >= (ix.ns - 1) as i128 {
        return (0, 0);
    }
    let j = d as usize;
    let b = ix.starts[j];
    let e = ix.starts[j + 1];
    (b as usize, e as usize)
}

/// The read-only state of an index probe (shared by the probe tasks): the index of key `xk` over the new input's
/// rows, per key the probe column with the joined input whose ids index it and the build column, and the candidate
/// flags of the new input (`all`: every row is a candidate).
pub struct XProbe {
    pub nk: usize,
    pub xk: usize,
    pub cnt: usize,
    pub len: usize,
    pub ix: KIx,
    pub pcols: Vec<KCol>,
    pub plens: Vec<usize>,
    pub px: Vec<usize>,
    pub bcols: Vec<KCol>,
    pub all: bool,
    pub flags: Vec<bool>,
    /// The candidate test of the new input's rows when given (instead of `flags`): a kernel over its rows.
    pub kern: Option<Kern>,
}

pub open spec fn xpk(p: XProbe, ids: Seq<Vec<u32>>, r: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.pcols@[k], ids[p.px@[k] as int]@[r] as int))
}

pub open spec fn xbk(p: XProbe, row: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.bcols@[k], row))
}

pub open spec fn xmatch(p: XProbe, ids: Seq<Vec<u32>>, r: int, row: int) -> bool {
    xpk(p, ids, r) == xbk(p, row)
}

pub open spec fn xmem(p: XProbe, row: int) -> bool {
    p.all || match p.kern {
        Some(k) => kv(k, row) == Truth::True,
        None => p.flags@[row],
    }
}

pub open spec fn xprobe_wf(p: XProbe, ids: Seq<Vec<u32>>) -> bool {
    &&& p.pcols@.len() == p.nk
    &&& p.plens@.len() == p.nk
    &&& p.px@.len() == p.nk
    &&& p.bcols@.len() == p.nk
    &&& p.xk < p.nk
    &&& p.len < u32::MAX
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.plens@[k] as int == kcol_len(p.pcols@[k])
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] kcol_len(p.bcols@[k]) == p.len
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.px@[k]) < ids.len() && ids[p.px@[k] as int]@.len() == p.cnt
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < p.cnt ==> (#[trigger] ids[p.px@[k] as int]@[r]) < p.plens@[k]
    &&& xcol_ok(p.ix, p.bcols@[p.xk as int], p.len as int)
    &&& (!p.all && p.kern is None ==> p.flags@.len() == p.len)
    &&& (p.kern matches Some(k) ==> kern_wf(k, p.len as nat) && !has_like(k))
}

/// The keys of listed tuple `r` and row `row` other than the index key are equal (the index key is given equal).
pub fn xkeys_eq(p: &XProbe, ids: &Vec<Vec<u32>>, r: usize, row: usize) -> (b: bool)
    requires
        xprobe_wf(*p, ids@),
        r < p.cnt,
        row < p.len,
        kcol_at(p.bcols@[p.xk as int], row as int) == xpk(*p, ids@, r as int)[p.xk as int],
    ensures
        b == xmatch(*p, ids@, r as int, row as int),
    no_unwind
{
    let nk = p.nk;
    let xk = p.xk;
    let mut k: usize = 0;
    while k < nk
        invariant
            xprobe_wf(*p, ids@),
            r < p.cnt,
            row < p.len,
            nk == p.nk,
            xk == p.xk,
            k <= nk,
            kcol_at(p.bcols@[p.xk as int], row as int) == xpk(*p, ids@, r as int)[p.xk as int],
            forall|k2: int| 0 <= k2 < k ==> #[trigger] xpk(*p, ids@, r as int)[k2] == xbk(*p, row as int)[k2],
        decreases nk - k,
    {
        if k != xk {
            let x = ids[p.px[k]][r];
            proof { assert(x < p.plens@[k as int]); }
            let v = kcol_get(&p.pcols[k], x as usize);
            proof { assert(kcol_len(p.bcols@[k as int]) == p.len); }
            let bv = kcol_get(&p.bcols[k], row);
            if v != bv {
                proof { assert(xpk(*p, ids@, r as int)[k as int] != xbk(*p, row as int)[k as int]); }
                return false;
            }
        }
        k = k + 1;
    }
    proof { assert(xpk(*p, ids@, r as int) =~= xbk(*p, row as int)); }
    true
}

/// The first `n` entries of `s, w` are exactly the pairs (listed tuple, flagged row) with equal keys of the listed
/// tuples `lo .. hi`, ordered by tuple and then by row.
pub open spec fn xout_pre(p: XProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& n <= w.len()
    &&& forall|q: int| 0 <= q < n ==> lo <= #[trigger] s[q] < hi && (w[q] as int) < p.len && xmem(p, w[q] as int)
            && xmatch(p, ids, s[q] as int, w[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < n ==> #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2])
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < p.len && xmem(p, i) && #[trigger] xmatch(p, ids, r, i) ==>
            exists|q: int| 0 <= q < n && s[q] == r && w[q] == i
}

pub open spec fn xout_ok(p: XProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& s.len() == w.len()
    &&& xout_pre(p, ids, lo, hi, s, w, s.len() as int)
}

pub proof fn lemma_xout_same(p: XProbe, ids: Seq<Vec<u32>>, lo: int, hi: int, s0: Seq<usize>, w0: Seq<u32>, s: Seq<usize>,
    w: Seq<u32>, n: int)
    requires
        xout_pre(p, ids, lo, hi, s0, w0, n),
        n <= s.len(),
        n <= w.len(),
        forall|q: int| 0 <= q < n ==> s[q] == s0[q] && w[q] == w0[q],
    ensures
        xout_pre(p, ids, lo, hi, s, w, n),
{
    assert forall|q: int| 0 <= q < n implies lo <= #[trigger] s[q] < hi && (w[q] as int) < p.len && xmem(p, w[q] as int)
        && xmatch(p, ids, s[q] as int, w[q] as int) by {
        assert(s[q] == s0[q]);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < n implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]) by {
        assert(s0[q1] < s0[q2] || (s0[q1] == s0[q2] && w0[q1] < w0[q2]));
    }
    assert forall|r: int, i: int| lo <= r < hi && 0 <= i < p.len && xmem(p, i) && #[trigger] xmatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < n && s[q] == r && w[q] == i by {
        let q = choose|q: int| 0 <= q < n && s0[q] == r && w0[q] == i;
        assert(s[q] == r && w[q] == i);
    }
}

pub proof fn lemma_xout_row(p: XProbe, ids: Seq<Vec<u32>>, lo: int, r: int, s: Seq<usize>, w: Seq<u32>, used: int, u: int)
    requires
        lo <= r,
        xout_pre(p, ids, lo, r, s, w, used),
        used <= u <= s.len(),
        u <= w.len(),
        forall|q: int| used <= q < u ==> #[trigger] s[q] == r && (w[q] as int) < p.len && xmem(p, w[q] as int)
            && xmatch(p, ids, r, w[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] w[q1] < #[trigger] w[q2],
        forall|i: int| 0 <= i < p.len && xmem(p, i) && xmatch(p, ids, r, i) ==> exists|q: int| used <= q < u && w[q] == i,
    ensures
        xout_pre(p, ids, lo, r + 1, s, w, u),
{
    assert forall|q: int| 0 <= q < u implies lo <= #[trigger] s[q] < r + 1 && (w[q] as int) < p.len && xmem(p, w[q] as int)
        && xmatch(p, ids, s[q] as int, w[q] as int) by {
        if q >= used {
            assert(s[q] == r);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < u implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]) by {
        if q2 < used {
        } else if q1 < used {
            assert(s[q1] < r);
            assert(s[q2] == r);
        } else {
            assert(s[q1] == r && s[q2] == r);
            assert(w[q1] < w[q2]);
        }
    }
    assert forall|r2: int, i: int| lo <= r2 < r + 1 && 0 <= i < p.len && xmem(p, i) && #[trigger] xmatch(p, ids, r2, i) implies
        exists|q: int| 0 <= q < u && s[q] == r2 && w[q] == i by {
        if r2 < r {
            let q = choose|q: int| 0 <= q < used && s[q] == r2 && w[q] == i;
        } else {
            let q = choose|q: int| used <= q < u && w[q] == i;
            assert(s[q] == r2);
        }
    }
}

pub proof fn lemma_xout_concat(p: XProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, s1: Seq<usize>, w1: Seq<u32>,
    s2: Seq<usize>, w2: Seq<u32>, n2: int)
    requires
        a <= b <= d,
        xout_ok(p, ids, a, b, s1, w1),
        xout_pre(p, ids, b, d, s2, w2, n2),
    ensures
        xout_ok(p, ids, a, d, s1 + s2.subrange(0, n2), w1 + w2.subrange(0, n2)),
{
    let s = s1 + s2.subrange(0, n2);
    let w = w1 + w2.subrange(0, n2);
    let l1 = s1.len() as int;
    assert(s.len() == l1 + n2);
    assert(w.len() == l1 + n2);
    assert forall|q: int| 0 <= q < s.len() implies (q < l1 ==> s[q] == s1[q] && w[q] == w1[q])
        && (q >= l1 ==> s[q] == s2[q - l1] && w[q] == w2[q - l1]) by {}
    assert forall|q: int| 0 <= q < s.len() implies a <= #[trigger] s[q] < d && (w[q] as int) < p.len && xmem(p, w[q] as int)
        && xmatch(p, ids, s[q] as int, w[q] as int) by {
        if q < l1 {
            assert(s[q] == s1[q] && w[q] == w1[q]);
        } else {
            assert(s[q] == s2[q - l1] && w[q] == w2[q - l1]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]) by {
        if q2 < l1 {
            assert(s[q1] == s1[q1] && w[q1] == w1[q1]);
            assert(s[q2] == s1[q2] && w[q2] == w1[q2]);
        } else if q1 < l1 {
            assert(s[q1] == s1[q1]);
            assert(s[q2] == s2[q2 - l1]);
            assert(s1[q1] < b);
            assert(b <= s2[q2 - l1]);
        } else {
            assert(s[q1] == s2[q1 - l1] && w[q1] == w2[q1 - l1]);
            assert(s[q2] == s2[q2 - l1] && w[q2] == w2[q2 - l1]);
            assert(s2[q1 - l1] < s2[q2 - l1] || (s2[q1 - l1] == s2[q2 - l1] && w2[q1 - l1] < w2[q2 - l1]));
        }
    }
    assert forall|r: int, i: int| a <= r < d && 0 <= i < p.len && xmem(p, i) && #[trigger] xmatch(p, ids, r, i) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == i by {
        if r < b {
            let q = choose|q: int| 0 <= q < s1.len() && s1[q] == r && w1[q] == i;
            assert(s[q] == r && w[q] == i);
        } else {
            let q = choose|q: int| 0 <= q < n2 && s2[q] == r && w2[q] == i;
            assert(s[q + l1] == r && w[q + l1] == i);
        }
    }
}

pub proof fn lemma_xout_empty(p: XProbe, ids: Seq<Vec<u32>>, a: int, s: Seq<usize>, w: Seq<u32>)
    requires s.len() == 0, w.len() == 0,
    ensures xout_ok(p, ids, a, a, s, w),
{
}

/// Probes listed tuples `lo, lo + 1, ...` through the index into the buffers `src, wid` (`no_unwind`: usable in
/// worker bodies): returns `(used, stop)` with the first `used` entries exactly the pairs of tuples `lo .. stop`;
/// `stop < hi` when the buffers are full.
#[verifier::spinoff_prover]
pub fn xprobe_rows(p: &XProbe, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, src: &mut Vec<usize>, wid: &mut Vec<u32>) -> (res: (usize, usize))
    requires
        xprobe_wf(*p, ids@),
        lo <= hi <= p.cnt,
        old(src)@.len() == old(wid)@.len(),
    ensures
        final(src)@.len() == old(src)@.len(),
        final(wid)@.len() == old(wid)@.len(),
        res.0 <= final(src)@.len(),
        lo <= res.1 <= hi,
        xout_pre(*p, ids@, lo as int, res.1 as int, final(src)@, final(wid)@, res.0 as int),
    no_unwind
{
    let cap = src.len();
    let xk = p.xk;
    let mut used: usize = 0;
    let mut r: usize = lo;
    while r < hi
        invariant
            xprobe_wf(*p, ids@),
            xk == p.xk,
            lo <= r <= hi,
            hi <= p.cnt,
            cap == old(src)@.len(),
            cap == old(wid)@.len(),
            src@.len() == cap,
            wid@.len() == cap,
            used <= cap,
            xout_pre(*p, ids@, lo as int, r as int, src@, wid@, used as int),
        decreases hi - r,
    {
        let x = ids[p.px[xk]][r];
        proof { assert(x < p.plens@[xk as int]); }
        let v = kcol_get(&p.pcols[xk], x as usize);
        let ghost bc = p.bcols@[xk as int];
        let ghost len = p.len as int;
        proof {
            assert(v == xpk(*p, ids@, r as int)[xk as int]);
            assert(xfacts(p.ix, bc, len, v as int));
        }
        let (b, e) = xrange(&p.ix, v);
        let ghost s0 = src@;
        let ghost w0 = wid@;
        let mut u: usize = used;
        let mut pos: usize = b;
        while pos < e
            invariant
                xprobe_wf(*p, ids@),
                xk == p.xk,
                bc == p.bcols@[xk as int],
                len == p.len as int,
                lo <= r < hi,
                hi <= p.cnt,
                cap == old(src)@.len(),
                cap == old(wid)@.len(),
                src@.len() == cap,
                wid@.len() == cap,
                used <= u <= cap,
                b <= pos <= e,
                (b as int, e as int) == kbounds(p.ix, v as int),
                xfacts(p.ix, bc, len, v as int),
                v == xpk(*p, ids@, r as int)[xk as int],
                xout_pre(*p, ids@, lo as int, r as int, s0, w0, used as int),
                forall|q: int| 0 <= q < used ==> src@[q] == s0[q] && wid@[q] == w0[q],
                forall|q: int| used <= q < u ==> #[trigger] src@[q] == r && (wid@[q] as int) < p.len && xmem(*p, wid@[q] as int)
                    && xmatch(*p, ids@, r as int, wid@[q] as int) && (pos < e ==> (wid@[q] as int) < kix_row(p.ix, pos as int)),
                forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] wid@[q1] < #[trigger] wid@[q2],
                forall|p2: int| b <= p2 < pos && xmem(*p, kix_row(p.ix, p2)) && xmatch(*p, ids@, r as int, #[trigger] kix_row(p.ix, p2)) ==>
                    exists|q: int| used <= q < u && wid@[q] as int == kix_row(p.ix, p2),
            decreases e - pos,
        {
            let row = kix_row_exec(&p.ix, pos);
            let ghost u0 = u;
            let ghost sp = src@;
            let ghost wp = wid@;
            proof {
                assert(0 <= kix_row(p.ix, pos as int) < len && kcol_at(bc, kix_row(p.ix, pos as int)) as int == v as int);
            }
            let flagged = p.all || match &p.kern {
                Some(k) => kern_true(k, row, Ghost(p.len as nat)),
                None => p.flags[row],
            };
            let hit = flagged && xkeys_eq(p, ids, r, row);
            if hit {
                if u >= cap {
                    proof { lemma_xout_same(*p, ids@, lo as int, r as int, s0, w0, src@, wid@, used as int); }
                    return (used, r);
                }
                src[u] = r;
                wid[u] = row as u32;
                u = u + 1;
            }
            proof {
                assert(forall|q: int| 0 <= q < u0 ==> src@[q] == sp[q] && wid@[q] == wp[q]);
                if pos + 1 < e {
                    assert(kix_row(p.ix, pos as int) < kix_row(p.ix, pos + 1));
                }
                assert forall|q: int| used <= q < u implies #[trigger] src@[q] == r && (wid@[q] as int) < p.len && xmem(*p, wid@[q] as int)
                    && xmatch(*p, ids@, r as int, wid@[q] as int) && (pos + 1 < e ==> (wid@[q] as int) < kix_row(p.ix, pos + 1)) by {
                    if q < u0 {
                        assert(sp[q] == r && (wp[q] as int) < kix_row(p.ix, pos as int));
                    } else {
                        assert(wid@[q] as int == row as int);
                    }
                }
                assert forall|q1: int, q2: int| used <= q1 < q2 < u implies #[trigger] wid@[q1] < #[trigger] wid@[q2] by {
                    if q2 < u0 {
                        assert(wp[q1] < wp[q2]);
                    } else {
                        assert((wp[q1] as int) < kix_row(p.ix, pos as int));
                    }
                }
                assert forall|p2: int| b <= p2 < pos + 1 && xmem(*p, kix_row(p.ix, p2)) && xmatch(*p, ids@, r as int, #[trigger] kix_row(p.ix, p2)) implies
                    exists|q: int| used <= q < u && wid@[q] as int == kix_row(p.ix, p2) by {
                    if p2 < pos {
                        let q = choose|q: int| used <= q < u0 && wp[q] as int == kix_row(p.ix, p2);
                        assert(wid@[q] == wp[q]);
                    } else {
                        assert(hit);
                        assert(wid@[u0 as int] as int == kix_row(p.ix, p2));
                    }
                }
            }
            pos = pos + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < p.len && xmem(*p, i) && xmatch(*p, ids@, r as int, i) implies
                exists|q: int| used <= q < u && wid@[q] == i by {
                assert(xpk(*p, ids@, r as int)[xk as int] == xbk(*p, i)[xk as int]);
                assert(kcol_at(bc, i) as int == v as int);
                let p2 = choose|p2: int| b <= p2 < e && #[trigger] kix_row(p.ix, p2) == i;
                assert(xmatch(*p, ids@, r as int, kix_row(p.ix, p2)));
                let q = choose|q: int| used <= q < u && wid@[q] as int == kix_row(p.ix, p2);
                assert(wid@[q] == i);
            }
            lemma_xout_same(*p, ids@, lo as int, r as int, s0, w0, src@, wid@, used as int);
            lemma_xout_row(*p, ids@, lo as int, r as int, src@, wid@, used as int, u as int);
        }
        used = u;
        r = r + 1;
    }
    (used, hi)
}

/// Appends to `s, w` the pairs of listed tuples `lo .. hi` (calling thread), probing into buffers of growing size
/// (`false`: out of rounds).
pub fn xprobe_append(p: &XProbe, ids: &Vec<Vec<u32>>, a: usize, lo: usize, hi: usize, cap0: usize, s: &mut Vec<usize>, w: &mut Vec<u32>) -> (ok: bool)
    requires
        xprobe_wf(*p, ids@),
        a <= lo <= hi <= p.cnt,
        xout_ok(*p, ids@, a as int, lo as int, old(s)@, old(w)@),
    ensures
        ok ==> xout_ok(*p, ids@, a as int, hi as int, final(s)@, final(w)@),
{
    let mut at = lo;
    let mut cap: usize = if cap0 < 1024 { 1024 } else if cap0 > 0x1000_0000 { 0x1000_0000 } else { cap0 };
    let mut fuel: usize = 64;
    while at < hi && fuel > 0
        invariant
            xprobe_wf(*p, ids@),
            a <= lo <= at <= hi,
            hi <= p.cnt,
            1024 <= cap <= 0x1000_0000,
            xout_ok(*p, ids@, a as int, at as int, s@, w@),
        decreases fuel,
    {
        let mut bs: Vec<usize> = vec![0usize; cap];
        let mut bw: Vec<u32> = vec![0u32; cap];
        let (used, stop) = xprobe_rows(p, ids, at, hi, &mut bs, &mut bw);
        let ghost s1 = s@;
        let ghost w1 = w@;
        let ghost bsv = bs@;
        let ghost bwv = bw@;
        take_usize(s, bs, used);
        take_u32(w, bw, used);
        proof {
            lemma_xout_concat(*p, ids@, a as int, at as int, stop as int, s1, w1, bsv, bwv, used as int);
        }
        at = stop;
        if cap < 0x0800_0000 {
            cap = cap * 2;
        }
        fuel = fuel - 1;
    }
    at == hi
}

/// One worker task of an index probe: the pairs of listed tuples `lo .. hi`, into the preallocated buffers.
pub struct XProbeTask {
    pub p: Arc<XProbe>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub src: Vec<usize>,
    pub wid: Vec<u32>,
}

impl WorkerTask for XProbeTask {
    type Output = (Vec<usize>, Vec<u32>, usize, usize);

    open spec fn pre(&self) -> bool {
        &&& xprobe_wf(*self.p, (*self.ids)@)
        &&& self.lo <= self.hi <= (*self.p).cnt
        &&& self.src@.len() == self.wid@.len()
    }

    open spec fn post(&self, o: (Vec<usize>, Vec<u32>, usize, usize)) -> bool {
        &&& self.lo <= o.3 <= self.hi
        &&& xout_pre(*self.p, (*self.ids)@, self.lo as int, o.3 as int, o.0@, o.1@, o.2 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<usize>, Vec<u32>, usize, usize)) {
        let XProbeTask { p, ids, lo, hi, src, wid } = self;
        let mut src = src;
        let mut wid = wid;
        let pr: &XProbe = &*p;
        let ir: &Vec<Vec<u32>> = &*ids;
        let (used, stop) = xprobe_rows(pr, ir, lo, hi, &mut src, &mut wid);
        (src, wid, used, stop)
    }
}

pub proof fn lemma_ipiece_push(p: IProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, ps: Seq<Piece>, pc: Piece)
    requires
        a <= b <= d <= p.cnt,
        iout_ok(p, ids, a, b, pcs_s(ps), pcs_w(ps)),
        pieces_ok(ps),
        pieces_slt(ps, p.cnt as int),
        pieces_wlt(ps, p.m as int),
        iout_pre(p, ids, b, d, pc.src@, pc.w@, pc.used as int),
    ensures
        iout_ok(p, ids, a, d, pcs_s(ps.push(pc)), pcs_w(ps.push(pc))),
        pieces_ok(ps.push(pc)),
        pieces_slt(ps.push(pc), p.cnt as int),
        pieces_wlt(ps.push(pc), p.m as int),
{
    let ps2 = ps.push(pc);
    lemma_pcs_push(ps, pc);
    lemma_iout_concat(p, ids, a, b, d, pcs_s(ps), pcs_w(ps), pc.src@, pc.w@, pc.used as int);
    assert forall|q: int| 0 <= q < ps2.len() implies (#[trigger] ps2[q]).used <= ps2[q].src@.len() && ps2[q].used <= ps2[q].w@.len() by {
        if q < ps.len() { assert(ps2[q] == ps[q]); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].src@[u] as int) < p.cnt by {
        if q < ps.len() { assert(ps2[q] == ps[q]); } else { assert(ps2[q] == pc); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].w@[u] as int) < p.m by {
        if q < ps.len() {
            assert(ps2[q] == ps[q]);
        } else {
            assert(ps2[q] == pc);
            assert(b <= pc.src@[u] < d);
        }
    }
}

/// The key pairs of every listed tuple as pieces: on `nt` worker tasks over contiguous chunks of the list (a chunk
/// whose buffers fill up is finished on the calling thread as one more piece), or on the calling thread (`nt == 1`).
pub fn int_probe_pieces(p: Arc<IProbe>, ids: Arc<Vec<Vec<u32>>>, nt: usize, est: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<Piece>>)
    requires
        iprobe_wf(*p, (*ids)@),
        1 <= nt <= MAX_WORKERS,
        nt == 1 || nt <= (*p).cnt,
    ensures
        r matches Some(ps) ==> iout_ok(*p, (*ids)@, 0, (*p).cnt as int, pcs_s(ps@), pcs_w(ps@))
            && pieces_ok(ps@) && pieces_slt(ps@, (*p).cnt as int) && pieces_wlt(ps@, (*p).m as int),
{
    let ghost ig = (*ids)@;
    let pr: &IProbe = &*p;
    let ir: &Vec<Vec<u32>> = &*ids;
    let cnt = pr.cnt;
    let mut ps: Vec<Piece> = Vec::new();
    proof { lemma_iout_empty(*pr, ig, 0, pcs_s(ps@), pcs_w(ps@)); }
    if nt == 1 {
        let mut s: Vec<usize> = Vec::new();
        let mut c: Vec<u32> = Vec::new();
        let cap = chunk_cap(cnt, est);
        proof { lemma_iout_empty(*pr, ig, 0, s@, c@); }
        if !probe_append(pr, ir, 0, 0, cnt, cap, &mut s, &mut c) {
            return None;
        }
        let used = s.len();
        let pc = Piece { src: s, w: c, used };
        proof { lemma_ipiece_push(*pr, ig, 0, 0, cnt as int, ps@, pc); }
        ps.push(pc);
        return Some(ps);
    }
    let size = cnt / nt;
    proof {
        assert(size * nt <= cnt) by (nonlinear_arith) requires size == cnt / nt, nt >= 1, cnt >= 0;
    }
    let mut tasks: Vec<ProbeTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= cnt,
            (*ids)@ == ig,
            cnt == (*p).cnt,
            iprobe_wf(*p, ig),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].p == *p
                &&& (*tasks@[q].ids)@ == ig
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, cnt as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, cnt as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, cnt as int);
            assert(i * size <= cnt) by (nonlinear_arith) requires i < nt, size * nt <= cnt, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= cnt) by (nonlinear_arith) requires i + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { cnt } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, cnt as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, cnt as int));
        }
        let cap = chunk_cap(hi - lo, est);
        let src: Vec<usize> = crate::agent::joins::fact_last_join::zv_usize(cap);
        let cix: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(cap);
        let task = ProbeTask { p: p.clone(), ids: ids.clone(), lo, hi, src, cix };
        proof {
            assert(*task.p == *p);
            assert((*task.ids)@ == ig);
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs0 = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs0@;
    let mut outs = outs0;
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= cnt,
            *pr == *p,
            ir@ == ig,
            cnt == (*p).cnt,
            iprobe_wf(*p, ig),
            ov.len() == nt,
            ts.len() == nt,
            outs@ == ov.subrange(q as int, nt as int),
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(ov[j]) && *ts[j].p == *p && (*ts[j].ids)@ == ig
                && ts[j].lo == chunk_lo(j, size as int, nt as int, cnt as int)
                && ts[j].hi == chunk_lo(j + 1, size as int, nt as int, cnt as int),
            0 <= chunk_lo(q as int, size as int, nt as int, cnt as int) <= cnt,
            iout_ok(*p, ig, 0, chunk_lo(q as int, size as int, nt as int, cnt as int), pcs_s(ps@), pcs_w(ps@)),
            pieces_ok(ps@),
            pieces_slt(ps@, cnt as int),
            pieces_wlt(ps@, (*p).m as int),
        decreases nt - q,
    {
        proof {
            assert(ts[q as int].post(ov[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, cnt as int);
        }
        let o = outs.remove(0);
        proof {
            assert(o == ov[q as int]);
            assert(outs@ =~= ov.subrange(q + 1, nt as int));
        }
        let lo = q * size;
        proof {
            assert(q * size <= cnt) by (nonlinear_arith) requires q < nt, size * nt <= cnt, size >= 0;
            assert(lo as int == chunk_lo(q as int, size as int, nt as int, cnt as int));
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            if q + 1 < nt {
                assert((q + 1) * size <= cnt) by (nonlinear_arith) requires q + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let hi = if q + 1 == nt { cnt } else { lo + size };
        proof {
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            assert(hi as int == chunk_lo(q + 1, size as int, nt as int, cnt as int));
        }
        let (src, cix, used, stop) = o;
        let pc = Piece { src, w: cix, used };
        proof { lemma_ipiece_push(*pr, ig, 0, lo as int, stop as int, ps@, pc); }
        ps.push(pc);
        if stop < hi {
            let mut s2: Vec<usize> = Vec::new();
            let mut c2: Vec<u32> = Vec::new();
            let cap = chunk_cap(hi - stop, 2);
            proof { lemma_iout_empty(*pr, ig, stop as int, s2@, c2@); }
            if !probe_append(pr, ir, stop, stop, hi, cap, &mut s2, &mut c2) {
                return None;
            }
            let u2 = s2.len();
            let pc2 = Piece { src: s2, w: c2, used: u2 };
            proof { lemma_ipiece_push(*pr, ig, 0, stop as int, hi as int, ps@, pc2); }
            ps.push(pc2);
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, cnt as int) == cnt);
    }
    Some(ps)
}

pub proof fn lemma_xpiece_push(p: XProbe, ids: Seq<Vec<u32>>, a: int, b: int, d: int, ps: Seq<Piece>, pc: Piece)
    requires
        a <= b <= d <= p.cnt,
        xout_ok(p, ids, a, b, pcs_s(ps), pcs_w(ps)),
        pieces_ok(ps),
        pieces_slt(ps, p.cnt as int),
        xout_pre(p, ids, b, d, pc.src@, pc.w@, pc.used as int),
    ensures
        xout_ok(p, ids, a, d, pcs_s(ps.push(pc)), pcs_w(ps.push(pc))),
        pieces_ok(ps.push(pc)),
        pieces_slt(ps.push(pc), p.cnt as int),
{
    let ps2 = ps.push(pc);
    lemma_pcs_push(ps, pc);
    lemma_xout_concat(p, ids, a, b, d, pcs_s(ps), pcs_w(ps), pc.src@, pc.w@, pc.used as int);
    assert forall|q: int| 0 <= q < ps2.len() implies (#[trigger] ps2[q]).used <= ps2[q].src@.len() && ps2[q].used <= ps2[q].w@.len() by {
        if q < ps.len() { assert(ps2[q] == ps[q]); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].src@[u] as int) < p.cnt by {
        if q < ps.len() { assert(ps2[q] == ps[q]); } else { assert(ps2[q] == pc); }
    }
}

/// The index pairs of every listed tuple as pieces: on `nt` worker tasks over contiguous chunks of the list (a chunk
/// whose buffers fill up is finished on the calling thread as one more piece), or on the calling thread (`nt == 1`).
pub fn xprobe_pieces(p: Arc<XProbe>, ids: Arc<Vec<Vec<u32>>>, nt: usize, est: usize, dispatch: &mut Dispatch)
    -> (r: Option<Vec<Piece>>)
    requires
        xprobe_wf(*p, (*ids)@),
        1 <= nt <= MAX_WORKERS,
        nt == 1 || nt <= (*p).cnt,
    ensures
        r matches Some(ps) ==> xout_ok(*p, (*ids)@, 0, (*p).cnt as int, pcs_s(ps@), pcs_w(ps@))
            && pieces_ok(ps@) && pieces_slt(ps@, (*p).cnt as int),
{
    let ghost ig = (*ids)@;
    let pr: &XProbe = &*p;
    let ir: &Vec<Vec<u32>> = &*ids;
    let cnt = pr.cnt;
    let mut ps: Vec<Piece> = Vec::new();
    proof { lemma_xout_empty(*pr, ig, 0, pcs_s(ps@), pcs_w(ps@)); }
    if nt == 1 {
        let mut s: Vec<usize> = Vec::new();
        let mut w: Vec<u32> = Vec::new();
        let cap = chunk_cap(cnt, est);
        proof { lemma_xout_empty(*pr, ig, 0, s@, w@); }
        if !xprobe_append(pr, ir, 0, 0, cnt, cap, &mut s, &mut w) {
            return None;
        }
        let used = s.len();
        let pc = Piece { src: s, w, used };
        proof { lemma_xpiece_push(*pr, ig, 0, 0, cnt as int, ps@, pc); }
        ps.push(pc);
        return Some(ps);
    }
    let size = cnt / nt;
    proof {
        assert(size * nt <= cnt) by (nonlinear_arith) requires size == cnt / nt, nt >= 1, cnt >= 0;
    }
    let mut tasks: Vec<XProbeTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            size * nt <= cnt,
            (*ids)@ == ig,
            cnt == (*p).cnt,
            xprobe_wf(*p, ig),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].p == *p
                &&& (*tasks@[q].ids)@ == ig
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, cnt as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, cnt as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, cnt as int);
            assert(i * size <= cnt) by (nonlinear_arith) requires i < nt, size * nt <= cnt, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= cnt) by (nonlinear_arith) requires i + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { cnt } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, cnt as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, cnt as int));
        }
        let cap = chunk_cap(hi - lo, est);
        let src: Vec<usize> = crate::agent::joins::fact_last_join::zv_usize(cap);
        let wid: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(cap);
        let task = XProbeTask { p: p.clone(), ids: ids.clone(), lo, hi, src, wid };
        proof {
            assert(*task.p == *p);
            assert((*task.ids)@ == ig);
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs0 = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs0@;
    let mut outs = outs0;
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= cnt,
            *pr == *p,
            ir@ == ig,
            cnt == (*p).cnt,
            xprobe_wf(*p, ig),
            ov.len() == nt,
            ts.len() == nt,
            outs@ == ov.subrange(q as int, nt as int),
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(ov[j]) && *ts[j].p == *p && (*ts[j].ids)@ == ig
                && ts[j].lo == chunk_lo(j, size as int, nt as int, cnt as int)
                && ts[j].hi == chunk_lo(j + 1, size as int, nt as int, cnt as int),
            0 <= chunk_lo(q as int, size as int, nt as int, cnt as int) <= cnt,
            xout_ok(*p, ig, 0, chunk_lo(q as int, size as int, nt as int, cnt as int), pcs_s(ps@), pcs_w(ps@)),
            pieces_ok(ps@),
            pieces_slt(ps@, cnt as int),
        decreases nt - q,
    {
        proof {
            assert(ts[q as int].post(ov[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, cnt as int);
        }
        let o = outs.remove(0);
        proof {
            assert(o == ov[q as int]);
            assert(outs@ =~= ov.subrange(q + 1, nt as int));
        }
        let lo = q * size;
        proof {
            assert(q * size <= cnt) by (nonlinear_arith) requires q < nt, size * nt <= cnt, size >= 0;
            assert(lo as int == chunk_lo(q as int, size as int, nt as int, cnt as int));
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            if q + 1 < nt {
                assert((q + 1) * size <= cnt) by (nonlinear_arith) requires q + 1 < nt, size * nt <= cnt, size >= 0;
            }
        }
        let hi = if q + 1 == nt { cnt } else { lo + size };
        proof {
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
            assert(hi as int == chunk_lo(q + 1, size as int, nt as int, cnt as int));
        }
        let (src, wid, used, stop) = o;
        let pc = Piece { src, w: wid, used };
        proof { lemma_xpiece_push(*pr, ig, 0, lo as int, stop as int, ps@, pc); }
        ps.push(pc);
        if stop < hi {
            let mut s2: Vec<usize> = Vec::new();
            let mut w2: Vec<u32> = Vec::new();
            let cap = chunk_cap(hi - stop, 2);
            proof { lemma_xout_empty(*pr, ig, stop as int, s2@, w2@); }
            if !xprobe_append(pr, ir, stop, stop, hi, cap, &mut s2, &mut w2) {
                return None;
            }
            let u2 = s2.len();
            let pc2 = Piece { src: s2, w: w2, used: u2 };
            proof { lemma_xpiece_push(*pr, ig, 0, stop as int, hi as int, ps@, pc2); }
            ps.push(pc2);
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, cnt as int) == cnt);
    }
    Some(ps)
}

// ------------------------------------------------------------------------------------------- index-join steps

pub open spec fn xprobe_for(p: XProbe, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, cnt: nat) -> bool {
    &&& p.nk == ks.len()
    &&& p.cnt == cnt
    &&& p.pcols@ == pcs
    &&& p.bcols@ == bcs
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.px@[k] == ks[k].x
    &&& kcols_int(pcs, bcs)
}

pub open spec fn xflags_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, y: int, p: XProbe) -> bool {
    &&& p.len == input_len(db, &env.inputs@[y])
    &&& forall|i: int| 0 <= i < p.len ==> #[trigger] xmem(p, i) == cand_ok(db, env, pv, ms, y, i as u32)
}

pub proof fn lemma_xmatch_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: XProbe, pcs: Seq<KCol>,
    bcs: Seq<KCol>, dates: Seq<bool>, r: int, id: u32)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        tkeys_ok(env, ks, pcs, bcs, dates),
        xprobe_for(p, ks, pcs, bcs, cnt),
        0 <= r < cnt,
        cand_ok(db, env, pv, ms, y, id),
    ensures
        xmatch(p, ids, r, id as int) == keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, id)),
{
    let t = ltup(ids, jset, r);
    let pvs = probe_vals(db, env, t, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let a = xpk(p, ids, r);
    let b = xbk(p, id as int);
    assert(good(db, env, pv, ms, jset, t));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], b[k]) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
        assert(kc_int(pcs[k]) && kc_int(bcs[k]));
        lemma_list_id(db, env, pv, ms, jset, ids, cnt, y, ks[k], pcs[k], dates[k], r);
        lemma_build_id(db, env, pv, ms, jset, y, ks[k], bcs[k], dates[k], id);
        assert(p.px@[k] == ks[k].x);
        assert(p.pcols@[k] == pcs[k]);
        assert(p.bcols@[k] == bcs[k]);
    }
    assert(all_hkind(pvs)) by {
        assert forall|k: int| 0 <= k < pvs.len() implies hkind(#[trigger] pvs[k]) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    assert(all_hkind(bvs)) by {
        assert forall|k: int| 0 <= k < bvs.len() implies hkind(#[trigger] bvs[k]) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    assert(no_null(pvs)) by {
        assert forall|k: int| 0 <= k < pvs.len() implies !(#[trigger] pvs[k] is Null) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, id);
    if a == b {
        assert forall|k: int| 0 <= k < ks.len() implies pvs[k] == bvs[k] by {
            assert(pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], b[k]));
        }
        assert(pvs =~= bvs);
    }
    if pvs == bvs {
        assert forall|k: int| 0 <= k < ks.len() implies a[k] == b[k] by {
            assert(pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], b[k]));
            assert(pvs[k] == bvs[k]);
        }
        assert(a =~= b);
    }
}

/// The row pairs of a step: exactly the pairs (listed tuple `s[q]`, candidate `w[q]` of `y`) on which the keys are
/// `True`, each once.
pub open spec fn rpairs_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, ks: Seq<JKey>, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& s.len() == w.len()
    &&& forall|q: int| 0 <= q < s.len() ==> (#[trigger] s[q]) < cnt && cand_ok(db, env, pv, ms, y, w[q])
            && keys_true(db, env, pv, ks, ltup(ids, jset, s[q] as int).update(y, w[q]))
    &&& forall|q1: int, q2: int| 0 <= q1 < s.len() && 0 <= q2 < s.len() && q1 != q2 ==>
            #[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2]
    &&& forall|r: int, id: u32| 0 <= r < cnt && cand_ok(db, env, pv, ms, y, id)
            && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, id)) ==>
            exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == id
}

pub proof fn lemma_xpairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: XProbe, pcs: Seq<KCol>,
    bcs: Seq<KCol>, dates: Seq<bool>, s: Seq<usize>, w: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        tkeys_ok(env, ks, pcs, bcs, dates),
        xprobe_for(p, ks, pcs, bcs, cnt),
        xflags_ok(db, env, pv, ms, y, p),
        xout_ok(p, ids, 0, cnt as int, s, w),
    ensures
        rpairs_exact(db, env, pv, ms, jset, ids, cnt, y, ks, s, w),
{
    assert forall|q: int| 0 <= q < s.len() implies (#[trigger] s[q]) < cnt && cand_ok(db, env, pv, ms, y, w[q])
        && keys_true(db, env, pv, ks, ltup(ids, jset, s[q] as int).update(y, w[q])) by {
        assert(xout_pre(p, ids, 0, cnt as int, s, w, s.len() as int));
        assert(0 <= s[q] < cnt && (w[q] as int) < p.len && xmem(p, w[q] as int));
        assert(xmem(p, w[q] as int) == cand_ok(db, env, pv, ms, y, (w[q] as int) as u32));
        assert(cand_ok(db, env, pv, ms, y, (w[q] as int) as u32));
        lemma_xmatch_keys(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, pcs, bcs, dates, s[q] as int, w[q]);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < s.len() && 0 <= q2 < s.len() && q1 != q2 implies
        #[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2] by {
        if q1 < q2 {
            assert(s[q1] < s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]));
        } else {
            assert(s[q2] < s[q1] || (s[q2] == s[q1] && w[q2] < w[q1]));
        }
    }
    assert forall|r: int, id: u32| 0 <= r < cnt && cand_ok(db, env, pv, ms, y, id)
        && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, id)) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == id by {
        lemma_cand_lt(db, env, pv, ms, y, id);
        assert(xmem(p, id as int) == cand_ok(db, env, pv, ms, y, (id as int) as u32));
        lemma_xmatch_keys(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, pcs, bcs, dates, r, id);
        assert(xmatch(p, ids, r, id as int));
    }
}

pub proof fn lemma_rpairs_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, s: Seq<usize>, w: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        resid.len() == 0,
        rpairs_exact(db, env, pv, ms, jset, ids, cnt, y, ks, s, w),
    ensures
        pairs_exact(db, env, pv, ms, jset, ids, cnt, y, s, w),
{
    let j2 = jset.update(y, true);
    assert forall|r: int| 0 <= r < s.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids, jset, y, s, w, r)) by {
        let t = ltup(ids, jset, s[r] as int);
        assert(s[r] < cnt);
        assert(good(db, env, pv, ms, jset, t));
        lemma_extend_good(db, env, pv, ms, jset, y, t, w[r], ks, resid);
    }
    assert forall|r1: int, r2: int| 0 <= r1 < r2 < s.len() implies (#[trigger] s[r1] != #[trigger] s[r2] || w[r1] != w[r2]) by {
        assert(s[r1] != s[r2] || w[r1] != w[r2]);
    }
    assert(pairs_sound(db, env, pv, ms, jset, ids, y, s, w));
    assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids, jset, y, s, w, t2) by {
        lemma_restrict_good(db, env, pv, ms, jset, y, t2);
        let t0 = t2.update(y, NULL_ID);
        let id = t2[y];
        let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids, jset, r0) == t0;
        lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
        assert(ltup(ids, jset, r0).update(y, id) == t2);
        assert(keys_true(db, env, pv, ks, ltup(ids, jset, r0).update(y, id)));
        let q0 = choose|q0: int| 0 <= q0 < s.len() && s[q0] == r0 && w[q0] == id;
        assert(ext(ids, jset, y, s, w, q0) == t2);
    }
}

/// The outputs of a step from its row pairs: the pairs on which the residuals are `True`.
#[verifier::spinoff_prover]
pub fn finish_rows<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, Ghost(cy): Ghost<Seq<u32>>, resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>,
    s: &Vec<usize>, w: &Vec<u32>) -> (res: Option<(Vec<usize>, Vec<u32>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
        rpairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
    ensures
        res matches Some(p) ==> pairs_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat, y as int, p.0@, p.1@),
{
    let ghost pv = conj_views(conjs@);
    let n = jset.len();
    let len = s.len();
    let nr = resid.len();
    let mut scratch = null_ids(n);
    let mut os: Vec<usize> = Vec::with_capacity(len);
    let mut on: Vec<u32> = Vec::with_capacity(len);
    let ghost mut from: Seq<int> = Seq::empty();
    let ghost j2 = jset@.update(y as int, true);
    let mut q: usize = 0;
    while q < len
        invariant
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            j2 == jset@.update(y as int, true),
            step_ok(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, cy, ks, resid@),
            rpairs_exact(db, env, pv, ms, jset@, ids@, cnt as nat, y as int, ks, s@, w@),
            len == s@.len(),
            nr == resid@.len(),
            n == jset@.len(),
            q <= len,
            scratch_ok(scratch@, jset@),
            os@.len() == from.len(),
            on@.len() == from.len(),
            forall|j: int| 0 <= j < from.len() ==> 0 <= #[trigger] from[j] < q,
            forall|j1: int, j3: int| 0 <= j1 < j3 < from.len() ==> #[trigger] from[j1] < #[trigger] from[j3],
            forall|j: int| 0 <= j < from.len() ==> #[trigger] os@[j] == s@[from[j]] && on@[j] == w@[from[j]],
            forall|j: int| 0 <= j < from.len() ==> (#[trigger] os@[j]) < cnt,
            forall|j: int| 0 <= j < from.len() ==> good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)),
            forall|q2: int| 0 <= q2 < q && resid_true(db, env, pv, resid@, #[trigger] ext(ids@, jset@, y as int, s@, w@, q2)) ==>
                exists|j: int| 0 <= j < from.len() && from[j] == q2,
        decreases len - q,
    {
        let r = s[q];
        let id = w[q];
        let ghost t = ltup(ids@, jset@, r as int);
        let ghost t2 = t.update(y as int, id);
        proof {
            assert(r < cnt);
            assert(keys_true(db, env, pv, ks, t2));
            assert(good(db, env, pv, ms, jset@, t));
            lemma_good_shaped(db, env, pv, ms, jset@, t);
            assert(cand_ok(db, env, pv, ms, y as int, id));
            lemma_cand_lt(db, env, pv, ms, y as int, id);
            assert(shaped(db, env.inputs@, j2, t2));
            lemma_shaped_ok(db, env.inputs@, j2, t2);
            assert(ext(ids@, jset@, y as int, s@, w@, q as int) == t2);
        }
        let keep = if nr == 0 {
            true
        } else {
            fill_scratch(jset, ids, cnt, r, &mut scratch);
            scratch.set(y, id);
            proof { assert(scratch@ =~= t2); }
            let res = all_true_at(env, conjs, subs, resid, &scratch, Ghost(db));
            scratch.set(y, NULL_ID);
            proof { assert(scratch@ =~= t); }
            match res {
                None => { return None; },
                Some(b) => b,
            }
        };
        proof {
            assert(keep == resid_true(db, env, pv, resid@, t2));
        }
        let ghost from_b = from;
        if keep {
            let ghost os0 = os@;
            let ghost on0 = on@;
            let ghost from0 = from;
            os.push(r);
            on.push(id);
            proof {
                from = from.push(q as int);
                lemma_extend_good(db, env, pv, ms, jset@, y as int, t, id, ks, resid@);
                assert forall|j: int| 0 <= j < from.len() implies #[trigger] os@[j] == s@[from[j]] && on@[j] == w@[from[j]] by {
                    if j < from0.len() { assert(os@[j] == os0[j] && on@[j] == on0[j] && from[j] == from0[j]); }
                }
                assert forall|j: int| 0 <= j < from.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids@, jset@, y as int, os@, on@, j)) by {
                    if j < from0.len() {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == ext(ids@, jset@, y as int, os0, on0, j));
                    } else {
                        assert(ext(ids@, jset@, y as int, os@, on@, j) == t2);
                    }
                }
                assert forall|j: int| 0 <= j < from.len() implies (#[trigger] os@[j]) < cnt by {
                    if j < from0.len() { assert(os@[j] == os0[j]); }
                }
            }
        }
        proof {
            assert forall|q2: int| 0 <= q2 < q + 1 && resid_true(db, env, pv, resid@, #[trigger] ext(ids@, jset@, y as int, s@, w@, q2)) implies
                exists|j: int| 0 <= j < from.len() && from[j] == q2 by {
                if q2 == q {
                    assert(keep);
                    assert(from[from.len() - 1] == q2);
                } else {
                    let j = choose|j: int| 0 <= j < from_b.len() && from_b[j] == q2;
                    assert(from[j] == q2);
                }
            }
        }
        proof {
            assert forall|j: int| 0 <= j < from.len() implies #[trigger] os@[j] == s@[from[j]] && on@[j] == w@[from[j]] by {
                if !keep { assert(from == from_b); }
            }
        }
        q = q + 1;
    }
    proof {
        let src = os@;
        let nid = on@;
        assert forall|r1: int, r2: int| 0 <= r1 < r2 < src.len() implies (#[trigger] src[r1] != #[trigger] src[r2] || nid[r1] != nid[r2]) by {
            let q1 = from[r1];
            let q2 = from[r2];
            assert(q1 < q2);
            assert(s@[q1] != s@[q2] || w@[q1] != w@[q2]);
        }
        assert(pairs_sound(db, env, pv, ms, jset@, ids@, y as int, src, nid));
        assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids@, jset@, y as int, src, nid, t2) by {
            lemma_restrict_good(db, env, pv, ms, jset@, y as int, t2);
            let t0 = t2.update(y as int, NULL_ID);
            let id = t2[y as int];
            let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids@, jset@, r0) == t0;
            lemma_good_keys(db, env, pv, ms, jset@, y as int, ks, t2);
            assert(ltup(ids@, jset@, r0).update(y as int, id) == t2);
            assert(keys_true(db, env, pv, ks, ltup(ids@, jset@, r0).update(y as int, id)));
            let q0 = choose|q0: int| 0 <= q0 < s@.len() && s@[q0] == r0 && w@[q0] == id;
            assert(ext(ids@, jset@, y as int, s@, w@, q0) == t2);
            assert forall|x: int| 0 <= x < resid@.len() implies #[trigger] conj_true(db, env, t2, pv[resid@[x] as int]) by {
                lemma_good_conj(db, env, pv, ms, j2, t2, resid@[x] as int);
            }
            assert(resid_true(db, env, pv, resid@, ext(ids@, jset@, y as int, s@, w@, q0)));
            let j = choose|j: int| 0 <= j < from.len() && from[j] == q0;
            assert(ext(ids@, jset@, y as int, src, nid, j) == t2);
        }
    }
    Some((os, on))
}

pub proof fn lemma_inc_lo(c: Seq<u32>, i: int)
    requires
        forall|i1: int, i2: int| 0 <= i1 < i2 < c.len() ==> #[trigger] c[i1] < #[trigger] c[i2],
        0 <= i < c.len(),
    ensures
        c[i] >= i,
    decreases i,
{
    if i > 0 {
        lemma_inc_lo(c, i - 1);
        assert(c[i - 1] < c[i]);
    }
}

pub proof fn lemma_inc_hi(c: Seq<u32>, len: int, i: int)
    requires
        forall|i1: int, i2: int| 0 <= i1 < i2 < c.len() ==> #[trigger] c[i1] < #[trigger] c[i2],
        c.len() == len,
        forall|j: int| 0 <= j < len ==> #[trigger] c[j] < len,
        0 <= i < len,
    ensures
        c[i] <= i,
    decreases len - i,
{
    if i + 1 < len {
        lemma_inc_hi(c, len, i + 1);
        assert(c[i] < c[i + 1]);
    }
}

pub proof fn lemma_all_cands<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, y: int, cy: Seq<u32>)
    requires
        0 <= y < env.inputs@.len(),
        cands_ok(db, env, pv, ms, y, cy),
        cy.len() == input_len(db, &env.inputs@[y]),
    ensures
        forall|i: int| 0 <= i < cy.len() ==> #[trigger] cand_ok(db, env, pv, ms, y, i as u32),
{
    let len = cy.len() as int;
    assert forall|j: int| 0 <= j < len implies #[trigger] cy[j] < len by {
        assert(cand_ok(db, env, pv, ms, y, cy[j]));
        lemma_cand_lt(db, env, pv, ms, y, cy[j]);
    }
    assert forall|i: int| 0 <= i < len implies #[trigger] cand_ok(db, env, pv, ms, y, i as u32) by {
        lemma_inc_lo(cy, i);
        lemma_inc_hi(cy, len, i);
        assert(cy[i] as int == i);
        assert(cand_ok(db, env, pv, ms, y, cy[i]));
    }
}

/// `true` exactly at the listed rows.
pub fn cand_flags(cy: &Vec<u32>, len: usize) -> (f: Vec<bool>)
    requires forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < len,
    ensures
        f@.len() == len,
        forall|a: int| 0 <= a < len && #[trigger] f@[a] ==> exists|i: int| 0 <= i < cy@.len() && cy@[i] as int == a,
        forall|i: int| 0 <= i < cy@.len() ==> #[trigger] f@[cy@[i] as int],
{
    let mut f: Vec<bool> = vec![false; len];
    let m = cy.len();
    let mut i: usize = 0;
    while i < m
        invariant
            m == cy@.len(),
            forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < len,
            i <= m,
            f@.len() == len,
            forall|a: int| 0 <= a < len && #[trigger] f@[a] ==> exists|i2: int| 0 <= i2 < i && cy@[i2] as int == a,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] f@[cy@[i2] as int],
        decreases m - i,
    {
        let id = cy[i] as usize;
        proof { assert(cy@[i as int] as int == id); }
        let ghost f0 = f@;
        f[id] = true;
        proof {
            assert forall|a: int| 0 <= a < len && #[trigger] f@[a] implies exists|i2: int| 0 <= i2 < i + 1 && cy@[i2] as int == a by {
                if a != id as int {
                    assert(f0[a]);
                    let i2 = choose|i2: int| 0 <= i2 < i && cy@[i2] as int == a;
                } else {
                    assert(cy@[i as int] as int == a);
                }
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] f@[cy@[i2] as int] by {
                if i2 < i { assert(f0[cy@[i2] as int]); }
            }
        }
        i = i + 1;
    }
    f
}

pub fn build_xprobe<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, ks: &Vec<JKey>,
    pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, xk: usize, ix: KIx, len: usize, all: bool,
    flags: Vec<bool>, kern: Option<Kern>) -> (p: XProbe)
    requires
        kcols_int(pcs@, bcs@),
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset, ids@, cnt as nat),
        y < env.inputs@.len(),
        !jset[y as int],
        keys_conj(env, pv, ms, jset, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        xk < ks@.len(),
        len == input_len(db, &env.inputs@[y as int]),
        0 < len,
        xcol_ok(ix, bcs@[xk as int], len as int),
        !all && kern is None ==> flags@.len() == len,
        kern matches Some(k) ==> kern_wf(k, len as nat) && !has_like(k),
    ensures
        xprobe_wf(p, ids@),
        xprobe_for(p, ks@, pcs@, bcs@, cnt as nat),
        p.len == len,
        p.all == all,
        p.flags@ == flags@,
        p.kern == kern,
{
    let nk = ks.len();
    let n = env.inputs.len();
    proof { lemma_input_len_bound(db, env, y as int); }
    let ghost st = single_tuple(n as nat, y as int, 0);
    proof {
        assert(shaped(db, env.inputs@, unit_set(n as nat, y as int), st));
        lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, y as int), st);
        assert(st[y as int] == 0);
    }
    let mut pcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut plens: Vec<usize> = Vec::with_capacity(nk);
    let mut px: Vec<usize> = Vec::with_capacity(nk);
    let mut bcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            pcs@.len() == nk,
            bcs@.len() == nk,
            k <= nk,
            pcols@ == pcs@.subrange(0, k as int),
            bcols@ == bcs@.subrange(0, k as int),
            plens@.len() == k,
            px@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] plens@[k2] as int == kcol_len(pcs@[k2]),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] px@[k2] == ks@[k2].x,
        decreases nk - k,
    {
        let pc = pcs[k];
        pcols.push(pc);
        plens.push(kcol_len_exec(&pc));
        px.push(ks[k].x);
        bcols.push(bcs[k]);
        proof {
            assert(pcols@ =~= pcs@.subrange(0, k + 1));
            assert(bcols@ =~= bcs@.subrange(0, k + 1));
        }
        k = k + 1;
    }
    proof {
        assert(pcols@ =~= pcs@);
        assert(bcols@ =~= bcs@);
    }
    let p = XProbe { nk, xk, cnt, len, ix, pcols, plens, px, bcols, all, flags, kern };
    proof {
        assert forall|k: int| 0 <= k < nk implies #[trigger] kcol_len(p.bcols@[k]) == p.len by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_tpos_val(db, env, st, ks@[k].bp as int, bcs@[k], dates[k]);
        }
        assert forall|k: int| 0 <= k < nk implies (#[trigger] p.px@[k]) < ids@.len() && ids@[p.px@[k] as int]@.len() == cnt by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(jset[ks@[k].x as int]);
        }
        assert forall|k: int, r: int| 0 <= k < nk && 0 <= r < cnt implies (#[trigger] ids@[p.px@[k] as int]@[r]) < p.plens@[k] by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_list_id(db, env, pv, ms, jset, ids@, cnt as nat, y as int, ks@[k], pcs@[k], dates[k], r);
        }
    }
    p
}

/// Sampled positions of `bucket_est`.
pub const BK_SAMPLES: u64 = 1024;

/// The mean bucket size (x1024) of the keys of a sample of the candidates `cy` (`full`: the rows `0 .. fm`; a planning
/// heuristic). The sample positions are scattered multiplicatively (`i * 2654435761 mod m`): an even stride could
/// alias with a period of the key column (keys of every third row without matches, say).
pub fn bucket_est(ix: &KIx, bc: &KCol, cy: &Vec<u32>, full: bool, fm: usize) -> (r: u64)
    requires
        1 <= ix.starts@.len() <= u32::MAX,
        ix.ns == ix.starts@.len(),
{
    let m = if full { fm } else { cy.len() };
    if m == 0 {
        return 1024;
    }
    let ns: u64 = if (m as u64) < BK_SAMPLES { m as u64 } else { BK_SAMPLES };
    let bl = kcol_len_exec(bc);
    let mut sum: u64 = 0;
    let mut cntv: u64 = 0;
    let mut i: u64 = 0;
    while i < ns
        invariant
            !full ==> m == cy@.len(),
            m >= 1,
            i <= ns,
            cntv <= i,
            ns <= BK_SAMPLES,
            bl == kcol_len(*bc),
            1 <= ix.starts@.len() <= u32::MAX,
            ix.ns == ix.starts@.len(),
        decreases ns - i,
    {
        assert(i * 2654435761u64 <= 1024 * 2654435761u64) by (nonlinear_arith) requires i <= 1024;
        let q: usize = ((i * 2654435761u64) % (m as u64)) as usize;
        let id: usize = if full { q } else { cy[q] as usize };
        if id < bl {
            let v = kcol_get(bc, id);
            let (b, e) = xrange(ix, v);
            let d: u64 = if e > b { (e - b) as u64 } else { 0 };
            sum = sum.saturating_add(d);
            cntv = cntv + 1;
        }
        i = i + 1;
    }
    if cntv == 0 { 1024 } else { sum.saturating_mul(1024) / cntv }
}

/// The best integer key of a step to probe through an index of `y`: the key (not a date key) whose build column
/// has an index, with the smallest sampled bucket; `(key, index, mean bucket x1024)`.
pub fn index_key<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, cy: &Vec<u32>, full: bool, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>,
    dts: &Vec<bool>) -> (r: Option<(usize, KIx, u64)>)
    requires
        kcols_int(pcs@, bcs@),
        env_ok(env, db),
        y < env.inputs@.len(),
        keys_conj(env, pv, ms, jset, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dts@),
    ensures
        r matches Some(o) ==> o.0 < ks@.len() && !dts@[o.0 as int]
            && xcol_ok(o.1, bcs@[o.0 as int], input_len(db, &env.inputs@[y as int]) as int),
{
    let nk = ks.len();
    let ylen = input_len_exec(env, y, Ghost(db));
    let mut best: Option<(usize, KIx, u64)> = None;
    let mut k: usize = 0;
    while k < nk
        invariant
            env_ok(env, db),
            y < env.inputs@.len(),
            nk == ks@.len(),
            keys_conj(env, pv, ms, jset, y as int, ks@),
            tkeys_ok(env, ks@, pcs@, bcs@, dts@),
            kcols_int(pcs@, bcs@),
            k <= nk,
            best matches Some(o) ==> o.0 < ks@.len() && !dts@[o.0 as int]
                && xcol_ok(o.1, bcs@[o.0 as int], input_len(db, &env.inputs@[y as int]) as int),
        decreases nk - k,
    {
        if !dts[k] {
            let kq = ks[k];
            match col_index(env, kq.bp, Ghost(db)) {
                Some(ix) => {
                    proof {
                        assert(hash_conj(env, pv, ms, jset, y as int, ks@[k as int].h as int, ks@[k as int].pp as int,
                            ks@[k as int].bp as int, ks@[k as int].x as int));
                        assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dts@[k as int]));
                        assert(kc_int(pcs@[k as int]) && kc_int(bcs@[k as int]));
                        lemma_ix_col(db, env, kq.bp as int, bcs@[k as int], ix);
                    }
                    let bk = bucket_est(&ix, &bcs[k], cy, full, ylen);
                    let better = match &best {
                        Some(o) => bk < o.2,
                        None => true,
                    };
                    if better {
                        best = Some((k, ix, bk));
                    }
                },
                None => {},
            }
        }
        k = k + 1;
    }
    best
}

/// Rows above which a probed structure is out of the caches: each probe then waits for memory.
pub const BIG_ROWS: u64 = 0x0040_0000;

/// Estimated cost of one probe into a structure over `rows` rows.
pub fn probe_unit(rows: u64) -> u64 {
    if rows > BIG_ROWS { 16 } else { 4 }
}

/// The cost of inserting one hash entry: the table is built on the calling thread while the probes run on up to
/// `workers` tasks.
pub fn build_weight(workers: usize) -> u64 {
    if workers > 64 { 128 } else if workers > 4 { 2 * (workers as u64) } else { 8 }
}

/// The mean rows per key value of index `ix` over `len` rows, times 1024 (`u64::MAX`: no key range).
pub fn mean_bucket(ix: &KIx, len: u64) -> u64 {
    if ix.ns > 1 { len.saturating_mul(1024) / ((ix.ns - 1) as u64) } else { u64::MAX }
}

/// Estimated cost of a hash step: building `m` candidates (`bw` each) and probing `card` tuples.
pub fn hash_cost(card: u64, m: u64, bw: u64) -> u64 {
    // An insert into a table out of the caches waits for memory like a probe does.
    let pu = probe_unit(m);
    let w = if bw < pu { pu } else { bw };
    m.saturating_mul(w).saturating_add(card.saturating_mul(pu))
}

/// Estimated cost of an index step: `card` bucket lookups of mean size `bk / 1024`, plus the candidate flags of the
/// `len` rows when only `m` of them are candidates.
pub fn ix_cost(card: u64, bk: u64, m: u64, len: u64) -> u64 {
    let flags: u64 = if m < len { (len / 4).saturating_add(m) } else { 0 };
    card.saturating_mul(probe_unit(len)).saturating_add((card.saturating_mul(bk) / 1024).saturating_mul(3)).saturating_add(flags)
}

/// A step adding `y` through the index `ix` of key `xk`: the pairs (listed tuple, candidate of `y`) on which every
/// key and residual is `True`, as the new list. The candidates of `y` are `cy` or (`full`) all its rows.
pub fn index_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, cy: &Vec<u32>, full: bool, resid: &Vec<usize>,
    ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, xk: usize, ix: KIx, bk: u64,
    workers: usize, dispatch: &mut Dispatch) -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        kcols_int(pcs@, bcs@),
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        y < env.inputs@.len(),
        step_ok(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat, y as int,
            cview(cy@, full, input_len(db, &env.inputs@[y as int])), ks@, resid@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        xk < ks@.len(),
        xcol_ok(ix, bcs@[xk as int], input_len(db, &env.inputs@[y as int]) as int),
    ensures
        res matches Some(o) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let ghost ig = (*ida)@;
    let ghost cyg = cview(cy@, full, input_len(db, &env.inputs@[y as int]));
    let len = input_len_exec(env, y, Ghost(db));
    let m = if full { len } else { cy.len() };
    if len == 0 {
        return None;
    }
    let all = m == len;
    proof {
        lemma_input_len_bound(db, env, y as int);
        assert(cyg.len() == m);
        if all {
            lemma_all_cands(db, env, pv, ms, y as int, cyg);
        }
        assert forall|i: int| 0 <= i < cyg.len() implies (#[trigger] cyg[i] as int) < len by {
            assert(cand_ok(db, env, pv, ms, y as int, cyg[i]));
            lemma_cand_lt(db, env, pv, ms, y as int, cyg[i]);
        }
        if !all {
            assert(!full && cy@ == cyg);
        }
    }
    let flags: Vec<bool> = if all { Vec::new() } else { cand_flags(cy, len) };
    let ghost fv = flags@;
    let idr: &Vec<Vec<u32>> = &*ida;
    let p = build_xprobe(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), idr, cnt, y, ks, pcs, bcs, Ghost(dates), xk, ix,
        len, all, flags, None);
    proof {
        assert forall|i: int| 0 <= i < p.len implies #[trigger] xmem(p, i) == cand_ok(db, env, pv, ms, y as int, i as u32) by {
            if all {
                assert(cand_ok(db, env, pv, ms, y as int, i as u32));
            } else {
                assert(cy@ == cyg);
                if fv[i] {
                    let i2 = choose|i2: int| 0 <= i2 < cy@.len() && cy@[i2] as int == i;
                    assert(cand_ok(db, env, pv, ms, y as int, cy@[i2]));
                    assert(cy@[i2] == i as u32);
                }
                if cand_ok(db, env, pv, ms, y as int, i as u32) {
                    let i2 = choose|i2: int| 0 <= i2 < cy@.len() && cy@[i2] == i as u32;
                    assert(fv[cy@[i2] as int]);
                }
            }
        }
        assert(xflags_ok(db, env, pv, ms, y as int, p));
    }
    // Pairs per probe tuple expected from the index buckets and the candidate share (buffer sizing only).
    let fo: u64 = bk.saturating_mul(m as u64) / (len as u64) / 1024;
    let fo: u64 = fo.saturating_add(fo / 4).saturating_add(1);
    let est: usize = if fo > 64 { 64 } else { fo as usize };
    let est: usize = if cnt > 0 && est > 1 && cnt > 0x0400_0000 / est {
        if 0x0400_0000 / cnt == 0 { 1 } else { 0x0400_0000 / cnt }
    } else {
        est
    };
    // Worker tasks of at least 1024 tuples and about 16K probes each.
    let work: u64 = (cnt as u64).saturating_mul(1 + bk / 1024);
    let mut nt: usize = 1;
    if workers > 1 && cnt >= 2048 && work >= 32768 {
        let w = work / 16384;
        nt = if w > workers as u64 { workers } else { w as usize };
        if nt > cnt / 1024 {
            nt = cnt / 1024;
        }
        if nt == 0 {
            nt = 1;
        }
    }
    let ghost pg = p;
    let pa: Arc<XProbe> = Arc::new(p);
    let ps = match xprobe_pieces(pa, ida.clone(), nt, est, dispatch) {
        Some(o) => o,
        None => { return None; },
    };
    let ghost sv = pcs_s(ps@);
    let ghost wv = pcs_w(ps@);
    proof {
        lemma_xpairs(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cyg, ks@, resid@, pg, pcs@, bcs@, dates, sv, wv);
    }
    if resid.len() == 0 {
        let bid: Arc<Vec<u32>> = Arc::new(Vec::new());
        proof {
            lemma_rpairs_done(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cyg, ks@, resid@, sv, wv);
            assert(ynid((*bid)@, true, wv) =~= wv);
        }
        finish_step(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, ps, bid, true, workers, dispatch)
    } else {
        let (s, w) = merge_pieces(&ps);
        match crate::agent::subqueries::batched::batched_join_residuals::par_finish_rows(env, conjs, subs, Ghost(db), Ghost(ms), jset, idr, cnt, y, Ghost(cyg), resid, Ghost(ks@), &s, &w, workers, dispatch) {
            Some((os, on)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, os, on, workers, dispatch),
            None => None,
        }
    }
}

/// A step adding `y` through the index `ix` of key `xk` when the candidates of `y` are tested by the kernel `kn`
/// (`lazy_ok`): the kernel is evaluated on the rows the index finds, nothing is listed for `y`; the new list. `em` is
/// the estimated number of candidates (buffer sizing only).
pub fn index_step_lazy<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, kn: Kern, Ghost(cyg): Ghost<Seq<u32>>, em: u64,
    resid: &Vec<usize>, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, xk: usize, ix: KIx,
    bk: u64, workers: usize, dispatch: &mut Dispatch) -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        kcols_int(pcs@, bcs@),
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        y < env.inputs@.len(),
        step_ok(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat, y as int, cyg, ks@, resid@),
        lazy_ok(db, env, conj_views(conjs@), ms, y as int, kn),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        xk < ks@.len(),
        xcol_ok(ix, bcs@[xk as int], input_len(db, &env.inputs@[y as int]) as int),
    ensures
        res matches Some(o) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let ghost ig = (*ida)@;
    let len = input_len_exec(env, y, Ghost(db));
    if len == 0 {
        return None;
    }
    proof {
        lemma_input_len_bound(db, env, y as int);
    }
    let flags: Vec<bool> = Vec::new();
    let idr: &Vec<Vec<u32>> = &*ida;
    let p = build_xprobe(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), idr, cnt, y, ks, pcs, bcs, Ghost(dates), xk, ix,
        len, false, flags, Some(kn));
    proof {
        assert forall|i: int| 0 <= i < p.len implies #[trigger] xmem(p, i) == cand_ok(db, env, pv, ms, y as int, i as u32) by {
            assert((i as u32) as int == i);
            assert((kv(kn, (i as u32) as int) == Truth::True) == cand_ok(db, env, pv, ms, y as int, i as u32));
        }
        assert(xflags_ok(db, env, pv, ms, y as int, p));
    }
    // Pairs per probe tuple expected from the index buckets and the candidate share (buffer sizing only).
    let m: u64 = if em > len as u64 { len as u64 } else { em };
    let fo: u64 = bk.saturating_mul(m) / (len as u64) / 1024;
    let fo: u64 = fo.saturating_add(fo / 4).saturating_add(1);
    let est: usize = if fo > 64 { 64 } else { fo as usize };
    let est: usize = if cnt > 0 && est > 1 && cnt > 0x0400_0000 / est {
        if 0x0400_0000 / cnt == 0 { 1 } else { 0x0400_0000 / cnt }
    } else {
        est
    };
    // Worker tasks of at least 1024 tuples and about 16K probes each.
    let work: u64 = (cnt as u64).saturating_mul(1 + bk / 1024);
    let mut nt: usize = 1;
    if workers > 1 && cnt >= 2048 && work >= 32768 {
        let w = work / 16384;
        nt = if w > workers as u64 { workers } else { w as usize };
        if nt > cnt / 1024 {
            nt = cnt / 1024;
        }
        if nt == 0 {
            nt = 1;
        }
    }
    let ghost pg = p;
    let pa: Arc<XProbe> = Arc::new(p);
    let ps = match xprobe_pieces(pa, ida.clone(), nt, est, dispatch) {
        Some(o) => o,
        None => { return None; },
    };
    let ghost sv = pcs_s(ps@);
    let ghost wv = pcs_w(ps@);
    proof {
        lemma_xpairs(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cyg, ks@, resid@, pg, pcs@, bcs@, dates, sv, wv);
    }
    if resid.len() == 0 {
        let bid: Arc<Vec<u32>> = Arc::new(Vec::new());
        proof {
            lemma_rpairs_done(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cyg, ks@, resid@, sv, wv);
            assert(ynid((*bid)@, true, wv) =~= wv);
        }
        finish_step(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, ps, bid, true, workers, dispatch)
    } else {
        let (s, w) = merge_pieces(&ps);
        match crate::agent::subqueries::batched::batched_join_residuals::par_finish_rows(env, conjs, subs, Ghost(db), Ghost(ms), jset, idr, cnt, y, Ghost(cyg), resid, Ghost(ks@), &s, &w, workers, dispatch) {
            Some((os, on)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, os, on, workers, dispatch),
            None => None,
        }
    }
}

// ------------------------------------------------------------------------------------------- pieces and gathering

/// A piece of the pairs of a step: entry `u < used` pairs listed tuple `src[u]` with `w[u]` (a build entry of a
/// hash probe, or the id of the new input's row). The probe tasks return their buffers as pieces, unmerged.
pub struct Piece {
    pub src: Vec<usize>,
    pub w: Vec<u32>,
    pub used: usize,
}

pub open spec fn pcs_s(ps: Seq<Piece>) -> Seq<usize>
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else { pcs_s(ps.drop_last()) + ps.last().src@.subrange(0, ps.last().used as int) }
}

pub open spec fn pcs_w(ps: Seq<Piece>) -> Seq<u32>
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else { pcs_w(ps.drop_last()) + ps.last().w@.subrange(0, ps.last().used as int) }
}

pub open spec fn pieces_ok(ps: Seq<Piece>) -> bool {
    forall|q: int| 0 <= q < ps.len() ==> (#[trigger] ps[q]).used <= ps[q].src@.len() && ps[q].used <= ps[q].w@.len()
}

pub open spec fn pieces_slt(ps: Seq<Piece>, b: int) -> bool {
    forall|q: int, u: int| 0 <= q < ps.len() && 0 <= u < ps[q].used ==> (#[trigger] ps[q].src@[u] as int) < b
}

pub open spec fn pieces_wlt(ps: Seq<Piece>, b: int) -> bool {
    forall|q: int, u: int| 0 <= q < ps.len() && 0 <= u < ps[q].used ==> (#[trigger] ps[q].w@[u] as int) < b
}

pub proof fn lemma_pcs_push(ps: Seq<Piece>, pc: Piece)
    ensures
        pcs_s(ps.push(pc)) == pcs_s(ps) + pc.src@.subrange(0, pc.used as int),
        pcs_w(ps.push(pc)) == pcs_w(ps) + pc.w@.subrange(0, pc.used as int),
{
    assert(ps.push(pc).drop_last() =~= ps);
}

pub proof fn lemma_pcs_step(ps: Seq<Piece>, q: int)
    requires 0 <= q < ps.len(),
    ensures
        pcs_s(ps.subrange(0, q + 1)) == pcs_s(ps.subrange(0, q)) + ps[q].src@.subrange(0, ps[q].used as int),
        pcs_w(ps.subrange(0, q + 1)) == pcs_w(ps.subrange(0, q)) + ps[q].w@.subrange(0, ps[q].used as int),
{
    assert(ps.subrange(0, q + 1) =~= ps.subrange(0, q).push(ps[q]));
    lemma_pcs_push(ps.subrange(0, q), ps[q]);
}

pub proof fn lemma_pcs_len(ps: Seq<Piece>)
    requires pieces_ok(ps),
    ensures
        pcs_s(ps).len() == pcs_w(ps).len(),
        forall|q: int| 0 <= q <= ps.len() ==> #[trigger] pcs_s(ps.subrange(0, q)).len() <= pcs_s(ps).len(),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(ps.subrange(0, 0) =~= ps);
    } else {
        let pd = ps.drop_last();
        assert forall|q: int| 0 <= q < pd.len() implies (#[trigger] pd[q]).used <= pd[q].src@.len() && pd[q].used <= pd[q].w@.len() by {
            assert(pd[q] == ps[q]);
        }
        lemma_pcs_len(pd);
        assert(ps[ps.len() - 1].used <= ps[ps.len() - 1].src@.len());
        assert forall|q: int| 0 <= q <= ps.len() implies #[trigger] pcs_s(ps.subrange(0, q)).len() <= pcs_s(ps).len() by {
            if q == ps.len() {
                assert(ps.subrange(0, q) =~= ps);
            } else {
                assert(ps.subrange(0, q) =~= pd.subrange(0, q));
                assert(pcs_s(pd.subrange(0, q)).len() <= pcs_s(pd).len());
            }
        }
    }
}

pub proof fn lemma_pcs_one(ps: Seq<Piece>, src: Seq<usize>, w: Seq<u32>)
    requires ps.len() == 1, ps[0].src@ == src, ps[0].w@ == w, ps[0].used == src.len(), src.len() == w.len(),
    ensures pcs_s(ps) == src, pcs_w(ps) == w, pieces_ok(ps),
{
    assert(ps =~= Seq::<Piece>::empty().push(ps[0]));
    lemma_pcs_push(Seq::<Piece>::empty(), ps[0]);
    assert(src.subrange(0, src.len() as int) =~= src);
    assert(w.subrange(0, w.len() as int) =~= w);
    assert(Seq::<usize>::empty() + src =~= src);
    assert(Seq::<u32>::empty() + w =~= w);
}

/// The value of column `k` at an entry (listed tuple `s`, `w`): `ids[k][s]` (`mode` 0), `bid[w]` (1) or `w`.
pub open spec fn cval(ids: Seq<Vec<u32>>, bid: Seq<u32>, k: int, mode: int, s: usize, w: u32) -> u32 {
    if mode == 0 { ids[k]@[s as int] } else if mode == 1 { bid[w as int] } else { w }
}

/// The ids of the new input for entries `w`: the entries themselves (`direct`) or the build ids `bid[w]`.
pub open spec fn ynid(bid: Seq<u32>, direct: bool, w: Seq<u32>) -> Seq<u32> {
    Seq::new(w.len(), |t: int| if direct { w[t] } else { bid[w[t] as int] })
}

pub open spec fn ctask_ok(ps: Seq<Piece>, ids: Seq<Vec<u32>>, bid: Seq<u32>, k: int, mode: int) -> bool {
    &&& pieces_ok(ps)
    &&& mode == 0 ==> 0 <= k < ids.len() && pieces_slt(ps, ids[k]@.len() as int)
    &&& mode == 1 ==> pieces_wlt(ps, bid.len() as int)
}

/// `out[t] = cval(t)` for every entry `t` of the pieces (`no_unwind`: usable in worker bodies).
pub fn fill_col(ps: &Vec<Piece>, ids: &Vec<Vec<u32>>, bid: &Vec<u32>, k: usize, mode: usize, out: &mut Vec<u32>)
    requires
        ctask_ok(ps@, ids@, bid@, k as int, mode as int),
        old(out)@.len() == pcs_s(ps@).len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|t: int| 0 <= t < final(out)@.len() ==>
            #[trigger] final(out)@[t] == cval(ids@, bid@, k as int, mode as int, pcs_s(ps@)[t], pcs_w(ps@)[t]),
    no_unwind
{
    let ghost tot = pcs_s(ps@).len();
    proof { lemma_pcs_len(ps@); }
    let col: &Vec<u32> = if mode == 0 { &ids[k] } else { bid };
    let olen = out.len();
    let np = ps.len();
    let mut off: usize = 0;
    let mut q: usize = 0;
    proof { assert(ps@.subrange(0, 0).len() == 0); }
    while q < np
        invariant
            ctask_ok(ps@, ids@, bid@, k as int, mode as int),
            mode == 0 ==> col@ == ids@[k as int]@,
            mode != 0 ==> col@ == bid@,
            np == ps@.len(),
            q <= np,
            tot == pcs_s(ps@).len(),
            tot == pcs_w(ps@).len(),
            out@.len() == tot,
            olen == tot,
            forall|q2: int| 0 <= q2 <= ps@.len() ==> #[trigger] pcs_s(ps@.subrange(0, q2)).len() <= pcs_s(ps@).len(),
            off as int == pcs_s(ps@.subrange(0, q as int)).len(),
            off as int == pcs_w(ps@.subrange(0, q as int)).len(),
            forall|t: int| 0 <= t < off ==> #[trigger] out@[t] == cval(ids@, bid@, k as int, mode as int,
                pcs_s(ps@.subrange(0, q as int))[t], pcs_w(ps@.subrange(0, q as int))[t]),
        decreases np - q,
    {
        let pc = &ps[q];
        let used = pc.used;
        let ghost a = pcs_s(ps@.subrange(0, q as int));
        let ghost aw = pcs_w(ps@.subrange(0, q as int));
        proof {
            lemma_pcs_step(ps@, q as int);
            assert(pc.used <= pc.src@.len() && pc.used <= pc.w@.len());
            assert(pcs_s(ps@.subrange(0, q + 1)).len() <= tot);
        }
        let mut u: usize = 0;
        while u < used
            invariant
                ctask_ok(ps@, ids@, bid@, k as int, mode as int),
                mode == 0 ==> col@ == ids@[k as int]@,
                mode != 0 ==> col@ == bid@,
                q < np,
                np == ps@.len(),
                *pc == ps@[q as int],
                a == pcs_s(ps@.subrange(0, q as int)),
                aw == pcs_w(ps@.subrange(0, q as int)),
                used == pc.used,
                used <= pc.src@.len(),
                used <= pc.w@.len(),
                off + used <= tot,
                out@.len() == tot,
                olen == tot,
                u <= used,
                forall|t: int| 0 <= t < off ==> #[trigger] out@[t] == cval(ids@, bid@, k as int, mode as int, a[t], aw[t]),
                forall|t: int| off <= t < off + u ==> #[trigger] out@[t] == cval(ids@, bid@, k as int, mode as int,
                    pc.src@[t - off], pc.w@[t - off]),
            decreases used - u,
        {
            proof {
                if mode == 0 { assert((ps@[q as int].src@[u as int] as int) < ids@[k as int]@.len()); }
                if mode == 1 { assert((ps@[q as int].w@[u as int] as int) < bid@.len()); }
            }
            let v = if mode == 0 {
                col[pc.src[u]]
            } else {
                let w = pc.w[u];
                if mode == 1 { col[w as usize] } else { w }
            };
            out[off + u] = v;
            u = u + 1;
        }
        proof {
            let b = pc.src@.subrange(0, used as int);
            let bw = pc.w@.subrange(0, used as int);
            assert(pcs_s(ps@.subrange(0, q + 1)) == a + b);
            assert(pcs_w(ps@.subrange(0, q + 1)) == aw + bw);
            assert forall|t: int| 0 <= t < off + used implies #[trigger] out@[t] == cval(ids@, bid@, k as int, mode as int,
                (a + b)[t], (aw + bw)[t]) by {
                if t >= off {
                    assert(out@[t] == cval(ids@, bid@, k as int, mode as int, pc.src@[t - off], pc.w@[t - off]));
                    assert(b[t - off] == pc.src@[t - off]);
                    assert(bw[t - off] == pc.w@[t - off]);
                }
            }
        }
        off = off + used;
        q = q + 1;
    }
    proof { assert(ps@.subrange(0, np as int) =~= ps@); }
}

/// One column of a gather over shared pieces (see `fill_col`).
pub struct ColTask {
    pub ps: Arc<Vec<Piece>>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub bid: Arc<Vec<u32>>,
    pub k: usize,
    pub mode: usize,
    pub out: Vec<u32>,
}

impl WorkerTask for ColTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        &&& ctask_ok((*self.ps)@, (*self.ids)@, (*self.bid)@, self.k as int, self.mode as int)
        &&& self.out@.len() == pcs_s((*self.ps)@).len()
    }

    open spec fn post(&self, o: Vec<u32>) -> bool {
        &&& o@.len() == pcs_s((*self.ps)@).len()
        &&& forall|t: int| 0 <= t < o@.len() ==> #[trigger] o@[t] == cval((*self.ids)@, (*self.bid)@, self.k as int,
                self.mode as int, pcs_s((*self.ps)@)[t], pcs_w((*self.ps)@)[t])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.out.len() as u64)
    }

    fn run(self) -> (o: Vec<u32>) {
        let ColTask { ps, ids, bid, k, mode, out } = self;
        let mut out = out;
        let pr: &Vec<Piece> = &*ps;
        let ir: &Vec<Vec<u32>> = &*ids;
        let br: &Vec<u32> = &*bid;
        fill_col(pr, ir, br, k, mode, &mut out);
        out
    }
}

/// Runs the tasks one after the other on the calling thread.
pub fn run_cols(tasks: Vec<ColTask>) -> (outs: Vec<Vec<u32>>)
    requires forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        outs@.len() == tasks@.len(),
        forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost orig = tasks@;
    let n = tasks.len();
    let mut tasks = tasks;
    let mut outs: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == orig.len(),
            i <= n,
            tasks@ == orig.subrange(i as int, n as int),
            outs@.len() == i,
            forall|j: int| 0 <= j < n ==> #[trigger] orig[j].pre(),
            forall|j: int| 0 <= j < i ==> #[trigger] orig[j].post(outs@[j]),
        decreases n - i,
    {
        let t = tasks.remove(0);
        proof { assert(t == orig[i as int]); }
        let o = t.run();
        outs.push(o);
        proof { assert(tasks@ =~= orig.subrange(i + 1, n as int)); }
        i = i + 1;
    }
    outs
}

/// The column-major list of the pairs of the pieces: per input of `jset` its ids at the listed tuples, and for `y`
/// the ids `ynid(bid, direct, w)`; the columns are filled by one task each (in parallel for long lists); also the
/// number of pairs (`None`: a failed worker join or too many entries).
pub fn gather_pieces(ps: Vec<Piece>, ids: Arc<Vec<Vec<u32>>>, bid: Arc<Vec<u32>>, direct: bool, jset: &Vec<bool>, cnt: usize,
    y: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        (*ids)@.len() == jset@.len(),
        forall|k: int| 0 <= k < jset@.len() && jset@[k] ==> (#[trigger] (*ids)@[k])@.len() == cnt,
        y < jset@.len(),
        !jset@[y as int],
        pieces_ok(ps@),
        pieces_slt(ps@, cnt as int),
        !direct ==> pieces_wlt(ps@, (*bid)@.len() as int),
    ensures
        r matches Some(o) ==> {
            &&& o.1 == pcs_s(ps@).len()
            &&& o.0@.len() == jset@.len()
            &&& forall|k: int| 0 <= k < o.0@.len() && jset@.update(y as int, true)[k] ==> (#[trigger] o.0@[k])@.len() == pcs_s(ps@).len()
            &&& forall|r: int| 0 <= r < pcs_s(ps@).len() ==> #[trigger] ltup(o.0@, jset@.update(y as int, true), r)
                    == ext((*ids)@, jset@, y as int, pcs_s(ps@), ynid((*bid)@, direct, pcs_w(ps@)), r)
        },
{
    let ghost ig = (*ids)@;
    let ghost bg = (*bid)@;
    let ghost pg = ps@;
    let ghost src = pcs_s(pg);
    let ghost wv = pcs_w(pg);
    let ghost nid = ynid(bg, direct, wv);
    proof { lemma_pcs_len(pg); }
    let np = ps.len();
    let mut total: usize = 0;
    let mut q: usize = 0;
    proof { assert(pg.subrange(0, 0).len() == 0); }
    while q < np
        invariant
            pg == ps@,
            np == pg.len(),
            pieces_ok(pg),
            q <= np,
            total as int == pcs_s(pg.subrange(0, q as int)).len(),
        decreases np - q,
    {
        let used = ps[q].used;
        proof {
            lemma_pcs_step(pg, q as int);
            assert(pg[q as int].used <= pg[q as int].src@.len());
        }
        if used > usize::MAX - total {
            return None;
        }
        total = total + used;
        q = q + 1;
    }
    proof { assert(pg.subrange(0, np as int) =~= pg); }
    let n = jset.len();
    let psa: Arc<Vec<Piece>> = Arc::new(ps);
    let mut tasks: Vec<ColTask> = Vec::with_capacity(n);
    let mut tks: Vec<usize> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            y < n,
            !jset@[y as int],
            (*psa)@ == pg,
            (*ids)@ == ig,
            (*bid)@ == bg,
            ig.len() == n,
            forall|k: int| 0 <= k < n && jset@[k] ==> (#[trigger] ig[k])@.len() == cnt,
            pieces_ok(pg),
            pieces_slt(pg, cnt as int),
            !direct ==> pieces_wlt(pg, bg.len() as int),
            src == pcs_s(pg),
            total as int == src.len(),
            k <= n,
            tasks@.len() == tks@.len(),
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& (*tasks@[t].ps)@ == pg
                &&& (*tasks@[t].ids)@ == ig
                &&& (*tasks@[t].bid)@ == bg
                &&& tasks@[t].k == tks@[t]
                &&& tks@[t] < n
                &&& tasks@[t].mode == (if jset@[tks@[t] as int] { 0usize } else if direct { 2usize } else { 1usize })
            },
        decreases n - k,
    {
        if jset[k] || k == y {
            let mode: usize = if jset[k] { 0 } else if direct { 2 } else { 1 };
            let out: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(total);
            let task = ColTask { ps: psa.clone(), ids: ids.clone(), bid: bid.clone(), k, mode, out };
            proof {
                assert((*task.ps)@ == pg);
                assert(task.out@.len() == total);
                if mode == 0 {
                    assert(jset@[k as int]);
                    assert(ig[k as int]@.len() == cnt);
                }
                assert(ctask_ok((*task.ps)@, (*task.ids)@, (*task.bid)@, task.k as int, task.mode as int));
                assert(task.out@.len() == pcs_s((*task.ps)@).len());
                assert(task.pre());
            }
            let ghost t0 = tasks@;
            let ghost k0 = tks@;
            tasks.push(task);
            tks.push(k);
            proof {
                assert forall|t: int| 0 <= t < tasks@.len() implies {
                    &&& (#[trigger] tasks@[t]).pre()
                    &&& (*tasks@[t].ps)@ == pg
                    &&& (*tasks@[t].ids)@ == ig
                    &&& (*tasks@[t].bid)@ == bg
                    &&& tasks@[t].k == tks@[t]
                    &&& tks@[t] < n
                    &&& tasks@[t].mode == (if jset@[tks@[t] as int] { 0usize } else if direct { 2usize } else { 1usize })
                } by {
                    if t < t0.len() {
                        assert(tasks@[t] == t0[t] && tks@[t] == k0[t]);
                    }
                }
            }
        }
        k = k + 1;
    }
    let nt = tasks.len();
    let ghost ts = tasks@;
    let outs0: Vec<Vec<u32>> = if workers > 1 && nt >= 2 && nt <= workers && total >= 32768 {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    } else {
        run_cols(tasks)
    };
    let ghost ov = outs0@;
    let mut outs = outs0;
    let mut out: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut t: usize = 0;
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            y < n,
            ts.len() == nt,
            ov.len() == nt,
            tks@.len() == nt,
            t <= nt,
            outs@ == ov.subrange(t as int, nt as int),
            forall|t2: int| 0 <= t2 < nt ==> {
                &&& (#[trigger] ts[t2]).post(ov[t2])
                &&& (*ts[t2].ps)@ == pg
                &&& (*ts[t2].ids)@ == ig
                &&& (*ts[t2].bid)@ == bg
                &&& ts[t2].k == tks@[t2]
                &&& tks@[t2] < n
                &&& ts[t2].mode == (if jset@[tks@[t2] as int] { 0usize } else if direct { 2usize } else { 1usize })
            },
            src == pcs_s(pg),
            wv == pcs_w(pg),
            nid == ynid(bg, direct, wv),
            total as int == src.len(),
            src.len() == wv.len(),
            k <= n,
            out@.len() == k,
            forall|k2: int| 0 <= k2 < k && jset@.update(y as int, true)[k2] ==> (#[trigger] out@[k2])@.len() == src.len()
                && forall|r: int| 0 <= r < src.len() ==> #[trigger] out@[k2]@[r] == (if jset@[k2] { ig[k2]@[src[r] as int] } else { nid[r] }),
        decreases n - k,
    {
        if jset[k] || k == y {
            if t < nt && tks[t] == k {
                let c = outs.remove(0);
                proof {
                    assert(c == ov[t as int]);
                    assert(ts[t as int].post(ov[t as int]));
                    assert(ts[t as int].k == k);
                    assert((*ts[t as int].ps)@ == pg);
                    assert(c@.len() == src.len());
                    assert forall|r: int| 0 <= r < src.len() implies #[trigger] c@[r] == (if jset@[k as int] { ig[k as int]@[src[r] as int] } else { nid[r] }) by {
                        assert(c@[r] == cval(ig, bg, k as int, ts[t as int].mode as int, src[r], wv[r]));
                    }
                    assert(outs@ =~= ov.subrange(t + 1, nt as int));
                }
                let ghost o0 = out@;
                out.push(c);
                proof {
                    assert forall|k2: int| 0 <= k2 < k + 1 && jset@.update(y as int, true)[k2] implies (#[trigger] out@[k2])@.len() == src.len()
                        && forall|r: int| 0 <= r < src.len() ==> #[trigger] out@[k2]@[r] == (if jset@[k2] { ig[k2]@[src[r] as int] } else { nid[r] }) by {
                        if k2 < k { assert(out@[k2] == o0[k2]); }
                    }
                }
                t = t + 1;
            } else {
                return None;
            }
        } else {
            let ghost o0 = out@;
            out.push(Vec::new());
            proof {
                assert forall|k2: int| 0 <= k2 < k + 1 && jset@.update(y as int, true)[k2] implies (#[trigger] out@[k2])@.len() == src.len()
                    && forall|r: int| 0 <= r < src.len() ==> #[trigger] out@[k2]@[r] == (if jset@[k2] { ig[k2]@[src[r] as int] } else { nid[r] }) by {
                    if k2 < k { assert(out@[k2] == o0[k2]); }
                }
            }
        }
        k = k + 1;
    }
    proof {
        let j2 = jset@.update(y as int, true);
        assert forall|r: int| 0 <= r < src.len() implies #[trigger] ltup(out@, j2, r) == ext(ig, jset@, y as int, src, nid, r) by {
            assert forall|k2: int| 0 <= k2 < n implies #[trigger] ltup(out@, j2, r)[k2] == ext(ig, jset@, y as int, src, nid, r)[k2] by {
                if j2[k2] {
                    assert(out@[k2]@[r] == (if jset@[k2] { ig[k2]@[src[r] as int] } else { nid[r] }));
                }
            }
            assert(ltup(out@, j2, r) =~= ext(ig, jset@, y as int, src, nid, r));
        }
    }
    Some((out, total))
}

pub fn merge_pieces(ps: &Vec<Piece>) -> (r: (Vec<usize>, Vec<u32>))
    requires pieces_ok(ps@),
    ensures r.0@ == pcs_s(ps@), r.1@ == pcs_w(ps@),
{
    let np = ps.len();
    let mut s: Vec<usize> = Vec::new();
    let mut c: Vec<u32> = Vec::new();
    let mut q: usize = 0;
    proof { assert(ps@.subrange(0, 0).len() == 0); }
    while q < np
        invariant
            np == ps@.len(),
            q <= np,
            pieces_ok(ps@),
            s@ == pcs_s(ps@.subrange(0, q as int)),
            c@ == pcs_w(ps@.subrange(0, q as int)),
        decreases np - q,
    {
        let pc = &ps[q];
        proof {
            lemma_pcs_step(ps@, q as int);
            assert(pc.used <= pc.src@.len() && pc.used <= pc.w@.len());
        }
        append_usize(&mut s, &pc.src, pc.used);
        append_u32(&mut c, &pc.w, pc.used);
        q = q + 1;
    }
    proof { assert(ps@.subrange(0, np as int) =~= ps@); }
    (s, c)
}

pub fn finish_step<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, ps: Vec<Piece>, bid: Arc<Vec<u32>>, direct: bool,
    workers: usize, dispatch: &mut Dispatch) -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        list_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat),
        y < jset@.len(),
        !jset@[y as int],
        pieces_ok(ps@),
        pieces_slt(ps@, cnt as int),
        !direct ==> pieces_wlt(ps@, (*bid)@.len() as int),
        pairs_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat, y as int, pcs_s(ps@), ynid((*bid)@, direct, pcs_w(ps@))),
    ensures
        res matches Some(o) ==> list_exact(db, env, pv, ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost ig = (*ida)@;
    let ghost src = pcs_s(ps@);
    let ghost nid = ynid((*bid)@, direct, pcs_w(ps@));
    match gather_pieces(ps, ida, bid, direct, jset, cnt, y, workers, dispatch) {
        Some(o) => {
            proof {
                lemma_gather_exact(db, env, pv, ms, jset@, ig, cnt as nat, y as int, src, nid, o.0@);
            }
            Some(o)
        },
        None => None,
    }
}

pub fn pairs_list<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, src: Vec<usize>, nid: Vec<u32>, workers: usize,
    dispatch: &mut Dispatch) -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        list_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat),
        y < jset@.len(),
        !jset@[y as int],
        pairs_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat, y as int, src@, nid@),
    ensures
        res matches Some(o) ==> list_exact(db, env, pv, ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost sv = src@;
    let ghost nv = nid@;
    let used = src.len();
    let mut ps: Vec<Piece> = Vec::with_capacity(1);
    ps.push(Piece { src, w: nid, used });
    let bid: Arc<Vec<u32>> = Arc::new(Vec::new());
    proof {
        lemma_pcs_one(ps@, sv, nv);
        assert(ynid((*bid)@, true, nv) =~= nv);
        assert forall|q: int, u: int| 0 <= q < ps@.len() && 0 <= u < ps@[q].used implies (#[trigger] ps@[q].src@[u] as int) < cnt by {
            assert(q == 0);
            assert(sv[u] < cnt);
        }
    }
    finish_step(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, ps, bid, true, workers, dispatch)
}

pub proof fn lemma_map_pairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, s: Seq<usize>, c: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        resid.len() == 0,
        kpairs_exact(db, env, pv, jset, ids, cnt, y, cy, ks, s, c),
    ensures
        pairs_exact(db, env, pv, ms, jset, ids, cnt, y, s, ynid(cy, false, c)),
{
    let j2 = jset.update(y, true);
    let nv = ynid(cy, false, c);
    assert forall|r: int| 0 <= r < s.len() implies #[trigger] nv[r] == cy[c[r] as int] by {}
    assert forall|r: int| 0 <= r < s.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids, jset, y, s, nv, r)) by {
        let t = ltup(ids, jset, s[r] as int);
        let id = cy[c[r] as int];
        assert(nv[r] == id);
        assert(good(db, env, pv, ms, jset, t));
        assert(cand_ok(db, env, pv, ms, y, id));
        assert(keys_true(db, env, pv, ks, t.update(y, id)));
        lemma_extend_good(db, env, pv, ms, jset, y, t, id, ks, resid);
    }
    assert forall|r1: int, r2: int| 0 <= r1 < r2 < s.len() implies (#[trigger] s[r1] != #[trigger] s[r2] || nv[r1] != nv[r2]) by {
        assert(s[r1] != s[r2] || c[r1] != c[r2]);
        assert(nv[r1] == cy[c[r1] as int] && nv[r2] == cy[c[r2] as int]);
        if s[r1] == s[r2] {
            let i1 = c[r1] as int;
            let i2 = c[r2] as int;
            if i1 < i2 { assert(cy[i1] < cy[i2]); } else { assert(cy[i2] < cy[i1]); }
        }
    }
    assert(pairs_sound(db, env, pv, ms, jset, ids, y, s, nv));
    assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids, jset, y, s, nv, t2) by {
        lemma_restrict_good(db, env, pv, ms, jset, y, t2);
        let t0 = t2.update(y, NULL_ID);
        let id = t2[y];
        let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids, jset, r0) == t0;
        let i = choose|i: int| 0 <= i < cy.len() && cy[i] == id;
        lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
        assert(ltup(ids, jset, r0).update(y, cy[i]) == t2);
        assert(keys_true(db, env, pv, ks, ltup(ids, jset, r0).update(y, cy[i])));
        let q0 = choose|q0: int| 0 <= q0 < s.len() && s[q0] == r0 && c[q0] == i;
        assert(nv[q0] == cy[c[q0] as int]);
        assert(ext(ids, jset, y, s, nv, q0) == t2);
    }
}

/// A step adding `y` with integer keys `ks` by a hash join: the joined list probes the table of the integer build
/// keys of the candidates of `y` (on worker tasks for long lists), then the residuals are checked; the new list.
pub fn hash_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, cyv: Vec<u32>, resid: &Vec<usize>, ks: &Vec<JKey>,
    pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat, y as int, cyv@, ks@, resid@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
    ensures
        res matches Some(o) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let ghost ig = (*ida)@;
    let idr: &Vec<Vec<u32>> = &*ida;
    // The candidates of `y`, shared with the gather tasks as the build ids.
    let cya: Arc<Vec<u32>> = Arc::new(cyv);
    let cy: &Vec<u32> = &*cya;
    let p = build_iprobe(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), idr, cnt, y, cy, ks, pcs, bcs, Ghost(dates), workers, dispatch);
    // Pairs per probe tuple expected from the sampled fan-out of the build side (buffer sizing only).
    let mut est: u64 = u64::MAX;
    let mut k: usize = 0;
    proof { lemma_cands_lt(db, env, pv, ms, y as int, cy@); }
    while k < ks.len()
        invariant
            env_ok(env, db),
            y < env.inputs@.len(),
            ids_lt(db, env, y as int, cview(cy@, false, input_len(db, &env.inputs@[y as int]))),
        decreases ks@.len() - k,
    {
        let f = fanout_est(env, cy, false, y, ks[k].bp, Ghost(db), Ghost(pv), Ghost(ms));
        if f < est {
            est = f;
        }
        k = k + 1;
    }
    // At most 16 pairs per tuple and 2^26 pairs in all are preallocated; fuller buffers grow on the calling thread.
    let est: usize = if est > 16 { 16 } else if est == 0 { 1 } else { est as usize };
    let est: usize = if cnt > 0 && est > 1 && cnt > 0x0400_0000 / est {
        if 0x0400_0000 / cnt == 0 { 1 } else { 0x0400_0000 / cnt }
    } else {
        est
    };
    // Worker tasks of at least 1024 tuples and about 16K probes or pairs each.
    let work: u64 = (cnt as u64).saturating_mul(1 + est as u64);
    let mut nt: usize = 1;
    if workers > 1 && cnt >= 2048 && work >= 32768 {
        let w = work / 16384;
        nt = if w > workers as u64 { workers } else { w as usize };
        if nt > cnt / 1024 {
            nt = cnt / 1024;
        }
        if nt == 0 {
            nt = 1;
        }
    }
    let ghost pg = p;
    let pa: Arc<IProbe> = Arc::new(p);
    let ps = match int_probe_pieces(pa, ida.clone(), nt, est, dispatch) {
        Some(o) => o,
        None => { return None; },
    };
    let ghost sv = pcs_s(ps@);
    let ghost cv = pcs_w(ps@);
    proof {
        lemma_kpairs(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cy@, ks@, resid@, pg, pcs@, bcs@, dates, sv, cv);
    }
    if resid.len() == 0 {
        proof {
            lemma_map_pairs(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cy@, ks@, resid@, sv, cv);
        }
        finish_step(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, ps, cya, false, workers, dispatch)
    } else {
        let (s, c) = merge_pieces(&ps);
        match finish_pairs(env, conjs, subs, Ghost(db), Ghost(ms), jset, idr, cnt, y, cy, resid, Ghost(ks@), &s, &c) {
            Some((os, on)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, os, on, workers, dispatch),
            None => None,
        }
    }
}

// ------------------------------------------------------------------------------------------- planning

/// Planning estimates of one conjunct: a column equality between inputs `a` and `b` (`a == n` otherwise) with, for
/// each side as the input being added, the expected matches per probe tuple (x1024) and the mean index bucket of its
/// column (x1024; `u64::MAX` without a usable index).
#[derive(Clone, Copy)]
pub struct EqEst {
    pub a: usize,
    pub b: usize,
    pub fo_a: u64,
    pub fo_b: u64,
    pub bk_a: u64,
    pub bk_b: u64,
    /// The positions of the two columns, and the sampled joint fan-out (x1024) of all equalities between `a` and
    /// `b` when adding `a` (`cf_a`) or `b` (`cf_b`), `u64::MAX` when not sampled (`join_cost_estimates`).
    pub pa: usize,
    pub pb: usize,
    pub cf_a: u64,
    pub cf_b: u64,
}

/// The estimates of adding input `k` through its column at position `bp` probed by the column at position `pp`:
/// (matches per probe tuple x1024, mean index bucket x1024 or `u64::MAX`).
pub fn side_est<'a, 'b>(env: &Env<'a, 'b>, cy: &Vec<u32>, full: bool, k: usize, bp: usize, pp: usize, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: (u64, u64))
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        ids_lt(db, env, k as int, cview(cy@, full, input_len(db, &env.inputs@[k as int]))),
{
    let ulen = input_len_exec(env, k, Ghost(db));
    let len = ulen as u64;
    let m = if full { len } else { cy.len() as u64 };
    let mut bk: u64 = u64::MAX;
    match typed_pos(env, bp, Ghost(db)) {
        Some((bc, bd)) => match typed_pos(env, pp, Ghost(db)) {
            Some((pc, pd)) => {
                if !bd && !pd {
                    match col_index(env, bp, Ghost(db)) {
                        Some(ix) => {
                            // The bucket a probe meets: the probe column's sampled values looked up in the index
                            // (sampling the indexed rows themselves would weigh buckets by their size and miss the
                            // probe keys without rows).
                            proof { lemma_ix_col(db, env, bp as int, bc, ix); }
                            bk = bucket_est(&ix, &pc, cy, true, kcol_len_exec(&pc));
                        },
                        None => {},
                    }
                }
            },
            // A probe column that is not an integer column (e.g. of a materialized input): its values are looked up
            // in the index one by one (few_probe_index_join); the bucket is the mean rows per key value.
            None => {
                if !bd {
                    match col_index(env, bp, Ghost(db)) {
                        Some(ix) => { bk = mean_bucket(&ix, len); },
                        None => {},
                    }
                }
            },
        },
        None => {},
    }
    // An index bucket counts rows of the whole table (scaled by the candidate share); the sampled fan-out already
    // counts candidates.
    // Without an index: rows per value over the whole input, scaled by the candidate share (a filtered build side
    // matches only that share of the probe tuples).
    let fo: u64 = if bk != u64::MAX {
        if len == 0 { bk } else { bk.saturating_mul(m) / len }
    } else {
        proof {
            lemma_input_len_bound(db, env, k as int);
            let cv = cview(cy@, true, input_len(db, &env.inputs@[k as int]));
            assert forall|i: int| 0 <= i < cv.len() implies (#[trigger] cv[i] as int) < input_len(db, &env.inputs@[k as int]) by {}
        }
        let f = fanout_est(env, cy, true, k, bp, Ghost(db), Ghost(pv), Ghost(ms)).saturating_mul(1024);
        if len == 0 { f } else { f.saturating_mul(m) / len }
    };
    (fo, bk)
}

/// The estimated cost (with its output) and output size of adding input `y` to the joined inputs `jset` holding
/// `card` tuples, and whether a column equality connects `y` to them.
pub fn step_est(card: u64, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64) -> (r: (u64, u64, bool))
    requires
        y < jset@.len(),
        mc@.len() == jset@.len(),
        lens@.len() == jset@.len(),
        scans@.len() == jset@.len(),
{
    crate::agent::joins::join_cost_estimates::step_est(card, y, jset, ests, mc, lens, scans, bw)
}

/// The first input of the join: the one whose greedy join order (the cheapest connected step first) has the lowest
/// estimated total cost.
pub fn plan_first(n: usize, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64) -> (x0: usize)
    requires
        n >= 1,
        mc@.len() == n,
        lens@.len() == n,
        scans@.len() == n,
    ensures
        x0 < n,
{
    let mut best: usize = 0;
    let mut bestc: u64 = u64::MAX;
    let mut x: usize = 0;
    while x < n
        invariant n >= 1, mc@.len() == n, lens@.len() == n, scans@.len() == n, x <= n, best < n,
        decreases n - x,
    {
        let mut js = bools(n, false);
        js.set(x, true);
        let mut card: u64 = mc[x];
        let mut total: u64 = mc[x].saturating_add(scans[x]);
        let mut step: usize = 1;
        while step < n
            invariant n >= 1, mc@.len() == n, lens@.len() == n, scans@.len() == n, js@.len() == n, x < n, step <= n,
            decreases n - step,
        {
            let mut y: usize = n;
            let mut yc: u64 = u64::MAX;
            let mut yo: u64 = 0;
            let mut yconn = false;
            let mut k: usize = 0;
            while k < n
                invariant n >= 1, mc@.len() == n, lens@.len() == n, scans@.len() == n, js@.len() == n, k <= n, y == n || y < n,
                decreases n - k,
            {
                if !js[k] {
                    let (c, o, cn) = step_est(card, k, &js, ests, mc, lens, scans, bw);
                    if y == n || (cn && !yconn) || (cn == yconn && c < yc) {
                        y = k;
                        yc = c;
                        yo = o;
                        yconn = cn;
                    }
                }
                k = k + 1;
            }
            if y == n {
                break;
            }
            total = total.saturating_add(yc);
            card = if yo == 0 { 1 } else { yo };
            js.set(y, true);
            step = step + 1;
        }
        if total < bestc {
            best = x;
            bestc = total;
        }
        x = x + 1;
    }
    best
}

// ------------------------------------------------------------------------------------------- the block

/// Base inputs of at least this many rows whose filters compile into one kernel without LIKE keep them deferred
/// (`lazy_ok`): the kernel tests the rows a join step reaches instead of listing the candidates up front.
pub const LAZY_MIN_ROWS: usize = 65536;

/// `e` describes `pr` as an equality `Col(e.0) = Col(e.1)` between a column of input `e.2` and one of input `e.3`.
pub open spec fn eq_ok<'a, 'b>(env: &Env<'a, 'b>, pr: Pred, e: (usize, usize, usize, usize)) -> bool {
    let c0 = env.ctx@.len();
    let w = env.posmap@.len();
    &&& pr == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(e.0 as nat), b: Expr::Col(e.1 as nat) }
    &&& c0 <= e.0 < c0 + w
    &&& env.posmap@[e.0 - c0].0 == e.2
    &&& c0 <= e.1 < c0 + w
    &&& env.posmap@[e.1 - c0].0 == e.3
    &&& e.2 < env.inputs@.len()
    &&& e.3 < env.inputs@.len()
}

/// The column equality a conjunct is, if it is one between columns of the inputs (`.2 == n` otherwise).
pub fn eq_info<'a, 'b>(p: &EPred, env: &Env<'a, 'b>) -> (r: (usize, usize, usize, usize))
    ensures r.2 < env.inputs@.len() ==> eq_ok(env, view_pred(*p), r),
{
    let n = env.inputs.len();
    let none = (0usize, 0usize, n, 0usize);
    match p {
        EPred::Cmp { op: CmpOp::Eq, a: EExpr::Col(i), b: EExpr::Col(j) } => {
            let c0 = env.ctx.len();
            let w = env.posmap.len();
            let (i, j) = (*i, *j);
            if i < c0 || j < c0 || i - c0 >= w || j - c0 >= w {
                return none;
            }
            let ka = env.posmap[i - c0].0;
            let kb = env.posmap[j - c0].0;
            if ka >= n || kb >= n {
                return none;
            }
            proof {
                assert(view_expr(EExpr::Col(i)) == Expr::Col(i as nat));
                assert(view_expr(EExpr::Col(j)) == Expr::Col(j as nat));
                assert(view_pred(*p) == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(i as nat), b: Expr::Col(j as nat) });
            }
            (i, j, ka, kb)
        },
        _ => none,
    }
}

/// The hash of the value at position `bp` of candidate `i` of input `k` (`None`: not readable).
pub fn sample_hash<'a, 'b>(env: &Env<'a, 'b>, cy: &Vec<u32>, full: bool, k: usize, bp: usize, i: usize, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<u64>)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        ids_lt(db, env, k as int, cview(cy@, full, input_len(db, &env.inputs@[k as int]))),
        i < cview(cy@, full, input_len(db, &env.inputs@[k as int])).len(),
{
    let ghost cv = cview(cy@, full, input_len(db, &env.inputs@[k as int]));
    let n = env.inputs.len();
    let id: u32 = if full { i as u32 } else { cy[i] };
    proof {
        assert(id == cv[i as int]);
        assert((cv[i as int] as int) < input_len(db, &env.inputs@[k as int]));
    }
    let mut scratch = null_ids(n);
    scratch.set(k, id);
    proof {
        assert(scratch@ =~= single_tuple(n as nat, k as int, id));
        assert(shaped(db, env.inputs@, unit_set(n as nat, k as int), single_tuple(n as nat, k as int, id)));
        lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, k as int), single_tuple(n as nat, k as int, id));
    }
    match read_col(env, &scratch, bp, Ghost(db)) {
        Some(v) => Some(sval_hash(v)),
        None => None,
    }
}

/// Estimated rows of input `k` per value of its column at position `bp`, from a sample of its candidates (a planning
/// heuristic: it decides only the join order).
#[verifier::loop_isolation(false)]
pub fn fanout_est<'a, 'b>(env: &Env<'a, 'b>, cy: &Vec<u32>, full: bool, k: usize, bp: usize, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (f: u64)
    requires
        env_ok(env, db),
        k < env.inputs@.len(),
        ids_lt(db, env, k as int, cview(cy@, full, input_len(db, &env.inputs@[k as int]))),
{
    let m = if full { input_len_exec(env, k, Ghost(db)) } else { cy.len() };
    if m == 0 {
        return 1;
    }
    // At most 512 sampled positions, scattered multiplicatively (`i * 2654435761 mod m`, as `bucket_est`): an even
    // stride could alias with a period of the key column. With at most 512 candidates every one is sampled.
    let ns: usize = if m > 512 { 512 } else { m };
    let mut hs: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < ns
        invariant
            m == cview(cy@, full, input_len(db, &env.inputs@[k as int])).len(),
            ns <= m,
            ns <= 512,
            i <= ns,
            hs@.len() == i,
        decreases ns - i,
    {
        let q: usize = if m > 512 {
            assert(i as u64 * 2654435761u64 <= 512 * 2654435761u64) by (nonlinear_arith) requires i <= 512;
            ((i as u64 * 2654435761u64) % (m as u64)) as usize
        } else {
            i
        };
        match sample_hash(env, cy, full, k, bp, q, Ghost(db), Ghost(pv), Ghost(ms)) {
            Some(h) => { hs.push(h); },
            None => { return 0xffff_ffff; },
        }
        i = i + 1;
    }
    // Count distinct sampled hashes (insertion sort of at most 512 values).
    let s = hs.len();
    let mut a: Vec<u64> = Vec::with_capacity(s);
    let mut x: usize = 0;
    while x < s
        invariant s == hs@.len(), x <= s, a@.len() == x,
        decreases s - x,
    {
        let v = hs[x];
        a.push(v);
        let mut y: usize = x;
        while y > 0
            invariant a@.len() == x + 1, y <= x,
            decreases y,
        {
            if a[y - 1] <= a[y] {
                break;
            }
            let t = a[y - 1];
            let u = a[y];
            a.set(y - 1, u);
            a.set(y, t);
            y = y - 1;
        }
        x = x + 1;
    }
    // Distinct values in the sample (`d`), seen once (`f1`) and twice (`f2`): the Chao1 estimate of the distinct
    // values of all `m` candidates, and the mean number of candidates per value.
    let mut d: u64 = 0;
    let mut f1: u64 = 0;
    let mut f2: u64 = 0;
    let mut run: u64 = 0;
    let mut z: usize = 0;
    while z < s
        invariant s == a@.len(), z <= s, d <= z, f1 <= z, f2 <= z, run <= z, s <= 512,
        decreases s - z,
    {
        if z == 0 || a[z] != a[z - 1] {
            if run == 1 { f1 = f1 + 1; } else if run == 2 { f2 = f2 + 1; }
            d = d + 1;
            run = 1;
        } else {
            run = run + 1;
        }
        z = z + 1;
    }
    if run == 1 { f1 = f1 + 1; } else if run == 2 { f2 = f2 + 1; }
    if d == 0 {
        return 1;
    }
    let ml = m as u64;
    if ml > 0xffff_ffff {
        return 1;
    }
    let g1: u64 = if f1 > 1024 { 1024 } else { f1 };
    let g2: u64 = if f2 > 1024 { 1024 } else { f2 };
    let dd: u64 = if d > 1024 { 1024 } else { d };
    let h1: u64 = if g1 > 0 { g1 - 1 } else { 0 };
    proof {
        assert(g1 * h1 <= 1024 * 1024) by (nonlinear_arith) requires g1 <= 1024, h1 <= 1024;
    }
    let pr: u64 = g1 * h1;
    let mut dist: u64 = if s == m { dd } else { dd + pr / (2 * (g2 + 1)) };
    if dist > ml { dist = ml; }
    if dist == 0 { dist = 1; }
    (ml + dist - 1) / dist
}

/// The values of column `bp` for the candidates of `y` (`None`: a value is not of a hashable kind).
pub fn build_keys<'a, 'b>(env: &Env<'a, 'b>, cy: &Vec<u32>, y: usize, bp: usize, Ghost(db): Ghost<Database>,
    Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        y < env.inputs@.len(),
        cands_ok(db, env, pv, ms, y as int, cy@),
    ensures
        r matches Some(keys) ==> keys_ok(db, env, y as int, cy@, keys@, bp as int),
{
    let n = env.inputs.len();
    let m = cy.len();
    let mut scratch = null_ids(n);
    let mut keys: Vec<SVal<'a>> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            y < n,
            m == cy@.len(),
            cands_ok(db, env, pv, ms, y as int, cy@),
            i <= m,
            scratch@.len() == n,
            forall|k: int| 0 <= k < n && k != y ==> #[trigger] scratch@[k] == NULL_ID,
            keys@.len() == i,
            forall|i2: int| 0 <= i2 < i ==>
                (#[trigger] keys@[i2])@ == env_row(db, env, single_tuple(n as nat, y as int, cy@[i2]))[bp as int] && hkind(keys@[i2]@),
        decreases m - i,
    {
        let id = cy[i];
        proof { lemma_cand_lt(db, env, pv, ms, y as int, id); }
        scratch.set(y, id);
        proof {
            assert(scratch@ =~= single_tuple(n as nat, y as int, id));
            assert(shaped(db, env.inputs@, unit_set(n as nat, y as int), scratch@));
            lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, y as int), scratch@);
        }
        let v = match read_col(env, &scratch, bp, Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        match v {
            SVal::Null => {},
            SVal::Int(_) => {},
            SVal::Date(_) => {},
            SVal::Text(_) => {},
            _ => { return None; },
        }
        keys.push(v);
        i = i + 1;
    }
    Some(keys)
}

pub fn mask_empty(mask: &Vec<bool>) -> (r: bool)
    ensures r == none_set(mask@),
{
    let n = mask.len();
    let mut i: usize = 0;
    while i < n
        invariant n == mask@.len(), i <= n, forall|k: int| 0 <= k < i ==> !#[trigger] mask@[k],
        decreases n - i,
    {
        if mask[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn key_of(ks: &Vec<JKey>, j: usize) -> (r: bool)
    ensures r == is_key(ks@, j as int),
{
    let n = ks.len();
    let mut k: usize = 0;
    while k < n
        invariant n == ks@.len(), k <= n, forall|k2: int| 0 <= k2 < k ==> (#[trigger] ks@[k2]).h != j,
        decreases n - k,
    {
        if ks[k].h == j {
            return true;
        }
        k = k + 1;
    }
    false
}

pub fn resid_list(masks: &Vec<Vec<bool>>, jset: &Vec<bool>, y: usize, ks: &Vec<JKey>) -> (r: Vec<usize>)
    requires
        forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
        y < jset@.len(),
    ensures
        resid_ok(mview(masks@), jset@.len(), jset@, y as int, ks@, r@),
{
    let ghost ms = mview(masks@);
    let n = jset.len();
    let mut jplus = copy_bools(jset);
    jplus.set(y, true);
    let unit = unit_vec(n, y);
    let nc = masks.len();
    let mut r: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            nc == masks@.len(),
            ms == mview(masks@),
            n == jset@.len(),
            y < n,
            jplus@ == jset@.update(y as int, true),
            unit@ == unit_set(n as nat, y as int),
            forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
            j <= nc,
            forall|q: int| 0 <= q < r@.len() ==>
                (#[trigger] r@[q]) < j && subset_of(ms[r@[q] as int], jset@.update(y as int, true)),
            forall|j2: int| 0 <= j2 < j && subset_of(#[trigger] ms[j2], jset@.update(y as int, true)) && !subset_of(ms[j2], jset@)
                && !subset_of(ms[j2], unit_set(n as nat, y as int)) && !is_key(ks@, j2) ==> exists|q: int| 0 <= q < r@.len() && r@[q] == j2,
        decreases nc - j,
    {
        proof { assert(ms[j as int] == masks@[j as int]@); }
        let m = &masks[j];
        if !key_of(ks, j) && mask_within(m, &jplus) && !mask_within(m, jset) && !mask_within(m, &unit) {
            let ghost r0 = r@;
            r.push(j);
            proof {
                assert forall|j2: int| 0 <= j2 < j + 1 && subset_of(#[trigger] ms[j2], jset@.update(y as int, true)) && !subset_of(ms[j2], jset@)
                    && !subset_of(ms[j2], unit_set(n as nat, y as int)) && !is_key(ks@, j2) implies exists|q: int| 0 <= q < r@.len() && r@[q] == j2 by {
                    if j2 < j {
                        let q = choose|q: int| 0 <= q < r0.len() && r0[q] == j2;
                        assert(r@[q] == j2);
                    } else {
                        assert(r@[r0.len() as int] == j2);
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert(ms.len() == nc);
    }
    r
}

pub fn copy_bools(v: &Vec<bool>) -> (r: Vec<bool>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut r: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, r@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(v[i]);
        i = i + 1;
    }
    assert(r@ =~= v@);
    r
}

pub open spec fn nfalse(s: Seq<bool>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { nfalse(s.drop_last()) + if s.last() { 0nat } else { 1nat } }
}

pub proof fn lemma_nfalse_set(s: Seq<bool>, y: int)
    requires 0 <= y < s.len(), !s[y],
    ensures nfalse(s.update(y, true)) < nfalse(s),
    decreases s.len(),
{
    let u = s.update(y, true);
    if y == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(u.drop_last() =~= s.drop_last().update(y, true));
        lemma_nfalse_set(s.drop_last(), y);
    }
}

pub proof fn lemma_init_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int,
    c: Seq<u32>, ids: Seq<Vec<u32>>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= x0 < env.inputs@.len(),
        cands_ok(db, env, pv, ms, x0, c),
        ids.len() == env.inputs@.len(),
        ids[x0]@ == c,
    ensures
        list_exact(db, env, pv, ms, unit_set(env.inputs@.len(), x0), ids, c.len()),
{
    let n = env.inputs@.len();
    let u = unit_set(n, x0);
    assert forall|r: int| 0 <= r < c.len() implies #[trigger] ltup(ids, u, r) == single_tuple(n, x0, c[r]) by {
        assert(ltup(ids, u, r) =~= single_tuple(n, x0, c[r]));
    }
    assert forall|r: int| 0 <= r < c.len() implies good(db, env, pv, ms, u, #[trigger] ltup(ids, u, r)) by {
        assert(ltup(ids, u, r) == single_tuple(n, x0, c[r]));
        assert(cand_ok(db, env, pv, ms, x0, c[r]));
    }
    assert forall|r1: int, r2: int| 0 <= r1 < c.len() && 0 <= r2 < c.len() && r1 != r2 implies
        #[trigger] ltup(ids, u, r1) != #[trigger] ltup(ids, u, r2) by {
        assert(ltup(ids, u, r1) == single_tuple(n, x0, c[r1]));
        assert(ltup(ids, u, r2) == single_tuple(n, x0, c[r2]));
        if r1 < r2 { assert(c[r1] < c[r2]); } else { assert(c[r2] < c[r1]); }
        assert(single_tuple(n, x0, c[r1])[x0] == c[r1]);
        assert(single_tuple(n, x0, c[r2])[x0] == c[r2]);
    }
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, u, t) implies exists|r: int| 0 <= r < c.len() && ltup(ids, u, r) == t by {
        lemma_good_shaped(db, env, pv, ms, u, t);
        assert(t =~= single_tuple(n, x0, t[x0]));
        assert(cand_ok(db, env, pv, ms, x0, t[x0]));
        let r = choose|r: int| 0 <= r < c.len() && c[r] == t[x0];
        assert(ltup(ids, u, r) == t);
    }
}

pub proof fn lemma_final<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, rs: &RowSet)
    requires
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset, rs.ids@, rs.n as nat),
        forall|k: int| 0 <= k < jset.len() ==> #[trigger] jset[k],
    ensures
        rowset_wf(db, env.inputs@, rs),
        block_exact(db, env, pv, rs),
{
    let n = env.inputs@.len();
    assert forall|r: int| 0 <= r < rs.n implies #[trigger] src_tuple(rs, r) == ltup(rs.ids@, jset, r) by {
        assert(src_tuple(rs, r) =~= ltup(rs.ids@, jset, r));
    }
    assert forall|k: int| 0 <= k < n implies (#[trigger] rs.ids@[k])@.len() == rs.n by {
        assert(jset[k]);
    }
    assert forall|r: int| 0 <= r < rs.n implies tuple_ok(db, env.inputs@, #[trigger] src_tuple(rs, r))
        && full_tuple(db, env.inputs@, src_tuple(rs, r)) && all_true(db, env, src_tuple(rs, r), pv) by {
        let t = ltup(rs.ids@, jset, r);
        assert(good(db, env, pv, ms, jset, t));
        lemma_good_shaped(db, env, pv, ms, jset, t);
        assert forall|k: int| 0 <= k < n implies #[trigger] t[k] < input_len(db, &env.inputs@[k]) by {
            assert(jset[k]);
        }
        assert forall|j: int| 0 <= j < pv.len() implies #[trigger] conj_true(db, env, t, pv[j]) by {
            assert(subset_of(ms[j], jset));
            lemma_good_conj(db, env, pv, ms, jset, t, j);
        }
    }
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] all_true(db, env, tup, pv) implies
        exists|r: int| 0 <= r < rs.n && #[trigger] src_tuple(rs, r) == tup by {
        reveal(good);
        assert(shaped(db, env.inputs@, jset, tup)) by {
            assert forall|k: int| 0 <= k < n implies (if jset[k] { #[trigger] tup[k] < input_len(db, &env.inputs@[k]) } else { tup[k] == NULL_ID }) by {
                assert(jset[k]);
            }
        }
        assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset) implies #[trigger] conj_true(db, env, tup, pv[j]) by {
            assert(conj_true(db, env, tup, pv[j]));
        }
        assert(good(db, env, pv, ms, jset, tup));
        let r = choose|r: int| 0 <= r < rs.n && ltup(rs.ids@, jset, r) == tup;
        assert(src_tuple(rs, r) == tup);
    }
}

pub fn empty_rowset(n: usize) -> (r: RowSet)
    ensures r.n == 0, r.ids@.len() == n, forall|k: int| 0 <= k < n ==> (#[trigger] r.ids@[k])@.len() == 0,
{
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant k <= n, ids@.len() == k, forall|k2: int| 0 <= k2 < k ==> (#[trigger] ids@[k2])@.len() == 0,
        decreases n - k,
    {
        ids.push(Vec::new());
        k = k + 1;
    }
    RowSet { n: 0, ids }
}

pub proof fn lemma_full_cand<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, k: int, tup: Seq<u32>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= k < env.inputs@.len(),
        full_tuple(db, env.inputs@, tup),
        all_true(db, env, tup, pv),
    ensures
        cand_ok(db, env, pv, ms, k, tup[k]),
{
    reveal(good);
    let n = env.inputs@.len();
    let u = unit_set(n, k);
    let id = tup[k];
    let st = single_tuple(n, k, id);
    assert(tup[k] < input_len(db, &env.inputs@[k]));
    assert(shaped(db, env.inputs@, u, st));
    lemma_shaped_ok(db, env.inputs@, u, st);
    assert(tuple_ok(db, env.inputs@, tup)) by {
        assert forall|x: int| 0 <= x < n implies (#[trigger] tup[x] == NULL_ID || tup[x] < input_len(db, &env.inputs@[x])) by {
            assert(tup[x] < input_len(db, &env.inputs@[x]));
        }
    }
    assert forall|j: int| 0 <= j < pv.len() && subset_of(ms[j], u) implies #[trigger] conj_true(db, env, st, pv[j]) by {
        assert(conj_true(db, env, tup, pv[j]));
        assert(agree_on(st, tup, ms[j])) by {
            assert forall|x: int| 0 <= x < ms[j].len() && #[trigger] ms[j][x] implies st[x] == tup[x] by {
                assert(u[x]);
            }
        }
        assert(conj_local(db, env, pv[j], ms[j]));
        lemma_use_local(db, env, pv[j], ms[j], st, tup);
    }
}

pub proof fn lemma_empty_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, rs: &RowSet)
    requires
        rs.n == 0,
        rs.ids@.len() == env.inputs@.len(),
        forall|k: int| 0 <= k < env.inputs@.len() ==> (#[trigger] rs.ids@[k])@.len() == 0,
        forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> !#[trigger] all_true(db, env, tup, pv),
    ensures
        rowset_wf(db, env.inputs@, rs),
        block_exact(db, env, pv, rs),
{
}

/// The tuples of the product of `env.inputs` on which every conjunct is `True`, each exactly once.
///
/// `None` when a conjunct cannot be evaluated on some (padded) tuple by `ev_pred` (an SQL error, a subquery, a
/// value outside the machine domain), when a hash join's probe value is not of a hashable kind (Int, Date, Text,
/// NULL), when a cross product (no usable column equality) would exceed 10^8 pairs, or when an integer-key or index
/// probe fails (a failed worker join, or its output buffers still full after 64 rounds of growth).
pub fn eval_block<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>) -> (r: Option<RowSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        env.inputs@.len() >= 1,
        conjs_total(db, env, conj_views(conjs@)),
    ensures
        r matches Some(rs) ==> rowset_wf(db, env.inputs@, &rs) && block_exact(db, env, conj_views(conjs@), &rs),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nc = conjs.len();
    // An empty input: no full tuple.
    let mut k: usize = 0;
    while k < n
        invariant n == env.inputs@.len(), k <= n, env_ok(env, db), pv == conj_views(conjs@),
        decreases n - k,
    {
        if input_len_exec(env, k, Ghost(db)) == 0 {
            let rs = empty_rowset(n);
            proof {
                assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies !#[trigger] all_true(db, env, tup, pv) by {
                    assert(tup[k as int] < input_len(db, &env.inputs@[k as int]));
                }
                lemma_empty_exact(db, env, pv, &rs);
            }
            return Some(rs);
        }
        k = k + 1;
    }
    let mut masks: Vec<Vec<bool>> = Vec::with_capacity(nc);
    let mut j: usize = 0;
    while j < nc
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            nc == conjs@.len(),
            n == env.inputs@.len(),
            pv == conj_views(conjs@),
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            j <= nc,
            masks@.len() == j,
            forall|j2: int| 0 <= j2 < j ==> (#[trigger] masks@[j2])@.len() == n && conj_local(db, env, pv[j2], masks@[j2]@),
        decreases nc - j,
    {
        // A planned IN conjunct on a bare column reads only that column's input (its kernel filters that input).
        let any = match &subs.entries[j] {
            SubEntry::InSet { key, .. } => base_col(env, key, Ghost(db)),
            _ => false,
        };
        // A comparison planned against a constant (an uncorrelated scalar subquery evaluated once) whose operand is
        // a column of a materialized input reads only that input (`filter_input` answers it on its single tuples).
        let cmpc = match &subs.entries[j] {
            SubEntry::CmpConst { e, .. } => mat_col(env, e, Ghost(db)),
            _ => false,
        };
        let m = conj_mask(conjs[j], env, any, cmpc, Ghost(db));
        // A planned subquery conjunct that reads one input only (at any depth) filters that input (`single_input_subqueries`).
        let m = match crate::agent::subqueries::single_input_subqueries::sub_mask(conjs[j], env, &subs.entries[j], &m, Ghost(db)) {
            Some(mk) => mk,
            None => m,
        };
        masks.push(m);
        j = j + 1;
    }
    let ghost ms = mview(masks@);
    // Conjuncts reading no input: evaluated once.
    let nulls = null_ids(n);
    proof {
        assert(shaped(db, env.inputs@, Seq::new(n as nat, |i: int| false), nulls@));
        lemma_shaped_ok(db, env.inputs@, Seq::new(n as nat, |i: int| false), nulls@);
    }
    let mut j: usize = 0;
    while j < nc
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            nc == conjs@.len(),
            n == env.inputs@.len(),
            pv == conj_views(conjs@),
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            masks@.len() == nc,
            ms == mview(masks@),
            nulls@ == null_tuple(n as nat),
            tuple_ok(db, env.inputs@, nulls@),
            j <= nc,
            forall|j2: int| 0 <= j2 < nc ==> (#[trigger] masks@[j2])@.len() == n && conj_local(db, env, pv[j2], masks@[j2]@),
            forall|j2: int| 0 <= j2 < j && none_set(#[trigger] ms[j2]) ==> conj_true(db, env, null_tuple(n as nat), pv[j2]),
        decreases nc - j,
    {
        proof { assert(ms[j as int] == masks@[j as int]@); }
        if mask_empty(&masks[j]) {
            proof { assert(pv[j as int] == view_pred(*conjs@[j as int])); }
            match ev_conj(env, conjs, subs, j, &nulls, Ghost(db)) {
                None => { return None; },
                Some(t) => match t {
                    Truth::True => {},
                    _ => {
                        let rs = empty_rowset(n);
                        proof {
                            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies !#[trigger] all_true(db, env, tup, pv) by {
                                if all_true(db, env, tup, pv) {
                                    assert(conj_true(db, env, tup, pv[j as int]));
                                    assert(agree_on(tup, nulls@, masks@[j as int]@));
                                    lemma_use_local(db, env, pv[j as int], masks@[j as int]@, tup, nulls@);
                                }
                            }
                            lemma_empty_exact(db, env, pv, &rs);
                        }
                        return Some(rs);
                    },
                },
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|j2: int| 0 <= j2 < ms.len() implies (#[trigger] ms[j2]).len() == n && conj_local(db, env, pv[j2], ms[j2]) by {
            assert(ms[j2] == masks@[j2]@);
        }
        assert(setup_ok(db, env, pv, ms));
    }
    // Candidates of every input (`full`: every row is one, not stored; `lazy`: a deferred filter of a large base
    // input, its kernel tests the rows a join step reaches).
    let mut cands: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut full: Vec<bool> = Vec::with_capacity(n);
    let mut lazy: Vec<Option<Kern>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            n == env.inputs@.len(),
            pv == conj_views(conjs@),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            k <= n,
            cands@.len() == k,
            full@.len() == k,
            lazy@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        decreases n - k,
    {
        let len = input_len_exec(env, k, Ghost(db));
        let is_base = match &env.inputs[k] { Input::Base(_) => true, _ => false };
        // No conjunct reads only this input: every row is a candidate.
        let fl = filter_list(env, conjs, subs, &masks, k, len, Ghost(db), Ghost(ms));
        let lz: Option<Kern> = if fl.len() > 0 && is_base && len >= LAZY_MIN_ROWS {
            crate::agent::joins::deferred_filters::lazy_filter(env, conjs, subs, &masks, k, len, Ghost(db), Ghost(ms))
        } else {
            None
        };
        if fl.len() == 0 {
            proof {
                lemma_input_len_bound(db, env, k as int);
                let c = cview(Seq::<u32>::empty(), true, len as nat);
                assert forall|i: int| 0 <= i < c.len() implies #[trigger] c[i] as int == i by {}
                lemma_iota_cands(db, env, pv, ms, k as int, fl@, c);
            }
            cands.push(Vec::new());
            full.push(true);
            lazy.push(None);
        } else if lz.is_some() {
            cands.push(Vec::new());
            full.push(false);
            lazy.push(lz);
        } else {
            let fc = if is_base {
                filter_kern(env, conjs, subs, &masks, k, len, workers, dispatch, Ghost(db), Ghost(ms))
            } else {
                filter_input(env, conjs, subs, &masks, k, len, Ghost(db), Ghost(ms))
            };
            let c = match fc {
                Some(c) => c,
                None => { return None; },
            };
            // No candidate: no full tuple passes every conjunct.
            if c.len() == 0 {
                let rs = empty_rowset(n);
                proof {
                    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies !#[trigger] all_true(db, env, tup, pv) by {
                        if all_true(db, env, tup, pv) {
                            lemma_full_cand(db, env, pv, ms, k as int, tup);
                            assert(cands_ok(db, env, pv, ms, k as int, c@));
                        }
                    }
                    lemma_empty_exact(db, env, pv, &rs);
                }
                return Some(rs);
            }
            cands.push(c);
            full.push(false);
            lazy.push(None);
        }
        k = k + 1;
    }
    let mut eqs: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(nc);
    let mut j: usize = 0;
    while j < nc
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            nc == conjs@.len(),
            pv == conj_views(conjs@),
            j <= nc,
            eqs@.len() == j,
            forall|j2: int| 0 <= j2 < j && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, pv[j2], eqs@[j2]),
        decreases nc - j,
    {
        let e = eq_info(conjs[j], env);
        eqs.push(e);
        j = j + 1;
    }
    // Candidate counts (estimated by sampling for deferred filters) and input lengths.
    let mut mc: Vec<u64> = Vec::with_capacity(n);
    let mut lens: Vec<u64> = Vec::with_capacity(n);
    let mut scans: Vec<u64> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            n == cands@.len(),
            n == full@.len(),
            n == lazy@.len(),
            forall|k2: int| 0 <= k2 < n ==> input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
            k <= n,
            mc@.len() == k,
            lens@.len() == k,
            scans@.len() == k,
        decreases n - k,
    {
        let len = input_len_exec(env, k, Ghost(db));
        scans.push(if lazy[k].is_some() { (len as u64) / 4 } else { 0 });
        let c: u64 = match &lazy[k] {
            Some(kn) => {
                proof {
                    assert(input_cands_ok(db, env, pv, ms, k as int, cands@[k as int]@, full@[k as int], lazy@[k as int]));
                    assert(lazy_ok(db, env, pv, ms, k as int, *kn));
                }
                crate::agent::filters::scan_kernels::kern_sample(kn, len)
            },
            None => if full[k] { len as u64 } else { cands[k].len() as u64 },
        };
        mc.push(c);
        lens.push(len as u64);
        k = k + 1;
    }
    // Planning estimates: per column equality and side, the expected matches per probe tuple and the index bucket.
    let mut ests: Vec<EqEst> = Vec::with_capacity(nc);
    let mut j: usize = 0;
    while j < nc
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            n == cands@.len(),
            n == full@.len(),
            n == lazy@.len(),
            n == mc@.len(),
            n == lens@.len(),
            n == scans@.len(),
            forall|k2: int| 0 <= k2 < n ==> input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
            nc == eqs@.len(),
            j <= nc,
        decreases nc - j,
    {
        let e = eqs[j];
        let est = if e.2 < n && e.3 < n && e.2 != e.3 {
            let la = lazy[e.2].is_some();
            let lb = lazy[e.3].is_some();
            proof {
                lemma_input_ids_lt(db, env, pv, ms, e.2 as int, cands@[e.2 as int]@, full@[e.2 as int], lazy@[e.2 as int]);
                lemma_input_ids_lt(db, env, pv, ms, e.3 as int, cands@[e.3 as int]@, full@[e.3 as int], lazy@[e.3 as int]);
            }
            let (fa, ba) = side_est(env, &cands[e.2], full[e.2] || la, e.2, e.0, e.1, Ghost(db), Ghost(pv), Ghost(ms));
            let (fb, bb) = side_est(env, &cands[e.3], full[e.3] || lb, e.3, e.1, e.0, Ghost(db), Ghost(pv), Ghost(ms));
            // A deferred filter keeps about `mc / len` of the rows the sample saw.
            let fa = if la && lens[e.2] > 0 { fa.saturating_mul(mc[e.2]) / lens[e.2] } else { fa };
            let fb = if lb && lens[e.3] > 0 { fb.saturating_mul(mc[e.3]) / lens[e.3] } else { fb };
            EqEst { a: e.2, b: e.3, fo_a: fa, fo_b: fb, bk_a: ba, bk_b: bb, pa: e.0, pb: e.1, cf_a: u64::MAX, cf_b: u64::MAX }
        } else {
            EqEst { a: n, b: n, fo_a: 0, fo_b: 0, bk_a: u64::MAX, bk_b: u64::MAX, pa: 0, pb: 0, cf_a: u64::MAX, cf_b: u64::MAX }
        };
        ests.push(est);
        j = j + 1;
    }
    // Joint fan-outs of composite keys (join_cost_estimates).
    crate::agent::joins::join_cost_estimates::pair_fanouts(env, &eqs, &mut ests, &mc, &lens, Ghost(db));
    // A fact-last plan (the dimensions joined first, the fact added by a reverse hash step) when its estimate
    // beats the greedy left-deep plan (`fact_last_join`).
    match crate::agent::joins::fact_last_join::fl_plan(env, &masks, &eqs, &ests, &mc, &lens, &scans, build_weight(workers), Ghost(db)) {
        Some((_f, d, want)) => {
            return crate::agent::joins::fact_last_join::fl_run(env, conjs, subs, Ghost(db), Ghost(ms), &masks, cands, &full, lazy, &eqs, &mc,
                &lens, &scans, &ests, d, &want, workers, dispatch);
        },
        None => {},
    }
    // The first input: the cheapest estimated greedy plan.
    let x0 = plan_first(n, &ests, &mc, &lens, &scans, build_weight(workers));
    // The candidates of the first input become the first list (moved; a joined input's candidates are not needed).
    let ghost cold = cands@;
    let ghost lold = lazy@;
    let mut c0: Vec<u32> = Vec::new();
    cands.set_and_swap(x0, &mut c0);
    let mut lz0: Option<Kern> = None;
    lazy.set_and_swap(x0, &mut lz0);
    proof {
        lemma_input_len_bound(db, env, x0 as int);
        assert(input_cands_ok(db, env, pv, ms, x0 as int, cold[x0 as int]@, full@[x0 as int], lold[x0 as int]));
        assert(lz0 == lold[x0 as int]);
    }
    // An unfiltered big first input: its rows as blocks filled by worker tasks (no serial id list).
    let len0 = input_len_exec(env, x0, Ghost(db));
    if lz0.is_none() && full[x0] && workers >= 2 && len0 >= IOTA_PAR {
        match crate::agent::joins::unfiltered_first_input::iota_blocks(len0, workers, dispatch) {
            Some((bs0, offs0g)) => {
                let ghost offs0 = offs0g@;
                let mut sl0: Vec<usize> = Vec::with_capacity(n);
                let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
                let mut k: usize = 0;
                while k < n
                    invariant k <= n, ids@.len() == k, sl0@.len() == k, forall|k2: int| 0 <= k2 < k ==> sl0@[k2] == 0usize,
                    decreases n - k,
                {
                    ids.push(Vec::new());
                    sl0.push(0);
                    k = k + 1;
                }
                let jset = unit_vec(n, x0);
                proof {
                    let cv = cview(c0@, true, len0 as nat);
                    assert(cands_ok(db, env, pv, ms, x0 as int, cv));
                    assert forall|id: u32| 0 <= id < len0 implies #[trigger] cand_ok(db, env, pv, ms, x0 as int, id) by {
                        assert(cv[id as int] == id);
                    }
                    crate::agent::joins::unfiltered_first_input::lemma_iota_exact(db, env, pv, ms, x0 as int, crate::agent::joins::chunked_tuple_lists::bsv(bs0@), offs0, len0 as int, sl0@);
                    assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies
                        input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                        assert(k2 != x0);
                        assert(cands@[k2] == cold[k2]);
                        assert(lazy@[k2] == lold[k2]);
                    }
                }
                let (ids, cnt, jset) = match crate::agent::joins::join_loop::join_loop(env, conjs, subs, Ghost(db), Ghost(ms), &masks, cands,
                    &full, lazy, &eqs, &mc, &lens, &scans, &ests, ids, len0, jset, bs0, sl0, 1, true, workers, dispatch) {
                    Some(o) => o,
                    None => { return None; },
                };
                let rs = RowSet { n: cnt, ids };
                proof {
                    lemma_final(db, env, pv, ms, jset@, &rs);
                }
                return Some(rs);
            },
            None => { return None; },
        }
    }
    // A big first input with a deferred filter: its candidates as blocks of parallel scan tasks (no serial list).
    if lz0.is_some() && workers >= 2 && len0 >= crate::agent::joins::filtered_first_input::KSCAN_MIN {
        let kn = match lz0 { Some(kn) => kn, None => { return None; } };
        proof {
            assert forall|k2: int| 0 <= k2 < n && k2 != x0 implies
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                assert(cands@[k2] == cold[k2]);
                assert(lazy@[k2] == lold[k2]);
            }
        }
        let (ids, cnt, jset) = match crate::agent::joins::filtered_first_input::kscan_join(env, conjs, subs, Ghost(db), Ghost(ms), &masks,
            cands, &full, lazy, &eqs, &mc, &lens, &scans, &ests, x0, kn, workers, dispatch) {
            Some(o) => o,
            None => { return None; },
        };
        let rs = RowSet { n: cnt, ids };
        proof {
            lemma_final(db, env, pv, ms, jset@, &rs);
        }
        return Some(rs);
    }
    // One worker, a big first input with a deferred filter: its first step fused into its scan (`scan_fused_join`).
    let lz0 = if lz0.is_some() && len0 >= crate::agent::joins::filtered_first_input::KSCAN_MIN {
        let kn = match lz0 { Some(kn) => kn, None => { return None; } };
        proof {
            assert forall|k2: int| 0 <= k2 < n && k2 != x0 implies
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                assert(cands@[k2] == cold[k2]);
                assert(lazy@[k2] == lold[k2]);
            }
        }
        match crate::agent::joins::scan_fused_join::kd_first(env, conjs, Ghost(db), Ghost(ms), &masks, &mut cands, &mut full, &mut lazy,
            &eqs, &mc, &lens, &scans, &ests, x0, kn, len0, workers, dispatch) {
            Ok((bs2, sl2, jset2, tot)) => {
                let mut ids2: Vec<Vec<u32>> = Vec::with_capacity(n);
                let mut k2: usize = 0;
                while k2 < n
                    invariant k2 <= n, ids2@.len() == k2,
                    decreases n - k2,
                {
                    ids2.push(Vec::new());
                    k2 = k2 + 1;
                }
                let (ids, cnt, jset) = match crate::agent::joins::join_loop::join_loop(env, conjs, subs, Ghost(db), Ghost(ms), &masks, cands,
                    &full, lazy, &eqs, &mc, &lens, &scans, &ests, ids2, tot, jset2, bs2, sl2, 2, true, workers, dispatch) {
                    Some(o) => o,
                    None => { return None; },
                };
                let rs = RowSet { n: cnt, ids };
                proof {
                    lemma_final(db, env, pv, ms, jset@, &rs);
                }
                return Some(rs);
            },
            Err(Some(kb)) => Some(kb),
            Err(None) => { return None; },
        }
    } else {
        proof {
            assert forall|k2: int| 0 <= k2 < n && k2 != x0 implies
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                assert(cands@[k2] == cold[k2]);
                assert(lazy@[k2] == lold[k2]);
            }
        }
        lz0
    };
    let c0 = match lz0 {
        Some(kn) => match crate::agent::joins::deferred_filters::lazy_rows(env, x0, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
            Some(c) => c,
            None => { return None; },
        },
        None => materialize(c0, full[x0], len0),
    };
    let ghost c0v = c0@;
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant k <= n, ids@.len() == k,
        decreases n - k,
    {
        ids.push(Vec::new());
        k = k + 1;
    }
    let mut cnt: usize = c0.len();
    ids.set(x0, c0);
    let mut jset = unit_vec(n, x0);
    proof {
        assert(cands_ok(db, env, pv, ms, x0 as int, c0v));
        lemma_init_exact(db, env, pv, ms, x0 as int, c0v, ids@);
        assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies
            input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
            assert(k2 != x0);
        }
    }
    let (ids, cnt, jset) = match crate::agent::joins::join_loop::join_loop(env, conjs, subs, Ghost(db), Ghost(ms), &masks, cands, &full,
        lazy, &eqs, &mc, &lens, &scans, &ests, ids, cnt, jset, Vec::new(), Vec::new(), 0, false, workers, dispatch) {
        Some(o) => o,
        None => { return None; },
    };
    let rs = RowSet { n: cnt, ids };
    proof {
        lemma_final(db, env, pv, ms, jset@, &rs);
    }
    Some(rs)
}

} // verus!
