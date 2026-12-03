//! Typed filter of a materialized input by one comparison of a column with a constant (a `subquery_conjunct_plans::SubEntry::CmpConst`
//! plan, e.g. a HAVING condition against an uncorrelated scalar subquery evaluated once): one pass over the column's
//! vector of the materialized relation instead of the generic per-row conjunct evaluation; numeric cells at one
//! scale compare with an integer threshold computed once (other cells use the generic value comparison).

use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::exec::scalar::cmp_holds_exec;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::relations::conjunct_reads::lemma_env_col;
use crate::agent::filters::scan_kernels::{num_threshold, ord_half, ord_exec};
use crate::agent::relations::tuple_lists::single_tuple;
use crate::agent::planning::subquery_conjunct_plans::{Subs, SubEntry, subs_ok, sub_entry_ok, cmp_const_ok};

verus! {

/// The comparison of a value `v` with the constant `c` (`c op v` when `flip`).
pub open spec fn mf_truth(op: CmpOp, c: Val, flip: bool, v: Val) -> Result<Truth, SqlError> {
    if flip { cmp_truth(op, c, v) } else { cmp_truth(op, v, c) }
}

/// The integer threshold `(s0, q, h)` answers the comparison of numerics at scale `s0` with the constant.
pub open spec fn thr_ok<'a>(thr: Option<(u32, i128, bool)>, c: SVal<'a>, flip: bool) -> bool {
    thr matches Some((s0, q, h)) ==> (!flip && (c matches SVal::Num(cc, cs)
        && forall|x: int| #[trigger] num_cmp(x, s0 as nat, cc as int, cs as nat) == ord_half(x, q as int, h)))
}

/// Whether the comparison of `v` with the constant is `True` (`None`: a comparison error).
fn row_pass<'a, 'b>(op: CmpOp, c: SVal<'a>, flip: bool, thr: Option<(u32, i128, bool)>, v: SVal<'b>) -> (r: Option<bool>)
    requires thr_ok(thr, c, flip),
    ensures r matches Some(b) ==> (b == (mf_truth(op, c@, flip, v@) == Ok::<Truth, SqlError>(Truth::True))),
{
    match thr {
        Some((s0, q, h)) => match v {
            SVal::Num(x, s) => {
                if s == s0 {
                    let o = ord_exec(x, q, h);
                    return Some(cmp_holds_exec(op, o));
                }
            },
            _ => {},
        },
        None => {},
    }
    let t = if flip { cmp_truth_sval(op, c, v) } else { cmp_truth_sval(op, v, c) };
    match t {
        Ok(Truth::True) => Some(true),
        Ok(_) => Some(false),
        Err(_) => None,
    }
}

proof fn lemma_mat_pos<'a, 'b>(db: Database, env: &Env<'a, 'b>, m: &MRel<'a>, i: int, cc: usize, id: u32)
    requires
        env_ok(env, db),
        env.inputs@.len() == 1,
        env.inputs@[0] == Input::Mat(*m),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (0usize, cc),
        (id as int) < m.len,
    ensures
        cc < m.width,
        env_row(db, env, single_tuple(1, 0, id))[i] == m.cols@[cc as int]@[id as int]@,
{
    let st = single_tuple(1, 0, id);
    assert(input_wf(db, &env.inputs@[0]));
    assert(st[0] == id);
    assert(tuple_ok(db, env.inputs@, st));
    lemma_env_col(db, env, st, i);
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[i - env.ctx@.len()].1 < input_width(&env.inputs@[0]));
    assert(slot_row(db, &env.inputs@[0], id) == mrel_row(m, id as int));
}

/// The comparison plan of conjunct `p` on every full tuple (the `CmpConst` case of `sub_entry_ok`).
pub open spec fn cmp_plan_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, op: CmpOp, e: EExpr, c: SVal<'a>, flip: bool) -> bool {
    forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) ==> #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, e, c, flip)
}

proof fn lemma_plan_of<'a, 'b>(db: Database, env: &Env<'a, 'b>, conjs: Seq<&'a EPred>, subs: &Subs<'a>, j: int,
    op: CmpOp, e: &'a EExpr, c: SVal<'a>, flip: bool)
    requires
        subs_ok(db, env, conjs, subs),
        0 <= j < conjs.len(),
        subs.entries@[j] == (SubEntry::CmpConst { op, e, c, flip }),
    ensures
        cmp_plan_ok(db, env, view_pred(*conjs[j]), op, *e, c, flip),
{
    let p = view_pred(*conjs[j]);
    assert(sub_entry_ok(db, env, p, subs.entries@[j]));
    assert(sub_entry_ok(db, env, p, SubEntry::CmpConst { op, e, c, flip }));
    assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) implies
        #[trigger] cmp_const_ok(db, env_row(db, env, tup), p, op, *e, c, flip) by {
        let en = SubEntry::CmpConst { op, e, c, flip };
        match en {
            SubEntry::CmpConst { op: o2, e: e2, c: c2, flip: f2 } => {
                assert(o2 == op && e2 == e && c2 == c && f2 == flip);
                assert(cmp_const_ok(db, env_row(db, env, tup), p, o2, *e2, c2, f2));
            },
            _ => {},
        }
    }
}

proof fn lemma_row_truth<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, m: &MRel<'a>, i: usize, cc: usize,
    op: CmpOp, c: SVal<'a>, flip: bool, id: u32)
    requires
        env_ok(env, db),
        cmp_plan_ok(db, env, p, op, EExpr::Col(i), c, flip),
        env.inputs@.len() == 1,
        env.inputs@[0] == Input::Mat(*m),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (0usize, cc),
        (id as int) < m.len,
    ensures
        conj_true(db, env, single_tuple(1, 0, id), p)
            == (mf_truth(op, c@, flip, m.cols@[cc as int]@[id as int]@) == Ok::<Truth, SqlError>(Truth::True)),
{
    let st = single_tuple(1, 0, id);
    let row = env_row(db, env, st);
    lemma_mat_pos(db, env, m, i as int, cc, id);
    assert(st[0] == id);
    assert(input_len(db, &env.inputs@[0]) == m.len);
    assert(full_tuple(db, env.inputs@, st));
    assert(cmp_const_ok(db, row, p, op, EExpr::Col(i), c, flip));
    reveal(cmp_const_ok);
    assert(view_expr(EExpr::Col(i)) == Expr::Col(i as nat));
    assert(eval_expr(db, row, view_expr(EExpr::Col(i))) == Ok::<Val, SqlError>(m.cols@[cc as int]@[id as int]@));
}

proof fn lemma_rows_truth<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: Pred, m: &MRel<'a>, i: usize, cc: usize,
    op: CmpOp, c: SVal<'a>, flip: bool)
    requires
        env_ok(env, db),
        cmp_plan_ok(db, env, p, op, EExpr::Col(i), c, flip),
        env.inputs@.len() == 1,
        env.inputs@[0] == Input::Mat(*m),
        env.ctx@.len() <= i < env.ctx@.len() + env.posmap@.len(),
        env.posmap@[i - env.ctx@.len()] == (0usize, cc),
    ensures
        forall|id: u32| (id as int) < m.len ==> (#[trigger] conj_true(db, env, single_tuple(1, 0, id), p)
            == (mf_truth(op, c@, flip, m.cols@[cc as int]@[id as int]@) == Ok::<Truth, SqlError>(Truth::True))),
{
    assert forall|id: u32| (id as int) < m.len implies (#[trigger] conj_true(db, env, single_tuple(1, 0, id), p)
        == (mf_truth(op, c@, flip, m.cols@[cc as int]@[id as int]@) == Ok::<Truth, SqlError>(Truth::True))) by {
        lemma_row_truth(db, env, p, m, i, cc, op, c, flip, id);
    }
}

/// The rows (increasing) of the only input `k` of the block, a materialized relation of `len` rows, on which conjunct
/// `j` is `True`, when its plan compares a column with a constant (`None`: another plan or form, or a comparison
/// error; the caller then uses the generic path).
pub fn mat_cmp_rows<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, j: usize, k: usize, len: usize,
    Ghost(db): Ghost<Database>) -> (r: Option<Vec<u32>>)
    requires
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        j < conjs@.len(),
        env.inputs@.len() == 1,
        k == 0,
        len == input_len(db, &env.inputs@[k as int]),
    ensures
        r matches Some(out) ==> {
            &&& out@.len() <= len
            &&& forall|i1: int, i2: int| 0 <= i1 < i2 < out@.len() ==> out@[i1] < out@[i2]
            &&& forall|i: int| 0 <= i < out@.len() ==> (#[trigger] out@[i] as int) < len
            &&& forall|id: u32| (id as int) < len ==> (out@.contains(id) <==>
                    #[trigger] conj_true(db, env, single_tuple(1, k as int, id), view_pred(*conjs@[j as int])))
        },
{
    let ghost p = view_pred(*conjs@[j as int]);
    proof {
        assert(sub_entry_ok(db, env, p, subs.entries@[j as int]));
        assert(input_wf(db, &env.inputs@[k as int]));
    }
    let (op, e, c, flip) = match &subs.entries[j] {
        SubEntry::CmpConst { op, e, c, flip } => (*op, *e, *c, *flip),
        _ => {
            return None;
        },
    };
    let i = match e {
        EExpr::Col(i) => *i,
        _ => {
            return None;
        },
    };
    let m = match &env.inputs[k] {
        Input::Mat(m) => m,
        _ => {
            return None;
        },
    };
    let c0 = env.ctx.len();
    if i < c0 || i - c0 >= env.posmap.len() {
        return None;
    }
    let (kk, cc) = env.posmap[i - c0];
    proof {
        assert(posmap_ok(env.posmap@, env.inputs@));
        assert(env.posmap@[i - c0] == (kk, cc));
    }
    if kk != 0 || cc >= m.width {
        return None;
    }
    let mut out: Vec<u32> = Vec::new();
    if len == 0 {
        return Some(out);
    }
    proof {
        assert(mrel_wf(m));
        assert(m.cols@[cc as int]@.len() == m.len);
    }
    let col: &Vec<SVal<'a>> = &m.cols[cc];
    // the threshold of numeric cells at the scale of the first row (when the constant is numeric)
    let thr: Option<(u32, i128, bool)> = if flip {
        None
    } else {
        match (col[0], c) {
            (SVal::Num(_, s0), SVal::Num(cc2, cs)) => match num_threshold(s0, cc2, cs) {
                Some((q, h)) => Some((s0, q, h)),
                None => None,
            },
            _ => None,
        }
    };
    proof {
        lemma_plan_of(db, env, conjs@, subs, j as int, op, e, c, flip);
        lemma_rows_truth(db, env, p, m, i, cc, op, c, flip);
    }
    let mut id: usize = 0;
    while id < len
        invariant
            k == 0,
            len < NULL_ID,
            col@.len() == len,
            thr_ok(thr, c, flip),
            forall|id2: u32| (id2 as int) < len ==> (#[trigger] conj_true(db, env, single_tuple(1, 0, id2), p)
                == (mf_truth(op, c@, flip, col@[id2 as int]@) == Ok::<Truth, SqlError>(Truth::True))),
            id <= len,
            out@.len() <= id,
            forall|i1: int, i2: int| 0 <= i1 < i2 < out@.len() ==> out@[i1] < out@[i2],
            forall|x: int| 0 <= x < out@.len() ==> (#[trigger] out@[x] as int) < id,
            forall|id2: u32| (id2 as int) < id ==> (out@.contains(id2) <==>
                #[trigger] conj_true(db, env, single_tuple(1, k as int, id2), p)),
        decreases len - id,
    {
        let v = col[id];
        let pass = match row_pass(op, c, flip, thr, v) {
            Some(b) => b,
            None => {
                return None;
            },
        };
        proof {
            assert(conj_true(db, env, single_tuple(1, 0, id as u32), p) == pass);
        }
        let ghost o0 = out@;
        if pass {
            out.push(id as u32);
        }
        proof {
            assert forall|id2: u32| (id2 as int) < id + 1 implies (out@.contains(id2) <==>
                #[trigger] conj_true(db, env, single_tuple(1, k as int, id2), p)) by {
                if (id2 as int) < id {
                    if out@.contains(id2) {
                        let w = choose|w: int| 0 <= w < out@.len() && out@[w] == id2;
                        if w < o0.len() {
                            assert(o0[w] == id2);
                            assert(o0.contains(id2));
                        }
                    }
                    if o0.contains(id2) {
                        let w = choose|w: int| 0 <= w < o0.len() && o0[w] == id2;
                        assert(out@[w] == id2);
                    }
                } else {
                    assert(id2 as int == id);
                    if pass {
                        assert(out@[o0.len() as int] == id2);
                    } else {
                        if out@.contains(id2) {
                            let w = choose|w: int| 0 <= w < out@.len() && out@[w] == id2;
                            assert(o0[w] == id2);
                        }
                    }
                }
            }
        }
        id = id + 1;
    }
    Some(out)
}

} // verus!
