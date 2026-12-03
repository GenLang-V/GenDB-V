//! Row evaluation of subquery-free expressions and conditions over a tuple of a FROM block (`inputs_and_tuples::Env`): each result is
//! the SQLSpec denotation (`spec::eval::eval_expr`, `eval_pred`) of the tuple's environment row, or `None` (an SQL error,
//! a value outside the machine domain, a subquery or an unsupported text result: the caller falls back).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::fns::apply_fn;
use crate::exec::value::*;
use crate::exec::ast::*;
use crate::exec::expr::lit_exec;
use crate::exec::fns::exec_fn;
use crate::exec::domain::{val_ts_ok, row_ts_ok};
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;

verus! {

pub fn ev_lit<'a>(l: &'a ELiteral) -> (r: Option<SVal<'a>>)
    ensures r matches Some(v) ==> lit_val(view_lit(*l)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match l {
        ELiteral::Text(b) => {
            let s = b.as_slice();
            Some(SVal::Text(s))
        },
        _ => match lit_exec(l) {
            Ok(v) => match scalar_from_eval(&v) {
                Some(s) => Some(s),
                None => None,
            },
            Err(_) => None,
        },
    }
}

pub fn ev_expr<'a, 'b>(e: &'a EExpr, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(v) ==> eval_expr(db, env_row(db, env, tup@), view_expr(*e)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
    decreases e, 1nat,
{
    match e {
        EExpr::Col(i) => read_col(env, tup, *i, Ghost(db)),
        EExpr::Lit(l) => ev_lit(l),
        EExpr::Neg { kind, arg } => {
            let v = ev_expr(arg, env, tup, Ghost(db))?;
            neg_sval(*kind, v)
        },
        EExpr::Arith { op, kind, a, b } => {
            let va = ev_expr(a, env, tup, Ghost(db))?;
            let vb = ev_expr(b, env, tup, Ghost(db))?;
            arith_sval(*op, *kind, va, vb)
        },
        EExpr::Cast { cast, arg } => {
            let v = ev_expr(arg, env, tup, Ghost(db))?;
            cast_sval(*cast, v)
        },
        EExpr::AddInterval { arg, months, days, micros } => {
            let v = ev_expr(arg, env, tup, Ghost(db))?;
            add_interval_sval(v, *months, *days, *micros)
        },
        EExpr::Call { f, args } => {
            let vs = ev_exprs(args, env, tup, Ghost(db))?;
            ev_call(*f, &vs)
        },
        EExpr::If { cond, then_e, else_e } => {
            let t = ev_pred(cond, env, tup, Ghost(db))?;
            match t {
                Truth::True => ev_expr(then_e, env, tup, Ghost(db)),
                _ => ev_expr(else_e, env, tup, Ghost(db)),
            }
        },
        EExpr::Subquery(_) => None,
    }
}

/// `spec::fns::apply_fn` on evaluated arguments (EXTRACT directly; other functions through the interpreter's
/// `exec_fn` on copies of the arguments, refusing text results).
pub fn ev_call<'a>(f: ScalarFn, vs: &Vec<SVal<'a>>) -> (r: Option<SVal<'a>>)
    requires svals_ok(vs@),
    ensures r matches Some(v) ==> apply_fn(f, svals_view(vs@)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match f {
        ScalarFn::ExtractYear | ScalarFn::ExtractMonth | ScalarFn::ExtractDay => {
            if vs.len() != 1 {
                return None;
            }
            proof {
                assert(svals_view(vs@) =~= seq![vs@[0]@]);
            }
            let v = extract_sval(f, vs[0]);
            v
        },
        ScalarFn::Like | ScalarFn::Substring2 | ScalarFn::Substring3 => crate::agent::expressions::text::like_and_substring::text_call(f, vs),
        _ => {
            let mut args: Vec<EVal> = Vec::new();
            let n = vs.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    n == vs@.len(),
                    i <= n,
                    args@.len() == i,
                    svals_ok(vs@),
                    forall|j: int| 0 <= j < i ==> (#[trigger] args@[j])@ == vs@[j]@,
                decreases n - i,
            {
                args.push(to_eval(vs[i]));
                i = i + 1;
            }
            proof {
                assert(view_row(args@) =~= svals_view(vs@));
                assert forall|j: int| 0 <= j < view_row(args@).len() implies val_ts_ok(#[trigger] view_row(args@)[j]) by {
                    assert(sval_ok(vs@[j]));
                }
            }
            match exec_fn(f, &args) {
                Ok(Ok(v)) => match scalar_from_eval(&v) {
                    Some(s) => if is_ts(s) { None } else { Some(s) },
                    None => None,
                },
                _ => None,
            }
        },
    }
}

pub fn ev_exprs<'a, 'b>(es: &'a Vec<EExpr>, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<Vec<SVal<'a>>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(vs) ==> eval_exprs(db, env_row(db, env, tup@), view_exprs(es@)) == Ok::<Row, SqlError>(svals_view(vs@))
            && svals_ok(vs@) && vs@.len() == es@.len(),
    decreases es, 2nat,
{
    let ghost row = env_row(db, env, tup@);
    let ghost ges = view_exprs(es@);
    let mut out: Vec<SVal<'a>> = Vec::new();
    let n = es.len();
    let mut i: usize = 0;
    proof {
        assert(ges.take(0) =~= Seq::<Expr>::empty());
        assert(svals_view(out@) =~= Seq::<Val>::empty());
        lemma_eval_exprs_empty(db, row);
        crate::exec::ast::lemma_view_exprs_index(es@);
    }
    while i < n
        invariant
            n == es@.len(),
            i <= n,
            ges == view_exprs(es@),
            ges.len() == n,
            row == env_row(db, env, tup@),
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            eval_exprs(db, row, ges.take(i as int)) == Ok::<Row, SqlError>(svals_view(out@)),
            svals_ok(out@),
            out@.len() == i,
        decreases n - i,
    {
        let v = ev_expr(&es[i], env, tup, Ghost(db))?;
        proof {
            assert(ges[i as int] == view_expr(es@[i as int]));
            let pre = ges.take(i as int + 1);
            assert(pre.drop_last() =~= ges.take(i as int));
            assert(pre.last() == ges[i as int]);
            lemma_eval_exprs_step(db, row, pre);
        }
        let ghost before = out@;
        out.push(v);
        proof {
            assert(svals_view(out@) =~= svals_view(before).push(v@));
            assert forall|j: int| 0 <= j < out@.len() implies sval_ok(#[trigger] out@[j]) by {
                if j < before.len() { assert(out@[j] == before[j]); }
            }
        }
        i = i + 1;
    }
    proof {
        assert(ges.take(n as int) =~= ges);
    }
    Some(out)
}

/// `eval_pred` of the tuple's environment row (both sides of AND / OR are evaluated, as in the denotation).
pub fn ev_pred<'a, 'b>(p: &'a EPred, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<Truth>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(t) ==> eval_pred(db, env_row(db, env, tup@), view_pred(*p)) == Ok::<Truth, SqlError>(t),
    decreases p, 1nat,
{
    match p {
        EPred::Cmp { op, a, b } => {
            let va = ev_expr(a, env, tup, Ghost(db))?;
            let vb = ev_expr(b, env, tup, Ghost(db))?;
            match cmp_truth_sval(*op, va, vb) {
                Ok(t) => Some(t),
                Err(_) => None,
            }
        },
        EPred::And(a, b) => {
            let ta = ev_pred(a, env, tup, Ghost(db))?;
            let tb = ev_pred(b, env, tup, Ghost(db))?;
            Some(crate::exec::scalar::truth_and_exec(ta, tb))
        },
        EPred::Or(a, b) => {
            let ta = ev_pred(a, env, tup, Ghost(db))?;
            let tb = ev_pred(b, env, tup, Ghost(db))?;
            Some(crate::exec::scalar::truth_or_exec(ta, tb))
        },
        EPred::Not(a) => {
            let ta = ev_pred(a, env, tup, Ghost(db))?;
            Some(crate::exec::scalar::truth_not_exec(ta))
        },
        EPred::IsNull(e) => {
            let v = ev_expr(e, env, tup, Ghost(db))?;
            match v {
                SVal::Null => Some(Truth::True),
                _ => Some(Truth::False),
            }
        },
        EPred::OfBool(e) => {
            let v = ev_expr(e, env, tup, Ghost(db))?;
            match v {
                SVal::Null => Some(Truth::Unknown),
                SVal::Bool(b) => if b { Some(Truth::True) } else { Some(Truth::False) },
                _ => None,
            }
        },
        EPred::Exists(_) | EPred::AnyCmp { .. } => None,
    }
}

} // verus!
