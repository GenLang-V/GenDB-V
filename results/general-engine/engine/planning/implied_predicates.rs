//! Condition rewrites of the planner: structural equality of AST nodes, and the conjuncts a disjunction implies (an
//! atom that occurs in every branch of an OR of ANDs is true wherever the OR is true; and the OR, over the branches, of
//! each branch's atoms that read one input only), which a FROM block adds as extra conjuncts so that join keys and
//! single-input filters inside OR branches still drive the join; and the column equalities two equality conjuncts
//! sharing a column imply (`a = b` and `b = c` give `a = c`), so that a filter reaching `c` through `b` also reaches
//! `a`'s input directly.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::int::IntKind;
use crate::exec::ast::*;
use crate::bridge::order::lemma_compare_antisym;
use crate::bridge::typing::val_family;
use crate::engine_link::keys::{lemma_compare_family, lemma_eq_through};
use crate::spec::types::*;
use crate::spec::int::*;
use crate::engine_link::colmap::id_map;
use crate::engine_link::remap::*;

verus! {

pub fn cmp_op_same(a: CmpOp, b: CmpOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (CmpOp::Eq, CmpOp::Eq) | (CmpOp::Ne, CmpOp::Ne) | (CmpOp::Lt, CmpOp::Lt) | (CmpOp::Le, CmpOp::Le)
        | (CmpOp::Gt, CmpOp::Gt) | (CmpOp::Ge, CmpOp::Ge) => true,
        _ => false,
    }
}

pub fn arith_op_same(a: ArithOp, b: ArithOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (ArithOp::Add, ArithOp::Add) | (ArithOp::Sub, ArithOp::Sub) | (ArithOp::Mul, ArithOp::Mul) => true,
        _ => false,
    }
}

pub fn num_kind_same(a: NumKind, b: NumKind) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (NumKind::Int4, NumKind::Int4) | (NumKind::Int8, NumKind::Int8) | (NumKind::Numeric, NumKind::Numeric) => true,
        _ => false,
    }
}

pub fn int_kind_same(a: IntKind, b: IntKind) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (IntKind::Int4, IntKind::Int4) | (IntKind::Int8, IntKind::Int8) => true,
        _ => false,
    }
}

pub fn cast_op_same(a: CastOp, b: CastOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (CastOp::Int4ToInt8, CastOp::Int4ToInt8) | (CastOp::IntToNumeric, CastOp::IntToNumeric)
        | (CastOp::DateToTimestamp, CastOp::DateToTimestamp) => true,
        _ => false,
    }
}

pub fn scalar_fn_same(a: ScalarFn, b: ScalarFn) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (ScalarFn::DivInt4, ScalarFn::DivInt4) | (ScalarFn::DivInt8, ScalarFn::DivInt8)
        | (ScalarFn::DivNumeric, ScalarFn::DivNumeric) | (ScalarFn::Like, ScalarFn::Like)
        | (ScalarFn::Substring2, ScalarFn::Substring2) | (ScalarFn::Substring3, ScalarFn::Substring3)
        | (ScalarFn::ExtractYear, ScalarFn::ExtractYear) | (ScalarFn::ExtractMonth, ScalarFn::ExtractMonth)
        | (ScalarFn::ExtractDay, ScalarFn::ExtractDay) | (ScalarFn::PadBpchar, ScalarFn::PadBpchar) => true,
        _ => false,
    }
}

fn bytes_same(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures r ==> a@ == b@,
{
    crate::agent::values::sql_values::bytes_eq(a.as_slice(), b.as_slice())
}

/// Literals with the same view (typed NULLs are never reported equal).
pub fn lit_same(a: &ELiteral, b: &ELiteral) -> (r: bool)
    ensures r ==> view_lit(*a) == view_lit(*b),
{
    match (a, b) {
        (ELiteral::Bool(x), ELiteral::Bool(y)) => *x == *y,
        (ELiteral::Int { v: x, kind: k1 }, ELiteral::Int { v: y, kind: k2 }) => *x == *y && int_kind_same(*k1, *k2),
        (ELiteral::Num { coeff: c1, scale: s1 }, ELiteral::Num { coeff: c2, scale: s2 }) => *c1 == *c2 && *s1 == *s2,
        (ELiteral::Date { y: y1, m: m1, d: d1 }, ELiteral::Date { y: y2, m: m2, d: d2 }) => *y1 == *y2 && *m1 == *m2 && *d1 == *d2,
        (ELiteral::Text(x), ELiteral::Text(y)) => bytes_same(x, y),
        _ => false,
    }
}

/// Expressions with the same view (subqueries are never reported equal).
pub fn expr_same(a: &EExpr, b: &EExpr) -> (r: bool)
    ensures r ==> view_expr(*a) == view_expr(*b),
    decreases a, 0nat,
{
    match (a, b) {
        (EExpr::Col(i), EExpr::Col(j)) => *i == *j,
        (EExpr::Lit(x), EExpr::Lit(y)) => lit_same(x, y),
        (EExpr::Neg { kind: k1, arg: a1 }, EExpr::Neg { kind: k2, arg: a2 }) => num_kind_same(*k1, *k2) && expr_same(a1, a2),
        (EExpr::Arith { op: o1, kind: k1, a: x1, b: y1 }, EExpr::Arith { op: o2, kind: k2, a: x2, b: y2 }) =>
            arith_op_same(*o1, *o2) && num_kind_same(*k1, *k2) && expr_same(x1, x2) && expr_same(y1, y2),
        (EExpr::Cast { cast: c1, arg: a1 }, EExpr::Cast { cast: c2, arg: a2 }) => cast_op_same(*c1, *c2) && expr_same(a1, a2),
        (EExpr::AddInterval { arg: a1, months: m1, days: d1, micros: u1 },
         EExpr::AddInterval { arg: a2, months: m2, days: d2, micros: u2 }) =>
            *m1 == *m2 && *d1 == *d2 && *u1 == *u2 && expr_same(a1, a2),
        (EExpr::Call { f: f1, args: x1 }, EExpr::Call { f: f2, args: x2 }) => scalar_fn_same(*f1, *f2) && exprs_same(x1, x2),
        (EExpr::If { cond: c1, then_e: t1, else_e: e1 }, EExpr::If { cond: c2, then_e: t2, else_e: e2 }) =>
            pred_same(c1, c2) && expr_same(t1, t2) && expr_same(e1, e2),
        _ => false,
    }
}

pub fn exprs_same(a: &Vec<EExpr>, b: &Vec<EExpr>) -> (r: bool)
    ensures r ==> view_exprs(a@) == view_exprs(b@),
    decreases a, 1nat,
{
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == a@.len(),
            n == b@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> view_expr(#[trigger] a@[j]) == view_expr(b@[j]),
        decreases n - i,
    {
        if !expr_same(&a[i], &b[i]) {
            return false;
        }
        i = i + 1;
    }
    proof {
        lemma_view_exprs_index(a@);
        lemma_view_exprs_index(b@);
        assert(view_exprs(a@) =~= view_exprs(b@));
    }
    true
}

/// Conditions with the same view (subqueries are never reported equal).
pub fn pred_same(a: &EPred, b: &EPred) -> (r: bool)
    ensures r ==> view_pred(*a) == view_pred(*b),
    decreases a, 0nat,
{
    match (a, b) {
        (EPred::Cmp { op: o1, a: x1, b: y1 }, EPred::Cmp { op: o2, a: x2, b: y2 }) =>
            cmp_op_same(*o1, *o2) && expr_same(x1, x2) && expr_same(y1, y2),
        (EPred::And(x1, y1), EPred::And(x2, y2)) => pred_same(x1, x2) && pred_same(y1, y2),
        (EPred::Or(x1, y1), EPred::Or(x2, y2)) => pred_same(x1, x2) && pred_same(y1, y2),
        (EPred::Not(x1), EPred::Not(x2)) => pred_same(x1, x2),
        (EPred::IsNull(x1), EPred::IsNull(x2)) => expr_same(x1, x2),
        (EPred::OfBool(x1), EPred::OfBool(x2)) => expr_same(x1, x2),
        _ => false,
    }
}

// ------------------------------------------------------------------------------------------- implied atoms

/// `a` holds wherever `p` is true.
pub open spec fn implies_atom(p: Pred, a: Pred) -> bool
    decreases p,
{
    p == a || match p {
        Pred::Or(x, y) => implies_atom(*x, a) && implies_atom(*y, a),
        Pred::And(x, y) => implies_atom(*x, a) || implies_atom(*y, a),
        _ => false,
    }
}

pub fn implied(p: &EPred, a: &EPred) -> (r: bool)
    ensures r ==> implies_atom(view_pred(*p), view_pred(*a)),
    decreases p,
{
    if pred_same(p, a) {
        return true;
    }
    match p {
        EPred::Or(x, y) => implied(x, a) && implied(y, a),
        EPred::And(x, y) => implied(x, a) || implied(y, a),
        _ => false,
    }
}

/// The atoms (non-AND conditions) of the leftmost branch of an OR tree, appended to `out`.
fn left_branch_atoms<'a>(p: &'a EPred, out: &mut Vec<&'a EPred>)
    decreases p,
{
    match p {
        EPred::Or(x, _) => left_branch_atoms(x, out),
        EPred::And(x, y) => {
            and_atoms(x, out);
            and_atoms(y, out);
        },
        _ => out.push(p),
    }
}

fn and_atoms<'a>(p: &'a EPred, out: &mut Vec<&'a EPred>)
    decreases p,
{
    match p {
        EPred::And(x, y) => {
            and_atoms(x, out);
            and_atoms(y, out);
        },
        _ => out.push(p),
    }
}

pub fn or_common_atoms<'a>(p: &'a EPred) -> (r: Vec<&'a EPred>)
    ensures forall|i: int| 0 <= i < r@.len() ==> implies_atom(view_pred(*p), view_pred(*#[trigger] r@[i])),
{
    let mut out: Vec<&'a EPred> = Vec::new();
    match p {
        EPred::Or(_, _) => {},
        _ => { return out; },
    }
    let mut cands: Vec<&'a EPred> = Vec::new();
    left_branch_atoms(p, &mut cands);
    let n = cands.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == cands@.len(),
            i <= n,
            forall|j: int| 0 <= j < out@.len() ==> implies_atom(view_pred(*p), view_pred(*#[trigger] out@[j])),
        decreases n - i,
    {
        let c = cands[i];
        if implied(p, c) {
            out.push(c);
        }
        i = i + 1;
    }
    out
}

// ------------------------------------------------------------------------------------------- implied conditions

/// `q` holds wherever `p` is true and `q` evaluates.
pub open spec fn implies_pred(p: Pred, q: Pred) -> bool
    decreases p, q,
{
    ||| p == q
    ||| match q {
        Pred::And(q1, q2) => implies_pred(p, *q1) && implies_pred(p, *q2),
        _ => false,
    }
    ||| match p {
        Pred::And(p1, p2) => implies_pred(*p1, q) || implies_pred(*p2, q),
        Pred::Or(p1, p2) => (implies_pred(*p1, q) && implies_pred(*p2, q)) || match q {
            Pred::Or(q1, q2) => implies_pred(*p1, *q1) && implies_pred(*p2, *q2),
            _ => false,
        },
        _ => false,
    }
}

pub proof fn lemma_implies_pred(db: Database, env: Row, p: Pred, q: Pred)
    requires
        implies_pred(p, q),
        eval_pred(db, env, p) == Ok::<Truth, SqlError>(Truth::True),
        eval_pred(db, env, q) is Ok,
    ensures
        eval_pred(db, env, q) == Ok::<Truth, SqlError>(Truth::True),
    decreases p, q,
{
    if p == q {
        return;
    }
    match q {
        Pred::And(q1, q2) => {
            if implies_pred(p, *q1) && implies_pred(p, *q2) {
                lemma_implies_pred(db, env, p, *q1);
                lemma_implies_pred(db, env, p, *q2);
                return;
            }
        },
        _ => {},
    }
    match p {
        Pred::And(p1, p2) => {
            if implies_pred(*p1, q) {
                lemma_implies_pred(db, env, *p1, q);
            } else {
                lemma_implies_pred(db, env, *p2, q);
            }
        },
        Pred::Or(p1, p2) => {
            let t1 = eval_pred(db, env, *p1) == Ok::<Truth, SqlError>(Truth::True);
            if implies_pred(*p1, q) && implies_pred(*p2, q) {
                if t1 {
                    lemma_implies_pred(db, env, *p1, q);
                } else {
                    lemma_implies_pred(db, env, *p2, q);
                }
            } else {
                match q {
                    Pred::Or(q1, q2) => {
                        if t1 {
                            lemma_implies_pred(db, env, *p1, *q1);
                        } else {
                            lemma_implies_pred(db, env, *p2, *q2);
                        }
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_atom_implies_pred(p: Pred, a: Pred)
    requires implies_atom(p, a),
    ensures implies_pred(p, a),
    decreases p,
{
    if p != a {
        match p {
            Pred::Or(x, y) => {
                lemma_atom_implies_pred(*x, a);
                lemma_atom_implies_pred(*y, a);
            },
            Pred::And(x, y) => {
                if implies_atom(*x, a) {
                    lemma_atom_implies_pred(*x, a);
                } else {
                    lemma_atom_implies_pred(*y, a);
                }
            },
            _ => {},
        }
    }
}

// ------------------------------------------------------------------------------------------- copies of nodes

fn clone_bytes(b: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == b@,
{
    let n = b.len();
    let mut r: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            i <= n,
            r@ == b@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(b[i]);
        proof { assert(r@ =~= b@.subrange(0, i as int + 1)); }
        i = i + 1;
    }
    proof { assert(b@.subrange(0, n as int) =~= b@); }
    r
}

pub fn clone_lit(l: &ELiteral) -> (r: ELiteral)
    ensures view_lit(r) == view_lit(*l),
{
    match l {
        ELiteral::Null { ty } => ELiteral::Null { ty: *ty },
        ELiteral::Bool(b) => ELiteral::Bool(*b),
        ELiteral::Int { v, kind } => ELiteral::Int { v: *v, kind: *kind },
        ELiteral::Num { coeff, scale } => ELiteral::Num { coeff: *coeff, scale: *scale },
        ELiteral::Date { y, m, d } => ELiteral::Date { y: *y, m: *m, d: *d },
        ELiteral::Text(b) => ELiteral::Text(clone_bytes(b)),
    }
}

pub fn clone_expr(e: &EExpr) -> (r: Option<EExpr>)
    ensures r matches Some(c) ==> view_expr(c) == view_expr(*e),
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => Some(EExpr::Col(*i)),
        EExpr::Lit(l) => Some(EExpr::Lit(clone_lit(l))),
        EExpr::Neg { kind, arg } => {
            let a = clone_expr(arg)?;
            Some(EExpr::Neg { kind: *kind, arg: Box::new(a) })
        },
        EExpr::Arith { op, kind, a, b } => {
            let x = clone_expr(a)?;
            let y = clone_expr(b)?;
            Some(EExpr::Arith { op: *op, kind: *kind, a: Box::new(x), b: Box::new(y) })
        },
        EExpr::Cast { cast, arg } => {
            let a = clone_expr(arg)?;
            Some(EExpr::Cast { cast: *cast, arg: Box::new(a) })
        },
        EExpr::AddInterval { arg, months, days, micros } => {
            let a = clone_expr(arg)?;
            Some(EExpr::AddInterval { arg: Box::new(a), months: *months, days: *days, micros: *micros })
        },
        EExpr::Call { f, args } => {
            let xs = clone_exprs(args)?;
            Some(EExpr::Call { f: *f, args: xs })
        },
        EExpr::If { cond, then_e, else_e } => {
            let c = clone_pred(cond)?;
            let t = clone_expr(then_e)?;
            let x = clone_expr(else_e)?;
            Some(EExpr::If { cond: Box::new(c), then_e: Box::new(t), else_e: Box::new(x) })
        },
        EExpr::Subquery(_) => None,
    }
}

pub fn clone_exprs(a: &Vec<EExpr>) -> (r: Option<Vec<EExpr>>)
    ensures r matches Some(c) ==> view_exprs(c@) == view_exprs(a@),
    decreases a, 1nat,
{
    let n = a.len();
    let mut out: Vec<EExpr> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == a@.len(),
            i <= n,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> view_expr(#[trigger] out@[j]) == view_expr(a@[j]),
        decreases n - i,
    {
        let c = clone_expr(&a[i])?;
        out.push(c);
        i = i + 1;
    }
    proof {
        lemma_view_exprs_index(a@);
        lemma_view_exprs_index(out@);
        assert(view_exprs(out@) =~= view_exprs(a@));
    }
    Some(out)
}

pub fn clone_pred(p: &EPred) -> (r: Option<EPred>)
    ensures r matches Some(c) ==> view_pred(c) == view_pred(*p),
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { op, a, b } => {
            let x = clone_expr(a)?;
            let y = clone_expr(b)?;
            Some(EPred::Cmp { op: *op, a: x, b: y })
        },
        EPred::And(x, y) => {
            let a = clone_pred(x)?;
            let b = clone_pred(y)?;
            Some(EPred::And(Box::new(a), Box::new(b)))
        },
        EPred::Or(x, y) => {
            let a = clone_pred(x)?;
            let b = clone_pred(y)?;
            Some(EPred::Or(Box::new(a), Box::new(b)))
        },
        EPred::Not(x) => {
            let a = clone_pred(x)?;
            Some(EPred::Not(Box::new(a)))
        },
        EPred::IsNull(e) => {
            let a = clone_expr(e)?;
            Some(EPred::IsNull(a))
        },
        EPred::OfBool(e) => {
            let a = clone_expr(e)?;
            Some(EPred::OfBool(a))
        },
        EPred::Exists(_) => None,
        EPred::AnyCmp { .. } => None,
    }
}

// ------------------------------------------------------------------------------------------- inputs read

/// No input read yet.
const NO_INPUT: usize = usize::MAX;

/// Records the input column `i` of an environment row (context of width `nctx`, then the block's columns, mapped by
/// `posmap` to their inputs) into `acc`: false when it reads a second input or is out of range.
fn note_col(i: usize, nctx: usize, posmap: &Vec<(usize, usize)>, acc: &mut usize) -> bool {
    if i < nctx {
        return true;
    }
    let p = i - nctx;
    if p >= posmap.len() {
        return false;
    }
    let k = posmap[p].0;
    if *acc == NO_INPUT {
        *acc = k;
        true
    } else {
        *acc == k
    }
}

/// The inputs an expression reads, accumulated in `acc`: false on a subquery or a second input.
fn expr_input(e: &EExpr, nctx: usize, posmap: &Vec<(usize, usize)>, acc: &mut usize) -> bool
    decreases e, 0nat,
{
    match e {
        EExpr::Col(i) => note_col(*i, nctx, posmap, acc),
        EExpr::Lit(_) => true,
        EExpr::Neg { arg, .. } => expr_input(arg, nctx, posmap, acc),
        EExpr::Arith { a, b, .. } => expr_input(a, nctx, posmap, acc) && expr_input(b, nctx, posmap, acc),
        EExpr::Cast { arg, .. } => expr_input(arg, nctx, posmap, acc),
        EExpr::AddInterval { arg, .. } => expr_input(arg, nctx, posmap, acc),
        EExpr::Call { args, .. } => exprs_input(args, nctx, posmap, acc),
        EExpr::If { cond, then_e, else_e } =>
            pred_input(cond, nctx, posmap, acc) && expr_input(then_e, nctx, posmap, acc)
                && expr_input(else_e, nctx, posmap, acc),
        EExpr::Subquery(_) => false,
    }
}

fn exprs_input(a: &Vec<EExpr>, nctx: usize, posmap: &Vec<(usize, usize)>, acc: &mut usize) -> bool
    decreases a, 1nat,
{
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant n == a@.len(), i <= n,
        decreases n - i,
    {
        if !expr_input(&a[i], nctx, posmap, acc) {
            return false;
        }
        i = i + 1;
    }
    true
}

fn pred_input(p: &EPred, nctx: usize, posmap: &Vec<(usize, usize)>, acc: &mut usize) -> bool
    decreases p, 0nat,
{
    match p {
        EPred::Cmp { a, b, .. } => expr_input(a, nctx, posmap, acc) && expr_input(b, nctx, posmap, acc),
        EPred::And(x, y) => pred_input(x, nctx, posmap, acc) && pred_input(y, nctx, posmap, acc),
        EPred::Or(x, y) => pred_input(x, nctx, posmap, acc) && pred_input(y, nctx, posmap, acc),
        EPred::Not(x) => pred_input(x, nctx, posmap, acc),
        EPred::IsNull(e) => expr_input(e, nctx, posmap, acc),
        EPred::OfBool(e) => expr_input(e, nctx, posmap, acc),
        EPred::Exists(_) => false,
        EPred::AnyCmp { .. } => false,
    }
}

/// The one input a subquery-free condition reads columns of (besides the context), if there is exactly one.
pub fn single_input(p: &EPred, nctx: usize, posmap: &Vec<(usize, usize)>) -> (r: Option<usize>) {
    let mut acc: usize = NO_INPUT;
    if pred_input(p, nctx, posmap, &mut acc) && acc != NO_INPUT {
        Some(acc)
    } else {
        None
    }
}

// ------------------------------------------------------------------------------------------- per-input filters

/// Most OR branches a disjunction may have for per-input filters to be derived from it.
pub const MAX_OR_BRANCHES: usize = 16;

fn or_branches(p: &EPred, cap: usize) -> (r: usize)
    requires cap <= 1024,
    ensures r <= cap + 1,
    decreases p,
{
    match p {
        EPred::Or(x, y) => {
            let a = or_branches(x, cap);
            if a > cap {
                return a;
            }
            let b = or_branches(y, cap);
            if a + b > cap { cap + 1 } else { a + b }
        },
        _ => 1,
    }
}

/// The AND of the atoms of the AND tree `p` that read input `k` only and are not implied by the whole disjunction
/// `whole` (those are extracted on their own); `None` when there is no such atom.
fn branch_atoms_on(whole: &EPred, p: &EPred, k: usize, nctx: usize, posmap: &Vec<(usize, usize)>) -> (r: Option<EPred>)
    ensures r matches Some(q) ==> implies_pred(view_pred(*p), view_pred(q)),
    decreases p,
{
    match p {
        EPred::And(x, y) => {
            let a = branch_atoms_on(whole, x, k, nctx, posmap);
            let b = branch_atoms_on(whole, y, k, nctx, posmap);
            match (a, b) {
                (Some(a), Some(b)) => {
                    proof {
                        assert(implies_pred(view_pred(*p), view_pred(a)));
                        assert(implies_pred(view_pred(*p), view_pred(b)));
                    }
                    Some(EPred::And(Box::new(a), Box::new(b)))
                },
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            }
        },
        _ => {
            match single_input(p, nctx, posmap) {
                Some(i) => {
                    if i == k && !implied(whole, p) {
                        clone_pred(p)
                    } else {
                        None
                    }
                },
                None => None,
            }
        },
    }
}

/// The OR tree `p` with every branch replaced by its atoms on input `k` (`None` when some branch has none).
fn or_on_input(whole: &EPred, p: &EPred, k: usize, nctx: usize, posmap: &Vec<(usize, usize)>) -> (r: Option<EPred>)
    ensures r matches Some(q) ==> implies_pred(view_pred(*p), view_pred(q)),
    decreases p,
{
    match p {
        EPred::Or(x, y) => {
            let a = or_on_input(whole, x, k, nctx, posmap)?;
            let b = or_on_input(whole, y, k, nctx, posmap)?;
            Some(EPred::Or(Box::new(a), Box::new(b)))
        },
        _ => branch_atoms_on(whole, p, k, nctx, posmap),
    }
}

/// Conditions on one input each that the disjunction `p` implies (at most `max`): for each input `k` of `ninputs`
/// such that every branch of `p` has atoms reading only input `k` (and the context of width `nctx`; `posmap` maps
/// the block's columns to inputs), the OR over the branches of the AND of those atoms. None when `p` is not an OR,
/// has more than `MAX_OR_BRANCHES` branches, or reads one input only.
pub fn or_input_filters(p: &EPred, nctx: usize, posmap: &Vec<(usize, usize)>, ninputs: usize, max: usize) -> (r: Vec<EPred>)
    ensures
        r@.len() <= max,
        forall|i: int| 0 <= i < r@.len() ==> implies_pred(view_pred(*p), view_pred(#[trigger] r@[i])),
{
    let mut out: Vec<EPred> = Vec::new();
    match p {
        EPred::Or(_, _) => {},
        _ => { return out; },
    }
    if or_branches(p, MAX_OR_BRANCHES) > MAX_OR_BRANCHES {
        return out;
    }
    match single_input(p, nctx, posmap) {
        Some(_) => { return out; },
        None => {},
    }
    let mut k: usize = 0;
    while k < ninputs && out.len() < max
        invariant
            out@.len() <= max,
            forall|i: int| 0 <= i < out@.len() ==> implies_pred(view_pred(*p), view_pred(#[trigger] out@[i])),
        decreases ninputs - k,
    {
        match or_on_input(p, p, k, nctx, posmap) {
            Some(q) => { out.push(q); },
            None => {},
        }
        k = k + 1;
    }
    out
}

// ------------------------------------------------------------------------------------------- equality chains

/// `q` is the equality of the other sides of the equalities `p1` and `p2`, which share a side (in any orientation):
/// `a = b` and `b = c` give `a = c`.
pub open spec fn eq_chain(p1: Pred, p2: Pred, q: Pred) -> bool {
    match (p1, p2, q) {
        (Pred::Cmp { op: o1, a: a1, b: b1 }, Pred::Cmp { op: o2, a: a2, b: b2 }, Pred::Cmp { op: o3, a: a3, b: b3 }) =>
            o1 == CmpOp::Eq && o2 == CmpOp::Eq && o3 == CmpOp::Eq && (
                (b1 == a2 && a3 == a1 && b3 == b2) || (b1 == b2 && a3 == a1 && b3 == a2)
                || (a1 == a2 && a3 == b1 && b3 == b2) || (a1 == b2 && a3 == b1 && b3 == a2)),
        _ => false,
    }
}

pub open spec fn chain_implied<'a>(conjs: Seq<&'a EPred>, q: Pred) -> bool {
    exists|y: int, z: int| 0 <= y < conjs.len() && 0 <= z < conjs.len()
        && #[trigger] eq_chain(view_pred(*conjs[y]), view_pred(*conjs[z]), q)
}

proof fn lemma_eq_true(db: Database, env: Row, a: Expr, b: Expr)
    requires eval_pred(db, env, Pred::Cmp { op: CmpOp::Eq, a, b }) == Ok::<Truth, SqlError>(Truth::True),
    ensures
        eval_expr(db, env, a) is Ok,
        eval_expr(db, env, b) is Ok,
        compare(eval_expr(db, env, a)->Ok_0, eval_expr(db, env, b)->Ok_0) == Some(0int),
{
}

/// SQL equality is transitive.
pub proof fn lemma_eq_chain(db: Database, env: Row, p1: Pred, p2: Pred, q: Pred)
    requires
        eq_chain(p1, p2, q),
        eval_pred(db, env, p1) == Ok::<Truth, SqlError>(Truth::True),
        eval_pred(db, env, p2) == Ok::<Truth, SqlError>(Truth::True),
    ensures
        eval_pred(db, env, q) == Ok::<Truth, SqlError>(Truth::True),
{
    if let (Pred::Cmp { op: o1, a: a1, b: b1 }, Pred::Cmp { op: o2, a: a2, b: b2 }, Pred::Cmp { op: o3, a: a3, b: b3 }) = (p1, p2, q) {
        lemma_eq_true(db, env, a1, b1);
        lemma_eq_true(db, env, a2, b2);
        let u1 = eval_expr(db, env, a1)->Ok_0;
        let v1 = eval_expr(db, env, b1)->Ok_0;
        let u2 = eval_expr(db, env, a2)->Ok_0;
        let v2 = eval_expr(db, env, b2)->Ok_0;
        lemma_compare_family(u1, v1);
        lemma_compare_family(u2, v2);
        lemma_compare_antisym(u1, v1);
        lemma_compare_antisym(u2, v2);
        // The shared side's value `k` equals both other sides: `k = x` and `k = y` give `x = y`.
        if b1 == a2 && a3 == a1 && b3 == b2 {
            lemma_eq_through(v1, u1, v2);
        } else if b1 == b2 && a3 == a1 && b3 == a2 {
            lemma_eq_through(v1, u1, u2);
        } else if a1 == a2 && a3 == b1 && b3 == b2 {
            lemma_eq_through(u1, v1, v2);
        } else {
            lemma_eq_through(u1, v1, u2);
        }
        let x = eval_expr(db, env, a3)->Ok_0;
        let y = eval_expr(db, env, b3)->Ok_0;
        lemma_compare_family(x, y);
    }
}

/// The input of block column `i` (an environment column past the context of width `nctx`), if it is one.
fn col_input(i: usize, nctx: usize, posmap: &Vec<(usize, usize)>) -> (r: Option<usize>) {
    if i < nctx || i - nctx >= posmap.len() {
        None
    } else {
        Some(posmap[i - nctx].0)
    }
}

/// The two block columns of an equality conjunct `Col(i) = Col(j)` between columns of different inputs.
fn col_eq(p: &EPred, nctx: usize, posmap: &Vec<(usize, usize)>) -> (r: Option<(usize, usize)>)
    ensures r matches Some(c) ==> view_pred(*p) == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(c.0 as nat), b: Expr::Col(c.1 as nat) }),
{
    if let EPred::Cmp { op, a, b } = p {
        if let (CmpOp::Eq, EExpr::Col(i), EExpr::Col(j)) = (op, a, b) {
            proof { assert(view_expr(*a) == Expr::Col(*i as nat) && view_expr(*b) == Expr::Col(*j as nat)); }
            match (col_input(*i, nctx, posmap), col_input(*j, nctx, posmap)) {
                (Some(ki), Some(kj)) => { if ki != kj { return Some((*i, *j)); } },
                _ => {},
            }
        }
    }
    None
}

/// Some conjunct of `conjs` or some element of `out` is the equality of columns `u` and `w` (either orientation).
fn has_col_eq(conjs: &Vec<&EPred>, out: &Vec<EPred>, u: usize, w: usize, nctx: usize, posmap: &Vec<(usize, usize)>) -> bool {
    let mut j: usize = 0;
    while j < conjs.len()
        decreases conjs@.len() - j,
    {
        match col_eq(conjs[j], nctx, posmap) {
            Some((a, b)) => { if (a == u && b == w) || (a == w && b == u) { return true; } },
            None => {},
        }
        j = j + 1;
    }
    let mut j: usize = 0;
    while j < out.len()
        decreases out@.len() - j,
    {
        match col_eq(&out[j], nctx, posmap) {
            Some((a, b)) => { if (a == u && b == w) || (a == w && b == u) { return true; } },
            None => {},
        }
        j = j + 1;
    }
    false
}

/// Most implied column equalities added to one block.
pub const MAX_EQ_CHAINS: usize = 8;

/// Appends to `out` (at most `MAX_EQ_CHAINS`) the column equalities `Col(u) = Col(w)` between different inputs that
/// two column-equality conjuncts sharing a column imply and that no conjunct (nor an earlier one) already states.
pub fn eq_chains(conjs: &Vec<&EPred>, nctx: usize, posmap: &Vec<(usize, usize)>, out: &mut Vec<EPred>)
    ensures
        final(out)@.len() >= old(out)@.len(),
        forall|i: int| 0 <= i < old(out)@.len() ==> final(out)@[i] == old(out)@[i],
        forall|i: int| old(out)@.len() <= i < final(out)@.len() ==> chain_implied(conjs@, view_pred(#[trigger] final(out)@[i])),
{
    let ghost o0 = out@;
    let nc = conjs.len();
    let mut added: usize = 0;
    let mut y: usize = 0;
    while y < nc
        invariant
            nc == conjs@.len(),
            out@.len() >= o0.len(),
            forall|i: int| 0 <= i < o0.len() ==> out@[i] == o0[i],
            forall|i: int| o0.len() <= i < out@.len() ==> chain_implied(conjs@, view_pred(#[trigger] out@[i])),
        decreases nc - y,
    {
        if let Some((a1, b1)) = col_eq(conjs[y], nctx, posmap) {
            let mut z: usize = y + 1;
            while z < nc
                invariant
                    nc == conjs@.len(),
                    y < nc,
                    view_pred(*conjs@[y as int]) == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(a1 as nat), b: Expr::Col(b1 as nat) }),
                    out@.len() >= o0.len(),
                    forall|i: int| 0 <= i < o0.len() ==> out@[i] == o0[i],
                    forall|i: int| o0.len() <= i < out@.len() ==> chain_implied(conjs@, view_pred(#[trigger] out@[i])),
                decreases nc - z,
            {
                if let Some((a2, b2)) = col_eq(conjs[z], nctx, posmap) {
                    // The other sides when the equalities share a column.
                    let ends: Option<(usize, usize)> =
                        if b1 == a2 { Some((a1, b2)) }
                        else if b1 == b2 { Some((a1, a2)) }
                        else if a1 == a2 { Some((b1, b2)) }
                        else if a1 == b2 { Some((b1, a2)) }
                        else { None };
                    if let Some((u, w)) = ends {
                        let distinct = match (col_input(u, nctx, posmap), col_input(w, nctx, posmap)) {
                            (Some(ku), Some(kw)) => ku != kw,
                            _ => false,
                        };
                        if distinct && added < MAX_EQ_CHAINS && !has_col_eq(conjs, out, u, w, nctx, posmap) {
                            let q = EPred::Cmp { op: CmpOp::Eq, a: EExpr::Col(u), b: EExpr::Col(w) };
                            proof {
                                let p1 = view_pred(*conjs@[y as int]);
                                let p2 = view_pred(*conjs@[z as int]);
                                assert(p2 == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(a2 as nat), b: Expr::Col(b2 as nat) }));
                                assert(view_expr(EExpr::Col(u)) == Expr::Col(u as nat));
                                assert(view_expr(EExpr::Col(w)) == Expr::Col(w as nat));
                                assert(view_pred(q) == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(u as nat), b: Expr::Col(w as nat) }));
                                if b1 == a2 {
                                    assert(u == a1 && w == b2);
                                } else if b1 == b2 {
                                    assert(u == a1 && w == a2);
                                } else if a1 == a2 {
                                    assert(u == b1 && w == b2);
                                } else {
                                    assert(a1 == b2 && u == b1 && w == a2);
                                }
                                assert(eq_chain(p1, p2, view_pred(q)));
                            }
                            let ghost before = out@;
                            out.push(q);
                            added = added + 1;
                            proof {
                                assert forall|i: int| o0.len() <= i < out@.len() implies chain_implied(conjs@, view_pred(#[trigger] out@[i])) by {
                                    if i < before.len() {
                                        assert(out@[i] == before[i]);
                                    } else {
                                        assert(out@[i] == q);
                                        assert(eq_chain(view_pred(*conjs@[y as int]), view_pred(*conjs@[z as int]), view_pred(out@[i])));
                                    }
                                }
                            }
                        }
                    }
                }
                z = z + 1;
            }
        }
        y = y + 1;
    }
}

pub fn eq_cmp(a: CmpOp, b: CmpOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (CmpOp::Eq, CmpOp::Eq) => true,
        (CmpOp::Ne, CmpOp::Ne) => true,
        (CmpOp::Lt, CmpOp::Lt) => true,
        (CmpOp::Le, CmpOp::Le) => true,
        (CmpOp::Gt, CmpOp::Gt) => true,
        (CmpOp::Ge, CmpOp::Ge) => true,
        _ => false,
    }
}

pub fn eq_arith(a: ArithOp, b: ArithOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (ArithOp::Add, ArithOp::Add) => true,
        (ArithOp::Sub, ArithOp::Sub) => true,
        (ArithOp::Mul, ArithOp::Mul) => true,
        _ => false,
    }
}

pub fn eq_kind(a: NumKind, b: NumKind) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (NumKind::Int4, NumKind::Int4) => true,
        (NumKind::Int8, NumKind::Int8) => true,
        (NumKind::Numeric, NumKind::Numeric) => true,
        _ => false,
    }
}

pub fn eq_cast(a: CastOp, b: CastOp) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (CastOp::Int4ToInt8, CastOp::Int4ToInt8) => true,
        (CastOp::IntToNumeric, CastOp::IntToNumeric) => true,
        (CastOp::DateToTimestamp, CastOp::DateToTimestamp) => true,
        _ => false,
    }
}

pub fn eq_fn(a: ScalarFn, b: ScalarFn) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (ScalarFn::DivInt4, ScalarFn::DivInt4) => true,
        (ScalarFn::DivInt8, ScalarFn::DivInt8) => true,
        (ScalarFn::DivNumeric, ScalarFn::DivNumeric) => true,
        (ScalarFn::Like, ScalarFn::Like) => true,
        (ScalarFn::Substring2, ScalarFn::Substring2) => true,
        (ScalarFn::Substring3, ScalarFn::Substring3) => true,
        (ScalarFn::ExtractYear, ScalarFn::ExtractYear) => true,
        (ScalarFn::ExtractMonth, ScalarFn::ExtractMonth) => true,
        (ScalarFn::ExtractDay, ScalarFn::ExtractDay) => true,
        (ScalarFn::PadBpchar, ScalarFn::PadBpchar) => true,
        _ => false,
    }
}

pub fn eq_ikind(a: IntKind, b: IntKind) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (IntKind::Int4, IntKind::Int4) => true,
        (IntKind::Int8, IntKind::Int8) => true,
        _ => false,
    }
}

pub fn eq_ty(a: ScalarTy, b: ScalarTy) -> (r: bool)
    ensures r ==> a == b,
{
    match (a, b) {
        (ScalarTy::Bool, ScalarTy::Bool) => true,
        (ScalarTy::Int4, ScalarTy::Int4) => true,
        (ScalarTy::Int8, ScalarTy::Int8) => true,
        (ScalarTy::Numeric { scale: s1 }, ScalarTy::Numeric { scale: s2 }) => s1 == s2,
        (ScalarTy::Date, ScalarTy::Date) => true,
        (ScalarTy::Timestamp, ScalarTy::Timestamp) => true,
        (ScalarTy::Text, ScalarTy::Text) => true,
        _ => false,
    }
}

pub fn eq_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures r ==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == a@.len(),
            n == b@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

pub fn eq_lit(a: &ELiteral, b: &ELiteral) -> (r: bool)
    ensures r ==> view_lit(*a) == view_lit(*b),
{
    match (a, b) {
        (ELiteral::Null { ty: t1 }, ELiteral::Null { ty: t2 }) => eq_ty(*t1, *t2),
        (ELiteral::Bool(x), ELiteral::Bool(y)) => *x == *y,
        (ELiteral::Int { v: v1, kind: k1 }, ELiteral::Int { v: v2, kind: k2 }) => *v1 == *v2 && eq_ikind(*k1, *k2),
        (ELiteral::Num { coeff: c1, scale: s1 }, ELiteral::Num { coeff: c2, scale: s2 }) => *c1 == *c2 && *s1 == *s2,
        (ELiteral::Date { y: y1, m: m1, d: d1 }, ELiteral::Date { y: y2, m: m2, d: d2 }) => *y1 == *y2 && *m1 == *m2 && *d1 == *d2,
        (ELiteral::Text(x), ELiteral::Text(y)) => eq_bytes(x, y),
        _ => false,
    }
}

/// `j` is position `i` moved past `hi - c` positions inserted at `c` (`remap_col` through the identity of `c`).
pub fn eq_col(i: usize, j: usize, c: usize, hi: usize) -> (r: bool)
    ensures r ==> j as nat == remap_col(id_map(c as nat), hi as nat, i as nat),
{
    if i < c {
        j == i
    } else {
        (j as u128) == (i as u128) - (c as u128) + (hi as u128)
    }
}

/// `b` is `a` with its column references moved (`remap_expr` through the identity of `c`, physical prefix `hi`).
pub fn eq_expr(a: &EExpr, b: &EExpr, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_expr(*b) == remap_expr(view_expr(*a), id_map(c as nat), hi as nat),
    decreases a, 0nat,
{
    match (a, b) {
        (EExpr::Col(i), EExpr::Col(j)) => eq_col(*i, *j, c, hi),
        (EExpr::Lit(x), EExpr::Lit(y)) => eq_lit(x, y),
        (EExpr::Neg { kind: k1, arg: a1 }, EExpr::Neg { kind: k2, arg: a2 }) => eq_kind(*k1, *k2) && eq_expr(a1, a2, c, hi),
        (EExpr::Arith { op: o1, kind: k1, a: x1, b: y1 }, EExpr::Arith { op: o2, kind: k2, a: x2, b: y2 }) =>
            eq_arith(*o1, *o2) && eq_kind(*k1, *k2) && eq_expr(x1, x2, c, hi) && eq_expr(y1, y2, c, hi),
        (EExpr::Cast { cast: c1, arg: a1 }, EExpr::Cast { cast: c2, arg: a2 }) => eq_cast(*c1, *c2) && eq_expr(a1, a2, c, hi),
        (EExpr::AddInterval { arg: a1, months: m1, days: d1, micros: u1 }, EExpr::AddInterval { arg: a2, months: m2, days: d2, micros: u2 }) =>
            *m1 == *m2 && *d1 == *d2 && *u1 == *u2 && eq_expr(a1, a2, c, hi),
        (EExpr::Call { f: f1, args: x1 }, EExpr::Call { f: f2, args: x2 }) => eq_fn(*f1, *f2) && eq_exprs(x1, x2, c, hi),
        (EExpr::If { cond: p1, then_e: t1, else_e: e1 }, EExpr::If { cond: p2, then_e: t2, else_e: e2 }) =>
            eq_pred(p1, p2, c, hi) && eq_expr(t1, t2, c, hi) && eq_expr(e1, e2, c, hi),
        (EExpr::Subquery(q1), EExpr::Subquery(q2)) => eq_query(q1, q2, c, hi),
        _ => false,
    }
}

pub fn eq_exprs(a: &Vec<EExpr>, b: &Vec<EExpr>, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_exprs(b@) == remap_exprs(view_exprs(a@), id_map(c as nat), hi as nat),
    decreases a, 1nat,
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let ghost m = id_map(c as nat);
    proof {
        lemma_view_exprs_index(a@);
        lemma_view_exprs_index(b@);
        lemma_remap_exprs_index(view_exprs(a@), m, hi as nat);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == a@.len(),
            n == b@.len(),
            i <= n,
            m == id_map(c as nat),
            forall|j: int| 0 <= j < i ==> view_expr(#[trigger] b@[j]) == remap_expr(view_expr(a@[j]), m, hi as nat),
        decreases n - i,
    {
        if !eq_expr(&a[i], &b[i], c, hi) {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n implies #[trigger] view_exprs(b@)[j] == remap_exprs(view_exprs(a@), m, hi as nat)[j] by {
            assert(view_exprs(b@)[j] == view_expr(b@[j]));
            assert(remap_exprs(view_exprs(a@), m, hi as nat)[j] == remap_expr(view_exprs(a@)[j], m, hi as nat));
        }
        assert(view_exprs(b@) =~= remap_exprs(view_exprs(a@), m, hi as nat));
    }
    true
}

pub fn eq_pred(a: &EPred, b: &EPred, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_pred(*b) == remap_pred(view_pred(*a), id_map(c as nat), hi as nat),
    decreases a, 0nat,
{
    match (a, b) {
        (EPred::Cmp { op: o1, a: x1, b: y1 }, EPred::Cmp { op: o2, a: x2, b: y2 }) =>
            eq_cmp(*o1, *o2) && eq_expr(x1, x2, c, hi) && eq_expr(y1, y2, c, hi),
        (EPred::And(x1, y1), EPred::And(x2, y2)) => eq_pred(x1, x2, c, hi) && eq_pred(y1, y2, c, hi),
        (EPred::Or(x1, y1), EPred::Or(x2, y2)) => eq_pred(x1, x2, c, hi) && eq_pred(y1, y2, c, hi),
        (EPred::Not(x1), EPred::Not(x2)) => eq_pred(x1, x2, c, hi),
        (EPred::IsNull(x1), EPred::IsNull(x2)) => eq_expr(x1, x2, c, hi),
        (EPred::OfBool(x1), EPred::OfBool(x2)) => eq_expr(x1, x2, c, hi),
        (EPred::Exists(q1), EPred::Exists(q2)) => eq_query(q1, q2, c, hi),
        (EPred::AnyCmp { op: o1, e: e1, q: q1 }, EPred::AnyCmp { op: o2, e: e2, q: q2 }) =>
            eq_cmp(*o1, *o2) && eq_expr(e1, e2, c, hi) && eq_query(q1, q2, c, hi),
        _ => false,
    }
}

pub fn eq_agg(a: &EAgg, b: &EAgg, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_agg(*b) == remap_agg(view_agg(*a), id_map(c as nat), hi as nat),
    decreases a, 0nat,
{
    match (a, b) {
        (EAgg::CountStar, EAgg::CountStar) => true,
        (EAgg::Count(x1), EAgg::Count(x2)) => eq_expr(x1, x2, c, hi),
        (EAgg::Sum { kind: k1, arg: x1 }, EAgg::Sum { kind: k2, arg: x2 }) => eq_kind(*k1, *k2) && eq_expr(x1, x2, c, hi),
        (EAgg::Min(x1), EAgg::Min(x2)) => eq_expr(x1, x2, c, hi),
        (EAgg::Max(x1), EAgg::Max(x2)) => eq_expr(x1, x2, c, hi),
        (EAgg::Avg { kind: k1, arg: x1 }, EAgg::Avg { kind: k2, arg: x2 }) => eq_kind(*k1, *k2) && eq_expr(x1, x2, c, hi),
        (EAgg::DistinctAgg(i1), EAgg::DistinctAgg(i2)) => eq_agg(i1, i2, c, hi),
        _ => false,
    }
}

pub fn eq_aggs(a: &Vec<EAgg>, b: &Vec<EAgg>, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_aggs(b@) == remap_aggs(view_aggs(a@), id_map(c as nat), hi as nat),
    decreases a, 1nat,
{
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let ghost m = id_map(c as nat);
    proof {
        lemma_view_aggs_index(a@);
        lemma_view_aggs_index(b@);
        lemma_remap_aggs_index(view_aggs(a@), m, hi as nat);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == a@.len(),
            n == b@.len(),
            i <= n,
            m == id_map(c as nat),
            forall|j: int| 0 <= j < i ==> view_agg(#[trigger] b@[j]) == remap_agg(view_agg(a@[j]), m, hi as nat),
        decreases n - i,
    {
        if !eq_agg(&a[i], &b[i], c, hi) {
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n implies #[trigger] view_aggs(b@)[j] == remap_aggs(view_aggs(a@), m, hi as nat)[j] by {
            assert(view_aggs(b@)[j] == view_agg(b@[j]));
            assert(remap_aggs(view_aggs(a@), m, hi as nat)[j] == remap_agg(view_aggs(a@)[j], m, hi as nat));
        }
        assert(view_aggs(b@) =~= remap_aggs(view_aggs(a@), m, hi as nat));
    }
    true
}

/// `b` is the query `a` with its column references moved: `remap_query` through the identity of the first `c`
/// positions, physical prefix `hi`.
pub fn eq_query(a: &EQuery, b: &EQuery, c: usize, hi: usize) -> (r: bool)
    ensures r ==> view_query(*b) == remap_query(view_query(*a), id_map(c as nat), hi as nat),
    decreases a, 0nat,
{
    match (a, b) {
        (EQuery::Table(t1), EQuery::Table(t2)) => *t1 == *t2,
        (EQuery::Filter { pred: p1, input: i1 }, EQuery::Filter { pred: p2, input: i2 }) =>
            eq_pred(p1, p2, c, hi) && eq_query(i1, i2, c, hi),
        (EQuery::Project { exprs: x1, input: i1 }, EQuery::Project { exprs: x2, input: i2 }) =>
            eq_exprs(x1, x2, c, hi) && eq_query(i1, i2, c, hi),
        (EQuery::Product { left: l1, right: r1 }, EQuery::Product { left: l2, right: r2 }) =>
            eq_query(l1, l2, c, hi) && eq_query(r1, r2, c, hi),
        (EQuery::LeftJoin { left: l1, right: r1, on: o1 }, EQuery::LeftJoin { left: l2, right: r2, on: o2 }) =>
            eq_query(l1, l2, c, hi) && eq_query(r1, r2, c, hi) && eq_pred(o1, o2, c, hi),
        (EQuery::Aggregate { aggs: g1, input: i1 }, EQuery::Aggregate { aggs: g2, input: i2 }) =>
            eq_aggs(g1, g2, c, hi) && eq_query(i1, i2, c, hi),
        (EQuery::GroupBy { keys: k1, aggs: g1, input: i1 }, EQuery::GroupBy { keys: k2, aggs: g2, input: i2 }) =>
            eq_exprs(k1, k2, c, hi) && eq_aggs(g1, g2, c, hi) && eq_query(i1, i2, c, hi),
        (EQuery::Distinct(i1), EQuery::Distinct(i2)) => eq_query(i1, i2, c, hi),
        _ => false,
    }
}

} // verus!
