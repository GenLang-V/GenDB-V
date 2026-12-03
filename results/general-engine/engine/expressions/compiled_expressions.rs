//! Compiled numeric expressions: an integer or numeric expression over base-table columns of a block, compiled once
//! into a tree of exact integer operations on coefficients (numerics carry a static scale), evaluated per tuple without
//! allocation (`no_unwind`, so worker tasks can run it). `compiled` states that a value of the tree is the SQLSpec
//! value of the source expression on the tuple's environment row.
//!
//! Compilation reads the columns of the rows through leaves (`VLeaf`): per tuple of a block's inputs, an outer
//! constant, a stored column of an input, a compiled value, or `EXTRACT(YEAR ..)` of a stored date. The leaves of a
//! block's environment rows are `env_leaves`; the rows of a SELECT list over a block have one leaf per projected
//! expression (`compile_leaf`), so expressions over a derived table compile straight to the block's tuples.
//! `leaves_ok(dom, rowf, ..)` states that the leaves give the rows `rowf(tup)` of the tuples of the domain `dom`;
//! `gcompiled` is `compiled` relative to them. Conditions without NULLs compile to `NCond` (comparisons of compiled
//! values, text equality and LIKE on stored text, a truth table per dictionary code, AND / OR / NOT), and value
//! expressions with `CASE` to `AExpr` (each branch a compiled tree of its own type).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::spec::int::*;
use crate::spec::numeric::*;
use crate::exec::ast::*;
use crate::exec::numeric::pow10_exec;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::spec::fns::like::like_value;
use crate::agent::expressions::text::like_and_substring::{
    LikePattern, like_pattern_wf, like_truth, like_compile, sub_par_ok
};
use crate::agent::expressions::text::literal_like_matcher::like_range;
use crate::agent::support::checked_arithmetic::{add_ck, i128_ok, mul_ck, sub_ck};
use crate::engine_link::order_free::*;
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_copy, ncol_len, ncol_val};
use crate::agent::expressions::text::like_and_substring::lemma_eval_exprs3;

verus! {

/// The SQL type of a compiled value: an integer, or a numeric of a fixed scale.
#[derive(Clone, Copy)]
pub enum NTy {
    Int,
    Num(u32),
}

pub open spec fn nval(ty: NTy, c: int) -> Val {
    match ty {
        NTy::Int => Val::Int(c),
        NTy::Num(s) => Val::Num { coeff: c, scale: s as nat },
    }
}

/// A compiled expression: exact integer operations on coefficients.
pub enum NExpr {
    /// The value of input `k`'s column at the tuple's id (`len` = the column's length).
    Col { k: usize, col: NCol, len: usize },
    Const(i128),
    Add(Box<NExpr>, Box<NExpr>),
    Sub(Box<NExpr>, Box<NExpr>),
    Mul(Box<NExpr>, Box<NExpr>),
    Neg(Box<NExpr>),
    /// Times a constant factor (a power of ten: scale alignment).
    Scale(Box<NExpr>, i128),
    /// An integer result of kind `k` (SQL error outside the kind's range).
    IntCheck(Box<NExpr>, IntKind),
}

/// The value of a compiled expression on a tuple (`None`: an index out of range, an intermediate outside `i128`, or an
/// integer outside its kind).
pub open spec fn nx_spec(e: NExpr, tup: Seq<u32>) -> Option<int>
    decreases e,
{
    match e {
        NExpr::Col { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(ncol_val(col, tup[k as int] as int)) } else { None },
        NExpr::Const(c) => Some(c as int),
        NExpr::Add(a, b) => match (nx_spec(*a, tup), nx_spec(*b, tup)) {
            (Some(x), Some(y)) => if i128_ok(x + y) { Some(x + y) } else { None },
            _ => None,
        },
        NExpr::Sub(a, b) => match (nx_spec(*a, tup), nx_spec(*b, tup)) {
            (Some(x), Some(y)) => if i128_ok(x - y) { Some(x - y) } else { None },
            _ => None,
        },
        NExpr::Mul(a, b) => match (nx_spec(*a, tup), nx_spec(*b, tup)) {
            (Some(x), Some(y)) => if i128_ok(x * y) { Some(x * y) } else { None },
            _ => None,
        },
        NExpr::Neg(a) => match nx_spec(*a, tup) {
            Some(x) => if i128_ok(-x) { Some(-x) } else { None },
            None => None,
        },
        NExpr::Scale(a, f) => match nx_spec(*a, tup) {
            Some(x) => if i128_ok(x * f) { Some(x * f) } else { None },
            None => None,
        },
        NExpr::IntCheck(a, kind) => match nx_spec(*a, tup) {
            Some(x) => if int_in_range(kind, x) { Some(x) } else { None },
            None => None,
        },
    }
}

pub open spec fn nx_wf(e: NExpr) -> bool
    decreases e,
{
    match e {
        NExpr::Col { k, col, len } => len == ncol_len(col),
        NExpr::Const(_) => true,
        NExpr::Add(a, b) | NExpr::Sub(a, b) | NExpr::Mul(a, b) => nx_wf(*a) && nx_wf(*b),
        NExpr::Neg(a) | NExpr::Scale(a, _) | NExpr::IntCheck(a, _) => nx_wf(*a),
    }
}

pub fn int_range_ck(kind: IntKind, x: i128) -> (r: bool)
    ensures r == int_in_range(kind, x as int),
    no_unwind
{
    match kind {
        IntKind::Int4 => -0x8000_0000i128 <= x && x <= 0x7fff_ffffi128,
        IntKind::Int8 => -0x8000_0000_0000_0000i128 <= x && x <= 0x7fff_ffff_ffff_ffffi128,
    }
}

pub fn nx_eval(e: &NExpr, tup: &Vec<u32>) -> (r: Option<i128>)
    requires nx_wf(*e),
    ensures
        match r {
            Some(c) => nx_spec(*e, tup@) == Some(c as int),
            None => nx_spec(*e, tup@) is None,
        },
    decreases e,
    no_unwind
{
    match e {
        NExpr::Col { k, col, len } => {
            if *k >= tup.len() {
                return None;
            }
            let id = tup[*k] as usize;
            if id >= *len {
                return None;
            }
            match col {
                NCol::I32(v) => Some(v[id] as i128),
                NCol::I64(v) => Some(v[id] as i128),
                NCol::N(v) => Some(v[id]),
            }
        },
        NExpr::Const(c) => Some(*c),
        NExpr::Add(a, b) => {
            let x = nx_eval(a, tup)?;
            let y = nx_eval(b, tup)?;
            add_ck(x, y)
        },
        NExpr::Sub(a, b) => {
            let x = nx_eval(a, tup)?;
            let y = nx_eval(b, tup)?;
            sub_ck(x, y)
        },
        NExpr::Mul(a, b) => {
            let x = nx_eval(a, tup)?;
            let y = nx_eval(b, tup)?;
            mul_ck(x, y)
        },
        NExpr::Neg(a) => {
            let x = nx_eval(a, tup)?;
            sub_ck(0, x)
        },
        NExpr::Scale(a, f) => {
            let x = nx_eval(a, tup)?;
            mul_ck(x, *f)
        },
        NExpr::IntCheck(a, kind) => {
            let x = nx_eval(a, tup)?;
            if int_range_ck(*kind, x) { Some(x) } else { None }
        },
    }
}

proof fn lemma_eval_arith(db: Database, row: Row, op: ArithOp, kind: NumKind, ea: Expr, eb: Expr, va: Val, vb: Val)
    requires eval_expr(db, row, ea) == Ok::<Val, SqlError>(va), eval_expr(db, row, eb) == Ok::<Val, SqlError>(vb),
    ensures eval_expr(db, row, Expr::Arith { op, kind, a: Box::new(ea), b: Box::new(eb) }) == arith(op, kind, va, vb),
{
}

proof fn lemma_eval_cmp(db: Database, row: Row, op: CmpOp, ea: Expr, eb: Expr, va: Val, vb: Val)
    requires eval_expr(db, row, ea) == Ok::<Val, SqlError>(va), eval_expr(db, row, eb) == Ok::<Val, SqlError>(vb),
    ensures eval_pred(db, row, Pred::Cmp { op, a: ea, b: eb }) == cmp_truth(op, va, vb),
{
}

proof fn lemma_eval_neg(db: Database, row: Row, kind: NumKind, ea: Expr, va: Val)
    requires eval_expr(db, row, ea) == Ok::<Val, SqlError>(va),
    ensures eval_expr(db, row, Expr::Neg { kind, arg: Box::new(ea) }) == neg(kind, va),
{
}

proof fn lemma_eval_cast(db: Database, row: Row, c: CastOp, ea: Expr, va: Val)
    requires eval_expr(db, row, ea) == Ok::<Val, SqlError>(va),
    ensures eval_expr(db, row, Expr::Cast { cast: c, arg: Box::new(ea) }) == cast(c, va),
{
}

proof fn lemma_num_arith_ok(op: ArithOp, ca: int, sa: nat, cb: int, sb: nat, c: int, s: nat)
    requires
        (c, s) == num_arith(op, ca, sa, cb, sb),
        i128_ok(c),
    ensures
        arith(op, NumKind::Numeric, Val::Num { coeff: ca, scale: sa }, Val::Num { coeff: cb, scale: sb })
            == Ok::<Val, SqlError>(Val::Num { coeff: c, scale: s }),
{
    lemma_num_in_range_small(c, s);
}

// ------------------------------------------------------------------------------------------- column leaves

/// How the rows an expression is evaluated on provide one column, per tuple of a block's inputs: the environment
/// rows of the tuples (outer-context constants and input columns), or the rows of a SELECT list over them (each
/// projected expression compiled into a leaf).
pub enum VLeaf<'a> {
    /// Not available.
    No,
    /// The same value on every tuple (an outer-context value).
    Const(SVal<'a>),
    /// Column `col` (`len` rows) of input `k`, at the tuple's id.
    Col { k: usize, col: TCol, len: usize },
    /// A compiled integer or numeric value.
    Num(NExpr, NTy),
    /// `EXTRACT(YEAR FROM ..)` of a date column (days since 1970) of input `k` (`len` rows).
    Year { k: usize, col: &'static [i32], len: usize },
    /// `SUBSTRING` (from character `start` to before `end`) of a flat text column of input `k` (`len` rows).
    Sub { k: usize, col: TCol, len: usize, start: i128, end: Option<i128> },
}

/// `EXTRACT(YEAR ..)` of the stored date `x` (days since 1970).
pub open spec fn year_of(x: int) -> int {
    crate::spec::fns::extract::extract_field(ScalarFn::ExtractYear, crate::spec::datetime::civil_from_date(x - 10957))
}

/// The value of a leaf on a tuple (`None`: an id out of range or a compiled value that does not exist).
pub open spec fn vl_val<'a>(l: VLeaf<'a>, tup: Seq<u32>) -> Option<Val> {
    match l {
        VLeaf::No => None,
        VLeaf::Const(v) => Some(v@),
        VLeaf::Col { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(tcol_value(col, tup[k as int] as int)) } else { None },
        VLeaf::Num(ne, ty) => match nx_spec(ne, tup) {
            Some(c) => Some(nval(ty, c)),
            None => None,
        },
        VLeaf::Year { k, col, len } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                Some(Val::Num { coeff: year_of(col@[tup[k as int] as int] as int), scale: 0 })
            } else {
                None
            },
        VLeaf::Sub { k, col, len, start, end } =>
            if k < tup.len() && (tup[k as int] as int) < len {
                Some(Val::Text(crate::agent::expressions::text::like_and_substring::sub_text(tcol_value(col, tup[k as int] as int)->Text_0, start, end)))
            } else {
                None
            },
    }
}

pub open spec fn vl_wf<'a>(l: VLeaf<'a>) -> bool {
    match l {
        VLeaf::No => true,
        VLeaf::Const(v) => sval_ok(v),
        VLeaf::Col { k, col, len } => tcol_wf(col, len as int) && tcol_len(col) == len,
        VLeaf::Num(ne, ty) => nx_wf(ne),
        VLeaf::Year { k, col, len } => col@.len() == len,
        VLeaf::Sub { k, col, len, start, end } => tcol_wf(col, len as int) && tcol_len(col) == len && flat_text(col)
            && bytes_fit(col) && crate::agent::expressions::text::like_and_substring::sub_par_ok(start, end),
    }
}

pub open spec fn leaves_ok<'a>(dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, lv: Seq<VLeaf<'a>>) -> bool {
    &&& forall|i: int| 0 <= i < lv.len() ==> vl_wf(#[trigger] lv[i])
    &&& forall|i: int, tup: Seq<u32>| 0 <= i < lv.len() && dom(tup) && (#[trigger] vl_val(lv[i], tup)) is Some ==>
            i < rowf(tup).len() && rowf(tup)[i] == vl_val(lv[i], tup)->Some_0
}

pub open spec fn env_dom<'a, 'b>(db: Database, env: &Env<'a, 'b>) -> spec_fn(Seq<u32>) -> bool {
    |t: Seq<u32>| full_tuple(db, env.inputs@, t)
}

pub open spec fn env_rowf<'a, 'b>(db: Database, env: &Env<'a, 'b>) -> spec_fn(Seq<u32>) -> Row {
    |t: Seq<u32>| env_row(db, env, t)
}

pub fn tcol_copy(c: &TCol) -> (r: TCol)
    ensures r == *c,
{
    match c {
        TCol::I32(v) => TCol::I32(*v),
        TCol::I64(v) => TCol::I64(*v),
        TCol::N32(v, s) => TCol::N32(*v, *s),
        TCol::N64(v, s) => TCol::N64(*v, *s),
        TCol::N128(v, s) => TCol::N128(*v, *s),
        TCol::Date(v) => TCol::Date(*v),
        TCol::T64(o, b) => TCol::T64(*o, *b),
        TCol::T32(o, b) => TCol::T32(*o, *b),
        TCol::T64Z(o, b) => TCol::T64Z(*o, *b),
        TCol::Dict { codes, offs, bytes } => TCol::Dict { codes: *codes, offs: *offs, bytes: *bytes },
        TCol::Nul(s, v) => TCol::Nul(crate::agent::storage_access::base_tables::slice_copy(s), *v),
        TCol::Dk { codes, offs, bytes } => TCol::Dk { codes: crate::agent::storage_access::base_tables::codes_copy(codes), offs: *offs, bytes: *bytes },
    }
}

pub fn nx_clone(e: &NExpr) -> (r: NExpr)
    ensures r == *e,
    decreases e,
{
    match e {
        NExpr::Col { k, col, len } => NExpr::Col { k: *k, col: ncol_copy(col), len: *len },
        NExpr::Const(c) => NExpr::Const(*c),
        NExpr::Add(a, b) => NExpr::Add(Box::new(nx_clone(a)), Box::new(nx_clone(b))),
        NExpr::Sub(a, b) => NExpr::Sub(Box::new(nx_clone(a)), Box::new(nx_clone(b))),
        NExpr::Mul(a, b) => NExpr::Mul(Box::new(nx_clone(a)), Box::new(nx_clone(b))),
        NExpr::Neg(a) => NExpr::Neg(Box::new(nx_clone(a))),
        NExpr::Scale(a, f) => NExpr::Scale(Box::new(nx_clone(a)), *f),
        NExpr::IntCheck(a, kind) => NExpr::IntCheck(Box::new(nx_clone(a)), *kind),
    }
}

pub fn vl_clone<'a>(l: &VLeaf<'a>) -> (r: VLeaf<'a>)
    ensures r == *l,
{
    match l {
        VLeaf::No => VLeaf::No,
        VLeaf::Const(v) => VLeaf::Const(*v),
        VLeaf::Col { k, col, len } => VLeaf::Col { k: *k, col: tcol_copy(col), len: *len },
        VLeaf::Num(ne, ty) => VLeaf::Num(nx_clone(ne), *ty),
        VLeaf::Year { k, col, len } => VLeaf::Year { k: *k, col: *col, len: *len },
        VLeaf::Sub { k, col, len, start, end } => VLeaf::Sub { k: *k, col: tcol_copy(col), len: *len, start: *start, end: *end },
    }
}

/// The leaves of a block's environment rows: the outer-context values, then every column of every base input.
pub fn env_leaves<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Vec<VLeaf<'a>>)
    requires env_ok(env, db),
    ensures
        r@.len() == env.ctx@.len() + env.posmap@.len(),
        leaves_ok(env_dom(db, env), env_rowf(db, env), r@),
{
    let nc = env.ctx.len();
    let np = env.posmap.len();
    let mut out: Vec<VLeaf<'a>> = Vec::new();
    let ghost dom = env_dom(db, env);
    let ghost rowf = env_rowf(db, env);
    let mut i: usize = 0;
    while i < nc
        invariant
            env_ok(env, db),
            nc == env.ctx@.len(),
            dom == env_dom(db, env),
            rowf == env_rowf(db, env),
            i <= nc,
            out@.len() == i,
            leaves_ok(dom, rowf, out@),
        decreases nc - i,
    {
        let v = env.ctx[i];
        let ghost before = out@;
        out.push(VLeaf::Const(v));
        proof {
            assert forall|j: int| 0 <= j < out@.len() implies vl_wf(#[trigger] out@[j]) by {
                if j < i { assert(out@[j] == before[j]); } else { assert(svals_ok(env.ctx@)); }
            }
            assert forall|j: int, tup: Seq<u32>| 0 <= j < out@.len() && dom(tup) && (#[trigger] vl_val(out@[j], tup)) is Some implies
                j < rowf(tup).len() && rowf(tup)[j] == vl_val(out@[j], tup)->Some_0 by {
                if j < i {
                    assert(out@[j] == before[j]);
                } else {
                    assert(svals_view(env.ctx@)[i as int] == v@);
                    assert(env_row(db, env, tup)[i as int] == svals_view(env.ctx@)[i as int]);
                }
            }
        }
        i = i + 1;
    }
    let mut p: usize = 0;
    while p < np
        invariant
            env_ok(env, db),
            nc == env.ctx@.len(),
            np == env.posmap@.len(),
            dom == env_dom(db, env),
            rowf == env_rowf(db, env),
            p <= np,
            out@.len() == nc + p,
            leaves_ok(dom, rowf, out@),
        decreases np - p,
    {
        let (k, c) = env.posmap[p];
        proof {
            assert(env.posmap@[p as int] == (k, c));
            assert(input_wf(db, &env.inputs@[k as int]));
        }
        let leaf: VLeaf<'a> = match &env.inputs[k] {
            Input::Base(t) => {
                let n = env.tabs.rows[*t];
                if n == 0 {
                    VLeaf::No
                } else {
                    proof {
                        assert(table_ok(env.tabs, db, *t as int));
                        assert(c < table_width(*t as int));
                    }
                    let col = tcol_copy(&env.tabs.cols[*t][c]);
                    proof {
                        assert(tcol_wf(env.tabs.cols@[*t as int][c as int], n as int));
                        lemma_tcol_len(col, n as int);
                    }
                    VLeaf::Col { k, col, len: n }
                }
            },
            Input::Mat(_) => VLeaf::No,
        };
        let ghost before = out@;
        out.push(leaf);
        proof {
            let i = nc + p;
            assert forall|j: int| 0 <= j < out@.len() implies vl_wf(#[trigger] out@[j]) by {
                if j < i { assert(out@[j] == before[j]); }
            }
            assert forall|j: int, tup: Seq<u32>| 0 <= j < out@.len() && dom(tup) && (#[trigger] vl_val(out@[j], tup)) is Some implies
                j < rowf(tup).len() && rowf(tup)[j] == vl_val(out@[j], tup)->Some_0 by {
                if j < i {
                    assert(out@[j] == before[j]);
                } else {
                    let t = env.inputs@[k as int]->Base_0;
                    assert(env.inputs@[k as int] is Base);
                    assert(full_tuple(db, env.inputs@, tup));
                    assert(tuple_ok(db, env.inputs@, tup));
                    lemma_tuple_row_k(db, env.inputs@, tup, env.inputs@.len());
                    let id = tup[k as int];
                    assert(tuple_row_k(db, env.inputs@, tup, env.inputs@.len())[prefix_width(env.inputs@, k as nat) + (c as int)]
                        == slot_row(db, &env.inputs@[k as int], id)[c as int]);
                    assert(env_row(db, env, tup)[j] == tuple_row(db, env.inputs@, tup)[p as int]);
                    assert(table_ok(env.tabs, db, t as int));
                    assert(db.tables[t as int][id as int][c as int] == tcol_value(env.tabs.cols@[t as int][c as int], id as int));
                }
            }
        }
        p = p + 1;
    }
    out
}

pub proof fn lemma_tcol_len(c: TCol, n: int)
    requires tcol_wf(c, n),
    ensures tcol_len(c) == n,
{
    match c {
        TCol::Nul(s, valid) => { lemma_nul_wf(s, valid@, n); },
        TCol::Dk { codes, offs, bytes } => { lemma_dk_wf(codes, offs@, bytes@, n); },
        _ => {},
    }
}


// ------------------------------------------------------------------------------------------- compilation

pub open spec fn compiled<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, ne: NExpr, ty: NTy) -> bool {
    forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some ==>
        eval_expr(db, env_row(db, env, tup), e) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0))
}

pub open spec fn gcompiled(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, e: Expr, ne: NExpr,
    ty: NTy) -> bool {
    forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some ==>
        eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0))
}

fn compile_lit(l: &ELiteral) -> (r: Option<(NExpr, NTy)>)
    ensures r matches Some((ne, ty)) ==> ne matches NExpr::Const(c) && lit_val(view_lit(*l)) == Ok::<Val, SqlError>(nval(ty, c as int)),
{
    match l {
        ELiteral::Int { v, kind } => {
            if int_range_ck(*kind, *v as i128) { Some((NExpr::Const(*v as i128), NTy::Int)) } else { None }
        },
        ELiteral::Num { coeff, scale } => {
            if *scale <= 16383 {
                proof {
                    lemma_num_in_range_small(*coeff as int, *scale as nat);
                    assert(crate::spec::limits::numeric_dscale_max() == 16383) by (compute);
                }
                Some((NExpr::Const(*coeff), NTy::Num(*scale)))
            } else {
                None
            }
        },
        _ => None,
    }
}

fn compile_leafcol<'a>(i: usize, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(NExpr, NTy)>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some((ne, ty)) ==> nx_wf(ne) && gcompiled(db, dom, rowf, Expr::Col(i as nat), ne, ty),
{
    if i >= lv.len() {
        return None;
    }
    let ghost l = lv@[i as int];
    proof {
        assert(vl_wf(l));
    }
    let out = match &lv[i] {
        VLeaf::Const(v) => match v {
            SVal::Int(x) => (NExpr::Const(*x as i128), NTy::Int),
            SVal::Num(c, sc) => (NExpr::Const(*c), NTy::Num(*sc)),
            _ => { return None; },
        },
        VLeaf::Col { k, col, len } => match col {
            TCol::I64(v) => (NExpr::Col { k: *k, col: NCol::I64(*v), len: *len }, NTy::Int),
            TCol::I32(v) => (NExpr::Col { k: *k, col: NCol::I32(*v), len: *len }, NTy::Int),
            TCol::N32(v, sc) => (NExpr::Col { k: *k, col: NCol::I32(*v), len: *len }, NTy::Num(*sc)),
            TCol::N64(v, sc) => (NExpr::Col { k: *k, col: NCol::I64(*v), len: *len }, NTy::Num(*sc)),
            TCol::N128(v, sc) => (NExpr::Col { k: *k, col: NCol::N(*v), len: *len }, NTy::Num(*sc)),
            _ => { return None; },
        },
        VLeaf::Num(ne, ty) => (nx_clone(ne), *ty),
        _ => { return None; },
    };
    proof {
        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(out.0, tup) is Some implies
            eval_expr(db, rowf(tup), Expr::Col(i as nat)) == Ok::<Val, SqlError>(nval(out.1, nx_spec(out.0, tup)->Some_0)) by {
            assert(vl_val(l, tup) == Some(nval(out.1, nx_spec(out.0, tup)->Some_0)));
            assert(i < rowf(tup).len() && rowf(tup)[i as int] == vl_val(lv@[i as int], tup)->Some_0);
        }
    }
    Some(out)
}

pub fn compile_g<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(NExpr, NTy)>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some((ne, ty)) ==> nx_wf(ne) && gcompiled(db, dom, rowf, view_expr(*e), ne, ty),
    decreases e,
{
    hide(eval_expr);
    match e {
        EExpr::Col(i) => compile_leafcol(*i, lv, Ghost(db), Ghost(dom), Ghost(rowf)),
        EExpr::Lit(l) => {
            let (ne, ty) = compile_lit(l)?;
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0)) by {
                    reveal(eval_expr);
                }
            }
            Some((ne, ty))
        },
        EExpr::Cast { cast, arg } => {
            let (na, ta) = compile_g(arg, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            match (cast, ta) {
                (CastOp::IntToNumeric, NTy::Int) => {
                    proof {
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(na, tup) is Some implies
                            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(NTy::Num(0), nx_spec(na, tup)->Some_0)) by {
                            lemma_eval_cast(db, rowf(tup), *cast, view_expr(**arg), nval(ta, nx_spec(na, tup)->Some_0));
                        }
                    }
                    Some((na, NTy::Num(0)))
                },
                (CastOp::Int4ToInt8, NTy::Int) => {
                    proof {
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(na, tup) is Some implies
                            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(NTy::Int, nx_spec(na, tup)->Some_0)) by {
                            lemma_eval_cast(db, rowf(tup), *cast, view_expr(**arg), nval(ta, nx_spec(na, tup)->Some_0));
                        }
                    }
                    Some((na, NTy::Int))
                },
                _ => None,
            }
        },
        EExpr::Neg { kind, arg } => {
            let (na, ta) = compile_g(arg, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            match (kind, ta) {
                (NumKind::Numeric, NTy::Num(s)) => {
                    let ne = NExpr::Neg(Box::new(na));
                    proof {
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(ta, nx_spec(ne, tup)->Some_0)) by {
                            let ca = nx_spec(na, tup)->Some_0;
                            lemma_eval_neg(db, rowf(tup), *kind, view_expr(**arg), nval(ta, ca));
                            lemma_num_in_range_small(-ca, s as nat);
                        }
                    }
                    Some((ne, ta))
                },
                (NumKind::Int4, NTy::Int) | (NumKind::Int8, NTy::Int) => {
                    let ik = match kind { NumKind::Int8 => IntKind::Int8, _ => IntKind::Int4 };
                    let ne = NExpr::IntCheck(Box::new(NExpr::Neg(Box::new(na))), ik);
                    proof {
                        assert(nx_wf(NExpr::Neg(Box::new(na))));
                        assert(nx_wf(ne));
                        assert(ik == int_kind_of(*kind));
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(NTy::Int, nx_spec(ne, tup)->Some_0)) by {
                            assert(nx_spec(NExpr::Neg(Box::new(na)), tup) is Some);
                            let ca = nx_spec(na, tup)->Some_0;
                            lemma_eval_neg(db, rowf(tup), *kind, view_expr(**arg), nval(ta, ca));
                        }
                    }
                    Some((ne, NTy::Int))
                },
                _ => None,
            }
        },
        EExpr::Arith { op, kind, a, b } => {
            let (na, ta) = compile_g(a, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let (nb, tb) = compile_g(b, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            compile_arith(*op, *kind, na, ta, nb, tb, Ghost(db), Ghost(dom), Ghost(rowf), Ghost(view_expr(**a)), Ghost(view_expr(**b)))
        },
        _ => None,
    }
}

pub fn compile_num<'a, 'b>(e: &'a EExpr, env: &Env<'a, 'b>, Ghost(db): Ghost<Database>) -> (r: Option<(NExpr, NTy)>)
    requires env_ok(env, db),
    ensures r matches Some((ne, ty)) ==> nx_wf(ne) && compiled(db, env, view_expr(*e), ne, ty),
{
    let ghost dom = env_dom(db, env);
    let ghost rowf = env_rowf(db, env);
    let lv = env_leaves(env, Ghost(db));
    let r = compile_g(e, &lv, Ghost(db), Ghost(dom), Ghost(rowf));
    let ghost gr = r;
    proof {
        if let Some((ne, ty)) = gr {
            assert forall|tup: Seq<u32>| full_tuple(db, env.inputs@, tup) && #[trigger] nx_spec(ne, tup) is Some implies
                eval_expr(db, env_row(db, env, tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(ty, nx_spec(ne, tup)->Some_0)) by {
                assert(dom(tup));
                assert(rowf(tup) == env_row(db, env, tup));
            }
        }
    }
    r
}

fn compile_arith(op: ArithOp, kind: NumKind, na: NExpr, ta: NTy, nb: NExpr, tb: NTy, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(ea): Ghost<Expr>,
    Ghost(eb): Ghost<Expr>) -> (r: Option<(NExpr, NTy)>)
    requires
        nx_wf(na), nx_wf(nb),
        gcompiled(db, dom, rowf, ea, na, ta),
        gcompiled(db, dom, rowf, eb, nb, tb),
    ensures
        r matches Some((ne, ty)) ==> nx_wf(ne)
            && gcompiled(db, dom, rowf, Expr::Arith { op, kind, a: Box::new(ea), b: Box::new(eb) }, ne, ty),
{
    hide(eval_expr);
    let ghost e = Expr::Arith { op, kind, a: Box::new(ea), b: Box::new(eb) };
    match (kind, ta, tb) {
        (NumKind::Numeric, NTy::Num(sa), NTy::Num(sb)) => {
            match op {
                ArithOp::Mul => {
                    if sa > u32::MAX - sb {
                        return None;
                    }
                    let s = sa + sb;
                    let ne = NExpr::Mul(Box::new(na), Box::new(nb));
                    proof {
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                            eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(nval(NTy::Num(s), nx_spec(ne, tup)->Some_0)) by {
                            let ca = nx_spec(na, tup)->Some_0;
                            let cb = nx_spec(nb, tup)->Some_0;
                            lemma_eval_arith(db, rowf(tup), op, kind, ea, eb, nval(ta, ca), nval(tb, cb));
                            lemma_num_arith_ok(op, ca, sa as nat, cb, sb as nat, ca * cb, s as nat);
                        }
                    }
                    Some((ne, NTy::Num(s)))
                },
                _ => {
                    let s = if sa >= sb { sa } else { sb };
                    let fa = pow10_exec(s - sa)?;
                    let fb = pow10_exec(s - sb)?;
                    let xa = NExpr::Scale(Box::new(na), fa);
                    let xb = NExpr::Scale(Box::new(nb), fb);
                    let ne = match op { ArithOp::Add => NExpr::Add(Box::new(xa), Box::new(xb)), _ => NExpr::Sub(Box::new(xa), Box::new(xb)) };
                    proof {
                        assert(nx_wf(xa) && nx_wf(xb));
                        assert(nx_wf(ne));
                        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                            eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(nval(NTy::Num(s), nx_spec(ne, tup)->Some_0)) by {
                            assert(nx_spec(xa, tup) is Some && nx_spec(xb, tup) is Some);
                            let ca = nx_spec(na, tup)->Some_0;
                            let cb = nx_spec(nb, tup)->Some_0;
                            assert(max_nat(sa as nat, sb as nat) == s as nat);
                            assert(align(ca, sa as nat, s as nat) == ca * fa);
                            assert(align(cb, sb as nat, s as nat) == cb * fb);
                            lemma_eval_arith(db, rowf(tup), op, kind, ea, eb, nval(ta, ca), nval(tb, cb));
                            lemma_num_arith_ok(op, ca, sa as nat, cb, sb as nat, nx_spec(ne, tup)->Some_0, s as nat);
                        }
                    }
                    Some((ne, NTy::Num(s)))
                },
            }
        },
        (NumKind::Int4, NTy::Int, NTy::Int) | (NumKind::Int8, NTy::Int, NTy::Int) => {
            let ik = match kind { NumKind::Int8 => IntKind::Int8, _ => IntKind::Int4 };
            let inner = match op {
                ArithOp::Add => NExpr::Add(Box::new(na), Box::new(nb)),
                ArithOp::Sub => NExpr::Sub(Box::new(na), Box::new(nb)),
                ArithOp::Mul => NExpr::Mul(Box::new(na), Box::new(nb)),
            };
            let ne = NExpr::IntCheck(Box::new(inner), ik);
            proof {
                assert(nx_wf(inner));
                assert(nx_wf(ne));
                assert(ik == int_kind_of(kind));
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nx_spec(ne, tup) is Some implies
                    eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(nval(NTy::Int, nx_spec(ne, tup)->Some_0)) by {
                    assert(nx_spec(inner, tup) is Some);
                    let ca = nx_spec(na, tup)->Some_0;
                    let cb = nx_spec(nb, tup)->Some_0;
                    lemma_eval_arith(db, rowf(tup), op, kind, ea, eb, nval(ta, ca), nval(tb, cb));
                }
            }
            Some((ne, NTy::Int))
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- projected columns

pub open spec fn gleaf_ok<'a>(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, e: Expr, l: VLeaf<'a>) -> bool {
    forall|tup: Seq<u32>| dom(tup) && (#[trigger] vl_val(l, tup)) is Some ==>
        eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(vl_val(l, tup)->Some_0)
}

proof fn lemma_eval_year(db: Database, row: Row, args: Seq<EExpr>, d: int)
    requires
        args.len() == 1,
        eval_expr(db, row, view_expr(args[0])) == Ok::<Val, SqlError>(Val::Date(d - 10957)),
    ensures
        eval_expr(db, row, Expr::Call { f: ScalarFn::ExtractYear, args: view_exprs(args) })
            == Ok::<Val, SqlError>(Val::Num { coeff: year_of(d), scale: 0 }),
{
    let es = view_exprs(args);
    crate::exec::ast::lemma_view_exprs_index(args);
    let v = Val::Date(d - 10957);
    lemma_eval_exprs_empty(db, row);
    assert(es.drop_last() =~= Seq::<Expr>::empty());
    lemma_eval_exprs_step(db, row, es);
    assert(Seq::<Val>::empty().push(v) =~= seq![v]);
    assert(eval_exprs(db, row, es) == Ok::<Row, SqlError>(seq![v]));
}

fn int_arg(e: &EExpr) -> (r: Option<i64>)
    ensures r matches Some(v) ==> lit_val(view_lit(e->Lit_0)) == Ok::<Val, SqlError>(Val::Int(v as int)) && e is Lit,
{
    match e {
        EExpr::Lit(l) => match compile_lit(l) {
            Some((ne, ty)) => match ty {
                NTy::Int => match ne {
                    NExpr::Const(c) => {
                        if c < -0x8000_0000_0000_0000i128 || c > 0x7fff_ffff_ffff_ffffi128 {
                            return None;
                        }
                        Some(c as i64)
                    },
                    _ => None,
                },
                _ => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// The leaf of `SUBSTRING(column FROM constant [FOR constant])` over a flat text column leaf.
#[verifier::spinoff_prover]
fn sub_leaf_of<'a>(f: ScalarFn, args: &Vec<EExpr>, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<VLeaf<'a>>)
    requires leaves_ok(dom, rowf, lv@), f is Substring3 || f is Substring2,
    ensures r matches Some(l) ==> vl_wf(l) && gleaf_ok(db, dom, rowf, Expr::Call { f, args: view_exprs(args@) }, l),
{
    let three = match f { ScalarFn::Substring3 => true, _ => false };
    let arity: usize = if three { 3 } else { 2 };
    if args.len() != arity {
        return None;
    }
    let i = match &args[0] { EExpr::Col(i) => *i, _ => { return None; } };
    if i >= lv.len() {
        return None;
    }
    let (k, col, len) = match &lv[i] {
        VLeaf::Col { k, col, len } => (*k, tcol_copy(col), *len),
        _ => { return None; },
    };
    match &col {
        TCol::T64(_, _) | TCol::T32(_, _) | TCol::T64Z(_, _) => {},
        _ => { return None; },
    }
    let st = int_arg(&args[1])?;
    let mut ln: i64 = 0;
    let mut end: Option<i128> = None;
    if three {
        ln = int_arg(&args[2])?;
        if ln < 0 {
            return None;
        }
        let sum: i128 = st as i128 + ln as i128;
        end = if sum > 0x7fff_ffffi128 { None } else { Some(sum) };
    }
    let start: i128 = st as i128;
    learn_bytes_fit(&col);
    let l = VLeaf::Sub { k, col, len, start, end };
    proof {
        assert(vl_wf(lv@[i as int]));
        assert(oend_of(end) == crate::agent::expressions::text::like_and_substring::sub_end(three, st as int, ln as int));
        assert forall|tup: Seq<u32>| dom(tup) && (#[trigger] vl_val(l, tup)) is Some implies
            eval_expr(db, rowf(tup), Expr::Call { f, args: view_exprs(args@) }) == Ok::<Val, SqlError>(vl_val(l, tup)->Some_0) by {
            let id = tup[k as int] as int;
            assert(vl_val(lv@[i as int], tup) == Some(tcol_value(col, id)));
            lemma_text_rows_d(col, len as int, id);
            let x = tcol_value(col, id)->Text_0;
            assert(rowf(tup)[i as int] == Val::Text(x));
            assert(view_expr(args@[0]) == Expr::Col(i as nat));
            assert(eval_expr(db, rowf(tup), view_expr(args@[1])) == Ok::<Val, SqlError>(Val::Int(st as int)));
            if three {
                assert(eval_expr(db, rowf(tup), view_expr(args@[2])) == Ok::<Val, SqlError>(Val::Int(ln as int)));
            }
            crate::agent::expressions::text::like_and_substring::lemma_sub_eval(db, rowf(tup), f, three, args@, x, st as int, ln as int);
        }
    }
    Some(l)
}

/// `like_and_substring::oend`.
pub open spec fn oend_of(e: Option<i128>) -> Option<int> {
    crate::agent::expressions::text::like_and_substring::oend(e)
}

/// The leaf of a projected expression over the leaves of the rows: a column leaf itself, `EXTRACT(YEAR ..)` of a
/// date column, or a compiled integer / numeric expression (`VLeaf::No` otherwise).
pub fn compile_leaf<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: VLeaf<'a>)
    requires leaves_ok(dom, rowf, lv@),
    ensures vl_wf(r), gleaf_ok(db, dom, rowf, view_expr(*e), r),
{
    match e {
        EExpr::Col(i) => {
            if *i < lv.len() {
                let l = vl_clone(&lv[*i]);
                proof {
                    assert(vl_wf(lv@[*i as int]));
                    assert forall|tup: Seq<u32>| dom(tup) && (#[trigger] vl_val(l, tup)) is Some implies
                        eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(vl_val(l, tup)->Some_0) by {
                        assert(vl_val(lv@[*i as int], tup) is Some);
                    }
                }
                return l;
            }
        },
        EExpr::Call { f, args } => {
            match f {
                ScalarFn::ExtractYear => {
                    if args.len() == 1 {
                        match &args[0] {
                            EExpr::Col(i) => {
                                if *i < lv.len() {
                                    match &lv[*i] {
                                        VLeaf::Col { k, col, len } => match col {
                                            TCol::Date(v) => {
                                                let l = VLeaf::Year { k: *k, col: *v, len: *len };
                                                proof {
                                                    assert(vl_wf(lv@[*i as int]));
                                                    assert forall|tup: Seq<u32>| dom(tup) && (#[trigger] vl_val(l, tup)) is Some implies
                                                        eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(vl_val(l, tup)->Some_0) by {
                                                        let id = tup[*k as int] as int;
                                                        assert(vl_val(lv@[*i as int], tup) == Some(tcol_value(*col, id)));
                                                        assert(tcol_value(*col, id) == Val::Date(v@[id] as int - 10957));
                                                        assert(rowf(tup)[*i as int] == Val::Date(v@[id] as int - 10957));
                                                        assert(view_expr(args@[0]) == Expr::Col(*i as nat));
                                                        lemma_eval_year(db, rowf(tup), args@, v@[id] as int);
                                                    }
                                                }
                                                return l;
                                            },
                                            _ => {},
                                        },
                                        _ => {},
                                    }
                                }
                            },
                            _ => {},
                        }
                    }
                },
                ScalarFn::Substring3 | ScalarFn::Substring2 => {
                    match sub_leaf_of(*f, args, lv, Ghost(db), Ghost(dom), Ghost(rowf)) {
                        Some(l) => {
                            proof { assert(view_expr(*e) == Expr::Call { f: *f, args: view_exprs(args@) }); }
                            return l;
                        },
                        None => {},
                    }
                },
                _ => {},
            }
        },
        _ => {},
    }
    match compile_g(e, lv, Ghost(db), Ghost(dom), Ghost(rowf)) {
        Some((ne, ty)) => {
            let l = VLeaf::Num(ne, ty);
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && (#[trigger] vl_val(l, tup)) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(vl_val(l, tup)->Some_0) by {
                    assert(nx_spec(ne, tup) is Some);
                }
            }
            l
        },
        None => VLeaf::No,
    }
}


// ------------------------------------------------------------------------------------------- EXTRACT(YEAR) per row

/// The civil year of the stored date `x` (days since 1970), as `spec::datetime::civil_from_unix_days`
/// (`exec::datetime::civil_from_date_exec` in unsigned arithmetic: whole eras are added so that every division has
/// non-negative operands, `no_unwind`).
fn civil_year_nu(x: i32) -> (r: i64)
    ensures
        r as int == crate::spec::datetime::civil_from_unix_days(x as int).0,
    no_unwind
{
    let z1: i64 = x as i64 + 719468;
    // 146097 * 14700 days: every i32 day count is then non-negative
    let zs: u64 = (z1 + 2147625900) as u64;
    let eu: u64 = zs / 146097;
    let du: u64 = zs % 146097;
    let era: i64 = eu as i64 - 14700;
    let doe: i64 = du as i64;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(zs as int, 146097);
        assert(z1 == era * 146097 + doe) by (nonlinear_arith)
            requires zs as int == z1 + 2147625900, zs as int == 146097 * eu + du, era == eu - 14700, doe == du;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(z1 as int, 146097, era as int, doe as int);
    }
    assert(0 <= du < 146097);
    let yu: u64 = (du - du / 1460 + du / 36524 - du / 146096) / 365;
    assert(yu <= 400);
    let yoe: i64 = yu as i64;
    let y = yoe + era * 400;
    let q4: i64 = (yu / 4) as i64;
    let q100: i64 = (yu / 100) as i64;
    let doy = doe - (365 * yoe + q4 - q100);
    assert(-200000 <= doy <= 200000);
    // 153 * 6536: the dividend is then non-negative
    let t: i64 = 5 * doy + 2 + 1000008;
    let tu: u64 = t as u64;
    let mq: u64 = tu / 153;
    let mr: u64 = tu % 153;
    let mp: i64 = mq as i64 - 6536;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(tu as int, 153);
        assert(5 * doy + 2 == mp * 153 + mr) by (nonlinear_arith)
            requires tu as int == 5 * doy + 2 + 1000008, tu as int == 153 * mq + mr, mp == mq - 6536;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(5 * doy + 2, 153, mp as int, mr as int);
    }
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    if m <= 2 { y + 1 } else { y }
}

pub fn year_nu(x: i32) -> (r: i128)
    ensures r as int == year_of(x as int),
    no_unwind
{
    let y = civil_year_nu(x);
    proof {
        assert(crate::spec::datetime::civil_from_date(x as int - 10957)
            == crate::spec::datetime::civil_from_unix_days(x as int));
    }
    if y > 0 { y as i128 } else { y as i128 - 1 }
}


// ------------------------------------------------------------------------------------------- conditions

/// A test of a text row's bytes.
pub enum TPred {
    Eq(Vec<u8>),
    Ne(Vec<u8>),
    Like(LikePattern),
}

pub open spec fn tp_spec(t: TPred, s: Seq<u8>) -> bool {
    match t {
        TPred::Eq(l) => s == l@,
        TPred::Ne(l) => s != l@,
        TPred::Like(lp) => like_truth(lp, s),
    }
}

pub open spec fn tp_wf(t: TPred) -> bool {
    match t {
        TPred::Like(lp) => like_pattern_wf(lp),
        _ => true,
    }
}

/// A flat text column (any stored layout but dictionaries).
pub open spec fn flat_text(c: TCol) -> bool {
    c is T64 || c is T32 || c is T64Z
}

pub open spec fn bytes_fit(c: TCol) -> bool {
    match c {
        TCol::T64(o, b) => b@.len() <= usize::MAX,
        TCol::T32(o, b) => b@.len() <= usize::MAX,
        TCol::T64Z(o, b) => b@.len() <= usize::MAX,
        TCol::Dict { codes, offs, bytes } => bytes@.len() <= usize::MAX,
        _ => true,
    }
}

pub fn learn_bytes_fit(c: &TCol)
    ensures bytes_fit(*c),
{
    match c {
        TCol::T64(o, b) => { let _l = b.len(); },
        TCol::T32(o, b) => { let _l = b.len(); },
        TCol::T64Z(o, b) => { let _l = b.len(); },
        TCol::Dict { codes, offs, bytes } => { let _l = bytes.len(); },
        _ => {},
    }
}

/// A compiled condition of two truth values (its leaves never meet NULL).
pub enum NCond {
    Const(bool),
    /// `cmp_holds(op, sign(a - b))` of two compiled values of one type (numerics at one scale).
    Cmp { op: CmpOp, a: NExpr, b: NExpr },
    /// A truth per dictionary code of input `k`'s column (`len` rows).
    Codes { k: usize, codes: &'static [u8], len: usize, tab: Vec<bool> },
    /// A test of the bytes of a flat text column of input `k` (`len` rows).
    Txt { k: usize, col: TCol, len: usize, tp: TPred },
    And(Box<NCond>, Box<NCond>),
    Or(Box<NCond>, Box<NCond>),
    Not(Box<NCond>),
}

/// The truth of a compiled condition on a tuple (`None`: an id out of range or a value that does not exist).
pub open spec fn nc_spec(c: NCond, tup: Seq<u32>) -> Option<bool>
    decreases c,
{
    match c {
        NCond::Const(b) => Some(b),
        NCond::Cmp { op, a, b } => match (nx_spec(a, tup), nx_spec(b, tup)) {
            (Some(x), Some(y)) => Some(cmp_holds(op, sign(x - y))),
            _ => None,
        },
        NCond::Codes { k, codes, len, tab } =>
            if k < tup.len() && (tup[k as int] as int) < len { Some(tab@[codes@[tup[k as int] as int] as int]) } else { None },
        NCond::Txt { k, col, len, tp } =>
            if k < tup.len() && (tup[k as int] as int) < len && tcol_value(col, tup[k as int] as int) is Text {
                Some(tp_spec(tp, tcol_value(col, tup[k as int] as int)->Text_0))
            } else {
                None
            },
        NCond::And(a, b) => match (nc_spec(*a, tup), nc_spec(*b, tup)) {
            (Some(x), Some(y)) => Some(x && y),
            _ => None,
        },
        NCond::Or(a, b) => match (nc_spec(*a, tup), nc_spec(*b, tup)) {
            (Some(x), Some(y)) => Some(x || y),
            _ => None,
        },
        NCond::Not(a) => match nc_spec(*a, tup) {
            Some(x) => Some(!x),
            None => None,
        },
    }
}

pub open spec fn nc_wf(c: NCond) -> bool
    decreases c,
{
    match c {
        NCond::Const(_) => true,
        NCond::Cmp { op, a, b } => nx_wf(a) && nx_wf(b),
        NCond::Codes { k, codes, len, tab } =>
            codes@.len() == len && forall|j: int| 0 <= j < len ==> (#[trigger] codes@[j] as int) < tab@.len(),
        NCond::Txt { k, col, len, tp } => tcol_wf(col, len as int) && flat_text(col) && bytes_fit(col) && tp_wf(tp),
        NCond::And(a, b) => nc_wf(*a) && nc_wf(*b),
        NCond::Or(a, b) => nc_wf(*a) && nc_wf(*b),
        NCond::Not(a) => nc_wf(*a),
    }
}

pub fn txt_bounds_nu(col: &TCol, j: usize, Ghost(n): Ghost<int>) -> (r: Option<(&'static [u8], usize, usize)>)
    requires tcol_wf(*col, n), bytes_fit(*col), (j as int) < n,
    ensures
        r matches Some((b, lo, hi)) ==> lo <= hi <= b@.len() && tcol_value(*col, j as int) == Val::Text(b@.subrange(lo as int, hi as int)),
    no_unwind
{
    match col {
        TCol::T64(o, b) => {
            proof {
                assert(0 <= o@[0]);
                assert(o@[0] <= o@[j as int]);
                assert(o@[j as int] <= o@[j + 1]);
                assert(o@[j + 1] <= o@[o@.len() - 1]);
            }
            let base = o[0];
            let lo = (o[j] - base) as usize;
            let hi = (o[j + 1] - base) as usize;
            Some((*b, lo, hi))
        },
        TCol::T32(o, b) => {
            proof {
                assert(o@[j as int] <= o@[j + 1] <= b@.len());
            }
            Some((*b, o[j] as usize, o[j + 1] as usize))
        },
        TCol::T64Z(o, b) => {
            proof {
                assert(0 <= o@[j as int] <= o@[j + 1] <= b@.len());
            }
            Some((*b, o[j] as usize, o[j + 1] as usize))
        },
        _ => None,
    }
}

pub fn range_eq_nu(b: &[u8], lo: usize, hi: usize, c: &Vec<u8>) -> (r: bool)
    requires lo <= hi <= b@.len(),
    ensures r == (b@.subrange(lo as int, hi as int) == c@),
    no_unwind
{
    let n = c.len();
    if hi - lo != n {
        proof {
            if b@.subrange(lo as int, hi as int) == c@ {
                assert(b@.subrange(lo as int, hi as int).len() == hi - lo);
            }
        }
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            lo <= hi <= b@.len(),
            hi - lo == n,
            n == c@.len(),
            i <= n,
            forall|q: int| 0 <= q < i ==> #[trigger] b@[lo + q] == c@[q],
        decreases n - i,
    {
        if b[lo + i] != c[i] {
            proof {
                assert(b@.subrange(lo as int, hi as int)[i as int] == b@[lo + i]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] b@.subrange(lo as int, hi as int)[q] == c@[q] by {
            assert(b@[lo + q] == c@[q]);
        }
        assert(b@.subrange(lo as int, hi as int) =~= c@);
    }
    true
}

/// `nc_spec`, executable (`None` may also stand for a row outside the LIKE fast path).
pub fn nc_eval(c: &NCond, tup: &Vec<u32>) -> (r: Option<bool>)
    requires nc_wf(*c),
    ensures r matches Some(b) ==> nc_spec(*c, tup@) == Some(b),
    decreases c,
    no_unwind
{
    match c {
        NCond::Const(b) => Some(*b),
        NCond::Cmp { op, a, b } => {
            let x = nx_eval(a, tup)?;
            let y = nx_eval(b, tup)?;
            let o: i8 = if x < y { -1 } else if x == y { 0 } else { 1 };
            let h = match op {
                CmpOp::Eq => o == 0,
                CmpOp::Ne => o != 0,
                CmpOp::Lt => o < 0,
                CmpOp::Le => o <= 0,
                CmpOp::Gt => o > 0,
                CmpOp::Ge => o >= 0,
            };
            Some(h)
        },
        NCond::Codes { k, codes, len, tab } => {
            if *k >= tup.len() {
                return None;
            }
            let id = tup[*k] as usize;
            if id >= *len {
                return None;
            }
            let d = codes[id] as usize;
            Some(tab[d])
        },
        NCond::Txt { k, col, len, tp } => {
            if *k >= tup.len() {
                return None;
            }
            let id = tup[*k] as usize;
            if id >= *len {
                return None;
            }
            let (b, lo, hi) = txt_bounds_nu(col, id, Ghost(*len as int))?;
            match tp {
                TPred::Eq(l) => Some(range_eq_nu(b, lo, hi, l)),
                TPred::Ne(l) => Some(!range_eq_nu(b, lo, hi, l)),
                TPred::Like(lp) => like_range(lp, b, lo, hi),
            }
        },
        NCond::And(a, b) => {
            let x = nc_eval(a, tup)?;
            let y = nc_eval(b, tup)?;
            Some(x && y)
        },
        NCond::Or(a, b) => {
            let x = nc_eval(a, tup)?;
            let y = nc_eval(b, tup)?;
            Some(x || y)
        },
        NCond::Not(a) => {
            let x = nc_eval(a, tup)?;
            Some(!x)
        },
    }
}

pub open spec fn ccompiled(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: Pred, c: NCond) -> bool {
    forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some ==>
        eval_pred(db, rowf(tup), p) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0))
}

/// The constant value of an expression (a literal, or a constant leaf).
fn const_sval<'a, 'c>(e: &'c EExpr, lv: &'c Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<SVal<'c>>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(v) ==> forall|tup: Seq<u32>| dom(tup) ==> #[trigger] eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(v@),
{
    match e {
        EExpr::Lit(l) => match l {
            ELiteral::Text(b) => {
                let v = SVal::Text(b.as_slice());
                proof {
                    assert forall|tup: Seq<u32>| dom(tup) implies #[trigger] eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(v@) by {}
                }
                Some(v)
            },
            _ => None,
        },
        EExpr::Col(i) => {
            if *i >= lv.len() {
                return None;
            }
            match &lv[*i] {
                VLeaf::Const(v) => {
                    let w: SVal<'c> = *v;
                    proof {
                        assert forall|tup: Seq<u32>| dom(tup) implies #[trigger] eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(w@) by {
                            assert(vl_val(lv@[*i as int], tup) == Some(w@));
                        }
                    }
                    Some(w)
                },
                _ => None,
            }
        },
        _ => None,
    }
}

pub fn bytes_vec(b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == b@,
{
    let n = b.len();
    let mut out: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == b@.len(), i <= n, out@ == b@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(b[i]);
        i = i + 1;
        proof {
            assert(out@ =~= b@.subrange(0, i as int));
        }
    }
    proof {
        assert(b@.subrange(0, n as int) =~= b@);
    }
    out
}

pub open spec fn text_leaf<'a>(l: VLeaf<'a>) -> bool {
    l matches VLeaf::Col { k, col, len } && (flat_text(col) || col is Dict)
}

fn dict_cmp_tab(op: CmpOp, offs: &'static [u32], bytes: &'static [u8], lit: &[u8]) -> (r: Option<Vec<bool>>)
    requires
        1 <= offs@.len(),
        forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
    ensures
        r matches Some(tab) ==> tab@.len() == offs@.len() - 1
            && forall|e: int| 0 <= e < offs@.len() - 1 ==> cmp_truth(op, Val::Text(bytes@.subrange(offs@[e] as int, offs@[e + 1] as int)), Val::Text(lit@))
                == Ok::<Truth, SqlError>(truth_of(#[trigger] tab@[e])),
{
    let nd = offs.len() - 1;
    let _bl = bytes.len();
    let mut tab: Vec<bool> = Vec::with_capacity(nd);
    let mut d: usize = 0;
    while d < nd
        invariant
            1 <= offs@.len(),
            forall|e: int| 0 <= e < offs@.len() - 1 ==> #[trigger] offs@[e] <= offs@[e + 1] <= bytes@.len(),
            nd == offs@.len() - 1,
            d <= nd,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> cmp_truth(op, Val::Text(bytes@.subrange(offs@[e] as int, offs@[e + 1] as int)), Val::Text(lit@))
                == Ok::<Truth, SqlError>(truth_of(#[trigger] tab@[e])),
        decreases nd - d,
    {
        proof {
            assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
        }
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let ent = vstd::slice::slice_subrange(bytes, lo, hi);
        match cmp_truth_sval(op, SVal::Text(ent), SVal::Text(lit)) {
            Ok(Truth::True) => { tab.push(true); },
            Ok(Truth::False) => { tab.push(false); },
            _ => { return None; },
        }
        d = d + 1;
    }
    Some(tab)
}

fn dict_like_tab(lp: &LikePattern, offs: &'static [u32], bytes: &'static [u8]) -> (r: Option<Vec<bool>>)
    requires
        like_pattern_wf(*lp),
        1 <= offs@.len(),
        forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
    ensures
        r matches Some(tab) ==> tab@.len() == offs@.len() - 1
            && forall|e: int| 0 <= e < offs@.len() - 1 ==> #[trigger] tab@[e]
                == like_truth(*lp, bytes@.subrange(offs@[e] as int, offs@[e + 1] as int)),
{
    let nd = offs.len() - 1;
    let _bl = bytes.len();
    let mut tab: Vec<bool> = Vec::with_capacity(nd);
    let mut d: usize = 0;
    while d < nd
        invariant
            like_pattern_wf(*lp),
            1 <= offs@.len(),
            forall|e: int| 0 <= e < offs@.len() - 1 ==> #[trigger] offs@[e] <= offs@[e + 1] <= bytes@.len(),
            nd == offs@.len() - 1,
            d <= nd,
            tab@.len() == d,
            forall|e: int| 0 <= e < d ==> #[trigger] tab@[e]
                == like_truth(*lp, bytes@.subrange(offs@[e] as int, offs@[e + 1] as int)),
        decreases nd - d,
    {
        proof {
            assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len());
        }
        let lo = offs[d] as usize;
        let hi = offs[d + 1] as usize;
        let m = like_range(lp, bytes, lo, hi)?;
        tab.push(m);
        d = d + 1;
    }
    Some(tab)
}

/// A comparison of a text column leaf with a text constant `lit` (`=`/`<>` on flat text, every operator on a
/// dictionary column).
fn text_cmp_cond<'a>(op: CmpOp, l: &VLeaf<'a>, lit: &[u8]) -> (r: Option<NCond>)
    requires vl_wf(*l), text_leaf(*l),
    ensures
        r matches Some(c) ==> nc_wf(c) && forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some ==>
            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
            && cmp_truth(op, vl_val(*l, tup)->Some_0, Val::Text(lit@)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)),
{
    match l {
        VLeaf::Col { k, col, len } => {
            match col {
                TCol::Dict { codes, offs, bytes } => {
                    let nd = offs.len() - 1;
                    proof {
                        assert(tcol_wf(*col, *len as int));
                    }
                    let tab = dict_cmp_tab(op, *offs, *bytes, lit)?;
                    let c = NCond::Codes { k: *k, codes: *codes, len: *len, tab };
                    proof {
                        assert forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some implies
                            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
                            && cmp_truth(op, vl_val(*l, tup)->Some_0, Val::Text(lit@)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                            let j = tup[*k as int] as int;
                            let e = codes@[j] as int;
                            assert(e < nd);
                        }
                    }
                    Some(c)
                },
                _ => {
                    let tp = match op {
                        CmpOp::Eq => TPred::Eq(bytes_vec(lit)),
                        CmpOp::Ne => TPred::Ne(bytes_vec(lit)),
                        _ => { return None; },
                    };
                    learn_bytes_fit(col);
                    let c = NCond::Txt { k: *k, col: tcol_copy(col), len: *len, tp };
                    proof {
                        assert forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some implies
                            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
                            && cmp_truth(op, vl_val(*l, tup)->Some_0, Val::Text(lit@)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                            let s = tcol_value(*col, tup[*k as int] as int)->Text_0;
                            crate::bridge::equality::lemma_lex_cmp_zero(s, lit@);
                        }
                    }
                    Some(c)
                },
            }
        },
        _ => None,
    }
}

fn text_like_cond<'a>(l: &VLeaf<'a>, lp: LikePattern) -> (r: Option<NCond>)
    requires vl_wf(*l), text_leaf(*l), like_pattern_wf(lp),
    ensures
        r matches Some(c) ==> nc_wf(c) && forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some ==>
            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
            && nc_spec(c, tup)->Some_0 == like_truth(lp, vl_val(*l, tup)->Some_0->Text_0),
{
    match l {
        VLeaf::Col { k, col, len } => {
            match col {
                TCol::Dict { codes, offs, bytes } => {
                    let nd = offs.len() - 1;
                    proof {
                        assert(tcol_wf(*col, *len as int));
                    }
                    let tab = dict_like_tab(&lp, *offs, *bytes)?;
                    let c = NCond::Codes { k: *k, codes: *codes, len: *len, tab };
                    proof {
                        assert forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some implies
                            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
                            && nc_spec(c, tup)->Some_0 == like_truth(lp, vl_val(*l, tup)->Some_0->Text_0) by {
                            let j = tup[*k as int] as int;
                            let e = codes@[j] as int;
                            assert(e < nd);
                        }
                    }
                    Some(c)
                },
                _ => {
                    let ghost lpg = lp;
                    learn_bytes_fit(col);
                    let c = NCond::Txt { k: *k, col: tcol_copy(col), len: *len, tp: TPred::Like(lp) };
                    proof {
                        assert forall|tup: Seq<u32>| #[trigger] nc_spec(c, tup) is Some implies
                            vl_val(*l, tup) is Some && vl_val(*l, tup)->Some_0 is Text
                            && nc_spec(c, tup)->Some_0 == like_truth(lpg, vl_val(*l, tup)->Some_0->Text_0) by {
                        }
                    }
                    Some(c)
                },
            }
        },
        _ => None,
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_like_eval_row(db: Database, row: Row, args: Seq<EExpr>, x: Val, pv: Val, ev: Val)
    requires
        args.len() == 3,
        eval_expr(db, row, view_expr(args[0])) == Ok::<Val, SqlError>(x),
        eval_expr(db, row, view_expr(args[1])) == Ok::<Val, SqlError>(pv),
        eval_expr(db, row, view_expr(args[2])) == Ok::<Val, SqlError>(ev),
    ensures
        eval_pred(db, row, Pred::OfBool(Expr::Call { f: ScalarFn::Like, args: view_exprs(args) }))
            == truth_res(like_value(x, pv, ev)),
{
    let es = view_exprs(args);
    crate::exec::ast::lemma_view_exprs_index(args);
    lemma_eval_exprs3(db, row, es, x, pv, ev);
    let vs = seq![x, pv, ev];
    assert(vs[0] == x && vs[1] == pv && vs[2] == ev);
    let call = Expr::Call { f: ScalarFn::Like, args: es };
    assert(eval_exprs(db, row, es) == Ok::<Row, SqlError>(vs));
    assert(crate::spec::fns::apply_fn(ScalarFn::Like, vs) == like_value(x, pv, ev));
    assert(eval_expr(db, row, call) == crate::spec::fns::apply_fn(ScalarFn::Like, vs));
    assert(eval_pred(db, row, Pred::OfBool(call)) == truth_res(eval_expr(db, row, call)));
}

pub open spec fn truth_res(r: Result<Val, SqlError>) -> Result<Truth, SqlError> {
    match r {
        Ok(v) => truth_of_val(v),
        Err(err) => Err(err),
    }
}

fn text_leaf_at<'a>(lv: &Vec<VLeaf<'a>>, i: usize) -> (r: bool)
    ensures r ==> i < lv@.len() && text_leaf(lv@[i as int]),
{
    if i >= lv.len() {
        return false;
    }
    match &lv[i] {
        VLeaf::Col { k, col, len } => match col {
            TCol::T64(_, _) | TCol::T32(_, _) | TCol::T64Z(_, _) | TCol::Dict { .. } => true,
            _ => false,
        },
        _ => false,
    }
}

#[verifier::spinoff_prover]
fn text_cmp<'a>(op: CmpOp, a: &EExpr, b: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<NCond>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(c) ==> nc_wf(c) && ccompiled(db, dom, rowf, Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) }, c),
{
    hide(eval_pred);
    let i = match a {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    if !text_leaf_at(lv, i) {
        return None;
    }
    proof {
        assert(vl_wf(lv@[i as int]));
    }
    let cv = const_sval(b, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let lit = match cv {
        SVal::Text(x) => x,
        _ => { return None; },
    };
    let c = text_cmp_cond(op, &lv[i], lit)?;
    proof {
        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
            eval_pred(db, rowf(tup), Pred::Cmp { op, a: view_expr(*a), b: view_expr(*b) })
                == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
            assert(vl_val(lv@[i as int], tup) is Some);
            assert(eval_expr(db, rowf(tup), view_expr(*b)) == Ok::<Val, SqlError>(cv@));
            assert(rowf(tup)[i as int] == vl_val(lv@[i as int], tup)->Some_0);
            assert(view_expr(*a) == Expr::Col(i as nat));
            assert(eval_expr(db, rowf(tup), view_expr(*a)) == Ok::<Val, SqlError>(vl_val(lv@[i as int], tup)->Some_0));
            lemma_eval_cmp(db, rowf(tup), op, view_expr(*a), view_expr(*b), vl_val(lv@[i as int], tup)->Some_0, cv@);
        }
    }
    Some(c)
}

/// A comparison of two compiled values of one type (numerics aligned to the larger scale).
#[verifier::spinoff_prover]
fn num_cmp_cond(op: CmpOp, na: NExpr, ta: NTy, nb: NExpr, tb: NTy, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(ea): Ghost<Expr>,
    Ghost(eb): Ghost<Expr>) -> (r: Option<NCond>)
    requires
        nx_wf(na), nx_wf(nb),
        gcompiled(db, dom, rowf, ea, na, ta),
        gcompiled(db, dom, rowf, eb, nb, tb),
    ensures r matches Some(c) ==> nc_wf(c) && ccompiled(db, dom, rowf, Pred::Cmp { op, a: ea, b: eb }, c),
{
    hide(eval_expr);
    hide(eval_pred);
    let ghost pr = Pred::Cmp { op, a: ea, b: eb };
    match (ta, tb) {
        (NTy::Int, NTy::Int) => {
            let c = NCond::Cmp { op, a: na, b: nb };
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
                    eval_pred(db, rowf(tup), pr) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                    assert(nx_spec(na, tup) is Some && nx_spec(nb, tup) is Some);
                    let ca = nx_spec(na, tup)->Some_0;
                    let cb = nx_spec(nb, tup)->Some_0;
                    assert(eval_expr(db, rowf(tup), ea) == Ok::<Val, SqlError>(Val::Int(ca)));
                    assert(eval_expr(db, rowf(tup), eb) == Ok::<Val, SqlError>(Val::Int(cb)));
                    lemma_eval_cmp(db, rowf(tup), op, ea, eb, Val::Int(ca), Val::Int(cb));
                }
            }
            Some(c)
        },
        (NTy::Num(sa), NTy::Num(sb)) => {
            let s = if sa >= sb { sa } else { sb };
            let fa = pow10_exec(s - sa)?;
            let fb = pow10_exec(s - sb)?;
            let xa = NExpr::Scale(Box::new(na), fa);
            let xb = NExpr::Scale(Box::new(nb), fb);
            let c = NCond::Cmp { op, a: xa, b: xb };
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
                    eval_pred(db, rowf(tup), pr) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                    assert(nx_spec(xa, tup) is Some && nx_spec(xb, tup) is Some);
                    assert(nx_spec(na, tup) is Some && nx_spec(nb, tup) is Some);
                    let ca = nx_spec(na, tup)->Some_0;
                    let cb = nx_spec(nb, tup)->Some_0;
                    assert(eval_expr(db, rowf(tup), ea) == Ok::<Val, SqlError>(Val::Num { coeff: ca, scale: sa as nat }));
                    assert(eval_expr(db, rowf(tup), eb) == Ok::<Val, SqlError>(Val::Num { coeff: cb, scale: sb as nat }));
                    assert(max_nat(sa as nat, sb as nat) == s as nat);
                    assert(align(ca, sa as nat, s as nat) == ca * fa);
                    assert(align(cb, sb as nat, s as nat) == cb * fb);
                    assert(nx_spec(xa, tup) == Some(ca * fa));
                    assert(nx_spec(xb, tup) == Some(cb * fb));
                    lemma_eval_cmp(db, rowf(tup), op, ea, eb, Val::Num { coeff: ca, scale: sa as nat }, Val::Num { coeff: cb, scale: sb as nat });
                }
            }
            Some(c)
        },
        _ => None,
    }
}

/// `OfBool(LIKE(text column of the rows, constant pattern, constant escape))`.
#[verifier::spinoff_prover]
fn like_cond<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<NCond>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(c) ==> nc_wf(c) && ccompiled(db, dom, rowf, Pred::OfBool(view_expr(*e)), c),
{
    let args = match e {
        EExpr::Call { f, args } => {
            match f {
                ScalarFn::Like => {},
                _ => { return None; },
            }
            args
        },
        _ => { return None; },
    };
    if args.len() != 3 {
        return None;
    }
    let i = match &args[0] {
        EExpr::Col(i) => *i,
        _ => { return None; },
    };
    if !text_leaf_at(lv, i) {
        return None;
    }
    proof {
        assert(vl_wf(lv@[i as int]));
    }
    let pv = const_sval(&args[1], lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let ev = const_sval(&args[2], lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (pb, eb) = match (pv, ev) {
        (SVal::Text(pb), SVal::Text(eb)) => (pb, eb),
        _ => { return None; },
    };
    let lp = like_compile(pb, eb)?;
    let ghost lpg = lp;
    let c = text_like_cond(&lv[i], lp)?;
    proof {
        assert(view_expr(*e) == Expr::Call { f: ScalarFn::Like, args: view_exprs(args@) });
        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
            eval_pred(db, rowf(tup), Pred::OfBool(view_expr(*e))) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
            assert(vl_val(lv@[i as int], tup) is Some);
            let x = vl_val(lv@[i as int], tup)->Some_0;
            assert(rowf(tup)[i as int] == x);
            assert(view_expr(args@[0]) == Expr::Col(i as nat));
            assert(eval_expr(db, rowf(tup), view_expr(args@[0])) == Ok::<Val, SqlError>(x));
            assert(eval_expr(db, rowf(tup), view_expr(args@[1])) == Ok::<Val, SqlError>(pv@));
            assert(eval_expr(db, rowf(tup), view_expr(args@[2])) == Ok::<Val, SqlError>(ev@));
            lemma_like_eval_row(db, rowf(tup), args@, x, pv@, ev@);
            assert(like_value(Val::Text(x->Text_0), pv@, ev@) == Ok::<Val, SqlError>(Val::Bool(like_truth(lpg, x->Text_0))));
        }
    }
    Some(c)
}

pub fn compile_cond<'a>(p: &EPred, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<NCond>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(c) ==> nc_wf(c) && ccompiled(db, dom, rowf, view_pred(*p), c),
    decreases p,
{
    match p {
        EPred::Cmp { op, a, b } => {
            match text_cmp(*op, a, b, lv, Ghost(db), Ghost(dom), Ghost(rowf)) {
                Some(c) => { return Some(c); },
                None => {},
            }
            let (na, ta) = compile_g(a, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let (nb, tb) = compile_g(b, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            num_cmp_cond(*op, na, ta, nb, tb, Ghost(db), Ghost(dom), Ghost(rowf), Ghost(view_expr(*a)), Ghost(view_expr(*b)))
        },
        EPred::OfBool(e) => like_cond(e, lv, Ghost(db), Ghost(dom), Ghost(rowf)),
        EPred::And(a, b) => {
            let ca = compile_cond(a, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let cb = compile_cond(b, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let c = NCond::And(Box::new(ca), Box::new(cb));
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
                    eval_pred(db, rowf(tup), view_pred(*p)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                    assert(nc_spec(ca, tup) is Some && nc_spec(cb, tup) is Some);
                }
            }
            Some(c)
        },
        EPred::Or(a, b) => {
            let ca = compile_cond(a, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let cb = compile_cond(b, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let c = NCond::Or(Box::new(ca), Box::new(cb));
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
                    eval_pred(db, rowf(tup), view_pred(*p)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                    assert(nc_spec(ca, tup) is Some && nc_spec(cb, tup) is Some);
                }
            }
            Some(c)
        },
        EPred::Not(a) => {
            let ca = compile_cond(a, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let c = NCond::Not(Box::new(ca));
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] nc_spec(c, tup) is Some implies
                    eval_pred(db, rowf(tup), view_pred(*p)) == Ok::<Truth, SqlError>(truth_of(nc_spec(c, tup)->Some_0)) by {
                    assert(nc_spec(ca, tup) is Some);
                }
            }
            Some(c)
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- CASE values

/// A compiled value expression with `CASE WHEN .. THEN .. ELSE .. END`: each branch a compiled tree of its own type
/// (numeric branches may have different scales: the value of a row carries its branch's type).
pub enum AExpr {
    N(NExpr, NTy),
    Case(NCond, Box<AExpr>, Box<AExpr>),
}

/// The coefficient and type of the value on a tuple (`None`: no value).
pub open spec fn ax_spec(a: AExpr, tup: Seq<u32>) -> Option<(int, NTy)>
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => match nx_spec(ne, tup) {
            Some(c) => Some((c, ty)),
            None => None,
        },
        AExpr::Case(c, x, y) => match nc_spec(c, tup) {
            Some(true) => ax_spec(*x, tup),
            Some(false) => ax_spec(*y, tup),
            None => None,
        },
    }
}

pub open spec fn ax_wf(a: AExpr) -> bool
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => nx_wf(ne),
        AExpr::Case(c, x, y) => nc_wf(c) && ax_wf(*x) && ax_wf(*y),
    }
}

/// Every branch is an integer (`num == false`), or every branch a numeric of scale at most `s` (`num`).
pub open spec fn ax_typed(a: AExpr, num: bool, s: nat) -> bool
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => match ty {
            NTy::Int => !num,
            NTy::Num(sc) => num && sc <= s,
        },
        AExpr::Case(c, x, y) => ax_typed(*x, num, s) && ax_typed(*y, num, s),
    }
}

pub proof fn lemma_ax_typed(a: AExpr, num: bool, s: nat, tup: Seq<u32>)
    requires ax_typed(a, num, s), ax_spec(a, tup) is Some,
    ensures
        match ax_spec(a, tup)->Some_0.1 {
            NTy::Int => !num,
            NTy::Num(sc) => num && sc <= s,
        },
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => {},
        AExpr::Case(c, x, y) => {
            if nc_spec(c, tup) == Some(true) {
                lemma_ax_typed(*x, num, s, tup);
            } else {
                lemma_ax_typed(*y, num, s, tup);
            }
        },
    }
}

/// The branch typing of a compiled value: `(num, largest scale)` (`None`: integer and numeric branches mixed, or a
/// scale past `u32`).
pub fn ax_type(a: &AExpr) -> (r: Option<(bool, u32)>)
    ensures r matches Some((num, s)) ==> ax_typed(*a, num, s as nat),
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => match ty {
            NTy::Int => Some((false, 0)),
            NTy::Num(sc) => Some((true, *sc)),
        },
        AExpr::Case(c, x, y) => {
            let (nx, sx) = ax_type(x)?;
            let (ny, sy) = ax_type(y)?;
            if nx != ny {
                return None;
            }
            let s = if sx >= sy { sx } else { sy };
            proof {
                lemma_typed_mono(**x, nx, sx as nat, s as nat);
                lemma_typed_mono(**y, ny, sy as nat, s as nat);
            }
            Some((nx, s))
        },
    }
}

pub proof fn lemma_typed_mono(a: AExpr, num: bool, s: nat, t: nat)
    requires ax_typed(a, num, s), s <= t,
    ensures ax_typed(a, num, t),
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => {},
        AExpr::Case(c, x, y) => {
            lemma_typed_mono(*x, num, s, t);
            lemma_typed_mono(*y, num, s, t);
        },
    }
}

pub open spec fn acompiled(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, e: Expr, a: AExpr) -> bool {
    forall|tup: Seq<u32>| dom(tup) && #[trigger] ax_spec(a, tup) is Some ==>
        eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(nval(ax_spec(a, tup)->Some_0.1, ax_spec(a, tup)->Some_0.0))
}

pub fn compile_aexpr<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<AExpr>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(a) ==> ax_wf(a) && acompiled(db, dom, rowf, view_expr(*e), a),
    decreases e,
{
    match e {
        EExpr::If { cond, then_e, else_e } => {
            let c = compile_cond(cond, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let x = compile_aexpr(then_e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let y = compile_aexpr(else_e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let a = AExpr::Case(c, Box::new(x), Box::new(y));
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] ax_spec(a, tup) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(ax_spec(a, tup)->Some_0.1, ax_spec(a, tup)->Some_0.0)) by {
                    assert(nc_spec(c, tup) is Some);
                    if nc_spec(c, tup) == Some(true) {
                        assert(ax_spec(x, tup) is Some);
                    } else {
                        assert(ax_spec(y, tup) is Some);
                    }
                }
            }
            Some(a)
        },
        _ => {
            let (ne, ty) = compile_g(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let a = AExpr::N(ne, ty);
            proof {
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] ax_spec(a, tup) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(nval(ax_spec(a, tup)->Some_0.1, ax_spec(a, tup)->Some_0.0)) by {
                    assert(nx_spec(ne, tup) is Some);
                }
            }
            Some(a)
        },
    }
}

/// Binary operation `op` (0: `+`, 1: `-`, 2: `*`).
pub open spec fn bop(op: u8, x: int, y: int) -> int {
    if op == 0 { x + y } else if op == 1 { x - y } else { x * y }
}

pub open spec fn bin_of(e: NExpr, op: u8, a: NExpr, c: NExpr) -> bool {
    match e {
        NExpr::Add(x, y) => op == 0 && *x == a && *y == c,
        NExpr::Sub(x, y) => op == 1 && *x == a && *y == c,
        NExpr::Mul(x, y) => op == 2 && *x == a && *y == c,
        _ => false,
    }
}

pub proof fn lemma_text_rows_d(col: TCol, n: int, j: int)
    requires tcol_wf(col, n), flat_text(col) || col is Dict, 0 <= j < n,
    ensures tcol_value(col, j) is Text,
{
}

} // verus!
