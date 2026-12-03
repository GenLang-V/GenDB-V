//! Parallel dense GROUP BY and aggregation with computed keys and arguments, over the tuple list of a FROM block or
//! through a SELECT list over it (`GroupBy(keys, aggs, Project(exprs, block))` without materializing the projection):
//! the keys and aggregate arguments are compiled over column leaves (`compiled_expressions::VLeaf`: outer constants, stored columns,
//! compiled values, `EXTRACT(YEAR ..)`), so a key may be an expression the plain-column paths do not take (a year of a
//! date, a projected expression) and an argument may hold `CASE` (`compiled_expressions::AExpr`, branches of different numeric
//! scales included).
//!
//! Every key maps a tuple to a key integer (`key_expressions::KFn`: a compiled integer or numeric value, a stored date, a year, a
//! dictionary code of a dictionary with distinct entries, or the row id of a small input whose key column has distinct
//! values); a key's digit is its integer minus the smallest one (found by a parallel pre-pass for value keys), and the
//! digits give a tuple's dense group index (`gidx`, Horner encoding `enc`). Distinct groups have distinct key rows:
//! each key's decoded value (`kf_dec`) determines its integer, and one key position has one type tag, so SQL "not
//! distinct" is equality (`lemma_kf_exact`).
//!
//! Contiguous chunks of the list run on `fork_join` workers; a task accumulates per dense group the row count, a
//! representative row, and per aggregate the exact sum of the arguments aligned to one scale with the largest scale
//! met (`acc_range`; meaning `gcnt`, `gsum`, `gmsc` over a range of the list, merged by `lemma_merge`). The calling
//! thread merges the chunks, keeps the groups with rows in index order, reads each group's key row from its
//! representative and finishes each aggregate (`fin_value`: COUNT(*), COUNT, SUM, AVG). The accumulators of a group
//! are those of its members' arguments (`dcell`, `lemma_dcell_prefix`), and the output rows are a permutation of
//! SQLSpec's `group_rows` (`lemma_group_link`, duplicate-free rows with the same contents).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::numeric::*;
use crate::spec::scalar::*;
use crate::spec::int::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::filled;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{
    NCond, nc_spec, nval, NTy, nx_spec, lemma_text_rows_d, bytes_fit, txt_bounds_nu, flat_text, vl_wf, VLeaf, vl_val,
    learn_bytes_fit, NExpr, leaves_ok, compile_leaf, ccompiled, nc_wf, compile_cond, nx_eval, year_nu, nc_eval, AExpr,
    ax_wf, ax_typed, nx_wf, ax_spec, year_of, nx_clone, tcol_copy, lemma_ax_typed, acompiled, compile_aexpr, ax_type
};
use crate::agent::expressions::block_evaluation::{
    nc_span, kspan, aspan, BW, bx_eval, bt, bk_eval, kslots, a_al, ba_eval, aslots, aok, lemma_kspan_pos, padded,
    kf_span, nx_span, ax_span
};
use crate::agent::expressions::text::substring_keys::{SUB_KEY_MAX, kenc, kdec, lemma_kdec_kenc, sub_key, sub_slice};
use crate::agent::expressions::text::like_and_substring::sub_text;
use crate::agent::aggregation::general_group_by::{
    lemma_tag_not_distinct, rows_tagged, keys_of, gargs_of, args_of, lemma_grid, lemma_members_step, lemma_column_push
};
use crate::engine_link::order_free::*;
use crate::engine_link::ops::{lemma_eval_op, uniform, group_by_op, aggregate_op};
use crate::engine_link::congruence::{lemma_group_by_bag, lemma_group_by_op_values, groups_order_free, lemma_aggregate_bag,
    group_key, group_args};
use crate::exec::relational::domain::{agg_value_results, agg_args_results, group_input_results, lemma_group_input_results};
use crate::bridge::collect::lemma_collect_all;
use crate::agent::aggregation::dense::dense_group_by::{lemma_group_link, bytes_eq, cix};
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_chunk};
use crate::agent::support::checked_arithmetic::{add_ck, mul_ck, sub_ck};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok, load_tuple};
use crate::agent::values::sql_values::{has_tag, tag_view, vtag};
use crate::agent::expressions::key_expressions::{
    CASE_MAX, DRID_MAX, KFn, TAB_MAX, case_from, dict_entry, kf_int, kf_wf, tab_code, tab_eval, tscale
};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val};
use crate::agent::expressions::bounded_block_evaluation::{MAX_SPAN, cspan, nspan};

verus! {

pub const DMAX_SPACE: usize = 0x40_0000;
/// Largest number of accumulator cells of all tasks together.
pub const DMAX_CELLS: usize = 0x80_0000;
/// Smallest number of tuples per task.
pub const DCHUNK: usize = 0x4000;

// =========================================================================================== keys

pub proof fn lemma_case_from_rng(cs: Seq<NCond>, tup: Seq<u32>, i: int)
    requires 0 <= i, case_from(cs, tup, i) is Some,
    ensures 0 <= case_from(cs, tup, i)->Some_0 <= cs.len(),
    decreases cs.len() - i,
{
    if i < cs.len() {
        if nc_spec(cs[i], tup) == Some(false) {
            lemma_case_from_rng(cs, tup, i + 1);
        }
    }
}

/// The value of code `x` of a sorted dictionary: NULL for the entry count, else its entry.
pub open spec fn dk_dec(offs: &'static [u64], bytes: &'static [u8], x: int) -> Val {
    if x == offs@.len() - 1 { Val::Null } else { Val::Text(dk_entry(offs@, bytes@, x)) }
}

pub open spec fn kf_dec(kf: KFn, x: int) -> Val {
    match kf {
        KFn::Num { ne, ty } => nval(ty, x),
        KFn::Tab { ne, ty, lo, tab, vals } => nval(ty, (*vals)@[x] as int),
        KFn::Date { k, col, len } => Val::Date(x - 10957),
        KFn::Year { k, col, len } => Val::Num { coeff: x, scale: 0 },
        KFn::YearT { .. } => Val::Num { coeff: x, scale: 0 },
        KFn::Dict { k, codes, len, offs, bytes } => Val::Text(dict_entry(offs, bytes, x)),
        KFn::Rid { k, col, len } => tcol_value(col, x),
        KFn::Sub { .. } => Val::Text(kdec(x, SUB_KEY_MAX as nat)),
        KFn::Case { cs, n, tag, sp, vals } => vals@[x],
        KFn::Dk { k, codes, len, offs, bytes } => dk_dec(offs, bytes, x),
    }
}

pub open spec fn kf_rng(kf: KFn, x: int) -> bool {
    match kf {
        KFn::Dict { k, codes, len, offs, bytes } => 0 <= x < offs@.len() - 1,
        KFn::Rid { k, col, len } => 0 <= x < len,
        KFn::Sub { .. } => kenc(kdec(x, SUB_KEY_MAX as nat)) == x,
        KFn::Case { cs, n, tag, sp, vals } => 0 <= x < n,
        KFn::Tab { ne, ty, lo, tab, vals } => 0 <= x < (*vals)@.len() && tab_code(lo as int, (*tab)@, (*vals)@.len() as int, (*vals)@[x] as int) == Some(x),
        KFn::Dk { k, codes, len, offs, bytes } => 0 <= x < offs@.len(),
        _ => true,
    }
}

pub open spec fn kf_tag(kf: KFn) -> (u8, u32) {
    match kf {
        KFn::Num { ne, ty } => match ty {
            NTy::Int => (2u8, 0u32),
            NTy::Num(s) => (3u8, s),
        },
        KFn::Tab { ne, ty, lo, tab, vals } => match ty {
            NTy::Int => (2u8, 0u32),
            NTy::Num(s) => (3u8, s),
        },
        KFn::Date { .. } => (4u8, 0u32),
        KFn::Year { .. } => (3u8, 0u32),
        KFn::YearT { .. } => (3u8, 0u32),
        KFn::Case { cs, n, tag, sp, vals } => tag,
        _ => (6u8, 0u32),
    }
}

pub open spec fn kcompiled(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, e: Expr, kf: KFn) -> bool {
    forall|tup: Seq<u32>| dom(tup) && #[trigger] kf_int(kf, tup) is Some ==>
        eval_expr(db, rowf(tup), e) == Ok::<Val, SqlError>(kf_dec(kf, kf_int(kf, tup)->Some_0))
}

pub proof fn lemma_kf_rng(kf: KFn, tup: Seq<u32>)
    requires kf_wf(kf), kf_int(kf, tup) is Some,
    ensures kf_rng(kf, kf_int(kf, tup)->Some_0),
{
    match kf {
        KFn::Dict { k, codes, len, offs, bytes } => {
            assert(tcol_wf(TCol::Dict { codes, offs, bytes }, len as int));
        },
        KFn::Sub { k, col, len, start, end } => {
            lemma_kdec_kenc(sub_text(tcol_value(col, tup[k as int] as int)->Text_0, start, end), SUB_KEY_MAX as nat);
        },
        KFn::Case { cs, n, tag, sp, vals } => {
            lemma_case_from_rng((*cs)@, tup, 0);
        },
        KFn::Tab { ne, ty, lo, tab, vals } => {
            let v = nx_spec(ne, tup)->Some_0;
            let o = v - lo;
            assert(((*tab)@[o] as int) < (*vals)@.len());
            assert((*vals)@[(*tab)@[o] as int] as int == lo + o);
        },
        KFn::Dk { k, codes, len, offs, bytes } => {
            lemma_dk_wf(codes, offs@, bytes@, len as int);
            assert(codes_at(codes, tup[k as int] as int) <= offs@.len() - 1);
        },
        _ => {},
    }
}

pub proof fn lemma_kf_tag(kf: KFn, x: int)
    requires kf_wf(kf), kf_rng(kf, x),
    ensures has_tag(kf_dec(kf, x), kf_tag(kf)),
{
    match kf {
        KFn::Rid { k, col, len } => {
            lemma_text_rows_d(col, len as int, x);
        },
        _ => {},
    }
}

pub proof fn lemma_kf_exact(kf: KFn, x: int, y: int)
    requires kf_wf(kf), kf_rng(kf, x), kf_rng(kf, y),
    ensures val_not_distinct(kf_dec(kf, x), kf_dec(kf, y)) == (x == y),
{
    lemma_kf_tag(kf, x);
    lemma_kf_tag(kf, y);
    lemma_tag_not_distinct(kf_dec(kf, x), kf_dec(kf, y), kf_tag(kf));
    match kf {
        KFn::Dict { k, codes, len, offs, bytes } => {
            if x != y {
                if x < y {
                    assert(dict_entry(offs, bytes, x) != dict_entry(offs, bytes, y));
                } else {
                    assert(dict_entry(offs, bytes, y) != dict_entry(offs, bytes, x));
                }
            }
        },
        KFn::Rid { k, col, len } => {
            if x != y {
                if x < y {
                    assert(tcol_value(col, x) != tcol_value(col, y));
                } else {
                    assert(tcol_value(col, y) != tcol_value(col, x));
                }
            }
        },
        KFn::Sub { .. } => {
            if x != y && kdec(x, SUB_KEY_MAX as nat) == kdec(y, SUB_KEY_MAX as nat) {
                assert(kenc(kdec(x, SUB_KEY_MAX as nat)) == kenc(kdec(y, SUB_KEY_MAX as nat)));
            }
        },
        KFn::Case { cs, n, tag, sp, vals } => {
            if x != y {
                if x < y {
                    assert(vals@[x] != vals@[y]);
                } else {
                    assert(vals@[y] != vals@[x]);
                }
            }
        },
        KFn::Tab { ne, ty, lo, tab, vals } => {
            if x != y && (*vals)@[x] == (*vals)@[y] {
                assert(tab_code(lo as int, (*tab)@, (*vals)@.len() as int, (*vals)@[x] as int) == Some(x));
                assert(tab_code(lo as int, (*tab)@, (*vals)@.len() as int, (*vals)@[y] as int) == Some(y));
            }
        },
        KFn::Dk { k, codes, len, offs, bytes } => {
            lemma_dk_dec_inj(codes, offs, bytes, len as int, x, y);
        },
        _ => {},
    }
}

pub proof fn lemma_dk_dec_inj(codes: Codes, offs: &'static [u64], bytes: &'static [u8], n: int, x: int, y: int)
    requires dk_wf(codes, offs@, bytes@, n), 0 <= x < offs@.len(), 0 <= y < offs@.len(),
    ensures (dk_dec(offs, bytes, x) == dk_dec(offs, bytes, y)) == (x == y),
{
    lemma_dk_wf(codes, offs@, bytes@, n);
    if x != offs@.len() - 1 && y != offs@.len() - 1 {
        lemma_dk_order(offs@, bytes@, x, y);
    }
}

/// The entries of a dictionary are distinct (at most 256 entries).
#[verifier::spinoff_prover]
fn dict_distinct(offs: &'static [u32], bytes: &'static [u8]) -> (r: bool)
    requires
        1 <= offs@.len(),
        forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
    ensures
        r ==> forall|d1: int, d2: int| 0 <= d1 < d2 < offs@.len() - 1 ==>
            #[trigger] dict_entry(offs, bytes, d1) != #[trigger] dict_entry(offs, bytes, d2),
{
    let nd = offs.len() - 1;
    if nd > 256 {
        return false;
    }
    let mut d1: usize = 0;
    while d1 < nd
        invariant
            nd == offs@.len() - 1,
            forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
            d1 <= nd,
            forall|a: int, b: int| 0 <= a < d1 && a < b < nd ==>
                #[trigger] dict_entry(offs, bytes, a) != #[trigger] dict_entry(offs, bytes, b),
        decreases nd - d1,
    {
        proof { assert(offs@[d1 as int] <= offs@[d1 + 1] <= bytes@.len()); }
        let ea = vstd::slice::slice_subrange(bytes, offs[d1] as usize, offs[d1 + 1] as usize);
        let mut d2: usize = d1 + 1;
        while d2 < nd
            invariant
                nd == offs@.len() - 1,
                forall|d: int| 0 <= d < offs@.len() - 1 ==> #[trigger] offs@[d] <= offs@[d + 1] <= bytes@.len(),
                d1 < nd,
                d1 < d2 <= nd,
                ea@ == dict_entry(offs, bytes, d1 as int),
                forall|b: int| d1 < b < d2 ==> dict_entry(offs, bytes, d1 as int) != #[trigger] dict_entry(offs, bytes, b),
            decreases nd - d2,
        {
            proof { assert(offs@[d2 as int] <= offs@[d2 + 1] <= bytes@.len()); }
            let eb = vstd::slice::slice_subrange(bytes, offs[d2] as usize, offs[d2 + 1] as usize);
            if bytes_eq(ea, eb) {
                return false;
            }
            d2 = d2 + 1;
        }
        d1 = d1 + 1;
    }
    true
}

fn text_row_at(col: &TCol, j: usize, Ghost(n): Ghost<int>) -> (r: Option<&'static [u8]>)
    requires tcol_wf(*col, n), bytes_fit(*col), 0 <= j < n,
    ensures r matches Some(b) ==> tcol_value(*col, j as int) == Val::Text(b@),
{
    match col {
        TCol::Dict { codes, offs, bytes } => {
            let d = codes[j] as usize;
            proof { assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len()); }
            Some(vstd::slice::slice_subrange(*bytes, offs[d] as usize, offs[d + 1] as usize))
        },
        _ => {
            let (b, lo, hi) = txt_bounds_nu(col, j, Ghost(n))?;
            Some(vstd::slice::slice_subrange(b, lo, hi))
        },
    }
}

fn col_distinct(col: &TCol, len: usize) -> (r: bool)
    requires tcol_wf(*col, len as int), bytes_fit(*col), flat_text(*col) || col is Dict,
    ensures r ==> len <= DRID_MAX && forall|i: int, j: int| 0 <= i < j < len ==> #[trigger] tcol_value(*col, i) != #[trigger] tcol_value(*col, j),
{
    if len > DRID_MAX {
        return false;
    }
    let mut i: usize = 0;
    while i < len
        invariant
            tcol_wf(*col, len as int), bytes_fit(*col), flat_text(*col) || col is Dict,
            len <= DRID_MAX,
            i <= len,
            forall|a: int, b: int| 0 <= a < i && a < b < len ==> #[trigger] tcol_value(*col, a) != #[trigger] tcol_value(*col, b),
        decreases len - i,
    {
        let ea = match text_row_at(col, i, Ghost(len as int)) {
            Some(b) => b,
            None => { return false; },
        };
        let mut j: usize = i + 1;
        while j < len
            invariant
                tcol_wf(*col, len as int), bytes_fit(*col),
                i < len,
                i < j <= len,
                tcol_value(*col, i as int) == Val::Text(ea@),
                forall|b: int| i < b < j ==> tcol_value(*col, i as int) != #[trigger] tcol_value(*col, b),
            decreases len - j,
        {
            let eb = match text_row_at(col, j, Ghost(len as int)) {
                Some(b) => b,
                None => { return false; },
            };
            if bytes_eq(ea, eb) {
                return false;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    true
}

/// The key of a stored column leaf (`None`: a dictionary with repeated entries, a text column of a large input or
/// with repeated values, or a nullable flat column).
fn col_key(k: usize, col: TCol, len: usize) -> (r: Option<KFn>)
    requires vl_wf(VLeaf::Col { k, col, len }),
    ensures
        r matches Some(kf) ==> kf_wf(kf) && forall|tup: Seq<u32>| #[trigger] kf_int(kf, tup) is Some ==>
            vl_val(VLeaf::Col { k, col, len }, tup) == Some(kf_dec(kf, kf_int(kf, tup)->Some_0)),
{
    learn_bytes_fit(&col);
    let ghost gcol = col;
    let kf = match col {
        TCol::Date(v) => KFn::Date { k, col: v, len },
        TCol::I64(v) => KFn::Num { ne: NExpr::Col { k, col: NCol::I64(v), len }, ty: NTy::Int },
        TCol::I32(v) => KFn::Num { ne: NExpr::Col { k, col: NCol::I32(v), len }, ty: NTy::Int },
        TCol::N32(v, sc) => KFn::Num { ne: NExpr::Col { k, col: NCol::I32(v), len }, ty: NTy::Num(sc) },
        TCol::N64(v, sc) => KFn::Num { ne: NExpr::Col { k, col: NCol::I64(v), len }, ty: NTy::Num(sc) },
        TCol::N128(v, sc) => KFn::Num { ne: NExpr::Col { k, col: NCol::N(v), len }, ty: NTy::Num(sc) },
        TCol::Dict { codes, offs, bytes } => {
            if !dict_distinct(offs, bytes) {
                return None;
            }
            KFn::Dict { k, codes, len, offs, bytes }
        },
        TCol::Dk { codes, offs, bytes } => {
            let kf = KFn::Dk { k, codes, len, offs, bytes };
            proof {
                assert forall|tup: Seq<u32>| #[trigger] kf_int(kf, tup) is Some implies
                    vl_val(VLeaf::Col { k, col: gcol, len }, tup) == Some(kf_dec(kf, kf_int(kf, tup)->Some_0)) by {
                    lemma_dk_value(codes, offs@, bytes@, tup[k as int] as int);
                }
            }
            return Some(kf);
        },
        TCol::Nul(_, _) => { return None; },
        _ => {
            if !col_distinct(&col, len) {
                return None;
            }
            KFn::Rid { k, col, len }
        },
    };
    Some(kf)
}

/// The key of a GROUP BY key expression over the leaves of the rows (`None`: another form, a dictionary with repeated
/// entries, or a text column of a large input or with repeated values).
pub fn compile_key<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<KFn>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(kf) ==> kf_wf(kf) && kcompiled(db, dom, rowf, view_expr(*e), kf),
{
    let l = compile_leaf(e, lv, Ghost(db), Ghost(dom), Ghost(rowf));
    let ghost gl = l;
    let kf = match l {
        VLeaf::Year { k, col, len } => KFn::Year { k, col, len },
        VLeaf::Num(ne, ty) => KFn::Num { ne, ty },
        VLeaf::Const(v) => match v {
            SVal::Int(x) => KFn::Num { ne: NExpr::Const(x as i128), ty: NTy::Int },
            SVal::Num(c, s) => KFn::Num { ne: NExpr::Const(c), ty: NTy::Num(s) },
            _ => { return None; },
        },
        VLeaf::Col { k, col, len } => col_key(k, col, len)?,
        VLeaf::Sub { k, col, len, start, end } => KFn::Sub { k, col, len, start, end },
        VLeaf::No => { return None; },
    };
    proof {
        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] kf_int(kf, tup) is Some implies
            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(kf_dec(kf, kf_int(kf, tup)->Some_0)) by {
            match kf {
                KFn::Sub { k, col, len, start, end } => {
                    lemma_kdec_kenc(sub_text(tcol_value(col, tup[k as int] as int)->Text_0, start, end), SUB_KEY_MAX as nat);
                },
                _ => {},
            }
            assert(vl_val(gl, tup) == Some(kf_dec(kf, kf_int(kf, tup)->Some_0)));
        }
    }
    Some(kf)
}

proof fn lemma_lit_eval(db: Database, l: ELiteral, v: Val)
    requires lit_val(view_lit(l)) == Ok::<Val, SqlError>(v),
    ensures forall|row: Row| #[trigger] eval_expr(db, row, view_expr(EExpr::Lit(l))) == Ok::<Val, SqlError>(v),
{
}

proof fn lemma_case_if(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, cond: Pred,
    then_e: Expr, else_e: Expr, gc: NCond, cs: Seq<NCond>, vs: Seq<Val>, i0: int)
    requires
        0 <= i0 < cs.len(),
        i0 < vs.len(),
        cs[i0] == gc,
        ccompiled(db, dom, rowf, cond, gc),
        forall|tup: Seq<u32>| dom(tup) ==> #[trigger] eval_expr(db, rowf(tup), then_e) == Ok::<Val, SqlError>(vs[i0]),
        forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs, tup, i0 + 1) is Some ==>
            eval_expr(db, rowf(tup), else_e) == Ok::<Val, SqlError>(vs[case_from(cs, tup, i0 + 1)->Some_0]),
    ensures
        forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs, tup, i0) is Some ==>
            eval_expr(db, rowf(tup), Expr::If { cond: Box::new(cond), then_e: Box::new(then_e), else_e: Box::new(else_e) })
                == Ok::<Val, SqlError>(vs[case_from(cs, tup, i0)->Some_0]),
{
    assert forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs, tup, i0) is Some implies
        eval_expr(db, rowf(tup), Expr::If { cond: Box::new(cond), then_e: Box::new(then_e), else_e: Box::new(else_e) })
            == Ok::<Val, SqlError>(vs[case_from(cs, tup, i0)->Some_0]) by {
        assert(nc_spec(gc, tup) is Some);
        assert(eval_pred(db, rowf(tup), cond) == Ok::<Truth, SqlError>(truth_of(nc_spec(gc, tup)->Some_0)));
        if nc_spec(gc, tup) == Some(true) {
            assert(case_from(cs, tup, i0) == Some(i0));
            assert(eval_expr(db, rowf(tup), then_e) == Ok::<Val, SqlError>(vs[i0]));
        } else {
            assert(case_from(cs, tup, i0) == case_from(cs, tup, i0 + 1));
            assert(case_from(cs, tup, i0 + 1) is Some);
        }
    }
}

/// The conditions and constant values of a chain `CASE WHEN c THEN lit .. ELSE lit END` appended to `cs` and `vs`
/// (`false`: another form).
#[verifier::spinoff_prover]
fn case_chain<'a, 'c>(e: &'c EExpr, lv: &Vec<VLeaf<'a>>, cs: &mut Vec<NCond>, vs: &mut Vec<SVal<'c>>,
    Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>)
    -> (ok: bool)
    requires
        leaves_ok(dom, rowf, lv@),
        old(vs)@.len() == old(cs)@.len(),
        old(cs)@.len() < CASE_MAX,
    ensures
        ok ==> final(cs)@.len() < CASE_MAX && final(vs)@.len() == final(cs)@.len() + 1,
        ok ==> final(cs)@.len() >= old(cs)@.len(),
        ok ==> forall|i: int| 0 <= i < old(cs)@.len() ==> #[trigger] final(cs)@[i] == old(cs)@[i],
        ok ==> forall|i: int| 0 <= i < old(vs)@.len() ==> #[trigger] final(vs)@[i] == old(vs)@[i],
        ok ==> forall|i: int| old(cs)@.len() <= i < final(cs)@.len() ==> nc_wf(#[trigger] final(cs)@[i]),
        ok ==> forall|i: int| old(vs)@.len() <= i < final(vs)@.len() ==> sval_ok(#[trigger] final(vs)@[i]),
        ok ==> forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(final(cs)@, tup, old(cs)@.len() as int) is Some ==>
            eval_expr(db, rowf(tup), view_expr(*e))
                == Ok::<Val, SqlError>(final(vs)@[case_from(final(cs)@, tup, old(cs)@.len() as int)->Some_0]@),
    decreases e,
{
    hide(eval_expr);
    hide(eval_pred);
    match e {
        EExpr::Lit(l) => {
            let v = match crate::agent::expressions::row_evaluation::ev_lit(l) {
                Some(v) => v,
                None => { return false; },
            };
            vs.push(v);
            proof {
                lemma_lit_eval(db, *l, v@);
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs@, tup, old(cs)@.len() as int) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e))
                        == Ok::<Val, SqlError>(vs@[case_from(cs@, tup, old(cs)@.len() as int)->Some_0]@) by {
                    assert(case_from(cs@, tup, cs@.len() as int) == Some(cs@.len() as int));
                }
            }
            true
        },
        EExpr::If { cond, then_e, else_e } => {
            if cs.len() + 2 >= CASE_MAX {
                return false;
            }
            let c = match compile_cond(cond, lv, Ghost(db), Ghost(dom), Ghost(rowf)) {
                Some(c) => c,
                None => { return false; },
            };
            let v = match &**then_e {
                EExpr::Lit(l) => match crate::agent::expressions::row_evaluation::ev_lit(l) {
                    Some(v) => v,
                    None => { return false; },
                },
                _ => { return false; },
            };
            let ghost i0 = cs@.len() as int;
            let ghost gc = c;
            cs.push(c);
            vs.push(v);
            let ghost cs1 = cs@;
            let ghost vs1 = vs@;
            if !case_chain(else_e, lv, cs, vs, Ghost(db), Ghost(dom), Ghost(rowf)) {
                return false;
            }
            proof {
                assert(cs@[i0] == cs1[i0] && cs1[i0] == gc);
                assert(vs@[i0] == vs1[i0] && vs1[i0] == v);
                let vv = svals_view(vs@);
                assert(vv.len() == vs@.len());
                match &**then_e {
                    EExpr::Lit(l) => { lemma_lit_eval(db, *l, v@); },
                    _ => {},
                }
                assert forall|tup: Seq<u32>| dom(tup) implies #[trigger] eval_expr(db, rowf(tup), view_expr(**then_e)) == Ok::<Val, SqlError>(vv[i0]) by {
                }
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs@, tup, i0 + 1) is Some implies
                    eval_expr(db, rowf(tup), view_expr(**else_e)) == Ok::<Val, SqlError>(vv[case_from(cs@, tup, i0 + 1)->Some_0]) by {
                    lemma_case_from_rng(cs@, tup, i0 + 1);
                    assert(eval_expr(db, rowf(tup), view_expr(**else_e)) == Ok::<Val, SqlError>(vs@[case_from(cs@, tup, i0 + 1)->Some_0]@));
                }
                lemma_case_if(db, dom, rowf, view_pred(**cond), view_expr(**then_e), view_expr(**else_e), gc, cs@, vv, i0);
                assert(view_expr(*e) == Expr::If { cond: Box::new(view_pred(**cond)), then_e: Box::new(view_expr(**then_e)),
                    else_e: Box::new(view_expr(**else_e)) });
                assert(ccompiled(db, dom, rowf, view_pred(**cond), gc));
                assert forall|tup: Seq<u32>| dom(tup) && #[trigger] case_from(cs@, tup, i0) is Some implies
                    eval_expr(db, rowf(tup), view_expr(*e))
                        == Ok::<Val, SqlError>(vs@[case_from(cs@, tup, i0)->Some_0]@) by {
                    lemma_case_from_rng(cs@, tup, i0);
                }
                assert forall|i: int| 0 <= i < old(cs)@.len() implies #[trigger] cs@[i] == old(cs)@[i] by {
                    assert(cs@[i] == cs1[i]);
                }
                assert forall|i: int| 0 <= i < old(vs)@.len() implies #[trigger] vs@[i] == old(vs)@[i] by {
                    assert(vs@[i] == vs1[i]);
                }
                assert forall|i: int| old(cs)@.len() <= i < cs@.len() implies nc_wf(#[trigger] cs@[i]) by {
                    if i == i0 { assert(cs@[i] == gc); }
                }
                assert forall|i: int| old(vs)@.len() <= i < vs@.len() implies sval_ok(#[trigger] vs@[i]) by {
                    if i == i0 { assert(vs@[i] == v); }
                }
            }
            true
        },
        _ => false,
    }
}

fn case_span(cs: &Vec<NCond>) -> (r: Option<usize>)
    requires forall|q: int| 0 <= q < cs@.len() ==> nc_wf(#[trigger] cs@[q]),
    ensures r matches Some(sp) ==> 1 <= sp <= MAX_SPAN && forall|q: int| 0 <= q < cs@.len() ==> cspan(#[trigger] cs@[q]) <= sp,
{
    let m = cs.len();
    let mut sp: usize = 1;
    let mut i: usize = 0;
    while i < m
        invariant
            m == cs@.len(),
            i <= m,
            1 <= sp <= MAX_SPAN,
            forall|q: int| 0 <= q < i ==> cspan(#[trigger] cs@[q]) <= sp,
        decreases m - i,
    {
        let x = match nc_span(&cs[i]) {
            Some(x) => x,
            None => { return None; },
        };
        if x > sp {
            sp = x;
        }
        i = i + 1;
    }
    Some(sp)
}

fn case_vals_ok<'c>(vs: &Vec<SVal<'c>>, tag: (u8, u32)) -> (ok: bool)
    ensures
        ok ==> forall|q: int| 0 <= q < vs@.len() ==> !(#[trigger] vs@[q]@ is Null) && has_tag(vs@[q]@, tag),
        ok ==> forall|q1: int, q2: int| 0 <= q1 < q2 < vs@.len() ==> #[trigger] vs@[q1]@ != #[trigger] vs@[q2]@,
{
    let n = vs.len();
    let mut a: usize = 0;
    while a < n
        invariant
            n == vs@.len(),
            a <= n,
            forall|q: int| 0 <= q < a ==> !(#[trigger] vs@[q]@ is Null) && has_tag(vs@[q]@, tag),
            forall|q1: int, q2: int| 0 <= q1 < q2 < n && q1 < a ==> #[trigger] vs@[q1]@ != #[trigger] vs@[q2]@,
        decreases n - a,
    {
        let va = vs[a];
        match va {
            SVal::Null => { return false; },
            _ => {},
        }
        if crate::agent::aggregation::general_group_by::tag_of(va) != tag {
            return false;
        }
        let mut b: usize = a + 1;
        while b < n
            invariant
                n == vs@.len(),
                a < b <= n,
                va == vs@[a as int],
                tag_view(tag) == vtag(va@),
                !(va@ is Null),
                forall|q2: int| a < q2 < b ==> va@ != #[trigger] vs@[q2]@,
            decreases n - b,
        {
            match compare_sval(va, vs[b]) {
                Some(c) => {
                    if c == 0 {
                        return false;
                    }
                    proof {
                        if va@ == vs@[b as int]@ {
                            crate::bridge::equality::lemma_val_not_distinct_structural(va@, va@);
                        }
                    }
                },
                None => { return false; },
            }
            b = b + 1;
        }
        a = a + 1;
    }
    true
}

/// A CASE key with constant results (`None`: another form, a NULL result, results of different types or two equal
/// results).
#[verifier::spinoff_prover]
fn case_key<'a>(e: &EExpr, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<KFn>)
    requires leaves_ok(dom, rowf, lv@),
    ensures r matches Some(kf) ==> kf_wf(kf) && kcompiled(db, dom, rowf, view_expr(*e), kf),
{
    hide(eval_expr);
    let mut cs: Vec<NCond> = Vec::new();
    let mut vs: Vec<SVal> = Vec::new();
    if !case_chain(e, lv, &mut cs, &mut vs, Ghost(db), Ghost(dom), Ghost(rowf)) {
        return None;
    }
    let m = cs.len();
    if m == 0 {
        return None;
    }
    let n = vs.len();
    let tag = crate::agent::aggregation::general_group_by::tag_of(vs[0]);
    let sp = case_span(&cs)?;
    if !case_vals_ok(&vs, tag) {
        return None;
    }
    let ghost gv = Seq::new(n as nat, |q: int| vs@[q]@);
    let ghost gcs = cs@;
    let kf = KFn::Case { cs: Arc::new(cs), n, tag, sp, vals: Ghost(gv) };
    proof {
        assert forall|q1: int, q2: int| 0 <= q1 < q2 < n implies #[trigger] gv[q1] != #[trigger] gv[q2] by {
            assert(vs@[q1]@ != vs@[q2]@);
        }
        assert forall|q: int| 0 <= q < n implies !(#[trigger] gv[q] is Null) && has_tag(gv[q], tag) by {}
        assert(kf_wf(kf));
        assert forall|tup: Seq<u32>| dom(tup) && #[trigger] kf_int(kf, tup) is Some implies
            eval_expr(db, rowf(tup), view_expr(*e)) == Ok::<Val, SqlError>(kf_dec(kf, kf_int(kf, tup)->Some_0)) by {
            assert(kf_int(kf, tup) == case_from(gcs, tup, 0));
            assert(case_from(gcs, tup, 0) is Some);
            lemma_case_from_rng(gcs, tup, 0);
            let x = case_from(gcs, tup, 0)->Some_0;
            assert(gv[x] == vs@[x]@);
        }
    }
    Some(kf)
}

pub fn kf_eval(kf: &KFn, tup: &Vec<u32>) -> (r: Option<i128>)
    requires kf_wf(*kf),
    ensures r matches Some(x) ==> kf_int(*kf, tup@) == Some(x as int),
    no_unwind
{
    match kf {
        KFn::Num { ne, ty } => nx_eval(ne, tup),
        KFn::Tab { ne, ty, lo, tab, vals } => {
            let v = nx_eval(ne, tup)?;
            tab_eval(*lo, &**tab, vals.len(), v)
        },
        KFn::Date { k, col, len } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            Some(col[id] as i128)
        },
        KFn::Year { k, col, len } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            Some(year_nu(col[id]))
        },
        KFn::YearT { k, col, len, dlo, tab } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            Some(year_nu(col[id]))
        },
        KFn::Dict { k, codes, len, offs, bytes } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            Some(codes[id] as i128)
        },
        KFn::Rid { k, col, len } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            Some(id as i128)
        },
        KFn::Sub { k, col, len, start, end } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            sub_key(col, id, *start, *end, Ghost(*len as int))
        },
        KFn::Dk { k, codes, len, offs, bytes } => {
            if *k >= tup.len() { return None; }
            let id = tup[*k] as usize;
            if id >= *len { return None; }
            proof { lemma_dk_wf(*codes, offs@, bytes@, *len as int); }
            Some(codes_get(codes, id) as i128)
        },
        KFn::Case { cs, n, tag, sp, vals } => case_eval(&**cs, tup),
    }
}

pub fn case_eval(cs: &Vec<NCond>, tup: &Vec<u32>) -> (r: Option<i128>)
    requires forall|i: int| 0 <= i < cs@.len() ==> nc_wf(#[trigger] cs@[i]), cs@.len() < CASE_MAX,
    ensures r matches Some(x) ==> case_from(cs@, tup@, 0) == Some(x as int),
    no_unwind
{
    let m = cs.len();
    let mut i: usize = 0;
    while i < m
        invariant
            m == cs@.len(),
            m < CASE_MAX,
            i <= m,
            forall|q: int| 0 <= q < m ==> nc_wf(#[trigger] cs@[q]),
            case_from(cs@, tup@, 0) == case_from(cs@, tup@, i as int),
        decreases m - i,
    {
        let b = match nc_eval(&cs[i], tup) {
            Some(b) => b,
            None => { return None; },
        };
        if b {
            return Some(i as i128);
        }
        i = i + 1;
    }
    Some(m as i128)
}

proof fn lemma_enc_take(d: Seq<int>, r: Seq<int>, q: int)
    requires digs_ok(d, r), 1 <= q <= d.len(),
    ensures
        enc(d.take(q), r.take(q)) == enc(d.take(q - 1), r.take(q - 1)) * r[q - 1] + d[q - 1],
        0 <= enc(d.take(q - 1), r.take(q - 1)),
{
    assert(d.take(q).drop_last() =~= d.take(q - 1));
    assert(r.take(q).drop_last() =~= r.take(q - 1));
    assert(digs_ok(d.take(q - 1), r.take(q - 1))) by {
        assert forall|i: int| 0 <= i < q - 1 implies 0 <= #[trigger] d.take(q - 1)[i] < r.take(q - 1)[i] by {
            assert(d.take(q - 1)[i] == d[i] && r.take(q - 1)[i] == r[i]);
        }
    }
    lemma_enc_bound(d.take(q - 1), r.take(q - 1));
}

/// The key integers of dense group `g` from the group index alone (its mixed-radix digits plus the keys' lower
/// bounds), without reading a row of the group: `dg[i]` is key `i`'s integer on every tuple `t` of the group
/// (`false`: a value outside `i128`; `dg` then unspecified).
pub fn group_keys(p: &GPlan, g: usize, dg: &mut Vec<i128>, Ghost(t): Ghost<Seq<u32>>) -> (ok: bool)
    requires plan_wf(*p), keys_good(*p, t), gidx(*p, t) == g as int, old(dg)@.len() == p.nk,
    ensures
        final(dg)@.len() == p.nk,
        ok ==> forall|i: int| 0 <= i < p.nk ==> kf_int(p.keys@[i], t) == Some(#[trigger] final(dg)@[i] as int),
    no_unwind
{
    let ghost d = digs(*p, t);
    let ghost r = rads(*p);
    let nk = p.nk;
    proof {
        lemma_digs_ok(*p, t);
        assert(d.take(nk as int) =~= d);
        assert(r.take(nk as int) =~= r);
    }
    let mut rem: usize = g;
    let mut q: usize = nk;
    while q > 0
        invariant
            plan_wf(*p),
            keys_good(*p, t),
            nk == p.nk,
            d == digs(*p, t),
            r == rads(*p),
            digs_ok(d, r),
            q <= nk,
            dg@.len() == nk,
            rem as int == enc(d.take(q as int), r.take(q as int)),
            forall|i: int| q <= i < nk ==> kf_int(p.keys@[i], t) == Some(#[trigger] dg@[i] as int),
        decreases q,
    {
        let rd = p.rad[q - 1];
        proof {
            lemma_enc_take(d, r, q as int);
            assert(r[q - 1] == rd as int);
            assert(0 <= d[q - 1] < rd);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(rem as int, rd as int,
                enc(d.take(q - 1), r.take(q - 1)), d[q - 1]);
            assert(kf_int(p.keys@[q - 1], t) is Some);
        }
        // the first key's digit is the remainder itself (no division)
        let dig = if q == 1 {
            proof {
                assert(d.take(0) =~= Seq::<int>::empty());
                assert(enc(d.take(0), r.take(0)) == 0);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(rem as int, rd as int);
                assert(rem as int == (rd as int) * ((rem as int) / (rd as int)) + (rem as int) % (rd as int));
                assert((rem as int) / (rd as int) == 0);
            }
            rem
        } else {
            rem % rd
        };
        let x = match add_ck(p.lo[q - 1], dig as i128) {
            Some(x) => x,
            None => { return false; },
        };
        let ghost before = dg@;
        dg[q - 1] = x;
        proof {
            assert(dig as int == d[q - 1]);
            assert(kf_int(p.keys@[q - 1], t) == Some(x as int));
            assert forall|i: int| q - 1 <= i < nk implies kf_int(p.keys@[i], t) == Some(#[trigger] dg@[i] as int) by {
                if i > q - 1 { assert(dg@[i] == before[i]); }
            }
        }
        rem = if q == 1 { 0 } else { rem / rd };
        q = q - 1;
    }
    true
}

/// The key value of key integer `x` (`None`: outside the value representation).
pub fn kf_value(kf: &KFn, x: i128, tup: &Vec<u32>) -> (r: Option<SVal<'static>>)
    requires kf_wf(*kf), kf_rng(*kf, x as int), kf_int(*kf, tup@) == Some(x as int),
    ensures r matches Some(v) ==> v@ == kf_dec(*kf, x as int) && sval_ok(v),
{
    match kf {
        KFn::Num { ne, ty } => match ty {
            NTy::Int => {
                if x < -0x8000_0000_0000_0000i128 || x > 0x7fff_ffff_ffff_ffffi128 {
                    return None;
                }
                Some(SVal::Int(x as i64))
            },
            NTy::Num(s) => Some(SVal::Num(x, *s)),
        },
        KFn::Date { k, col, len } => {
            if x < -0x1_0000_0000i128 || x > 0x1_0000_0000i128 {
                return None;
            }
            let d = x - 10957;
            if d < -0x8000_0000i128 || d > 0x7fff_ffffi128 {
                return None;
            }
            Some(SVal::Date(d as i32))
        },
        KFn::Year { k, col, len } => Some(SVal::Num(x, 0)),
        KFn::YearT { .. } => Some(SVal::Num(x, 0)),
        KFn::Tab { ne, ty, lo, tab, vals } => {
            let c = vals[x as usize];
            match ty {
                NTy::Int => {
                    if c < -0x8000_0000_0000_0000i128 || c > 0x7fff_ffff_ffff_ffffi128 {
                        return None;
                    }
                    Some(SVal::Int(c as i64))
                },
                NTy::Num(s) => Some(SVal::Num(c, *s)),
            }
        },
        KFn::Dict { k, codes, len, offs, bytes } => {
            let _ol = offs.len();
            let d = x as usize;
            let _bl = bytes.len();
            proof { assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len()); }
            Some(SVal::Text(vstd::slice::slice_subrange(*bytes, offs[d] as usize, offs[d + 1] as usize)))
        },
        KFn::Rid { k, col, len } => {
            learn_bytes_fit(col);
            let b = text_row_at(col, x as usize, Ghost(*len as int))?;
            Some(SVal::Text(b))
        },
        KFn::Sub { k, col, len, start, end } => {
            // the substring of the tuple's own row: the bytes whose numeral is `x`
            let id = tup[*k] as usize;
            let (b, lo, hi) = sub_slice(col, id, *start, *end, Ghost(*len as int))?;
            let v = SVal::Text(vstd::slice::slice_subrange(b, lo, hi));
            proof {
                lemma_kdec_kenc(b@.subrange(lo as int, hi as int), SUB_KEY_MAX as nat);
            }
            Some(v)
        },
        // the branch values live in the statement (the caller evaluates the key on a representative instead)
        KFn::Case { .. } => None,
        KFn::Dk { k, codes, len, offs, bytes } => {
            proof { lemma_dk_wf(*codes, offs@, bytes@, *len as int); }
            let ne = offs.len() - 1;
            if x as usize == ne {
                return Some(SVal::Null);
            }
            let _bl = bytes.len();
            let d = x as usize;
            proof { assert(offs@[d as int] <= offs@[d + 1] <= bytes@.len()); }
            let lo = offs[d];
            let hi = offs[d + 1];
            Some(SVal::Text(vstd::slice::slice_subrange(*bytes, lo as usize, hi as usize)))
        },
    }
}

// =========================================================================================== the plan

/// A compiled GROUP BY: per key its key function, smallest key integer and digit count; per aggregate its kind
/// (`ops`: 0 COUNT(*), 1 COUNT, 2 integer SUM/AVG, 3 numeric SUM/AVG), compiled argument and accumulation scale;
/// powers of ten; and the compiled values every tuple must have (`checks`: the projected expressions a key or
/// argument does not read).
pub struct GPlan {
    pub nk: usize,
    pub keys: Vec<KFn>,
    pub lo: Vec<i128>,
    pub rad: Vec<usize>,
    pub space: usize,
    pub na: usize,
    pub ops: Vec<u8>,
    pub args: Vec<AExpr>,
    pub sc: Vec<u32>,
    pub pw: Vec<i128>,
    pub checks: Vec<NExpr>,
    /// Per aggregate the typing its block evaluation uses (numerics aligned to `tsc`, or integers).
    pub tnum: Vec<bool>,
    pub tsc: Vec<u32>,
    /// Stack need of the block evaluation, in blocks (`block_evaluation`).
    pub span: usize,
}

pub open spec fn radseq(rad: Seq<usize>, n: nat) -> Seq<int> {
    Seq::new(n, |i: int| rad[i] as int)
}

pub open spec fn rads(p: GPlan) -> Seq<int> {
    radseq(p.rad@, p.nk as nat)
}

pub open spec fn prodr(r: Seq<int>) -> int
    decreases r.len(),
{
    if r.len() == 0 { 1 } else { prodr(r.drop_last()) * r.last() }
}

/// The mixed-radix number of digits `d` (most significant first).
pub open spec fn enc(d: Seq<int>, r: Seq<int>) -> int
    decreases d.len(),
{
    if d.len() == 0 || r.len() == 0 { 0 } else { enc(d.drop_last(), r.drop_last()) * r.last() + d.last() }
}

pub open spec fn digs_ok(d: Seq<int>, r: Seq<int>) -> bool {
    &&& d.len() == r.len()
    &&& forall|i: int| 0 <= i < d.len() ==> 0 <= #[trigger] d[i] < r[i]
}

pub open spec fn plan_wf(p: GPlan) -> bool {
    &&& p.keys@.len() == p.nk
    &&& p.lo@.len() == p.nk
    &&& p.rad@.len() == p.nk
    &&& forall|i: int| 0 <= i < p.nk ==> kf_wf(#[trigger] p.keys@[i])
    &&& forall|i: int| 0 <= i < p.nk ==> 1 <= #[trigger] p.rad@[i]
    &&& p.space as int == prodr(rads(p))
    &&& 1 <= p.space <= DMAX_SPACE
    &&& p.space * (p.na + 1) <= 0x1000_0000
    &&& p.ops@.len() == p.na
    &&& p.args@.len() == p.na
    &&& p.sc@.len() == p.na
    &&& p.na < 0x1000
    &&& p.nk < 0x1000
    &&& forall|j: int| 0 <= j < p.na ==> ax_wf(#[trigger] p.args@[j])
    &&& forall|j: int| 0 <= j < p.na ==> #[trigger] p.ops@[j] <= 3
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] == 2 ==> ax_typed(#[trigger] p.args@[j], false, 0)
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] == 3 ==> ax_typed(#[trigger] p.args@[j], true, p.sc@[j] as nat)
    &&& forall|j: int| 0 <= j < p.na ==> #[trigger] p.sc@[j] <= 38
    &&& p.pw@.len() == 39
    &&& forall|e: int| 0 <= e < 39 ==> #[trigger] p.pw@[e] as int == pow10(e as nat)
    &&& forall|c: int| 0 <= c < p.checks@.len() ==> nx_wf(#[trigger] p.checks@[c])
    &&& p.tnum@.len() == p.na
    &&& p.tsc@.len() == p.na
    &&& forall|j: int| 0 <= j < p.na ==> ax_typed(#[trigger] p.args@[j], p.tnum@[j], p.tsc@[j] as nat) && p.tsc@[j] <= 38
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] == 3 ==> #[trigger] p.tnum@[j] && p.tsc@[j] == p.sc@[j]
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] == 2 ==> !(#[trigger] p.tnum@[j])
    &&& 1 <= p.span <= MAX_SPAN
    &&& forall|i: int| 0 <= i < p.nk ==> kspan(#[trigger] p.keys@[i]) <= p.span
    &&& forall|c: int| 0 <= c < p.checks@.len() ==> nspan(#[trigger] p.checks@[c]) <= p.span
    &&& forall|j: int| 0 <= j < p.na ==> aspan(#[trigger] p.args@[j]) <= p.span
}

pub open spec fn digs(p: GPlan, tup: Seq<u32>) -> Seq<int> {
    Seq::new(p.nk as nat, |i: int| kf_int(p.keys@[i], tup)->Some_0 - p.lo@[i])
}

pub open spec fn keys_good(p: GPlan, tup: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < p.nk ==> #[trigger] kf_int(p.keys@[i], tup) is Some
        && 0 <= kf_int(p.keys@[i], tup)->Some_0 - p.lo@[i] < p.rad@[i]
}

pub open spec fn checks_good(p: GPlan, tup: Seq<u32>) -> bool {
    forall|c: int| 0 <= c < p.checks@.len() ==> #[trigger] nx_spec(p.checks@[c], tup) is Some
}

pub open spec fn args_good(p: GPlan, tup: Seq<u32>) -> bool {
    forall|j: int| 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] ax_spec(p.args@[j], tup) is Some
}

pub open spec fn nonull(tup: Seq<u32>) -> bool {
    forall|k: int| 0 <= k < tup.len() ==> #[trigger] tup[k] != NULL_ID
}

/// The tuple has no NULL padding, every key digit in range, every checked value and every argument.
pub open spec fn good(p: GPlan, tup: Seq<u32>) -> bool {
    nonull(tup) && keys_good(p, tup) && checks_good(p, tup) && args_good(p, tup)
}

pub open spec fn gidx(p: GPlan, tup: Seq<u32>) -> int {
    enc(digs(p, tup), rads(p))
}

/// The argument value of aggregate `j` on a tuple (NULL for COUNT(*)).
pub open spec fn aval(p: GPlan, j: int, tup: Seq<u32>) -> Val {
    if p.ops@[j] == 0 {
        Val::Null
    } else {
        nval(ax_spec(p.args@[j], tup)->Some_0.1, ax_spec(p.args@[j], tup)->Some_0.0)
    }
}

/// The argument of aggregate `j` as an integer to add: numerics aligned to the accumulation scale.
pub open spec fn al(p: GPlan, j: int, tup: Seq<u32>) -> int {
    let (c, ty) = ax_spec(p.args@[j], tup)->Some_0;
    if p.ops@[j] == 3 { c * pow10((p.sc@[j] - tscale(ty)) as nat) } else { c }
}

/// What aggregate `j` adds to its sum for a tuple (0 for counts).
pub open spec fn aadd(p: GPlan, j: int, tup: Seq<u32>) -> int {
    if p.ops@[j] >= 2 { al(p, j, tup) } else { 0 }
}

/// The scale of the argument of aggregate `j` (0 but for numeric sums).
pub open spec fn asc(p: GPlan, j: int, tup: Seq<u32>) -> int {
    if p.ops@[j] == 3 { tscale(ax_spec(p.args@[j], tup)->Some_0.1) } else { 0 }
}

pub open spec fn krow(p: GPlan, tup: Seq<u32>) -> Row {
    Seq::new(p.nk as nat, |i: int| kf_dec(p.keys@[i], kf_int(p.keys@[i], tup)->Some_0))
}

pub open spec fn arow(p: GPlan, tup: Seq<u32>) -> Row {
    Seq::new(p.na as nat, |j: int| aval(p, j, tup))
}

// ------------------------------------------------------------------------------------------- the encoding

pub proof fn lemma_prodr_take(r: Seq<int>, i: int)
    requires 0 <= i <= r.len(), forall|q: int| 0 <= q < r.len() ==> 1 <= #[trigger] r[q],
    ensures 1 <= prodr(r.take(i)) <= prodr(r),
    decreases r.len() - i,
{
    if i == r.len() {
        assert(r.take(i) =~= r);
        lemma_prodr_pos(r);
    } else {
        lemma_prodr_take(r, i + 1);
        assert(r.take(i + 1).drop_last() =~= r.take(i));
        lemma_prodr_pos(r.take(i));
        assert(prodr(r.take(i + 1)) == prodr(r.take(i)) * r[i]);
        assert(prodr(r.take(i)) <= prodr(r.take(i)) * r[i]) by (nonlinear_arith)
            requires prodr(r.take(i)) >= 1, r[i] >= 1;
    }
}

pub proof fn lemma_prodr_pos(r: Seq<int>)
    requires forall|q: int| 0 <= q < r.len() ==> 1 <= #[trigger] r[q],
    ensures 1 <= prodr(r),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_prodr_pos(r.drop_last());
        assert(prodr(r.drop_last()) * r.last() >= 1) by (nonlinear_arith)
            requires prodr(r.drop_last()) >= 1, r.last() >= 1;
    }
}

pub proof fn lemma_enc_bound(d: Seq<int>, r: Seq<int>)
    requires digs_ok(d, r),
    ensures 0 <= enc(d, r) < prodr(r),
    decreases d.len(),
{
    if d.len() > 0 {
        let d0 = d.drop_last();
        let r0 = r.drop_last();
        assert(digs_ok(d0, r0)) by {
            assert forall|i: int| 0 <= i < d0.len() implies 0 <= #[trigger] d0[i] < r0[i] by {
                assert(d0[i] == d[i] && r0[i] == r[i]);
            }
        }
        lemma_enc_bound(d0, r0);
        let e0 = enc(d0, r0);
        let m = r.last();
        let x = d.last();
        assert(0 <= x < m);
        assert(0 <= e0 * m + x < prodr(r0) * m) by (nonlinear_arith)
            requires 0 <= e0 < prodr(r0), 0 <= x < m;
    }
}

pub proof fn lemma_enc_inj(d1: Seq<int>, d2: Seq<int>, r: Seq<int>)
    requires digs_ok(d1, r), digs_ok(d2, r), enc(d1, r) == enc(d2, r),
    ensures d1 == d2,
    decreases r.len(),
{
    if r.len() > 0 {
        let r0 = r.drop_last();
        let a = d1.drop_last();
        let b = d2.drop_last();
        assert(digs_ok(a, r0)) by {
            assert forall|i: int| 0 <= i < a.len() implies 0 <= #[trigger] a[i] < r0[i] by {
                assert(a[i] == d1[i] && r0[i] == r[i]);
            }
        }
        assert(digs_ok(b, r0)) by {
            assert forall|i: int| 0 <= i < b.len() implies 0 <= #[trigger] b[i] < r0[i] by {
                assert(b[i] == d2[i] && r0[i] == r[i]);
            }
        }
        let m = r.last();
        let x = d1.last();
        let y = d2.last();
        let ea = enc(a, r0);
        let eb = enc(b, r0);
        assert(ea * m + x == eb * m + y);
        lemma_enc_bound(a, r0);
        lemma_enc_bound(b, r0);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(ea * m + x, m, ea, x);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(eb * m + y, m, eb, y);
        assert(ea == eb && x == y);
        lemma_enc_inj(a, b, r0);
        assert(d1 =~= a.push(x));
        assert(d2 =~= b.push(y));
    }
}

pub proof fn lemma_digs_ok(p: GPlan, tup: Seq<u32>)
    requires plan_wf(p), keys_good(p, tup),
    ensures digs_ok(digs(p, tup), rads(p)), 0 <= gidx(p, tup) < p.space,
{
    assert forall|i: int| 0 <= i < p.nk implies 0 <= #[trigger] digs(p, tup)[i] < rads(p)[i] by {
        assert(kf_int(p.keys@[i], tup) is Some);
    }
    lemma_enc_bound(digs(p, tup), rads(p));
}

pub proof fn lemma_key_match(p: GPlan, t1: Seq<u32>, t2: Seq<u32>)
    requires plan_wf(p), keys_good(p, t1), keys_good(p, t2),
    ensures row_not_distinct(krow(p, t1), krow(p, t2)) == (gidx(p, t1) == gidx(p, t2)),
        row_not_distinct(krow(p, t1), krow(p, t2)) == (krow(p, t1) == krow(p, t2)),
{
    lemma_digs_ok(p, t1);
    lemma_digs_ok(p, t2);
    let k1 = krow(p, t1);
    let k2 = krow(p, t2);
    assert forall|i: int| 0 <= i < p.nk implies #[trigger] val_not_distinct(k1[i], k2[i])
        == (digs(p, t1)[i] == digs(p, t2)[i]) by {
        let kf = p.keys@[i];
        assert(kf_int(kf, t1) is Some && kf_int(kf, t2) is Some);
        lemma_kf_rng(kf, t1);
        lemma_kf_rng(kf, t2);
        lemma_kf_exact(kf, kf_int(kf, t1)->Some_0, kf_int(kf, t2)->Some_0);
    }
    if gidx(p, t1) == gidx(p, t2) {
        lemma_enc_inj(digs(p, t1), digs(p, t2), rads(p));
        assert forall|i: int| 0 <= i < k1.len() implies val_not_distinct(#[trigger] k1[i], k2[i]) by {
            assert(digs(p, t1)[i] == digs(p, t2)[i]);
        }
        assert(k1 =~= k2) by {
            assert forall|i: int| 0 <= i < k1.len() implies k1[i] == k2[i] by {
                assert(digs(p, t1)[i] == digs(p, t2)[i]);
            }
        }
    }
    if row_not_distinct(k1, k2) {
        assert(digs(p, t1) =~= digs(p, t2)) by {
            assert forall|i: int| 0 <= i < p.nk implies digs(p, t1)[i] == digs(p, t2)[i] by {
                assert(val_not_distinct(k1[i], k2[i]));
            }
        }
        assert(k1 =~= k2) by {
            assert forall|i: int| 0 <= i < k1.len() implies k1[i] == k2[i] by {
                assert(digs(p, t1)[i] == digs(p, t2)[i]);
            }
        }
    }
    if k1 == k2 {
        assert forall|i: int| 0 <= i < k1.len() implies val_not_distinct(#[trigger] k1[i], k2[i]) by {
            let kf = p.keys@[i];
            lemma_kf_rng(kf, t1);
            lemma_kf_exact(kf, kf_int(kf, t1)->Some_0, kf_int(kf, t1)->Some_0);
        }
    }
}

// ------------------------------------------------------------------------------------------- one tuple

// ------------------------------------------------------------------------------------------- block evaluation

pub open spec fn kpre(p: GPlan, t: Seq<u32>, q: int, g: int) -> bool {
    &&& forall|x: int| 0 <= x < q ==> #[trigger] kf_int(p.keys@[x], t) is Some
            && 0 <= kf_int(p.keys@[x], t)->Some_0 - p.lo@[x] < p.rad@[x]
    &&& g == enc(digs(p, t).take(q), rads(p).take(q))
    &&& 0 <= g < prodr(rads(p).take(q))
}

pub proof fn lemma_kpre0(p: GPlan, t: Seq<u32>)
    requires plan_wf(p),
    ensures kpre(p, t, 0, 0),
{
    lemma_prodr_take(rads(p), 0);
    assert(digs(p, t).take(0) =~= Seq::<int>::empty());
    assert(rads(p).take(0) =~= Seq::<int>::empty());
}

pub proof fn lemma_kstep(p: GPlan, t: Seq<u32>, q: int, g: int, x: int)
    requires
        plan_wf(p),
        0 <= q < p.nk,
        kpre(p, t, q, g),
        kf_int(p.keys@[q], t) == Some(x),
        0 <= x - p.lo@[q] < p.rad@[q],
    ensures
        kpre(p, t, q + 1, g * p.rad@[q] + (x - p.lo@[q])),
        g * p.rad@[q] + (x - p.lo@[q]) < p.space,
{
    let r = rads(p);
    let d = x - p.lo@[q];
    let rd = p.rad@[q] as int;
    lemma_prodr_take(r, q + 1);
    assert(r.take(q + 1).drop_last() =~= r.take(q));
    assert(digs(p, t).take(q + 1).drop_last() =~= digs(p, t).take(q));
    assert(prodr(r.take(q + 1)) == prodr(r.take(q)) * rd);
    assert(g * rd + d < prodr(r.take(q)) * rd) by (nonlinear_arith)
        requires 0 <= g < prodr(r.take(q)), 0 <= d < rd;
    assert(0 <= g * rd + d) by (nonlinear_arith) requires 0 <= g, 0 <= d, rd >= 1;
    assert(digs(p, t).take(q + 1).last() == d);
    assert(r.take(q + 1).last() == rd);
    assert forall|y: int| 0 <= y < q + 1 implies #[trigger] kf_int(p.keys@[y], t) is Some
        && 0 <= kf_int(p.keys@[y], t)->Some_0 - p.lo@[y] < p.rad@[y] by {}
}

pub proof fn lemma_kfin(p: GPlan, t: Seq<u32>, g: int)
    requires plan_wf(p), kpre(p, t, p.nk as int, g),
    ensures keys_good(p, t), g == gidx(p, t),
{
    assert(digs(p, t).take(p.nk as int) =~= digs(p, t));
    assert(rads(p).take(p.nk as int) =~= rads(p));
}

#[verifier::loop_isolation(false)]
pub fn blk_nonull(ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize) -> (ok: bool)
    requires ids_len_ok(ids@, n as int), b + len <= n,
    ensures ok ==> forall|i: int| 0 <= i < len ==> nonull(#[trigger] ids_tuple(ids@, b + i)),
    no_unwind
{
    let m = ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == ids@.len(),
            k <= m,
            forall|kk: int, i: int| 0 <= kk < k && 0 <= i < len ==> #[trigger] ids@[kk]@[b + i] != NULL_ID,
        decreases m - k,
    {
        let l = &ids[k];
        proof { assert(l@.len() == n); }
        let mut i: usize = 0;
        while i < len
            invariant
                l@ == ids@[k as int]@,
                l@.len() == n,
                i <= len,
                forall|kk: int, i2: int| 0 <= kk < k && 0 <= i2 < len ==> #[trigger] ids@[kk]@[b + i2] != NULL_ID,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] l@[b + i2] != NULL_ID,
            decreases len - i,
        {
            if l[b + i] == NULL_ID {
                return false;
            }
            i = i + 1;
        }
        proof {
            assert forall|kk: int, i2: int| 0 <= kk < k + 1 && 0 <= i2 < len implies #[trigger] ids@[kk]@[b + i2] != NULL_ID by {
                if kk == k { assert(l@[b + i2] != NULL_ID); }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < len implies nonull(#[trigger] ids_tuple(ids@, b + i)) by {
            assert forall|kk: int| 0 <= kk < ids_tuple(ids@, b + i).len() implies #[trigger] ids_tuple(ids@, b + i)[kk] != NULL_ID by {
                assert(ids@[kk]@[b + i] != NULL_ID);
            }
        }
    }
    true
}

#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
pub fn blk_checks(p: &GPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>) -> (ok: bool)
    requires
        plan_wf(*p),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(stk)@.len() == p.span * BW,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        ok ==> forall|i: int| 0 <= i < len ==> checks_good(*p, #[trigger] ids_tuple(ids@, b + i)),
    no_unwind
{
    let nc = p.checks.len();
    let mut c: usize = 0;
    while c < nc
        invariant
            plan_wf(*p),
            ids_len_ok(ids@, n as int),
            b + len <= n,
            len <= BW,
            stk@.len() == p.span * BW,
            nc == p.checks@.len(),
            c <= nc,
            forall|cc: int, i: int| 0 <= cc < c && 0 <= i < len ==> #[trigger] nx_spec(p.checks@[cc], ids_tuple(ids@, b + i)) is Some,
        decreases nc - c,
    {
        proof {
            assert(nspan(p.checks@[c as int]) <= p.span);
            assert(nspan(p.checks@[c as int]) * len <= p.span * BW) by (nonlinear_arith)
                requires nspan(p.checks@[c as int]) <= p.span, len <= BW;
        }
        if !bx_eval(&p.checks[c], ids, n, b, len, stk, 0) {
            return false;
        }
        proof {
            assert forall|cc: int, i: int| 0 <= cc < c + 1 && 0 <= i < len implies
                #[trigger] nx_spec(p.checks@[cc], ids_tuple(ids@, b + i)) is Some by {
                if cc == c {
                    assert(bt(ids@, b as int, i) == ids_tuple(ids@, b + i));
                    assert(nx_spec(p.checks@[cc], bt(ids@, b as int, i)) == Some(stk@[0 + i] as int));
                }
            }
        }
        c = c + 1;
    }
    true
}

pub open spec fn keys_blk(p: GPlan, iv: Seq<Vec<u32>>, b: int, len: int, gix: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < len ==> keys_good(p, #[trigger] ids_tuple(iv, b + i)) && gix[i] as int == gidx(p, ids_tuple(iv, b + i))
        && gix[i] < p.space
}

/// The digit of a dictionary key `q` (codes of input `k`'s column) appended to the dense indexes of tuples
/// `b .. b + len`, read straight from the codes (`false`: a code outside the key's range).
#[verifier::spinoff_prover]
fn dict_digits(p: &GPlan, q: usize, k: usize, codes: &'static [u8], cl: usize, ids: &Vec<Vec<u32>>, n: usize,
    b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::Dict { k: k2, codes: c2, len: l2, .. } && k2 == k && c2 == codes && l2 == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < -0x1_0000_0000 || lo > 0x1_0000_0000 {
        return false;
    }
    let lo64 = lo as i64;
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            -0x1_0000_0000 <= lo <= 0x1_0000_0000,
            lo64 as int == lo as int,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::Dict { k: k2, codes: c2, len: l2, .. } && k2 == k && c2 == codes && l2 == cl,
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(p.keys@[q as int], t) == Some(codes@[id as int] as int));
        }
        // the digit in 64-bit arithmetic (a code and the key's low bound are small)
        let x = codes[id] as i64;
        let dx = x - lo64;
        if dx < 0 || dx >= 0x1_0000_0000i64 {
            return false;
        }
        let d = (dx as u32) as usize;
        if d >= rd {
            return false;
        }
        let g = gix[i];
        proof {
            assert(x as int == codes@[id as int] as int);
            assert(dx as int == x as int - lo as int);
            assert(d as int == dx as int);
            assert(0 <= x - p.lo@[q as int] < p.rad@[q as int]);
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

/// The digit of a sorted-dictionary key `q` (codes of input `k`'s column) appended to the dense indexes of tuples
/// `b .. b + len`, read straight from the codes (`false`: a code outside the key's range).
#[verifier::spinoff_prover]
fn dk_digits(p: &GPlan, q: usize, k: usize, codes: &Codes, cl: usize, ids: &Vec<Vec<u32>>, n: usize,
    b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::Dk { k: k2, codes: c2, len: l2, .. } && k2 == k && c2 == *codes && l2 == cl,
        codes_len(*codes) == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < 0 || lo > 0x1_0000_0000_0000 {
        return false;
    }
    let lo64 = lo as u64;
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= lo <= 0x1_0000_0000_0000,
            lo64 as int == lo as int,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::Dk { k: k2, codes: c2, len: l2, .. } && k2 == k && c2 == *codes && l2 == cl,
            codes_len(*codes) == cl,
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        let x = codes_get(codes, id);
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(p.keys@[q as int], t) == Some(x as int));
        }
        if x < lo64 || x - lo64 >= rd as u64 {
            return false;
        }
        let d = (x - lo64) as usize;
        let g = gix[i];
        proof {
            assert(d as int == x as int - lo as int);
            assert(0 <= x - p.lo@[q as int] < p.rad@[q as int]);
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

/// The digit of a key `q` that is a stored integer column (input `k`) appended to the dense indexes of tuples
/// `b .. b + len`, read straight from the column (`false`: a value outside the key's range).
#[verifier::spinoff_prover]
fn col_digits(p: &GPlan, q: usize, k: usize, col: &NCol, cl: usize, ids: &Vec<Vec<u32>>, n: usize,
    b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::Num { ne: NExpr::Col { k: k2, col: c2, len: l2 }, .. } && k2 == k && c2 == *col
            && l2 == cl,
        ncol_len(*col) == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < -0x1_0000_0000_0000_0000 || lo > 0x1_0000_0000_0000_0000 {
        return false;
    }
    let small = (match col { NCol::I32(_) => true, _ => false }) && -0x100_0000_0000 <= lo && lo <= 0x100_0000_0000
        && rd <= 0x7fff_ffff;
    let lo64: i64 = if small { lo as i64 } else { 0 };
    let rd64: i64 = if small { rd as i64 } else { 0 };
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            -0x1_0000_0000_0000_0000 <= lo <= 0x1_0000_0000_0000_0000,
            small ==> (*col is I32) && lo64 as int == lo as int && rd64 as int == rd as int
                && -0x100_0000_0000 <= lo <= 0x100_0000_0000 && rd <= 0x7fff_ffff,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::Num { ne: NExpr::Col { k: k2, col: c2, len: l2 }, .. } && k2 == k && c2 == *col
                && l2 == cl,
            ncol_len(*col) == cl,
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        let x: i128 = match col {
            NCol::I32(v) => v[id] as i128,
            NCol::I64(v) => v[id] as i128,
            NCol::N(v) => v[id],
        };
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(x as int == ncol_val(*col, id as int));
            assert(kf_int(p.keys@[q as int], t) == Some(x as int));
        }
        let d: usize = if small {
            // 64-bit arithmetic: an i32 value and a key bound inside 2^40
            let dx: i64 = (x as i64) - lo64;
            if dx < 0 || dx >= rd64 {
                return false;
            }
            dx as usize
        } else {
            if x < lo || x > lo + 0x7fff_ffff_ffff_ffff || x - lo >= rd as i128 {
                return false;
            }
            (x - lo) as usize
        };
        proof {
            assert(0 <= x - lo < rd);
            assert(d as int == x - lo);
        }
        let g = gix[i];
        proof {
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

/// The digit of a key `q` that is a table-coded stored integer column (input `k`) appended to the dense indexes of
/// tuples `b .. b + len`: the value's code straight from the column and the table (`false`: a value without a code
/// or outside the key's range).
#[verifier::spinoff_prover]
fn tab_digits(p: &GPlan, q: usize, k: usize, col: &NCol, cl: usize, tlo: i128, tab: &Vec<u32>, nv: usize,
    ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::Tab { ne: NExpr::Col { k: k2, col: c2, len: l2 }, lo: tl, tab: t2, vals: v2, .. }
            && k2 == k && c2 == *col && l2 == cl && tl == tlo && (*t2)@ == tab@ && (*v2)@.len() == nv,
        ncol_len(*col) == cl,
        tab@.len() <= TAB_MAX,
        -0x1_0000_0000_0000_0000i128 <= tlo <= 0x1_0000_0000_0000_0000i128,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < -0x1_0000_0000_0000_0000 || lo > 0x1_0000_0000_0000_0000 {
        return false;
    }
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            -0x1_0000_0000_0000_0000 <= lo <= 0x1_0000_0000_0000_0000,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::Tab { ne: NExpr::Col { k: k2, col: c2, len: l2 }, lo: tl, tab: t2, vals: v2, .. }
                && k2 == k && c2 == *col && l2 == cl && tl == tlo && (*t2)@ == tab@ && (*v2)@.len() == nv,
            ncol_len(*col) == cl,
            tab@.len() <= TAB_MAX,
            -0x1_0000_0000_0000_0000i128 <= tlo <= 0x1_0000_0000_0000_0000i128,
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        let v: i128 = match col {
            NCol::I32(v) => v[id] as i128,
            NCol::I64(v) => v[id] as i128,
            NCol::N(v) => v[id],
        };
        let x = match tab_eval(tlo, tab, nv, v) {
            Some(x) => x,
            None => { return false; },
        };
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(v as int == ncol_val(*col, id as int));
            assert(nx_spec(NExpr::Col { k, col: *col, len: cl }, t) == Some(v as int));
            assert(kf_int(p.keys@[q as int], t) == Some(x as int));
        }
        if x < lo || x > lo + 0x7fff_ffff_ffff_ffff || x - lo >= rd as i128 {
            return false;
        }
        let d = (x - lo) as usize;
        let g = gix[i];
        proof {
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

/// The digit of a key `q` that is the year of a stored date column (input `k`) appended to the dense indexes of
/// tuples `b .. b + len`, computed straight from the stored days (`false`: a year outside the key's range).
#[verifier::spinoff_prover]
fn year_digits(p: &GPlan, q: usize, k: usize, col: &'static [i32], cl: usize, ids: &Vec<Vec<u32>>, n: usize,
    b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::Year { k: k2, col: c2, len: l2 } && k2 == k && c2 == col && l2 == cl,
        col@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < -0x1_0000_0000_0000_0000 || lo > 0x1_0000_0000_0000_0000 {
        return false;
    }
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            -0x1_0000_0000_0000_0000 <= lo <= 0x1_0000_0000_0000_0000,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::Year { k: k2, col: c2, len: l2 } && k2 == k && c2 == col && l2 == cl,
            col@.len() == cl,
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        let x: i128 = year_nu(col[id]);
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(p.keys@[q as int], t) == Some(x as int));
        }
        if x < lo || x > lo + 0x7fff_ffff_ffff_ffff || x - lo >= rd as i128 {
            return false;
        }
        let d = (x - lo) as usize;
        let g = gix[i];
        proof {
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

fn yeart_digits(p: &GPlan, q: usize, k: usize, col: &'static [i32], cl: usize, dlo: i32, tab: &Vec<i32>, ids: &Vec<Vec<u32>>, n: usize,
    b: usize, len: usize, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        q < p.nk,
        p.keys@[q as int] matches KFn::YearT { k: k2, col: c2, len: l2, dlo: d2, tab: t2 } && k2 == k && c2 == col && l2 == cl
            && d2 == dlo && (*t2)@ == tab@,
        col@.len() == cl,
        tab@.len() <= TAB_MAX,
        -0x4000_0000 <= dlo <= 0x4000_0000,
        forall|o: int| 0 <= o < tab@.len() ==> #[trigger] tab@[o] as int == year_of(dlo + o),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(gix)@.len() == BW,
        forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, old(gix)@[i] as int),
    ensures
        final(gix)@.len() == BW,
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q + 1, final(gix)@[i] as int),
    no_unwind
{
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    let lo = p.lo[q];
    let rd = p.rad[q];
    if lo < -0x1_0000_0000_0000_0000 || lo > 0x1_0000_0000_0000_0000 {
        return false;
    }
    let ghost g0 = gix@;
    let mut i: usize = 0;
    while i < len
        invariant
            -0x1_0000_0000_0000_0000 <= lo <= 0x1_0000_0000_0000_0000,
            plan_wf(*p),
            q < p.nk,
            p.keys@[q as int] matches KFn::YearT { k: k2, col: c2, len: l2, dlo: d2, tab: t2 } && k2 == k && c2 == col && l2 == cl
                && d2 == dlo && (*t2)@ == tab@,
            col@.len() == cl,
            tab@.len() <= TAB_MAX,
            -0x4000_0000 <= dlo <= 0x4000_0000,
            forall|o: int| 0 <= o < tab@.len() ==> #[trigger] tab@[o] as int == year_of(dlo + o),
            ids_len_ok(ids@, n as int),
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            len <= BW,
            lo == p.lo@[q as int],
            rd == p.rad@[q as int],
            gix@.len() == BW,
            i <= len,
            forall|i2: int| i <= i2 < len ==> #[trigger] gix@[i2] == g0[i2],
            forall|i2: int| 0 <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, g0[i2] as int),
            forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = ids_tuple(ids@, b + i);
        let dd = col[id];
        let off: i64 = dd as i64 - dlo as i64;
        let x: i128 = if 0 <= off && off < tab.len() as i64 {
            proof { assert(tab@[off as int] as int == year_of(dlo + off)); }
            tab[off as usize] as i128
        } else {
            year_nu(dd)
        };
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(p.keys@[q as int], t) == Some(x as int));
        }
        if x < lo || x > lo + 0x7fff_ffff_ffff_ffff || x - lo >= rd as i128 {
            return false;
        }
        let d = (x - lo) as usize;
        let g = gix[i];
        proof {
            assert(kpre(*p, t, q as int, g as int));
            lemma_kstep(*p, t, q as int, g as int, x as int);
            assert(p.space <= DMAX_SPACE);
        }
        let ng = g * rd + d;
        let ghost before = gix@;
        gix[i] = ng;
        proof {
            assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] gix@[i2] == g0[i2] by {
                assert(gix@[i2] == before[i2]);
            }
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                if i2 < i { assert(gix@[i2] == before[i2]); }
            }
        }
        i = i + 1;
    }
    true
}

/// The dense group index of tuples `b .. b + len` into `gix[0 .. len]` (`false`: a key without a digit in range).
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
pub fn blk_keys(p: &GPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, gix: &mut Vec<usize>) -> (ok: bool)
    requires
        plan_wf(*p),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(stk)@.len() == p.span * BW,
        old(gix)@.len() == BW,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(gix)@.len() == BW,
        ok ==> keys_blk(*p, ids@, b as int, len as int, final(gix)@),
    no_unwind
{
    let mut i0: usize = 0;
    while i0 < len
        invariant
            plan_wf(*p),
            len <= BW,
            gix@.len() == BW,
            i0 <= len,
            forall|i: int| 0 <= i < i0 ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), 0, gix@[i] as int),
        decreases len - i0,
    {
        proof { lemma_kpre0(*p, ids_tuple(ids@, b + i0)); }
        gix[i0] = 0;
        i0 = i0 + 1;
    }
    let nk = p.nk;
    let mut q: usize = 0;
    while q < nk
        invariant
            plan_wf(*p),
            ids_len_ok(ids@, n as int),
            b + len <= n,
            len <= BW,
            stk@.len() == p.span * BW,
            gix@.len() == BW,
            nk == p.nk,
            q <= nk,
            forall|i: int| 0 <= i < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i), q as int, gix@[i] as int),
        decreases nk - q,
    {
        // a dictionary key or a stored integer column: its digits straight from the codes / values
        let mut dict = false;
        match &p.keys[q] {
            KFn::Dict { k, codes, len: cl, .. } => {
                if !dict_digits(p, q, *k, *codes, *cl, ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            KFn::Num { ne: NExpr::Col { k, col, len: cl }, .. } => {
                proof {
                    assert(kf_wf(p.keys@[q as int]));
                }
                if !col_digits(p, q, *k, col, *cl, ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            KFn::Tab { ne: NExpr::Col { k, col, len: cl }, lo: tlo, tab, vals, .. } => {
                proof {
                    assert(kf_wf(p.keys@[q as int]));
                }
                if !tab_digits(p, q, *k, col, *cl, *tlo, &**tab, vals.len(), ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            KFn::Year { k, col, len: cl } => {
                proof {
                    assert(kf_wf(p.keys@[q as int]));
                }
                if !year_digits(p, q, *k, *col, *cl, ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            KFn::YearT { k, col, len: cl, dlo, tab } => {
                proof {
                    assert(kf_wf(p.keys@[q as int]));
                }
                if !yeart_digits(p, q, *k, *col, *cl, *dlo, &**tab, ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            KFn::Dk { k, codes, len: cl, offs, bytes } => {
                proof {
                    assert(kf_wf(p.keys@[q as int]));
                    lemma_dk_wf(*codes, offs@, bytes@, *cl as int);
                }
                if !dk_digits(p, q, *k, codes, *cl, ids, n, b, len, gix) {
                    return false;
                }
                dict = true;
            },
            _ => {},
        }
        if dict {
            q = q + 1;
            continue;
        }
        proof {
            assert(kspan(p.keys@[q as int]) <= p.span);
            assert(kspan(p.keys@[q as int]) * len <= p.span * BW) by (nonlinear_arith)
                requires kspan(p.keys@[q as int]) <= p.span, len <= BW;
        }
        if !bk_eval(&p.keys[q], ids, n, b, len, stk, 0) {
            return false;
        }
        proof {
            assert(len <= p.span * BW) by (nonlinear_arith) requires 1 <= p.span, len <= BW;
        }
        let lo = p.lo[q];
        let rd = p.rad[q];
        let mut i: usize = 0;
        while i < len
            invariant
                plan_wf(*p),
                len <= BW,
                gix@.len() == BW,
                nk == p.nk,
                q < nk,
                lo == p.lo@[q as int],
                rd == p.rad@[q as int],
                stk@.len() == p.span * BW,
                len <= p.span * BW,
                kslots(p.keys@[q as int], ids@, b as int, len as int, stk@, 0),
                i <= len,
                forall|i2: int| i <= i2 < len ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, gix@[i2] as int),
                forall|i2: int| 0 <= i2 < i ==> #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int),
            decreases len - i,
        {
            let x = stk[i];
            let ghost t = ids_tuple(ids@, b + i);
            proof {
                assert(bt(ids@, b as int, i as int) == t);
                assert(kf_int(p.keys@[q as int], t) == Some(stk@[0 + i] as int));
            }
            if x < lo {
                return false;
            }
            let d128 = match sub_ck(x, lo) {
                Some(d) => d,
                None => { return false; },
            };
            if d128 >= rd as i128 {
                return false;
            }
            let d = d128 as usize;
            let g = gix[i];
            proof {
                assert(kpre(*p, t, q as int, g as int));
                lemma_kstep(*p, t, q as int, g as int, x as int);
                assert(p.space <= DMAX_SPACE);
            }
            let ng = g * rd + d;
            let ghost before = gix@;
            gix[i] = ng;
            proof {
                assert forall|i2: int| i + 1 <= i2 < len implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q as int, gix@[i2] as int) by {
                    assert(gix@[i2] == before[i2]);
                }
                assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] kpre(*p, ids_tuple(ids@, b + i2), q + 1, gix@[i2] as int) by {
                    if i2 < i { assert(gix@[i2] == before[i2]); }
                }
            }
            i = i + 1;
        }
        q = q + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < len implies keys_good(*p, #[trigger] ids_tuple(ids@, b + i))
            && gix@[i] as int == gidx(*p, ids_tuple(ids@, b + i)) && gix@[i] < p.space by {
            let t = ids_tuple(ids@, b + i);
            assert(kpre(*p, t, nk as int, gix@[i] as int));
            lemma_kfin(*p, t, gix@[i] as int);
            lemma_prodr_take(rads(*p), nk as int);
            assert(rads(*p).take(nk as int) =~= rads(*p));
        }
        assert(keys_blk(*p, ids@, b as int, len as int, gix@));
    }
    true
}

/// Aggregate `j`'s argument on tuple `i` of the block is in the block buffers (accumulated value and scale).
pub open spec fn vok(p: GPlan, iv: Seq<Vec<u32>>, b: int, bv: Seq<i128>, bs: Seq<u32>, i: int, j: int) -> bool {
    &&& ax_spec(p.args@[j], ids_tuple(iv, b + i)) is Some
    &&& p.ops@[j] >= 2 ==> bv[j * BW + i] as int == al(p, j, ids_tuple(iv, b + i))
            && bs[j * BW + i] as int == asc(p, j, ids_tuple(iv, b + i))
    &&& p.ops@[j] == 1 ==> bv[j * BW + i] as int == a_al(p.args@[j], ids_tuple(iv, b + i), p.tnum@[j], p.tsc@[j] as nat)
}

/// The accumulated value and scale of a constant CASE branch for aggregate `j` (as `vok` states them).
fn branch_val(p: &GPlan, j: usize, c: i128, ty: NTy) -> (r: Option<(i128, u32)>)
    requires
        plan_wf(*p),
        j < p.na,
        p.ops@[j as int] != 0,
    ensures
        r matches Some((v, s)) ==> {
            &&& p.ops@[j as int] >= 2 ==> v as int == (if p.ops@[j as int] == 3 { c * pow10((p.sc@[j as int] - tscale(ty)) as nat) } else { c as int })
                    && s as int == (if p.ops@[j as int] == 3 { tscale(ty) } else { 0 })
            &&& p.ops@[j as int] == 1 ==> v as int == (if p.tnum@[j as int] { c * pow10((p.tsc@[j as int] - tscale(ty)) as nat) } else { c as int })
        },
    no_unwind
{
    let op = p.ops[j];
    let sct: u32 = match ty { NTy::Int => 0, NTy::Num(s) => s };
    let (num, sc) = if op == 3 { (true, p.sc[j]) } else if op == 2 { (false, 0u32) } else { (p.tnum[j], p.tsc[j]) };
    if !num {
        return Some((c, 0u32));
    }
    if sct > sc || sc > 38 {
        return None;
    }
    let e = (sc - sct) as usize;
    let f = p.pw[e];
    let v = mul_ck(c, f)?;
    proof {
        assert(f as int == pow10(e as nat));
        assert(sct as int == tscale(ty));
    }
    Some((v, sct))
}

/// Aggregate `j`'s argument on tuples `b .. b + len` when it is `CASE WHEN <dictionary condition> THEN c1 ELSE c2
/// END`: per tuple one code and one truth from the table (`false`: another form, or an id out of range; only row `j`
/// of the buffers changed).
#[verifier::loop_isolation(false)]
fn case_codes_arg(p: &GPlan, j: usize, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, bv: &mut Vec<i128>,
    bs: &mut Vec<u32>) -> (ok: bool)
    requires
        plan_wf(*p),
        j < p.na,
        p.ops@[j as int] != 0,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
    ensures
        final(bv)@.len() == old(bv)@.len(),
        final(bs)@.len() == old(bs)@.len(),
        forall|x: int| 0 <= x < final(bv)@.len() && !(j * BW <= x < j * BW + len) ==> final(bv)@[x] == old(bv)@[x] && final(bs)@[x] == old(bs)@[x],
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] vok(*p, ids@, b as int, final(bv)@, final(bs)@, i, j as int),
    no_unwind
{
    match &p.args[j] {
        AExpr::Case(NCond::Codes { k, codes, len: cl, tab }, x, y) => {
            match (&**x, &**y) {
                (AExpr::N(NExpr::Const(ca), ta), AExpr::N(NExpr::Const(cb), tb)) => {
                    let (va, sa) = match branch_val(p, j, *ca, *ta) { Some(r) => r, None => { return false; } };
                    let (vb, sb) = match branch_val(p, j, *cb, *tb) { Some(r) => r, None => { return false; } };
                    if *k >= ids.len() {
                        return false;
                    }
                    let l = &ids[*k];
                    let ghost a = p.args@[j as int];
                    proof {
                        assert(l@.len() == n);
                        assert(j * BW + BW <= p.na * BW) by (nonlinear_arith) requires j < p.na;
                        assert(nc_wf(NCond::Codes { k: *k, codes: *codes, len: *cl, tab: *tab }));
                    }
                    let base = j * BW;
                    let ghost bv0 = bv@;
                    let ghost bs0 = bs@;
                    let mut i: usize = 0;
                    while i < len
                        invariant
                            *k < ids@.len(),
                            l@ == ids@[*k as int]@,
                            l@.len() == n,
                            b + len <= n,
                            base == j * BW,
                            base + BW <= bv@.len(),
                            bv@.len() == bv0.len(),
                            bs@.len() == bs0.len(),
                            i <= len,
                            len <= BW,
                            codes@.len() == *cl,
                            forall|z: int| 0 <= z < *cl ==> (#[trigger] codes@[z] as int) < tab@.len(),
                            forall|z: int| 0 <= z < bv@.len() && !(base <= z < base + i) ==> bv@[z] == bv0[z] && bs@[z] == bs0[z],
                            forall|i2: int| 0 <= i2 < i ==> #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, j as int),
                        decreases len - i,
                    {
                        let id = l[b + i] as usize;
                        if id >= *cl {
                            return false;
                        }
                        let h = tab[codes[id] as usize];
                        let ghost before_v = bv@;
                        let ghost before_s = bs@;
                        bv[base + i] = if h { va } else { vb };
                        bs[base + i] = if h { sa } else { sb };
                        proof {
                            let t = ids_tuple(ids@, b + i);
                            assert(t[*k as int] == ids@[*k as int]@[b + i]);
                            assert(nc_spec(NCond::Codes { k: *k, codes: *codes, len: *cl, tab: *tab }, t) == Some(h));
                            assert(nx_spec(NExpr::Const(*ca), t) == Some(*ca as int));
                            assert(nx_spec(NExpr::Const(*cb), t) == Some(*cb as int));
                            assert(ax_spec(**x, t) == Some((*ca as int, *ta)));
                            assert(ax_spec(**y, t) == Some((*cb as int, *tb)));
                            assert(ax_spec(a, t) == (if h { Some((*ca as int, *ta)) } else { Some((*cb as int, *tb)) }));
                            assert(vok(*p, ids@, b as int, bv@, bs@, i as int, j as int));
                            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, j as int) by {
                                if i2 < i {
                                    assert(vok(*p, ids@, b as int, before_v, before_s, i2, j as int));
                                    assert(bv@[j * BW + i2] == before_v[j * BW + i2]);
                                    assert(bs@[j * BW + i2] == before_s[j * BW + i2]);
                                }
                            }
                        }
                        i = i + 1;
                    }
                    true
                },
                _ => false,
            }
        },
        _ => false,
    }
}

/// The arguments of tuples `b .. b + len` into the block buffers (`bv`, `bs`: one row of `BW` per aggregate).
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
fn blk_args(p: &GPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    bv: &mut Vec<i128>, bs: &mut Vec<u32>) -> (ok: bool)
    requires
        plan_wf(*p),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(stk)@.len() == p.span * BW,
        old(sst)@.len() == p.span * BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(sst)@.len() == old(sst)@.len(),
        final(bv)@.len() == old(bv)@.len(),
        final(bs)@.len() == old(bs)@.len(),
        ok ==> forall|i: int, j: int| 0 <= i < len && 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] vok(*p, ids@, b as int, final(bv)@, final(bs)@, i, j),
    no_unwind
{
    let na = p.na;
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            ids_len_ok(ids@, n as int),
            b + len <= n,
            len <= BW,
            stk@.len() == p.span * BW,
            sst@.len() == p.span * BW,
            bv@.len() == p.na * BW,
            bs@.len() == p.na * BW,
            na == p.na,
            j <= na,
            forall|i: int, jj: int| 0 <= i < len && 0 <= jj < j && p.ops@[jj] != 0 ==> #[trigger] vok(*p, ids@, b as int, bv@, bs@, i, jj),
        decreases na - j,
    {
        let ghost bvb = bv@;
        let ghost bsb = bs@;
        let special = p.ops[j] != 0 && case_codes_arg(p, j, ids, n, b, len, bv, bs);
        proof {
            // a special attempt changes row j only
            assert forall|i2: int, jj: int| 0 <= i2 < len && 0 <= jj < j && p.ops@[jj] != 0 implies
                #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, jj) by {
                assert(vok(*p, ids@, b as int, bvb, bsb, i2, jj));
                assert(jj * BW + i2 < j * BW) by (nonlinear_arith) requires jj < j, i2 < BW, i2 >= 0;
                assert(0 <= jj * BW + i2) by (nonlinear_arith) requires jj >= 0, i2 >= 0;
                assert(bv@[jj * BW + i2] == bvb[jj * BW + i2]);
                assert(bs@[jj * BW + i2] == bsb[jj * BW + i2]);
            }
        }
        if special {
            proof {
                assert forall|i2: int, jj: int| 0 <= i2 < len && 0 <= jj < j + 1 && p.ops@[jj] != 0 implies
                    #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, jj) by {
                    if jj < j {
                        assert(vok(*p, ids@, b as int, bv@, bs@, i2, jj));
                    }
                }
            }
        } else if p.ops[j] != 0 {
            let num = p.tnum[j];
            let tsc = p.tsc[j];
            proof {
                assert(aspan(p.args@[j as int]) <= p.span);
                assert(aspan(p.args@[j as int]) * len <= p.span * BW) by (nonlinear_arith)
                    requires aspan(p.args@[j as int]) <= p.span, len <= BW;
                assert(ax_typed(p.args@[j as int], num, tsc as nat));
            }
            if !ba_eval(&p.args[j], ids, n, b, len, stk, sst, 0, num, tsc, &p.pw) {
                return false;
            }
            proof {
                assert(j * BW + len <= p.na * BW) by (nonlinear_arith) requires j < p.na, len <= BW;
            }
            let base = j * BW;
            let ghost bv0 = bv@;
            let ghost bs0 = bs@;
            let mut i: usize = 0;
            while i < len
                invariant
                    plan_wf(*p),
                    len <= BW,
                    bv@.len() == p.na * BW,
                    bs@.len() == p.na * BW,
                    stk@.len() == p.span * BW,
                    sst@.len() == p.span * BW,
                    j < na,
                    na == p.na,
                    base == j * BW,
                    base + len <= p.na * BW,
                    num == p.tnum@[j as int],
                    tsc == p.tsc@[j as int],
                    p.ops@[j as int] != 0,
                    aslots(p.args@[j as int], ids@, b as int, len as int, stk@, sst@, 0, num, tsc as nat),
                    i <= len,
                    forall|x: int| 0 <= x < bv@.len() && !(base <= x < base + i) ==> bv@[x] == bv0[x] && bs@[x] == bs0[x],
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, j as int),
                decreases len - i,
            {
                let ghost t = ids_tuple(ids@, b + i);
                proof {
                    assert(aok(p.args@[j as int], ids@, b as int, stk@, sst@, 0, num, tsc as nat, i as int));
                    assert(bt(ids@, b as int, i as int) == t);
                }
                let ghost before_v = bv@;
                let ghost before_s = bs@;
                bv[base + i] = stk[i];
                bs[base + i] = sst[i];
                proof {
                    assert(vok(*p, ids@, b as int, bv@, bs@, i as int, j as int));
                    assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, j as int) by {
                        if i2 < i {
                            assert(vok(*p, ids@, b as int, before_v, before_s, i2, j as int));
                            assert(bv@[j * BW + i2] == before_v[j * BW + i2]);
                            assert(bs@[j * BW + i2] == before_s[j * BW + i2]);
                        }
                    }
                }
                i = i + 1;
            }
            proof {
                assert forall|i2: int, jj: int| 0 <= i2 < len && 0 <= jj < j + 1 && p.ops@[jj] != 0 implies
                    #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, jj) by {
                    if jj < j {
                        assert(vok(*p, ids@, b as int, bv0, bs0, i2, jj));
                        assert(jj * BW + i2 < base) by (nonlinear_arith) requires jj < j, i2 < BW, base == j * BW, i2 >= 0;
                        assert(0 <= jj * BW + i2) by (nonlinear_arith) requires jj >= 0, i2 >= 0;
                        assert(bv@[jj * BW + i2] == bv0[jj * BW + i2]);
                        assert(bs@[jj * BW + i2] == bs0[jj * BW + i2]);
                    }
                }
            }
        } else {
            proof {
                assert forall|i2: int, jj: int| 0 <= i2 < len && 0 <= jj < j + 1 && p.ops@[jj] != 0 implies
                    #[trigger] vok(*p, ids@, b as int, bv@, bs@, i2, jj) by {
                }
            }
        }
        j = j + 1;
    }
    true
}

pub open spec fn blk_good(p: GPlan, iv: Seq<Vec<u32>>, b: int, len: int, gix: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < len ==> good(p, #[trigger] ids_tuple(iv, b + i)) && gix[i] as int == gidx(p, ids_tuple(iv, b + i))
        && gix[i] < p.space
}

/// Everything the accumulation needs of tuples `b .. b + len`: each tuple good, its dense group in `gix`, its
/// aggregate arguments in `bv`, `bs` (`false`: some tuple is not good, or a value outside the representation).
#[verifier::spinoff_prover]
pub fn blk_plan(p: &GPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>) -> (ok: bool)
    requires
        plan_wf(*p),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        len <= BW,
        old(stk)@.len() == p.span * BW,
        old(sst)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(sst)@.len() == old(sst)@.len(),
        final(gix)@.len() == BW,
        final(bv)@.len() == old(bv)@.len(),
        final(bs)@.len() == old(bs)@.len(),
        ok ==> blk_good(*p, ids@, b as int, len as int, final(gix)@),
        ok ==> forall|i: int, j: int| 0 <= i < len && 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] vok(*p, ids@, b as int, final(bv)@, final(bs)@, i, j),
    no_unwind
{
    if !blk_nonull(ids, n, b, len) {
        return false;
    }
    if !blk_checks(p, ids, n, b, len, stk) {
        return false;
    }
    if !blk_keys(p, ids, n, b, len, stk, gix) {
        return false;
    }
    if !blk_args(p, ids, n, b, len, stk, sst, bv, bs) {
        return false;
    }
    proof {
        assert forall|i: int| 0 <= i < len implies good(*p, #[trigger] ids_tuple(ids@, b + i))
            && gix@[i] as int == gidx(*p, ids_tuple(ids@, b + i)) && gix@[i] < p.space by {
            let t = ids_tuple(ids@, b + i);
            assert(nonull(t));
            assert(checks_good(*p, t));
            assert(keys_blk(*p, ids@, b as int, len as int, gix@));
            assert(keys_good(*p, t));
            assert forall|j: int| 0 <= j < p.na && p.ops@[j] != 0 implies #[trigger] ax_spec(p.args@[j], t) is Some by {
                assert(vok(*p, ids@, b as int, bv@, bs@, i, j));
            }
            assert(args_good(*p, t));
            assert(good(*p, t));
            assert(gix@[i] as int == gidx(*p, t));
        }
        assert(blk_good(*p, ids@, b as int, len as int, gix@));
    }
    true
}

// ------------------------------------------------------------------------------------------- accumulation

pub open spec fn ing(p: GPlan, iv: Seq<Vec<u32>>, g: int, r: int) -> bool {
    good(p, ids_tuple(iv, r)) && gidx(p, ids_tuple(iv, r)) == g
}

pub open spec fn gcnt(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int) -> int
    decreases hi - lo,
{
    if hi <= lo { 0 } else { gcnt(p, iv, lo, hi - 1, g) + if ing(p, iv, g, hi - 1) { 1int } else { 0int } }
}

/// The sum of the aligned arguments of aggregate `j` over the tuples of `lo .. hi` in group `g`.
pub open spec fn gsum(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int, j: int) -> int
    decreases hi - lo,
{
    if hi <= lo {
        0
    } else {
        gsum(p, iv, lo, hi - 1, g, j) + if ing(p, iv, g, hi - 1) { aadd(p, j, ids_tuple(iv, hi - 1)) } else { 0int }
    }
}

/// The largest argument scale of aggregate `j` over the tuples of `lo .. hi` in group `g` (0 for none).
pub open spec fn gmsc(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int, j: int) -> int
    decreases hi - lo,
{
    if hi <= lo {
        0
    } else {
        let m = gmsc(p, iv, lo, hi - 1, g, j);
        if ing(p, iv, g, hi - 1) && asc(p, j, ids_tuple(iv, hi - 1)) > m { asc(p, j, ids_tuple(iv, hi - 1)) } else { m }
    }
}

/// The accumulators of the tuples `lo .. hi`: per group its count and a representative tuple, per group and
/// aggregate the sum and largest scale.
pub open spec fn acc_ok(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>,
    msc: Seq<u32>) -> bool {
    &&& cnt.len() == p.space
    &&& rep.len() == p.space
    &&& sum.len() == p.space * p.na
    &&& msc.len() == p.space * p.na
    &&& forall|g: int| 0 <= g < p.space ==> #[trigger] cnt[g] as int == gcnt(p, iv, lo, hi, g)
    &&& forall|g: int| 0 <= g < p.space && cnt[g] > 0 ==> lo <= #[trigger] rep[g] < hi && ing(p, iv, g, rep[g] as int)
    &&& forall|g: int, j: int| 0 <= g < p.space && 0 <= j < p.na ==>
            #[trigger] sum[cix(g, j, p.na as int)] as int == gsum(p, iv, lo, hi, g, j)
            && msc[cix(g, j, p.na as int)] as int == gmsc(p, iv, lo, hi, g, j)
}

pub proof fn lemma_gcnt_bound(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int)
    requires lo <= hi,
    ensures 0 <= gcnt(p, iv, lo, hi, g) <= hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_gcnt_bound(p, iv, lo, hi - 1, g);
    }
}

pub proof fn lemma_gmsc_nonneg(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int, j: int)
    ensures 0 <= gmsc(p, iv, lo, hi, g, j),
    decreases hi - lo,
{
    if hi > lo {
        lemma_gmsc_nonneg(p, iv, lo, hi - 1, g, j);
    }
}

pub proof fn lemma_merge(p: GPlan, iv: Seq<Vec<u32>>, lo: int, mid: int, hi: int, g: int, j: int)
    requires lo <= mid <= hi,
    ensures
        gcnt(p, iv, lo, hi, g) == gcnt(p, iv, lo, mid, g) + gcnt(p, iv, mid, hi, g),
        gsum(p, iv, lo, hi, g, j) == gsum(p, iv, lo, mid, g, j) + gsum(p, iv, mid, hi, g, j),
        gmsc(p, iv, lo, hi, g, j) == if gmsc(p, iv, lo, mid, g, j) >= gmsc(p, iv, mid, hi, g, j) {
            gmsc(p, iv, lo, mid, g, j) } else { gmsc(p, iv, mid, hi, g, j) },
    decreases hi - mid,
{
    if hi > mid {
        lemma_merge(p, iv, lo, mid, hi - 1, g, j);
        lemma_gmsc_nonneg(p, iv, lo, mid, g, j);
        lemma_gmsc_nonneg(p, iv, mid, hi - 1, g, j);
    } else {
        lemma_gmsc_nonneg(p, iv, lo, mid, g, j);
    }
}

pub proof fn lemma_acc_empty(p: GPlan, iv: Seq<Vec<u32>>, lo: int, cnt: Seq<i64>, rep: Seq<u32>, sum: Seq<i128>, msc: Seq<u32>)
    requires
        plan_wf(p),
        cnt == Seq::new(p.space as nat, |_i: int| 0i64),
        rep.len() == p.space,
        sum == Seq::new((p.space * p.na) as nat, |_i: int| 0i128),
        msc == Seq::new((p.space * p.na) as nat, |_i: int| 0u32),
    ensures acc_ok(p, iv, lo, lo, cnt, rep, sum, msc),
{
    assert forall|g: int, j: int| 0 <= g < p.space && 0 <= j < p.na implies
        #[trigger] sum[cix(g, j, p.na as int)] as int == gsum(p, iv, lo, lo, g, j)
        && msc[cix(g, j, p.na as int)] as int == gmsc(p, iv, lo, lo, g, j) by {
        lemma_grid(g, j, p.na as int, p.space as int);
    }
}

pub open spec fn all_good(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi ==> #[trigger] good(p, ids_tuple(iv, r))
}

/// `vals`, `scs` hold the accumulated arguments of the tuple (for sums).
pub open spec fn vals_ok(p: GPlan, t: Seq<u32>, vals: Seq<i128>, scs: Seq<u32>) -> bool {
    forall|q: int| 0 <= q < p.na && p.ops@[q] >= 2 ==> #[trigger] vals[q] as int == al(p, q, t) && scs[q] as int == asc(p, q, t)
}

pub open spec fn vals_upto(p: GPlan, t: Seq<u32>, vals: Seq<i128>, scs: Seq<u32>, j: int) -> bool {
    forall|q: int| 0 <= q < j && p.ops@[q] >= 2 ==> #[trigger] vals[q] as int == al(p, q, t) && scs[q] as int == asc(p, q, t)
}

/// Tuple `r` (good, dense group `g`, aggregate arguments in `vals`, `scs`) accumulated: the accumulators of
/// `lo .. r` become those of `lo .. r + 1` (`false`: a sum outside `i128`).
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
fn acc_one(p: &GPlan, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(lo): Ghost<int>, r: usize, g: usize, vals: &Vec<i128>,
    scs: &Vec<u32>, cnt: &mut Vec<i64>, rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>) -> (ok: bool)
    requires
        plan_wf(*p),
        0 <= lo <= r,
        r < 0x1_0000_0000,
        vals@.len() == p.na,
        scs@.len() == p.na,
        good(*p, ids_tuple(iv, r as int)),
        g as int == gidx(*p, ids_tuple(iv, r as int)),
        g < p.space,
        vals_ok(*p, ids_tuple(iv, r as int), vals@, scs@),
        acc_ok(*p, iv, lo, r as int, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> acc_ok(*p, iv, lo, r + 1, final(cnt)@, final(rep)@, final(sum)@, final(msc)@),
    no_unwind
{
    let na = p.na;
    let ghost t = ids_tuple(iv, r as int);
    let ghost c0 = cnt@;
    let ghost r0 = rep@;
    let ghost s0 = sum@;
    let ghost m0 = msc@;
    proof {
        lemma_gcnt_bound(*p, iv, lo, r as int, g as int);
        assert(cnt@[g as int] as int == gcnt(*p, iv, lo, r as int, g as int));
    }
    let cg = cnt[g];
    if cg == 0 {
        rep[g] = r as u32;
    }
    cnt[g] = cg + 1;
    proof {
        assert(p.space * na <= 0x1000_0000) by (nonlinear_arith) requires p.space * (na + 1) <= 0x1000_0000, p.space >= 1, na >= 0;
    }
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(*p),
            na == p.na,
            g < p.space,
            p.space * na <= 0x1000_0000,
            cnt@.len() == p.space,
            rep@.len() == p.space,
            j <= na,
            vals@.len() == p.na,
            scs@.len() == p.na,
            sum@.len() == p.space * p.na,
            msc@.len() == p.space * p.na,
            t == ids_tuple(iv, r as int),
            good(*p, t),
            vals_ok(*p, t, vals@, scs@),
            forall|x: int| 0 <= x < sum@.len() && !(g * na <= x < g * na + j) ==> #[trigger] sum@[x] == s0[x],
            forall|x: int| 0 <= x < msc@.len() && !(g * na <= x < g * na + j) ==> #[trigger] msc@[x] == m0[x],
            forall|q: int| 0 <= q < j ==>
                #[trigger] sum@[cix(g as int, q, na as int)] as int == s0[cix(g as int, q, na as int)] as int + aadd(*p, q, t)
                && msc@[cix(g as int, q, na as int)] as int == (if p.ops@[q] >= 2 && asc(*p, q, t) > m0[cix(g as int, q, na as int)] as int {
                    asc(*p, q, t) } else { m0[cix(g as int, q, na as int)] as int }),
        decreases na - j,
    {
        proof {
            lemma_grid(g as int, j as int, na as int, p.space as int);
        }
        let x = g * na + j;
        if p.ops[j] >= 2 {
            let v = vals[j];
            let s = sum[x];
            let ns = match add_ck(s, v) {
                Some(z) => z,
                None => { return false; },
            };
            sum[x] = ns;
            let sc = scs[j];
            if sc > msc[x] {
                msc[x] = sc;
            }
        }
        j = j + 1;
    }
    proof {
        let tr = r as int;
        assert(t == ids_tuple(iv, tr));
        assert forall|g2: int| 0 <= g2 < p.space implies #[trigger] cnt@[g2] as int == gcnt(*p, iv, lo, tr + 1, g2) by {
            assert(ing(*p, iv, g2, tr) == (g2 == g));
        }
        assert forall|g2: int| 0 <= g2 < p.space && cnt@[g2] > 0 implies
            lo <= #[trigger] rep@[g2] < tr + 1 && ing(*p, iv, g2, rep@[g2] as int) by {
            if g2 != g {
                assert(c0[g2] > 0);
            }
        }
        assert forall|g2: int, j2: int| 0 <= g2 < p.space && 0 <= j2 < p.na implies
            #[trigger] sum@[cix(g2, j2, p.na as int)] as int == gsum(*p, iv, lo, tr + 1, g2, j2)
            && msc@[cix(g2, j2, p.na as int)] as int == gmsc(*p, iv, lo, tr + 1, g2, j2) by {
            lemma_grid(g2, j2, na as int, p.space as int);
            assert(ing(*p, iv, g2, tr) == (g2 == g));
            if g2 == g {
                let x = cix(g2, j2, na as int);
                assert(sum@[x] as int == s0[x] as int + aadd(*p, j2, t));
                if p.ops@[j2] < 2 {
                    assert(asc(*p, j2, t) == 0);
                    lemma_gmsc_nonneg(*p, iv, lo, tr, g2, j2);
                }
            } else {
                let x = cix(g2, j2, na as int);
                if g2 < g {
                    assert(g2 * na + na <= g * na) by (nonlinear_arith) requires g2 < g, na >= 0;
                } else {
                    assert(g * na + na <= g2 * na) by (nonlinear_arith) requires g < g2, na >= 0;
                }
                assert(sum@[x] == s0[x]);
                assert(msc@[x] == m0[x]);
            }
        }
        assert(acc_ok(*p, iv, lo, r + 1, cnt@, rep@, sum@, msc@));
    }
    true
}

/// Accumulate tuples `lo .. hi` of the list block by block (`false`: some tuple is not good, or a value outside the
/// representation).
#[verifier::spinoff_prover]
fn acc_range(p: &GPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, vals: &mut Vec<i128>, scs: &mut Vec<u32>,
    stk: &mut Vec<i128>, sst: &mut Vec<u32>, gix: &mut Vec<usize>, bv: &mut Vec<i128>, bs: &mut Vec<u32>,
    cnt: &mut Vec<i64>, rep: &mut Vec<u32>, sum: &mut Vec<i128>, msc: &mut Vec<u32>) -> (ok: bool)
    requires
        plan_wf(*p),
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        n < 0x1_0000_0000,
        old(vals)@.len() == p.na,
        old(scs)@.len() == p.na,
        old(stk)@.len() == p.span * BW,
        old(sst)@.len() == p.span * BW,
        old(gix)@.len() == BW,
        old(bv)@.len() == p.na * BW,
        old(bs)@.len() == p.na * BW,
        acc_ok(*p, ids@, lo as int, lo as int, old(cnt)@, old(rep)@, old(sum)@, old(msc)@),
    ensures
        final(cnt)@.len() == p.space,
        final(rep)@.len() == p.space,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        ok ==> acc_ok(*p, ids@, lo as int, hi as int, final(cnt)@, final(rep)@, final(sum)@, final(msc)@)
            && all_good(*p, ids@, lo as int, hi as int),
    no_unwind
{
    let ghost iv = ids@;
    let na = p.na;
    let mut r: usize = lo;
    while r < hi
        invariant
            plan_wf(*p),
            ids_len_ok(ids@, n as int),
            iv == ids@,
            lo <= r <= hi,
            hi <= n,
            n < 0x1_0000_0000,
            na == p.na,
            vals@.len() == p.na,
            scs@.len() == p.na,
            stk@.len() == p.span * BW,
            sst@.len() == p.span * BW,
            gix@.len() == BW,
            bv@.len() == p.na * BW,
            bs@.len() == p.na * BW,
            acc_ok(*p, iv, lo as int, r as int, cnt@, rep@, sum@, msc@),
            all_good(*p, iv, lo as int, r as int),
        decreases hi - r,
    {
        let len = if hi - r < BW { hi - r } else { BW };
        if !blk_plan(p, ids, n, r, len, stk, sst, gix, bv, bs) {
            return false;
        }
        proof {
            assert(blk_good(*p, iv, r as int, len as int, gix@));
        }
        proof {
            assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
        }
        let mut i: usize = 0;
        while i < len
            invariant
                plan_wf(*p),
                iv == ids@,
                lo <= r,
                r + len <= hi,
                hi <= n,
                n < 0x1_0000_0000,
                len <= BW,
                na == p.na,
                na * BW < 0x1000_0000,
                vals@.len() == p.na,
                scs@.len() == p.na,
                gix@.len() == BW,
                bv@.len() == p.na * BW,
                bs@.len() == p.na * BW,
                blk_good(*p, iv, r as int, len as int, gix@),
                forall|i2: int, j: int| 0 <= i2 < len && 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] vok(*p, iv, r as int, bv@, bs@, i2, j),
                i <= len,
                acc_ok(*p, iv, lo as int, r + i, cnt@, rep@, sum@, msc@),
                all_good(*p, iv, lo as int, r + i),
            decreases len - i,
        {
            let g = gix[i];
            let ghost t = ids_tuple(iv, r + i);
            let mut j: usize = 0;
            while j < na
                invariant
                    plan_wf(*p),
                    na == p.na,
                    na * BW < 0x1000_0000,
                    i < len,
                    len <= BW,
                    vals@.len() == p.na,
                    scs@.len() == p.na,
                    bv@.len() == p.na * BW,
                    bs@.len() == p.na * BW,
                    forall|j2: int| 0 <= j2 < p.na && p.ops@[j2] != 0 ==> #[trigger] vok(*p, iv, r as int, bv@, bs@, i as int, j2),
                    t == ids_tuple(iv, r + i),
                    j <= na,
                    vals_upto(*p, t, vals@, scs@, j as int),
                decreases na - j,
            {
                if p.ops[j] >= 2 {
                    proof {
                        assert(vok(*p, iv, r as int, bv@, bs@, i as int, j as int));
                        assert(j * BW + i < na * BW) by (nonlinear_arith) requires j < na, i < BW;
                    }
                    let ghost before_v = vals@;
                    let ghost before_s = scs@;
                    vals[j] = bv[j * BW + i];
                    scs[j] = bs[j * BW + i];
                    proof {
                        assert forall|q: int| 0 <= q < j + 1 && p.ops@[q] >= 2 implies
                            #[trigger] vals@[q] as int == al(*p, q, t) && scs@[q] as int == asc(*p, q, t) by {
                            if q < j {
                                assert(vals@[q] == before_v[q]);
                                assert(scs@[q] == before_s[q]);
                                assert(vals_upto(*p, t, before_v, before_s, j as int));
                            }
                        }
                        assert(vals_upto(*p, t, vals@, scs@, j + 1));
                    }
                }
                j = j + 1;
            }
            proof {
                assert(good(*p, ids_tuple(iv, r + i)));
                assert forall|q: int| 0 <= q < p.na && p.ops@[q] >= 2 implies
                    #[trigger] vals@[q] as int == al(*p, q, ids_tuple(iv, r + i)) && scs@[q] as int == asc(*p, q, ids_tuple(iv, r + i)) by {
                    assert(vals_upto(*p, t, vals@, scs@, na as int));
                }
                assert(vals_ok(*p, ids_tuple(iv, r + i), vals@, scs@));
            }
            if !acc_one(p, Ghost(iv), Ghost(lo as int), r + i, g, vals, scs, cnt, rep, sum, msc) {
                return false;
            }
            proof {
                assert forall|r2: int| lo <= r2 < r + i + 1 implies #[trigger] good(*p, ids_tuple(iv, r2)) by {
                    if r2 == r + i {
                        assert(good(*p, ids_tuple(iv, r + i)));
                    }
                }
            }
            i = i + 1;
        }
        r = r + len;
    }
    true
}

// =========================================================================================== parallel passes

pub open spec fn rng_ok(keys: Seq<KFn>, iv: Seq<Vec<u32>>, lo: int, hi: int, mn: Seq<i128>, mx: Seq<i128>) -> bool {
    &&& mn.len() == keys.len()
    &&& mx.len() == keys.len()
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < keys.len() ==> #[trigger] kf_int(keys[i], ids_tuple(iv, r)) is Some
            && mn[i] <= kf_int(keys[i], ids_tuple(iv, r))->Some_0 <= mx[i]
}

/// The key integer range of tuples `lo .. hi` (into `mn`, `mx`, which start as the empty range), block by block.
#[verifier::spinoff_prover]
fn range_scan(keys: &Vec<KFn>, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, stk: &mut Vec<i128>, ks: usize,
    mn: &mut Vec<i128>, mx: &mut Vec<i128>) -> (ok: bool)
    requires
        forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] keys@[i]) && kspan(keys@[i]) <= ks,
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        old(stk)@.len() == ks * BW,
        old(mn)@.len() == keys@.len(),
        old(mx)@.len() == keys@.len(),
    ensures
        final(mn)@.len() == keys@.len(),
        final(mx)@.len() == keys@.len(),
        ok ==> rng_ok(keys@, ids@, lo as int, hi as int, final(mn)@, final(mx)@)
            && forall|i: int| 0 <= i < keys@.len() ==> final(mn)@[i] <= old(mn)@[i] && final(mx)@[i] >= old(mx)@[i],
    no_unwind
{
    let ghost mn0 = mn@;
    let ghost mx0 = mx@;
    let nk = keys.len();
    let mut r: usize = lo;
    while r < hi
        invariant
            forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] keys@[i]) && kspan(keys@[i]) <= ks,
            ids_len_ok(ids@, n as int),
            lo <= r <= hi,
            hi <= n,
            nk == keys@.len(),
            stk@.len() == ks * BW,
            mn@.len() == nk,
            mx@.len() == nk,
            rng_ok(keys@, ids@, lo as int, r as int, mn@, mx@),
            forall|i: int| 0 <= i < nk ==> mn@[i] <= mn0[i] && mx@[i] >= mx0[i],
        decreases hi - r,
    {
        let len = if hi - r < BW { hi - r } else { BW };
        let ghost m1 = mn@;
        let ghost x1 = mx@;
        let mut q: usize = 0;
        while q < nk
            invariant
                forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] keys@[i]) && kspan(keys@[i]) <= ks,
                ids_len_ok(ids@, n as int),
                r + len <= hi,
                hi <= n,
                len <= BW,
                nk == keys@.len(),
                stk@.len() == ks * BW,
                q <= nk,
                mn@.len() == nk,
                mx@.len() == nk,
                forall|x: int| 0 <= x < nk ==> mn@[x] <= m1[x] && mx@[x] >= x1[x],
                forall|x: int| q <= x < nk ==> mn@[x] == m1[x] && mx@[x] == x1[x],
                forall|x: int, i: int| 0 <= x < q && 0 <= i < len ==> #[trigger] kf_int(keys@[x], ids_tuple(ids@, r + i)) is Some
                    && mn@[x] <= kf_int(keys@[x], ids_tuple(ids@, r + i))->Some_0 <= mx@[x],
            decreases nk - q,
        {
            proof {
                lemma_kspan_pos(keys@[q as int]);
                assert(kspan(keys@[q as int]) * len <= ks * BW) by (nonlinear_arith)
                    requires kspan(keys@[q as int]) <= ks, len <= BW;
                assert(len <= ks * BW) by (nonlinear_arith) requires 1 <= kspan(keys@[q as int]) <= ks, len <= BW;
            }
            if !bk_eval(&keys[q], ids, n, r, len, stk, 0) {
                return false;
            }
            let mut a = mn[q];
            let mut z = mx[q];
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == ks * BW,
                    len <= ks * BW,
                    i <= len,
                    a <= m1[q as int],
                    z >= x1[q as int],
                    kslots(keys@[q as int], ids@, r as int, len as int, stk@, 0),
                    forall|i2: int| 0 <= i2 < i ==> #[trigger] kf_int(keys@[q as int], ids_tuple(ids@, r + i2)) is Some
                        && a <= kf_int(keys@[q as int], ids_tuple(ids@, r + i2))->Some_0 <= z,
                decreases len - i,
            {
                let x = stk[i];
                proof {
                    assert(bt(ids@, r as int, i as int) == ids_tuple(ids@, r + i));
                    assert(kf_int(keys@[q as int], bt(ids@, r as int, i as int)) == Some(stk@[0 + i] as int));
                }
                if x < a { a = x; }
                if x > z { z = x; }
                i = i + 1;
            }
            let ghost mb = mn@;
            let ghost xb = mx@;
            mn[q] = a;
            mx[q] = z;
            proof {
                assert forall|x: int, i2: int| 0 <= x < q + 1 && 0 <= i2 < len implies #[trigger] kf_int(keys@[x], ids_tuple(ids@, r + i2)) is Some
                    && mn@[x] <= kf_int(keys@[x], ids_tuple(ids@, r + i2))->Some_0 <= mx@[x] by {
                    if x < q {
                        assert(mn@[x] == mb[x] && mx@[x] == xb[x]);
                    }
                }
            }
            q = q + 1;
        }
        proof {
            assert forall|r2: int, x: int| lo <= r2 < r + len && 0 <= x < keys@.len() implies
                #[trigger] kf_int(keys@[x], ids_tuple(ids@, r2)) is Some
                && mn@[x] <= kf_int(keys@[x], ids_tuple(ids@, r2))->Some_0 <= mx@[x] by {
                if r2 < r {
                    assert(kf_int(keys@[x], ids_tuple(ids@, r2)) is Some);
                } else {
                    let i2 = r2 - r;
                    assert(ids_tuple(ids@, r + i2) == ids_tuple(ids@, r2));
                    assert(kf_int(keys@[x], ids_tuple(ids@, r + i2)) is Some);
                }
            }
        }
        r = r + len;
    }
    true
}

/// One range task: the key integer range of tuples `lo .. hi`.
pub struct RTask {
    pub keys: Arc<Vec<KFn>>,
    pub ks: usize,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub stk: Vec<i128>,
    pub mn: Vec<i128>,
    pub mx: Vec<i128>,
}

impl WorkerTask for RTask {
    type Output = (Vec<i128>, Vec<i128>, bool);

    open spec fn pre(&self) -> bool {
        &&& forall|i: int| 0 <= i < (*self.keys)@.len() ==> kf_wf(#[trigger] (*self.keys)@[i]) && kspan((*self.keys)@[i]) <= self.ks
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.stk@.len() == self.ks * BW
        &&& self.mn@.len() == (*self.keys)@.len()
        &&& self.mx@.len() == (*self.keys)@.len()
    }

    open spec fn post(&self, out: (Vec<i128>, Vec<i128>, bool)) -> bool {
        out.2 ==> rng_ok((*self.keys)@, (*self.ids)@, self.lo as int, self.hi as int, out.0@, out.1@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<i128>, Vec<i128>, bool)) {
        let RTask { keys, ks, ids, n, lo, hi, stk, mn, mx } = self;
        let mut stk = stk;
        let mut mn = mn;
        let mut mx = mx;
        let kr: &Vec<KFn> = &*keys;
        let ir: &Vec<Vec<u32>> = &*ids;
        let ok = range_scan(kr, ir, n, lo, hi, &mut stk, ks, &mut mn, &mut mx);
        (mn, mx, ok)
    }
}

/// One accumulation task over tuples `lo .. hi`.
pub struct GTask {
    pub plan: Arc<GPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub vals: Vec<i128>,
    pub scs: Vec<u32>,
    pub stk: Vec<i128>,
    pub sst: Vec<u32>,
    pub gix: Vec<usize>,
    pub bv: Vec<i128>,
    pub bs: Vec<u32>,
    pub cnt: Vec<i64>,
    pub rep: Vec<u32>,
    pub sum: Vec<i128>,
    pub msc: Vec<u32>,
}

impl WorkerTask for GTask {
    type Output = (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, bool);

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.n < 0x1_0000_0000
        &&& self.vals@.len() == self.plan.na
        &&& self.scs@.len() == self.plan.na
        &&& self.stk@.len() == self.plan.span * BW
        &&& self.sst@.len() == self.plan.span * BW
        &&& self.gix@.len() == BW
        &&& self.bv@.len() == self.plan.na * BW
        &&& self.bs@.len() == self.plan.na * BW
        &&& acc_ok(*self.plan, (*self.ids)@, self.lo as int, self.lo as int, self.cnt@, self.rep@, self.sum@, self.msc@)
    }

    open spec fn post(&self, out: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, bool)) -> bool {
        out.4 ==> acc_ok(*self.plan, (*self.ids)@, self.lo as int, self.hi as int, out.0@, out.1@, out.2@, out.3@)
            && all_good(*self.plan, (*self.ids)@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, bool)) {
        let GTask { plan, ids, n, lo, hi, vals, scs, stk, sst, gix, bv, bs, cnt, rep, sum, msc } = self;
        let mut stk = stk;
        let mut sst = sst;
        let mut gix = gix;
        let mut bv = bv;
        let mut bs = bs;
        let mut vals = vals;
        let mut scs = scs;
        let mut cnt = cnt;
        let mut rep = rep;
        let mut sum = sum;
        let mut msc = msc;
        let pr: &GPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let ok = acc_range(pr, ir, n, lo, hi, &mut vals, &mut scs, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut cnt,
            &mut rep, &mut sum, &mut msc);
        (cnt, rep, sum, msc, ok)
    }
}

/// The number of tasks for `n` tuples on `workers` threads (1: run on the calling thread).
pub fn task_count(n: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= workers, nt >= 2 ==> nt * DCHUNK <= n,
{
    let mut nt = n / DCHUNK;
    if nt > workers {
        nt = workers;
    }
    if nt < 2 {
        return 1;
    }
    proof {
        assert(nt * DCHUNK <= n) by (nonlinear_arith) requires nt <= n / DCHUNK, DCHUNK > 0;
    }
    nt
}

pub fn kf_clone(kf: &KFn) -> (r: KFn)
    ensures r == *kf,
{
    match kf {
        KFn::Num { ne, ty } => KFn::Num { ne: nx_clone(ne), ty: *ty },
        KFn::Date { k, col, len } => KFn::Date { k: *k, col: *col, len: *len },
        KFn::Year { k, col, len } => KFn::Year { k: *k, col: *col, len: *len },
        KFn::Dict { k, codes, len, offs, bytes } => KFn::Dict { k: *k, codes: *codes, len: *len, offs: *offs, bytes: *bytes },
        KFn::Rid { k, col, len } => KFn::Rid { k: *k, col: tcol_copy(col), len: *len },
        KFn::Sub { k, col, len, start, end } => KFn::Sub { k: *k, col: tcol_copy(col), len: *len, start: *start, end: *end },
        KFn::Case { cs, n, tag, sp, vals } => KFn::Case { cs: cs.clone(), n: *n, tag: *tag, sp: *sp, vals: Ghost(vals@) },
        KFn::Tab { ne, ty, lo, tab, vals } => KFn::Tab { ne: nx_clone(ne), ty: *ty, lo: *lo, tab: tab.clone(), vals: vals.clone() },
        KFn::YearT { k, col, len, dlo, tab } => KFn::YearT { k: *k, col: *col, len: *len, dlo: *dlo, tab: tab.clone() },
        KFn::Dk { k, codes, len, offs, bytes } => KFn::Dk { k: *k, codes: codes_copy(codes), len: *len, offs: *offs, bytes: *bytes },
    }
}

pub fn kfs_clone(keys: &Vec<KFn>) -> (r: Vec<KFn>)
    ensures r@ == keys@,
{
    let n = keys.len();
    let mut out: Vec<KFn> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == keys@.len(), i <= n, out@ == keys@.subrange(0, i as int),
        decreases n - i,
    {
        out.push(kf_clone(&keys[i]));
        i = i + 1;
        proof { assert(out@ =~= keys@.subrange(0, i as int)); }
    }
    proof { assert(keys@.subrange(0, n as int) =~= keys@); }
    out
}

/// The key integer range of every tuple of the list, per key (`None`: a tuple without a key integer).
pub fn key_ranges(keys: &Vec<KFn>, ids: &Arc<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i128>, Vec<i128>)>)
    requires
        forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] keys@[i]),
        ids_len_ok((**ids)@, n as int),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((mn, mx)) ==> rng_ok(keys@, (**ids)@, 0, n as int, mn@, mx@),
{
    let nk = keys.len();
    let m = ids.len();
    let nt = task_count(n, workers);
    let nochecks: Vec<NExpr> = Vec::new();
    let noargs: Vec<AExpr> = Vec::new();
    let ks = plan_span(keys, &nochecks, &noargs)?;
    proof {
        assert(ks * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires ks <= MAX_SPAN;
    }
    let sw = ks * BW;
    if n < 2 * DCHUNK {
        let mut stk: Vec<i128> = filled(sw, 0i128);
        let mut mn: Vec<i128> = filled(nk, i128::MAX);
        let mut mx: Vec<i128> = filled(nk, i128::MIN);
        let ir: &Vec<Vec<u32>> = &**ids;
        if !range_scan(keys, ir, n, 0, n, &mut stk, ks, &mut mn, &mut mx) {
            return None;
        }
        return Some((mn, mx));
    }
    let ghost gk = keys@;
    let ghost giv = (**ids)@;
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let shared = Arc::new(kfs_clone(keys));
    let mut tasks: Vec<RTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            q <= nt,
            (*shared)@ == gk,
            (**ids)@ == giv,
            sw == ks * BW,
            forall|i: int| 0 <= i < gk.len() ==> kf_wf(#[trigger] gk[i]) && kspan(gk[i]) <= ks,
            ids_len_ok(giv, n as int),
            nk == gk.len(),
            m == giv.len(),
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && (*tasks@[t].keys)@ == gk && (*tasks@[t].ids)@ == giv
                && tasks@[t].lo as int == chunk_lo(t, size as int, nt as int, n as int)
                && tasks@[t].hi as int == chunk_lo(t + 1, size as int, nt as int, n as int),
        decreases nt - q,
    {
        proof {
            lemma_chunk(q as int, size as int, nt as int, n as int);
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
        }
        let lo = q * size;
        let hi = if q + 1 == nt { n } else { lo + size };
        let stk: Vec<i128> = padded(sw, 0i128);
        let mn: Vec<i128> = padded(nk, i128::MAX);
        let mx: Vec<i128> = padded(nk, i128::MIN);
        tasks.push(RTask { keys: shared.clone(), ks, ids: ids.clone(), n, lo, hi, stk, mn, mx });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut mn: Vec<i128> = filled(nk, i128::MAX);
    let mut mx: Vec<i128> = filled(nk, i128::MIN);
    let mut t: usize = 0;
    proof {
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
    }
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            t <= nt,
            outs@.len() == nt,
            ts.len() == nt,
            nk == gk.len(),
            forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(outs@[x]) && (*ts[x].keys)@ == gk && (*ts[x].ids)@ == giv
                && ts[x].lo as int == chunk_lo(x, size as int, nt as int, n as int)
                && ts[x].hi as int == chunk_lo(x + 1, size as int, nt as int, n as int),
            rng_ok(gk, giv, 0, chunk_lo(t as int, size as int, nt as int, n as int), mn@, mx@),
        decreases nt - t,
    {
        proof {
            lemma_chunk(t as int, size as int, nt as int, n as int);
        }
        if !outs[t].2 {
            return None;
        }
        let om = &outs[t].0;
        let ox = &outs[t].1;
        proof {
            assert(ts[t as int].post(outs@[t as int]));
        }
        let ghost m1 = mn@;
        let ghost x1 = mx@;
        let mut i: usize = 0;
        while i < nk
            invariant
                nk == gk.len(),
                i <= nk,
                om@.len() == nk,
                ox@.len() == nk,
                mn@.len() == nk,
                mx@.len() == nk,
                forall|q: int| 0 <= q < i ==> mn@[q] <= m1[q] && mn@[q] <= om@[q] && mx@[q] >= x1[q] && mx@[q] >= ox@[q],
                forall|q: int| i <= q < nk ==> mn@[q] == m1[q] && mx@[q] == x1[q],
            decreases nk - i,
        {
            if om[i] < mn[i] {
                mn[i] = om[i];
            }
            if ox[i] > mx[i] {
                mx[i] = ox[i];
            }
            i = i + 1;
        }
        proof {
            let lo = chunk_lo(t as int, size as int, nt as int, n as int);
            let hi = chunk_lo(t as int + 1, size as int, nt as int, n as int);
            assert forall|r: int, q: int| 0 <= r < hi && 0 <= q < gk.len() implies
                #[trigger] kf_int(gk[q], ids_tuple(giv, r)) is Some
                && mn@[q] <= kf_int(gk[q], ids_tuple(giv, r))->Some_0 <= mx@[q] by {
                if r < lo {
                    assert(kf_int(gk[q], ids_tuple(giv, r)) is Some);
                } else {
                    assert(rng_ok(gk, giv, lo, hi, om@, ox@));
                    assert(kf_int(gk[q], ids_tuple(giv, r)) is Some);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some((mn, mx))
}

fn merge_counts(p: &GPlan, tc: &mut Vec<i64>, trep: &mut Vec<u32>, c: &Vec<i64>, rp: &Vec<u32>, Ghost(iv): Ghost<Seq<Vec<u32>>>,
    Ghost(lo): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>)
    requires
        plan_wf(*p),
        0 <= lo <= mid <= hi < 0x1_0000_0000,
        old(tc)@.len() == p.space,
        old(trep)@.len() == p.space,
        c@.len() == p.space,
        rp@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] old(tc)@[g] as int == gcnt(*p, iv, lo, mid, g),
        forall|g: int| 0 <= g < p.space && old(tc)@[g] > 0 ==> lo <= #[trigger] old(trep)@[g] < mid && ing(*p, iv, g, old(trep)@[g] as int),
        forall|g: int| 0 <= g < p.space ==> #[trigger] c@[g] as int == gcnt(*p, iv, mid, hi, g),
        forall|g: int| 0 <= g < p.space && c@[g] > 0 ==> mid <= #[trigger] rp@[g] < hi && ing(*p, iv, g, rp@[g] as int),
    ensures
        final(tc)@.len() == p.space,
        final(trep)@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] final(tc)@[g] as int == gcnt(*p, iv, lo, hi, g),
        forall|g: int| 0 <= g < p.space && final(tc)@[g] > 0 ==> lo <= #[trigger] final(trep)@[g] < hi
            && ing(*p, iv, g, final(trep)@[g] as int),
{
    let ghost c0 = tc@;
    let ghost r0 = trep@;
    let space = p.space;
    let mut g: usize = 0;
    while g < space
        invariant
            space == p.space,
            0 <= lo <= mid <= hi < 0x1_0000_0000,
            g <= space,
            c@.len() == space,
            rp@.len() == space,
            c0.len() == space,
            r0.len() == space,
            tc@.len() == space,
            trep@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] c0[g2] as int == gcnt(*p, iv, lo, mid, g2),
            forall|g2: int| 0 <= g2 < space && c0[g2] > 0 ==> lo <= #[trigger] r0[g2] < mid && ing(*p, iv, g2, r0[g2] as int),
            forall|g2: int| 0 <= g2 < space ==> #[trigger] c@[g2] as int == gcnt(*p, iv, mid, hi, g2),
            forall|g2: int| 0 <= g2 < space && c@[g2] > 0 ==> mid <= #[trigger] rp@[g2] < hi && ing(*p, iv, g2, rp@[g2] as int),
            forall|g2: int| g <= g2 < space ==> #[trigger] tc@[g2] == c0[g2],
            forall|g2: int| g <= g2 < space ==> #[trigger] trep@[g2] == r0[g2],
            forall|g2: int| 0 <= g2 < g ==> #[trigger] tc@[g2] as int == gcnt(*p, iv, lo, hi, g2),
            forall|g2: int| 0 <= g2 < g && tc@[g2] > 0 ==> lo <= #[trigger] trep@[g2] < hi && ing(*p, iv, g2, trep@[g2] as int),
        decreases space - g,
    {
        proof {
            lemma_merge(*p, iv, lo, mid, hi, g as int, 0);
            lemma_gcnt_bound(*p, iv, lo, hi, g as int);
            lemma_gcnt_bound(*p, iv, lo, mid, g as int);
            lemma_gcnt_bound(*p, iv, mid, hi, g as int);
            assert(c0[g as int] as int == gcnt(*p, iv, lo, mid, g as int));
            assert(c@[g as int] as int == gcnt(*p, iv, mid, hi, g as int));
            assert(tc@[g as int] == c0[g as int]);
        }
        let cg = c[g];
        if cg > 0 {
            if tc[g] == 0 {
                trep[g] = rp[g];
            }
            tc[g] = tc[g] + cg;
        }
        g = g + 1;
    }
}

pub fn merge_cells(tsum: &mut Vec<i128>, tmsc: &mut Vec<u32>, s: &Vec<i128>, m: &Vec<u32>, cells: usize) -> (ok: bool)
    requires
        old(tsum)@.len() == cells,
        old(tmsc)@.len() == cells,
        s@.len() == cells,
        m@.len() == cells,
    ensures
        final(tsum)@.len() == cells,
        final(tmsc)@.len() == cells,
        ok ==> forall|y: int| 0 <= y < cells ==> #[trigger] final(tsum)@[y] as int == old(tsum)@[y] as int + s@[y] as int
            && final(tmsc)@[y] == (if m@[y] > old(tmsc)@[y] { m@[y] } else { old(tmsc)@[y] }),
    no_unwind
{
    let ghost s0 = tsum@;
    let ghost m0 = tmsc@;
    let mut x: usize = 0;
    while x < cells
        invariant
            x <= cells,
            tsum@.len() == cells,
            tmsc@.len() == cells,
            s@.len() == cells,
            m@.len() == cells,
            s0.len() == cells,
            m0.len() == cells,
            forall|y: int| x <= y < cells ==> #[trigger] tsum@[y] == s0[y],
            forall|y: int| x <= y < cells ==> #[trigger] tmsc@[y] == m0[y],
            forall|y: int| 0 <= y < x ==> #[trigger] tsum@[y] as int == s0[y] as int + s@[y] as int,
            forall|y: int| 0 <= y < x ==> #[trigger] tmsc@[y] == (if m@[y] > m0[y] { m@[y] } else { m0[y] }),
        decreases cells - x,
    {
        let ns = match add_ck(tsum[x], s[x]) {
            Some(z) => z,
            None => { return false; },
        };
        tsum[x] = ns;
        if m[x] > tmsc[x] {
            tmsc[x] = m[x];
        }
        x = x + 1;
    }
    true
}

/// Merge the accumulators of `mid .. hi` (`c`, `rp`, `s`, `m`) into those of `lo .. mid` (`false`: a sum outside
/// `i128`).
#[verifier::spinoff_prover]
fn merge_into(p: &GPlan, tc: &mut Vec<i64>, trep: &mut Vec<u32>, tsum: &mut Vec<i128>, tmsc: &mut Vec<u32>,
    c: &Vec<i64>, rp: &Vec<u32>, s: &Vec<i128>, m: &Vec<u32>, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(lo): Ghost<int>,
    Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (ok: bool)
    requires
        plan_wf(*p),
        0 <= lo <= mid <= hi < 0x1_0000_0000,
        acc_ok(*p, iv, lo, mid, old(tc)@, old(trep)@, old(tsum)@, old(tmsc)@),
        acc_ok(*p, iv, mid, hi, c@, rp@, s@, m@),
    ensures
        ok ==> acc_ok(*p, iv, lo, hi, final(tc)@, final(trep)@, final(tsum)@, final(tmsc)@),
{
    let ghost c0 = tc@;
    let ghost r0 = trep@;
    let ghost s0 = tsum@;
    let ghost m0 = tmsc@;
    let space = p.space;
    let na = p.na;
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    merge_counts(p, tc, trep, c, rp, Ghost(iv), Ghost(lo), Ghost(mid), Ghost(hi));
    let cells = space * na;
    if !merge_cells(tsum, tmsc, s, m, cells) {
        return false;
    }
    proof {
        assert forall|g2: int, j2: int| #![trigger tsum@[cix(g2, j2, na as int)]] #![trigger tmsc@[cix(g2, j2, na as int)]]
            0 <= g2 < space && 0 <= j2 < na implies
            tsum@[cix(g2, j2, na as int)] as int == gsum(*p, iv, lo, hi, g2, j2)
            && tmsc@[cix(g2, j2, na as int)] as int == gmsc(*p, iv, lo, hi, g2, j2) by {
            lemma_grid(g2, j2, na as int, space as int);
            lemma_merge(*p, iv, lo, mid, hi, g2, j2);
            let y = cix(g2, j2, na as int);
            assert(s0[cix(g2, j2, p.na as int)] as int == gsum(*p, iv, lo, mid, g2, j2));
            assert(m0[cix(g2, j2, p.na as int)] as int == gmsc(*p, iv, lo, mid, g2, j2));
            assert(s@[cix(g2, j2, p.na as int)] as int == gsum(*p, iv, mid, hi, g2, j2));
            assert(m@[cix(g2, j2, p.na as int)] as int == gmsc(*p, iv, mid, hi, g2, j2));
        }
    }
    true
}

/// The accumulators of every tuple of the list, on up to `workers` tasks (`None`: a tuple that is not good, or a sum
/// outside `i128`).
pub fn run_acc(plan: &Arc<GPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>)>)
    requires
        plan_wf(**plan),
        ids_len_ok((**ids)@, n as int),
        n < 0x1_0000_0000,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((c, rp, s, m)) ==> acc_ok(**plan, (**ids)@, 0, n as int, c@, rp@, s@, m@)
            && all_good(**plan, (**ids)@, 0, n as int),
{
    let p: &GPlan = &**plan;
    let ghost gp = *p;
    let ghost giv = (**ids)@;
    let space = p.space;
    let na = p.na;
    let m_in = ids.len();
    proof {
        assert(space * na < 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let cells = space * na;
    let per = space * (na + 1);
    let span = p.span;
    proof {
        assert(span * BW <= MAX_SPAN * BW) by (nonlinear_arith) requires span <= MAX_SPAN;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
    }
    let sw = span * BW;
    let aw = na * BW;
    let mut nt = task_count(n, workers);
    if per > DMAX_CELLS / nt {
        nt = DMAX_CELLS / per;
        if nt > workers {
            nt = workers;
        }
    }
    if nt < 1 || n < 2 * DCHUNK {
        let mut vals: Vec<i128> = filled(na, 0i128);
        let mut scs: Vec<u32> = filled(na, 0u32);
        let mut stk: Vec<i128> = filled(sw, 0i128);
        let mut sst: Vec<u32> = filled(sw, 0u32);
        let mut gix: Vec<usize> = filled(BW, 0usize);
        let mut bv: Vec<i128> = filled(aw, 0i128);
        let mut bs: Vec<u32> = filled(aw, 0u32);
        let mut cnt: Vec<i64> = filled(space, 0i64);
        let mut rep: Vec<u32> = filled(space, 0u32);
        let mut sum: Vec<i128> = filled(cells, 0i128);
        let mut msc: Vec<u32> = filled(cells, 0u32);
        proof {
            lemma_acc_empty(gp, giv, 0, cnt@, rep@, sum@, msc@);
        }
        let ir: &Vec<Vec<u32>> = &**ids;
        if !acc_range(p, ir, n, 0, n, &mut vals, &mut scs, &mut stk, &mut sst, &mut gix, &mut bv, &mut bs, &mut cnt, &mut rep,
            &mut sum, &mut msc) {
            return None;
        }
        return Some((cnt, rep, sum, msc));
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    let mut tasks: Vec<GTask> = Vec::with_capacity(nt);
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < 0x1_0000_0000,
            q <= nt,
            **plan == gp,
            plan_wf(gp),
            space == gp.space,
            na == gp.na,
            cells == space * na,
            sw == gp.span * BW,
            aw == gp.na * BW,
            (**ids)@ == giv,
            ids_len_ok(giv, n as int),
            m_in == giv.len(),
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == gp && (*tasks@[t].ids)@ == giv
                && tasks@[t].lo as int == chunk_lo(t, size as int, nt as int, n as int)
                && tasks@[t].hi as int == chunk_lo(t + 1, size as int, nt as int, n as int),
        decreases nt - q,
    {
        proof {
            lemma_chunk(q as int, size as int, nt as int, n as int);
            assert((q + 1) * size == q * size + size) by (nonlinear_arith);
        }
        let lo = q * size;
        let hi = if q + 1 == nt { n } else { lo + size };
        let vals: Vec<i128> = padded(na, 0i128);
        let scs: Vec<u32> = padded(na, 0u32);
        let stk: Vec<i128> = padded(sw, 0i128);
        let sst: Vec<u32> = padded(sw, 0u32);
        let gix: Vec<usize> = padded(BW, 0usize);
        let bv: Vec<i128> = padded(aw, 0i128);
        let bs: Vec<u32> = padded(aw, 0u32);
        let cnt: Vec<i64> = padded(space, 0i64);
        let rep: Vec<u32> = padded(space, 0u32);
        let sum: Vec<i128> = padded(cells, 0i128);
        let msc: Vec<u32> = padded(cells, 0u32);
        proof {
            lemma_acc_empty(gp, giv, lo as int, cnt@, rep@, sum@, msc@);
        }
        tasks.push(GTask { plan: plan.clone(), ids: ids.clone(), n, lo, hi, vals, scs, stk, sst, gix, bv, bs, cnt, rep, sum, msc });
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut tc: Vec<i64> = filled(space, 0i64);
    let mut trep: Vec<u32> = filled(space, 0u32);
    let mut tsum: Vec<i128> = filled(cells, 0i128);
    let mut tmsc: Vec<u32> = filled(cells, 0u32);
    proof {
        lemma_acc_empty(gp, giv, 0, tc@, trep@, tsum@, tmsc@);
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n < 0x1_0000_0000,
            t <= nt,
            plan_wf(gp),
            *p == gp,
            outs@.len() == nt,
            ts.len() == nt,
            forall|x: int| 0 <= x < nt ==> (#[trigger] ts[x]).post(outs@[x]) && *ts[x].plan == gp && (*ts[x].ids)@ == giv
                && ts[x].lo as int == chunk_lo(x, size as int, nt as int, n as int)
                && ts[x].hi as int == chunk_lo(x + 1, size as int, nt as int, n as int),
            acc_ok(gp, giv, 0, chunk_lo(t as int, size as int, nt as int, n as int), tc@, trep@, tsum@, tmsc@),
            all_good(gp, giv, 0, chunk_lo(t as int, size as int, nt as int, n as int)),
        decreases nt - t,
    {
        proof {
            lemma_chunk(t as int, size as int, nt as int, n as int);
            assert(ts[t as int].post(outs@[t as int]));
        }
        if !outs[t].4 {
            return None;
        }
        let ghost lo = chunk_lo(t as int, size as int, nt as int, n as int);
        let ghost hi = chunk_lo(t as int + 1, size as int, nt as int, n as int);
        if !merge_into(p, &mut tc, &mut trep, &mut tsum, &mut tmsc, &outs[t].0, &outs[t].1, &outs[t].2, &outs[t].3,
            Ghost(giv), Ghost(0), Ghost(lo), Ghost(hi)) {
            return None;
        }
        proof {
            assert forall|r: int| 0 <= r < hi implies #[trigger] good(gp, ids_tuple(giv, r)) by {
                if r >= lo {
                    assert(all_good(gp, giv, lo, hi));
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some((tc, trep, tsum, tmsc))
}

// =========================================================================================== aggregate values

/// Aggregate kind `op` of the plan computes aggregate `a`.
pub open spec fn agg_op(a: Agg, op: u8) -> bool {
    match a {
        Agg::CountStar => op == 0,
        Agg::Count(_) => op == 1,
        Agg::Sum { kind, arg } => match kind {
            NumKind::Numeric => op == 3,
            _ => op == 2,
        },
        Agg::Avg { kind, arg } => match kind {
            NumKind::Numeric => op == 3,
            _ => op == 2,
        },
        _ => false,
    }
}

/// The accumulators `(c, sum, m)` of aggregate kind `op` over the argument values `vs` (numeric sums at scale `s`,
/// `m` the largest value scale).
pub open spec fn dcell(op: u8, s: nat, c: int, sum: int, m: int, vs: Seq<Val>) -> bool {
    &&& c == vs.len()
    &&& op == 0 ==> forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Null
    &&& op != 0 ==> forall|i: int| 0 <= i < vs.len() ==> !(#[trigger] vs[i] is Null)
    &&& op == 2 ==> (forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Int) && sum == int_sum(vs)
    &&& op == 3 ==> (forall|i: int| 0 <= i < vs.len() ==> (#[trigger] vs[i] matches Val::Num { coeff, scale } && scale <= s))
            && num_sum(vs).1 == m && 0 <= m <= s && sum == num_sum(vs).0 * pow10((s - m) as nat)
}

pub proof fn lemma_dcell_empty(op: u8, s: nat)
    ensures dcell(op, s, 0, 0, 0, Seq::<Val>::empty()),
{
    assert(num_sum(Seq::<Val>::empty()) == (0int, 0nat));
    assert(int_sum(Seq::<Val>::empty()) == 0);
}

pub proof fn lemma_dcell_step(op: u8, s: nat, c: int, sum: int, m: int, vs: Seq<Val>, v: Val, add: int, sc: int)
    requires
        dcell(op, s, c, sum, m, vs),
        op <= 3,
        op == 0 ==> v is Null,
        op != 0 ==> !(v is Null),
        op == 2 ==> v is Int && add == v->Int_0,
        op == 3 ==> (v matches Val::Num { coeff, scale } && scale <= s && add == coeff * pow10((s - scale) as nat) && sc == scale),
    ensures
        dcell(op, s, c + 1, sum + (if op >= 2 { add } else { 0 }), if op == 3 && sc > m { sc } else { m }, vs.push(v)),
{
    let w = vs.push(v);
    assert(w.drop_last() =~= vs);
    assert(w.last() == v);
    if op == 3 {
        let (a, ma) = num_sum(vs);
        let (x, sx) = match v { Val::Num { coeff, scale } => (coeff, scale), _ => (0int, 0nat) };
        let mm = max_nat(ma, sx);
        assert(num_sum(w) == (num_add_coeff(a, ma, x, sx), mm));
        crate::bridge::order::lemma_pow10_add((mm - ma) as nat, (s - mm) as nat);
        crate::bridge::order::lemma_pow10_add((mm - sx) as nat, (s - mm) as nat);
        assert((mm - ma) as nat + (s - mm) as nat == (s - ma) as nat);
        assert((mm - sx) as nat + (s - mm) as nat == (s - sx) as nat);
        let p1 = pow10((mm - ma) as nat);
        let p2 = pow10((mm - sx) as nat);
        let p3 = pow10((s - mm) as nat);
        assert((a * p1 + x * p2) * p3 == a * (p1 * p3) + x * (p2 * p3)) by (nonlinear_arith);
        assert(num_add_coeff(a, ma, x, sx) == a * p1 + x * p2);
    }
    assert forall|i: int| 0 <= i < w.len() implies (op == 0 ==> #[trigger] w[i] is Null) && (op != 0 ==> !(w[i] is Null))
        && (op == 2 ==> w[i] is Int) && (op == 3 ==> (w[i] matches Val::Num { coeff, scale } && scale <= s)) by {
        if i < vs.len() {
            assert(w[i] == vs[i]);
        }
    }
}

/// The accumulators of group `g` over tuples `0 .. r` are those of its members' arguments (`ks`, `args`: the key and
/// argument rows of the list; `k`: a key not distinct from exactly the rows of group `g`).
pub proof fn lemma_dcell_prefix(p: GPlan, iv: Seq<Vec<u32>>, g: int, j: int, ks: Seq<Row>, args: Seq<Row>, k: Row, r: int)
    requires
        plan_wf(p),
        0 <= j < p.na,
        ks.len() == args.len(),
        0 <= r <= ks.len(),
        all_good(p, iv, 0, ks.len() as int),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (gidx(p, ids_tuple(iv, q)) == g),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[j] == aval(p, j, ids_tuple(iv, q)),
    ensures
        dcell(p.ops@[j], p.sc@[j] as nat, gcnt(p, iv, 0, r, g), gsum(p, iv, 0, r, g, j), gmsc(p, iv, 0, r, g, j),
            column(group_members(ks.take(r), args.take(r), k), j)),
    decreases r,
{
    if r == 0 {
        assert(ks.take(0).len() == 0);
        assert(column(group_members(ks.take(0), args.take(0), k), j) =~= Seq::<Val>::empty());
        lemma_dcell_empty(p.ops@[j], p.sc@[j] as nat);
    } else {
        lemma_dcell_prefix(p, iv, g, j, ks, args, k, r - 1);
        lemma_members_step(ks, args, r - 1, k);
        let m0 = group_members(ks.take(r - 1), args.take(r - 1), k);
        let t = ids_tuple(iv, r - 1);
        assert(good(p, t));
        if row_not_distinct(ks[r - 1], k) {
            lemma_column_push(m0, args[r - 1], j);
            assert(ing(p, iv, g, r - 1));
            let op = p.ops@[j];
            let v = aval(p, j, t);
            assert(args[r - 1][j] == v);
            if op != 0 {
                assert(ax_spec(p.args@[j], t) is Some);
                let (c, ty) = ax_spec(p.args@[j], t)->Some_0;
                if op == 2 {
                    lemma_ax_typed(p.args@[j], false, 0, t);
                } else if op == 3 {
                    lemma_ax_typed(p.args@[j], true, p.sc@[j] as nat, t);
                }
            }
            lemma_dcell_step(op, p.sc@[j] as nat, gcnt(p, iv, 0, r - 1, g), gsum(p, iv, 0, r - 1, g, j),
                gmsc(p, iv, 0, r - 1, g, j), column(m0, j), v, al(p, j, t), asc(p, j, t));
        } else {
            assert(!ing(p, iv, g, r - 1));
        }
    }
}

pub proof fn lemma_kinds(vs: Seq<Val>, kind: NumKind)
    ensures
        (forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Int) && !(kind is Numeric) ==> all_of_kind(kind, vs),
        (forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Num) && kind is Numeric ==> all_of_kind(kind, vs),
        (forall|i: int| 0 <= i < vs.len() ==> !(#[trigger] vs[i] is Null)) ==> count_non_null(vs) == vs.len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = vs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies d[i] == vs[i] by {}
        lemma_kinds(d, kind);
        if forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Int {
            assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] is Int by { assert(d[i] == vs[i]); }
        }
        if forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Num {
            assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] is Num by { assert(d[i] == vs[i]); }
        }
        if forall|i: int| 0 <= i < vs.len() ==> !(#[trigger] vs[i] is Null) {
            assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Null) by { assert(d[i] == vs[i]); }
            assert(!(vs[vs.len() - 1] is Null));
        }
    }
}

fn exact_div(x: i128, f: i128, Ghost(q): Ghost<int>) -> (r: i128)
    requires f > 0, x as int == q * f as int,
    ensures r as int == q,
{
    if f == 1 {
        proof {
            assert(q * f as int == q) by (nonlinear_arith) requires f == 1;
        }
        return x;
    }
    let fu = f as u128;
    if x >= 0 {
        let xu = x as u128;
        let d = xu / fu;
        proof {
            assert(xu as int == q * fu as int + 0);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(xu as int, fu as int, q, 0);
            assert(q >= 0) by (nonlinear_arith) requires x as int == q * f as int, x >= 0, f > 0;
            assert(q <= x) by (nonlinear_arith) requires x as int == q * f as int, q >= 0, f >= 1;
        }
        d as i128
    } else {
        let xu: u128 = ((-(x + 1)) as u128) + 1;
        let d = xu / fu;
        proof {
            assert(xu as int == -(x as int));
            assert(xu as int == (-q) * fu as int + 0) by (nonlinear_arith)
                requires xu as int == -(x as int), x as int == q * f as int, fu == f;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(xu as int, fu as int, -q, 0);
            assert(-q > 0) by (nonlinear_arith) requires x as int == q * f as int, x < 0, f > 0;
            assert(2 * (-q) <= xu) by (nonlinear_arith) requires xu as int == (-q) * fu as int, fu >= 2, -q > 0;
        }
        -(d as i128)
    }
}

/// The value of aggregate `a` (kind `op`) from its accumulators over the argument values `vs` (`None`: outside the
/// value domain or the representation).
pub fn fin_value(a: &EAgg, op: u8, c: i64, sum: i128, m: u32, s: u32, pw: &Vec<i128>, Ghost(vs): Ghost<Seq<Val>>)
    -> (r: Option<SVal<'static>>)
    requires
        agg_op(view_agg(*a), op),
        dcell(op, s as nat, c as int, sum as int, m as int, vs),
        s <= 38,
        pw@.len() == 39,
        forall|e: int| 0 <= e < 39 ==> #[trigger] pw@[e] as int == pow10(e as nat),
    ensures
        r matches Some(v) ==> agg_value(view_agg(*a), vs) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    proof {
        lemma_kinds(vs, NumKind::Int8);
        lemma_kinds(vs, NumKind::Int4);
        lemma_kinds(vs, NumKind::Numeric);
        if op == 3 {
            assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] is Num by {}
        }
    }
    match a {
        EAgg::CountStar => Some(SVal::Int(c)),
        EAgg::Count(_) => Some(SVal::Int(c)),
        EAgg::Sum { kind, arg } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            match kind {
                NumKind::Int4 => {
                    if sum >= -0x8000_0000_0000_0000i128 && sum <= 0x7fff_ffff_ffff_ffffi128 {
                        Some(SVal::Int(sum as i64))
                    } else {
                        None
                    }
                },
                NumKind::Int8 => {
                    proof {
                        lemma_num_in_range_small(sum as int, 0);
                    }
                    Some(SVal::Num(sum, 0))
                },
                NumKind::Numeric => {
                    let e = (s - m) as usize;
                    let f = pw[e];
                    proof {
                        lemma_pow10_positive(e as nat);
                    }
                    let q = exact_div(sum, f, Ghost(num_sum(vs).0));
                    proof {
                        lemma_num_in_range_small(q as int, m as nat);
                    }
                    Some(SVal::Num(q, m))
                },
            }
        },
        EAgg::Avg { kind, arg } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            let (s0, s1): (i128, u32) = match kind {
                NumKind::Numeric => {
                    let e = (s - m) as usize;
                    let f = pw[e];
                    proof {
                        lemma_pow10_positive(e as nat);
                    }
                    (exact_div(sum, f, Ghost(num_sum(vs).0)), m)
                },
                _ => (sum, 0u32),
            };
            proof {
                lemma_num_in_range_small(s0 as int, s1 as nat);
                assert((c as i128) as int == c as int);
            }
            match crate::exec::fns::div::num_div_exec(s0, s1, c as i128, 0) {
                Ok(Ok(ev)) => match scalar_from_eval(&ev) {
                    Some(sv) => if is_ts(sv) { None } else { Some(sv) },
                    None => None,
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// =========================================================================================== the rows of the output

// =========================================================================================== compiling

pub open spec fn agg_expr(a: Agg) -> Expr {
    match a {
        Agg::Count(e) => e,
        Agg::Sum { kind, arg } => arg,
        Agg::Avg { kind, arg } => arg,
        _ => Expr::Col(0),
    }
}

/// The plan computes the statement's keys and aggregates on the rows `rowf(tup)` of the tuples of `dom`.
pub open spec fn binds(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, kv: Seq<Expr>,
    av: Seq<Agg>) -> bool {
    &&& kv.len() == p.nk
    &&& av.len() == p.na
    &&& forall|i: int| 0 <= i < p.nk ==> #[trigger] kcompiled(db, dom, rowf, kv[i], p.keys@[i])
    &&& forall|j: int| 0 <= j < p.na ==> #[trigger] agg_op(av[j], p.ops@[j])
    &&& forall|j: int| 0 <= j < p.na && p.ops@[j] != 0 ==> #[trigger] acompiled(db, dom, rowf, agg_expr(av[j]), p.args@[j])
}

pub fn compile_keys<'a>(keys: &Vec<EExpr>, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<Vec<KFn>>)
    requires leaves_ok(dom, rowf, lv@),
    ensures
        r matches Some(ks) ==> ks@.len() == keys@.len()
            && forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] ks@[i]) && kcompiled(db, dom, rowf, view_expr(keys@[i]), ks@[i]),
{
    let nk = keys.len();
    let mut out: Vec<KFn> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant
            leaves_ok(dom, rowf, lv@),
            nk == keys@.len(),
            i <= nk,
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> kf_wf(#[trigger] out@[q]) && kcompiled(db, dom, rowf, view_expr(keys@[q]), out@[q]),
        decreases nk - i,
    {
        let kf = compile_key(&keys[i], lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
        out.push(kf);
        i = i + 1;
    }
    Some(out)
}

/// MIN / MAX as the COUNT of their argument (`ext`: the caller keeps their extremes itself; the accumulation of a
/// COUNT checks every argument value and evaluates it like MIN's / MAX's).
pub open spec fn xview(a: Agg) -> Agg {
    match a {
        Agg::Min(e) => Agg::Count(e),
        Agg::Max(e) => Agg::Count(e),
        _ => a,
    }
}

/// The keys of a GROUP BY over the leaves of the rows, a CASE key with constant results included (its values are not
/// held by the plan: the caller reads them from a representative row).
pub fn compile_keys_x<'a>(keys: &Vec<EExpr>, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<Vec<KFn>>)
    requires leaves_ok(dom, rowf, lv@),
    ensures
        r matches Some(ks) ==> ks@.len() == keys@.len()
            && forall|i: int| 0 <= i < keys@.len() ==> kf_wf(#[trigger] ks@[i]) && kcompiled(db, dom, rowf, view_expr(keys@[i]), ks@[i]),
{
    let nk = keys.len();
    let mut out: Vec<KFn> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant
            leaves_ok(dom, rowf, lv@),
            nk == keys@.len(),
            i <= nk,
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> kf_wf(#[trigger] out@[q]) && kcompiled(db, dom, rowf, view_expr(keys@[q]), out@[q]),
        decreases nk - i,
    {
        let kf = match compile_key(&keys[i], lv, Ghost(db), Ghost(dom), Ghost(rowf)) {
            Some(kf) => kf,
            None => case_key(&keys[i], lv, Ghost(db), Ghost(dom), Ghost(rowf))?,
        };
        out.push(kf);
        i = i + 1;
    }
    Some(out)
}

/// One aggregate over the leaves of the rows: kind, compiled argument and accumulation scale (`ext`: MIN / MAX of a
/// compiled value of one type are taken as COUNT of their argument, see `xview`).
pub fn compile_agg1<'a>(ag: &EAgg, lv: &Vec<VLeaf<'a>>, ext: bool, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(u8, AExpr, u32)>)
    requires leaves_ok(dom, rowf, lv@),
    ensures
        r matches Some((op, a, s)) ==> {
            &&& agg_op(xview(view_agg(*ag)), op)
            &&& !ext ==> xview(view_agg(*ag)) == view_agg(*ag)
            &&& (view_agg(*ag) is Min || view_agg(*ag) is Max) ==> a is N
            &&& s <= 38
            &&& ax_wf(a)
            &&& op == 2 ==> ax_typed(a, false, 0)
            &&& op == 3 ==> ax_typed(a, true, s as nat) && s <= 38
            &&& op != 0 ==> acompiled(db, dom, rowf, agg_expr(xview(view_agg(*ag))), a)
        },
{
    match ag {
        EAgg::CountStar => Some((0u8, AExpr::N(NExpr::Const(0), NTy::Int), 0u32)),
        EAgg::Count(e) => {
            let a = compile_aexpr(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            Some((1u8, a, 0u32))
        },
        EAgg::Sum { kind, arg } => {
            let a = compile_aexpr(arg, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let (op, s) = sum_kind(*kind, &a)?;
            Some((op, a, s))
        },
        EAgg::Avg { kind, arg } => {
            let a = compile_aexpr(arg, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            let (op, s) = sum_kind(*kind, &a)?;
            Some((op, a, s))
        },
        EAgg::Min(e) | EAgg::Max(e) => {
            if !ext {
                return None;
            }
            let a = compile_aexpr(e, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
            match a {
                AExpr::N(_, _) => Some((1u8, a, 0u32)),
                _ => None,
            }
        },
        _ => None,
    }
}

/// The aggregates of a GROUP BY or aggregation over the leaves of the rows: kinds, compiled arguments and
/// accumulation scales (`None`: MIN, MAX (unless `ext`), DISTINCT, or an argument that does not compile).
pub fn compile_aggs<'a>(aggs: &Vec<EAgg>, lv: &Vec<VLeaf<'a>>, ext: bool, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(Vec<u8>, Vec<AExpr>, Vec<u32>)>)
    requires leaves_ok(dom, rowf, lv@),
    ensures
        r matches Some((ops, args, sc)) ==> {
            &&& ops@.len() == aggs@.len()
            &&& args@.len() == aggs@.len()
            &&& sc@.len() == aggs@.len()
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] agg_op(xview(view_agg(aggs@[j])), ops@[j])
            &&& !ext ==> forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] xview(view_agg(aggs@[j])) == view_agg(aggs@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() && (view_agg(aggs@[j]) is Min || view_agg(aggs@[j]) is Max) ==> #[trigger] args@[j] is N
            &&& forall|j: int| 0 <= j < aggs@.len() ==> ax_wf(#[trigger] args@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 2 ==> ax_typed(#[trigger] args@[j], false, 0)
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 3 ==> ax_typed(#[trigger] args@[j], true, sc@[j] as nat) && sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] != 0 ==>
                    #[trigger] acompiled(db, dom, rowf, agg_expr(xview(view_agg(aggs@[j]))), args@[j])
        },
{
    let na = aggs.len();
    let mut ops: Vec<u8> = Vec::with_capacity(na);
    let mut args: Vec<AExpr> = Vec::with_capacity(na);
    let mut sc: Vec<u32> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            leaves_ok(dom, rowf, lv@),
            na == aggs@.len(),
            j <= na,
            ops@.len() == j,
            args@.len() == j,
            sc@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] agg_op(xview(view_agg(aggs@[q])), ops@[q]),
            !ext ==> forall|q: int| 0 <= q < j ==> #[trigger] xview(view_agg(aggs@[q])) == view_agg(aggs@[q]),
            forall|q: int| 0 <= q < j && (view_agg(aggs@[q]) is Min || view_agg(aggs@[q]) is Max) ==> #[trigger] args@[q] is N,
            forall|q: int| 0 <= q < j ==> ax_wf(#[trigger] args@[q]),
            forall|q: int| 0 <= q < j && ops@[q] == 2 ==> ax_typed(#[trigger] args@[q], false, 0),
            forall|q: int| 0 <= q < j && ops@[q] == 3 ==> ax_typed(#[trigger] args@[q], true, sc@[q] as nat) && sc@[q] <= 38,
            forall|q: int| 0 <= q < j ==> #[trigger] sc@[q] <= 38,
            forall|q: int| 0 <= q < j && ops@[q] != 0 ==> #[trigger] acompiled(db, dom, rowf, agg_expr(xview(view_agg(aggs@[q]))), args@[q]),
        decreases na - j,
    {
        let (op, a, s) = compile_agg1(&aggs[j], lv, ext, Ghost(db), Ghost(dom), Ghost(rowf))?;
        let ghost ga = a;
        ops.push(op);
        args.push(a);
        sc.push(s);
        proof {
            assert(ops@[j as int] == op && args@[j as int] == ga && sc@[j as int] == s);
        }
        j = j + 1;
    }
    Some((ops, args, sc))
}

/// `compile_aggs` without MIN / MAX, stated as before (`xview` the identity).
pub fn compile_aggs0<'a>(aggs: &Vec<EAgg>, lv: &Vec<VLeaf<'a>>, Ghost(db): Ghost<Database>, Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>,
    Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>) -> (r: Option<(Vec<u8>, Vec<AExpr>, Vec<u32>)>)
    requires leaves_ok(dom, rowf, lv@),
    ensures
        r matches Some((ops, args, sc)) ==> {
            &&& ops@.len() == aggs@.len()
            &&& args@.len() == aggs@.len()
            &&& sc@.len() == aggs@.len()
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] agg_op(view_agg(aggs@[j]), ops@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() ==> ax_wf(#[trigger] args@[j])
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 2 ==> ax_typed(#[trigger] args@[j], false, 0)
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] == 3 ==> ax_typed(#[trigger] args@[j], true, sc@[j] as nat) && sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() ==> #[trigger] sc@[j] <= 38
            &&& forall|j: int| 0 <= j < aggs@.len() && ops@[j] != 0 ==>
                    #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[j])), args@[j])
        },
{
    let (ops, args, sc) = compile_aggs(aggs, lv, false, Ghost(db), Ghost(dom), Ghost(rowf))?;
    proof {
        assert forall|j: int| 0 <= j < aggs@.len() implies #[trigger] agg_op(view_agg(aggs@[j]), ops@[j]) by {
            assert(xview(view_agg(aggs@[j])) == view_agg(aggs@[j]));
            assert(agg_op(xview(view_agg(aggs@[j])), ops@[j]));
        }
        assert forall|j: int| 0 <= j < aggs@.len() && ops@[j] != 0 implies
            #[trigger] acompiled(db, dom, rowf, agg_expr(view_agg(aggs@[j])), args@[j]) by {
            assert(xview(view_agg(aggs@[j])) == view_agg(aggs@[j]));
            assert(acompiled(db, dom, rowf, agg_expr(xview(view_agg(aggs@[j]))), args@[j]));
        }
    }
    Some((ops, args, sc))
}

/// The kind and accumulation scale of a SUM / AVG of kind `kind` over a compiled argument.
fn sum_kind(kind: NumKind, a: &AExpr) -> (r: Option<(u8, u32)>)
    ensures
        r matches Some((op, s)) ==> {
            &&& op == (if kind is Numeric { 3u8 } else { 2u8 })
            &&& op == 2 ==> ax_typed(*a, false, 0) && s == 0
            &&& op == 3 ==> ax_typed(*a, true, s as nat) && s <= 38
        },
{
    let (num, s) = ax_type(a)?;
    match kind {
        NumKind::Numeric => {
            if !num || s > 38 {
                return None;
            }
            Some((3u8, s))
        },
        _ => {
            if num {
                return None;
            }
            proof {
                lemma_typed_int0(*a, s as nat);
            }
            Some((2u8, 0u32))
        },
    }
}

pub proof fn lemma_typed_int0(a: AExpr, s: nat)
    requires ax_typed(a, false, s),
    ensures ax_typed(a, false, 0),
    decreases a,
{
    match a {
        AExpr::N(ne, ty) => {},
        AExpr::Case(c, x, y) => {
            lemma_typed_int0(*x, s);
            lemma_typed_int0(*y, s);
        },
    }
}

fn pow_table() -> (r: Option<Vec<i128>>)
    ensures r matches Some(pw) ==> pw@.len() == 39 && forall|e: int| 0 <= e < 39 ==> #[trigger] pw@[e] as int == pow10(e as nat),
{
    let mut pw: Vec<i128> = Vec::with_capacity(39);
    let mut e: u32 = 0;
    while e < 39
        invariant
            e <= 39,
            pw@.len() == e,
            forall|q: int| 0 <= q < e ==> #[trigger] pw@[q] as int == pow10(q as nat),
        decreases 39 - e,
    {
        let x = crate::exec::numeric::pow10_exec(e)?;
        pw.push(x);
        e = e + 1;
    }
    Some(pw)
}

pub proof fn lemma_row_sem(db: Database, dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, kv: Seq<Expr>,
    av: Seq<Agg>, t: Seq<u32>)
    requires plan_wf(p), binds(db, dom, rowf, p, kv, av), dom(t), good(p, t),
    ensures
        eval_exprs(db, rowf(t), kv) == Ok::<Row, SqlError>(krow(p, t)),
        agg_args(db, rowf(t), av) == Ok::<Row, SqlError>(arow(p, t)),
        group_input(db, rowf(t), kv, av) == Ok::<(Row, Row), SqlError>((krow(p, t), arow(p, t))),
{
    let row = rowf(t);
    let kr = krow(p, t);
    assert forall|i: int| 0 <= i < kv.len() implies #[trigger] eval_expr(db, row, kv[i]) == Ok::<Val, SqlError>(kr[i]) by {
        assert(kf_int(p.keys@[i], t) is Some);
        assert(kcompiled(db, dom, rowf, kv[i], p.keys@[i]));
    }
    crate::agent::relations::sources::lemma_exprs_each(db, row, kv, kr);
    let ar = arow(p, t);
    let rs = agg_arg_results(db, row, av);
    lemma_agg_arg_results_index(db, row, av);
    assert forall|j: int| 0 <= j < rs.len() implies #[trigger] rs[j] == Ok::<Val, SqlError>(ar[j]) by {
        assert(agg_op(av[j], p.ops@[j]));
        if p.ops@[j] != 0 {
            assert(ax_spec(p.args@[j], t) is Some);
            assert(acompiled(db, dom, rowf, agg_expr(av[j]), p.args@[j]));
        }
    }
    lemma_collect_all(rs, ar);
}

pub proof fn lemma_full<'a>(db: Database, inputs: Seq<Input<'a>>, t: Seq<u32>)
    requires tuple_ok(db, inputs, t), nonull(t),
    ensures full_tuple(db, inputs, t),
{
    assert forall|k: int| 0 <= k < inputs.len() implies #[trigger] t[k] < input_len(db, &inputs[k]) by {
        assert(t[k] != NULL_ID);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_one_row<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, iv: Seq<Vec<u32>>, checks: Seq<NExpr>, q: int)
    requires
        plan_wf(p),
        p.checks@ == checks,
        binds(db, dom, rowf, p, kv, av),
        0 <= q < rows.len(),
        good(p, ids_tuple(iv, q)),
        tuple_ok(db, inputs, ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        c + rows[q] == rowf(ids_tuple(iv, q)),
    ensures
        full_tuple(db, inputs, ids_tuple(iv, q)),
        dom(ids_tuple(iv, q)),
        group_input(db, c + rows[q], kv, av) == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), arow(p, ids_tuple(iv, q)))),
        agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(p, ids_tuple(iv, q))),
        keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q)),
        gargs_of(db, c, rows, kv, av)[q] == arow(p, ids_tuple(iv, q)),
{
    let t = ids_tuple(iv, q);
    lemma_full(db, inputs, t);
    assert(checks_good(p, t));
    assert(forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some);
    assert(dom(t));
    lemma_row_sem(db, dom, rowf, p, kv, av, t);
    assert(keys_of(db, c, rows, kv, av)[q] == group_key(db, c, kv, av)(rows[q]));
    assert(gargs_of(db, c, rows, kv, av)[q] == group_args(db, c, kv, av)(rows[q]));
}

pub proof fn lemma_list_rows<'a>(db: Database, inputs: Seq<Input<'a>>, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    dom: spec_fn(Seq<u32>) -> bool, rowf: spec_fn(Seq<u32>) -> Row, p: GPlan, iv: Seq<Vec<u32>>, checks: Seq<NExpr>, n: int)
    requires
        plan_wf(p),
        p.checks@ == checks,
        binds(db, dom, rowf, p, kv, av),
        rows.len() == n,
        all_good(p, iv, 0, n),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, inputs, #[trigger] ids_tuple(iv, q)),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, inputs, t)
            && (forall|x: int| 0 <= x < checks.len() ==> #[trigger] nx_spec(checks[x], t) is Some) ==> dom(t),
        forall|q: int| 0 <= q < n ==> c + rows[q] == rowf(#[trigger] ids_tuple(iv, q)),
    ensures
        forall|q: int| 0 <= q < n ==> full_tuple(db, inputs, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] group_input(db, c + rows[q], kv, av)
            == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), arow(p, ids_tuple(iv, q)))),
        forall|q: int| 0 <= q < n ==> #[trigger] agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(p, ids_tuple(iv, q))),
        keys_of(db, c, rows, kv, av).len() == n,
        gargs_of(db, c, rows, kv, av).len() == n,
        forall|q: int| 0 <= q < n ==> #[trigger] keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q)),
        forall|q: int| 0 <= q < n ==> #[trigger] gargs_of(db, c, rows, kv, av)[q] == arow(p, ids_tuple(iv, q)),
{
    hide(group_input);
    hide(agg_args);
    assert forall|q: int| 0 <= q < n implies full_tuple(db, inputs, #[trigger] ids_tuple(iv, q)) && dom(ids_tuple(iv, q))
        && group_input(db, c + rows[q], kv, av) == Ok::<(Row, Row), SqlError>((krow(p, ids_tuple(iv, q)), arow(p, ids_tuple(iv, q))))
        && agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(p, ids_tuple(iv, q)))
        && keys_of(db, c, rows, kv, av)[q] == krow(p, ids_tuple(iv, q))
        && gargs_of(db, c, rows, kv, av)[q] == arow(p, ids_tuple(iv, q)) by {
        assert(good(p, ids_tuple(iv, q)));
        lemma_one_row(db, inputs, c, rows, kv, av, dom, rowf, p, iv, checks, q);
    }
}

pub proof fn lemma_gcnt_pos(p: GPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, g: int, q: int)
    requires lo <= q < hi, ing(p, iv, g, q),
    ensures gcnt(p, iv, lo, hi, g) >= 1,
    decreases hi - lo,
{
    if hi - 1 > q {
        lemma_gcnt_pos(p, iv, lo, hi - 1, g, q);
    } else {
        lemma_gcnt_bound(p, iv, lo, hi - 1, g);
    }
}

pub proof fn lemma_members_all(ks: Seq<Row>, args: Seq<Row>, k: Row, r: int)
    requires 0 <= r <= ks.len(), ks.len() == args.len(), forall|q: int| 0 <= q < r ==> #[trigger] row_not_distinct(ks[q], k),
    ensures group_members(ks.take(r), args.take(r), k) == args.take(r),
    decreases r,
{
    if r > 0 {
        lemma_members_all(ks, args, k, r - 1);
        lemma_members_step(ks, args, r - 1, k);
        assert(args.take(r - 1).push(args[r - 1]) =~= args.take(r));
    } else {
        assert(args.take(0) =~= Seq::<Row>::empty());
    }
}

/// Aggregate `q`'s block typing: numerics aligned to `tsc` (`tnum`) or integers, matching its accumulation kind.
pub open spec fn type_ok(ops: Seq<u8>, args: Seq<AExpr>, sc: Seq<u32>, tnum: Seq<bool>, tsc: Seq<u32>, q: int) -> bool {
    &&& ax_typed(args[q], tnum[q], tsc[q] as nat)
    &&& tsc[q] <= 38
    &&& ops[q] == 3 ==> tnum[q] && tsc[q] == sc[q]
    &&& ops[q] == 2 ==> !tnum[q]
}

pub open spec fn sum_typed(ops: Seq<u8>, args: Seq<AExpr>, sc: Seq<u32>, q: int) -> bool {
    &&& ops[q] == 2 ==> ax_typed(args[q], false, 0)
    &&& ops[q] == 3 ==> ax_typed(args[q], true, sc[q] as nat) && sc[q] <= 38
}

/// Per aggregate the typing of its block evaluation: numerics aligned to the accumulation scale for numeric sums,
/// integers for integer sums, the branches' own typing for COUNT (`None`: a COUNT argument of mixed branch types).
#[verifier::spinoff_prover]
fn plan_types(ops: &Vec<u8>, args: &Vec<AExpr>, sc: &Vec<u32>) -> (r: Option<(Vec<bool>, Vec<u32>)>)
    requires
        ops@.len() == args@.len(),
        sc@.len() == args@.len(),
        forall|j: int| 0 <= j < args@.len() && ops@[j] == 2 ==> ax_typed(#[trigger] args@[j], false, 0),
        forall|j: int| 0 <= j < args@.len() && ops@[j] == 3 ==> ax_typed(#[trigger] args@[j], true, sc@[j] as nat) && sc@[j] <= 38,
    ensures
        r matches Some((tnum, tsc)) ==> {
            &&& tnum@.len() == args@.len()
            &&& tsc@.len() == args@.len()
            &&& forall|j: int| 0 <= j < args@.len() ==> ax_typed(#[trigger] args@[j], tnum@[j], tsc@[j] as nat) && tsc@[j] <= 38
            &&& forall|j: int| 0 <= j < args@.len() && ops@[j] == 3 ==> #[trigger] tnum@[j] && tsc@[j] == sc@[j]
            &&& forall|j: int| 0 <= j < args@.len() && ops@[j] == 2 ==> !(#[trigger] tnum@[j])
        },
{
    let na = args.len();
    proof {
        assert forall|q: int| 0 <= q < na implies #[trigger] sum_typed(ops@, args@, sc@, q) by {
            if ops@[q] == 2 { assert(ax_typed(args@[q], false, 0)); }
            if ops@[q] == 3 { assert(ax_typed(args@[q], true, sc@[q] as nat)); }
        }
    }
    let mut tnum: Vec<bool> = Vec::with_capacity(na);
    let mut tsc: Vec<u32> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            na == args@.len(),
            ops@.len() == na,
            sc@.len() == na,
            forall|q: int| 0 <= q < na ==> #[trigger] sum_typed(ops@, args@, sc@, q),
            j <= na,
            tnum@.len() == j,
            tsc@.len() == j,
            forall|q: int| 0 <= q < j ==> #[trigger] type_ok(ops@, args@, sc@, tnum@, tsc@, q),
        decreases na - j,
    {
        proof {
            assert(sum_typed(ops@, args@, sc@, j as int));
        }
        let (num, s) = if ops[j] == 3 {
            (true, sc[j])
        } else if ops[j] == 2 {
            (false, 0u32)
        } else {
            let (num, s) = ax_type(&args[j])?;
            if s > 38 {
                return None;
            }
            (num, s)
        };
        let ghost tn0 = tnum@;
        let ghost ts0 = tsc@;
        tnum.push(num);
        tsc.push(s);
        proof {
            assert(tnum@[j as int] == num && tsc@[j as int] == s);
            assert(type_ok(ops@, args@, sc@, tnum@, tsc@, j as int));
            assert forall|q: int| 0 <= q < j + 1 implies #[trigger] type_ok(ops@, args@, sc@, tnum@, tsc@, q) by {
                if q < j {
                    assert(tnum@[q] == tn0[q] && tsc@[q] == ts0[q]);
                    assert(type_ok(ops@, args@, sc@, tn0, ts0, q));
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < na implies ax_typed(#[trigger] args@[q], tnum@[q], tsc@[q] as nat) && tsc@[q] <= 38 by {
            assert(type_ok(ops@, args@, sc@, tnum@, tsc@, q));
        }
        assert forall|q: int| 0 <= q < na && ops@[q] == 3 implies #[trigger] tnum@[q] && tsc@[q] == sc@[q] by {
            assert(type_ok(ops@, args@, sc@, tnum@, tsc@, q));
        }
        assert forall|q: int| 0 <= q < na && ops@[q] == 2 implies !(#[trigger] tnum@[q]) by {
            assert(type_ok(ops@, args@, sc@, tnum@, tsc@, q));
        }
    }
    Some((tnum, tsc))
}

/// The stack need of the block evaluation of a plan's keys, checks and arguments (`None`: a tree too deep).
fn plan_span(keys: &Vec<KFn>, checks: &Vec<NExpr>, args: &Vec<AExpr>) -> (r: Option<usize>)
    ensures
        r matches Some(s) ==> {
            &&& 1 <= s <= MAX_SPAN
            &&& forall|i: int| 0 <= i < keys@.len() ==> kspan(#[trigger] keys@[i]) <= s
            &&& forall|c: int| 0 <= c < checks@.len() ==> nspan(#[trigger] checks@[c]) <= s
            &&& forall|j: int| 0 <= j < args@.len() ==> aspan(#[trigger] args@[j]) <= s
        },
{
    let mut s: usize = 1;
    let mut i: usize = 0;
    while i < keys.len()
        invariant 1 <= s <= MAX_SPAN, forall|q: int| 0 <= q < i ==> kspan(#[trigger] keys@[q]) <= s,
        decreases keys@.len() - i,
    {
        let x = kf_span(&keys[i])?;
        if x > s { s = x; }
        i = i + 1;
    }
    let mut c: usize = 0;
    while c < checks.len()
        invariant
            1 <= s <= MAX_SPAN,
            forall|q: int| 0 <= q < keys@.len() ==> kspan(#[trigger] keys@[q]) <= s,
            forall|q: int| 0 <= q < c ==> nspan(#[trigger] checks@[q]) <= s,
        decreases checks@.len() - c,
    {
        let x = nx_span(&checks[c])?;
        if x > s { s = x; }
        c = c + 1;
    }
    let mut j: usize = 0;
    while j < args.len()
        invariant
            1 <= s <= MAX_SPAN,
            forall|q: int| 0 <= q < keys@.len() ==> kspan(#[trigger] keys@[q]) <= s,
            forall|q: int| 0 <= q < checks@.len() ==> nspan(#[trigger] checks@[q]) <= s,
            forall|q: int| 0 <= q < j ==> aspan(#[trigger] args@[q]) <= s,
        decreases args@.len() - j,
    {
        let x = ax_span(&args[j])?;
        if x > s { s = x; }
        j = j + 1;
    }
    Some(s)
}

// =========================================================================================== the entry points

/// A well-formed plan from compiled keys (with their digit ranges), aggregates and checks (`None`: a tree too deep
/// for block evaluation, a COUNT argument of mixed types, or no power table).
pub fn build_plan(nk: usize, keys: Vec<KFn>, lo: Vec<i128>, rad: Vec<usize>, space: usize, na: usize, ops: Vec<u8>,
    args: Vec<AExpr>, sc: Vec<u32>, checks: Vec<NExpr>) -> (r: Option<GPlan>)
    requires
        keys@.len() == nk,
        lo@.len() == nk,
        rad@.len() == nk,
        forall|i: int| 0 <= i < nk ==> kf_wf(#[trigger] keys@[i]),
        forall|i: int| 0 <= i < nk ==> 1 <= #[trigger] rad@[i],
        space as int == prodr(radseq(rad@, nk as nat)),
        1 <= space <= DMAX_SPACE,
        space * (na + 1) <= 0x1000_0000,
        nk < 0x1000,
        na < 0x1000,
        ops@.len() == na,
        args@.len() == na,
        sc@.len() == na,
        forall|j: int| 0 <= j < na ==> ax_wf(#[trigger] args@[j]),
        forall|j: int| 0 <= j < na ==> #[trigger] ops@[j] <= 3,
        forall|j: int| 0 <= j < na && ops@[j] == 2 ==> ax_typed(#[trigger] args@[j], false, 0),
        forall|j: int| 0 <= j < na && ops@[j] == 3 ==> ax_typed(#[trigger] args@[j], true, sc@[j] as nat) && sc@[j] <= 38,
        forall|j: int| 0 <= j < na ==> #[trigger] sc@[j] <= 38,
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
    ensures
        r matches Some(p) ==> {
            &&& plan_wf(p)
            &&& p.nk == nk && p.keys@ == keys@ && p.lo@ == lo@ && p.rad@ == rad@ && p.space == space
            &&& p.na == na && p.ops@ == ops@ && p.args@ == args@ && p.sc@ == sc@ && p.checks@ == checks@
        },
{
    let pw = pow_table()?;
    let (tnum, tsc) = plan_types(&ops, &args, &sc)?;
    let span = plan_span(&keys, &checks, &args)?;
    let plan = GPlan { nk, keys, lo, rad, space, na, ops, args, sc, pw, checks, tnum, tsc, span };
    proof {
        assert(rads(plan) == radseq(plan.rad@, nk as nat));
    }
    Some(plan)
}

/// Ranges of the key integers as digit counts (`None`: more groups than `DMAX_SPACE`).
pub fn make_radices(mn: &Vec<i128>, mx: &Vec<i128>) -> (r: Option<(Vec<i128>, Vec<usize>, usize)>)
    requires mn@.len() == mx@.len(),
    ensures
        r matches Some((lo, rad, space)) ==> {
            &&& lo@.len() == mn@.len()
            &&& rad@.len() == mn@.len()
            &&& forall|i: int| 0 <= i < mn@.len() ==> #[trigger] lo@[i] == mn@[i]
            &&& forall|i: int| 0 <= i < mn@.len() ==> 1 <= #[trigger] rad@[i]
            &&& forall|i: int| 0 <= i < mn@.len() ==> mx@[i] as int - mn@[i] as int + 1 == #[trigger] rad@[i] as int
            &&& space as int == prodr(radseq(rad@, mn@.len()))
            &&& 1 <= space <= DMAX_SPACE
        },
{
    let nk = mn.len();
    let mut lo: Vec<i128> = Vec::with_capacity(nk);
    let mut rad: Vec<usize> = Vec::with_capacity(nk);
    let mut space: usize = 1;
    let mut i: usize = 0;
    while i < nk
        invariant
            nk == mn@.len(),
            nk == mx@.len(),
            i <= nk,
            lo@.len() == i,
            rad@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] lo@[q] == mn@[q],
            forall|q: int| 0 <= q < i ==> 1 <= #[trigger] rad@[q],
            forall|q: int| 0 <= q < i ==> mx@[q] as int - mn@[q] as int + 1 == #[trigger] rad@[q] as int,
            space as int == prodr(radseq(rad@, i as nat)),
            1 <= space <= DMAX_SPACE,
        decreases nk - i,
    {
        let a = mn[i];
        let b = mx[i];
        if b < a || a < -0x1_0000_0000_0000_0000i128 || b > 0x1_0000_0000_0000_0000i128 {
            return None;
        }
        let w = b - a + 1;
        if w > DMAX_SPACE as i128 {
            return None;
        }
        let wu = w as usize;
        if wu > DMAX_SPACE / space {
            return None;
        }
        let ghost before = radseq(rad@, i as nat);
        proof {
            assert(wu * space <= DMAX_SPACE) by (nonlinear_arith) requires wu <= DMAX_SPACE as int / space as int, space >= 1;
            assert(1 <= space * wu) by (nonlinear_arith) requires space >= 1, wu >= 1;
        }
        lo.push(a);
        rad.push(wu);
        space = space * wu;
        proof {
            let after = radseq(rad@, (i + 1) as nat);
            assert(after.drop_last() =~= before);
            assert(after.last() == wu as int);
        }
        i = i + 1;
    }
    Some((lo, rad, space))
}

/// Parallel `GROUP BY keys` with `aggs` over the rows `rows` of a tuple list (`ids`, `n` tuples over the
/// environment's inputs): keys and aggregates compiled over the leaves `lv` of the rows `rowf(tup)` of the tuples of
/// `dom` (full tuples on which the `checks` have values). `None`: not this path. On success every tuple is full with
/// every check, and if the rows are a bag-equal outcome of `input`, the output is one of the GROUP BY's.
#[verifier::spinoff_prover]
pub fn dgroup<'a, 'b>(env: &Env<'a, 'b>, n: usize, ids: &Arc<Vec<Vec<u32>>>, keys: &Vec<EExpr>, aggs: &Vec<EAgg>,
    lv: &Vec<VLeaf<'a>>, checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == env.inputs@.len(),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q)),
        n < NULL_ID,
        leaves_ok(dom, rowf, lv@),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) ==> dom(t),
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> svals_view(env.ctx@) + rows[q] == rowf(#[trigger] ids_tuple((**ids)@, q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == keys@.len() + aggs@.len()
            &&& forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q))
                    && dom(ids_tuple((**ids)@, q))
            &&& bag_ok(db, svals_view(env.ctx@), input, rows) ==>
                    bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@),
                        input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = (**ids)@;
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
    }
    let nk = keys.len();
    let na = aggs.len();
    if n == 0 || nk == 0 || nk >= 0x1000 || na >= 0x1000 {
        return None;
    }
    let kfs = compile_keys(keys, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (ops, args, sc) = compile_aggs0(aggs, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let (mn, mx) = key_ranges(&kfs, ids, n, workers, dispatch)?;
    let (lo, rad, space) = make_radices(&mn, &mx)?;
    let ghost gchecks = checks@;
    proof {
        assert(forall|j: int| 0 <= j < na ==> #[trigger] ops@[j] <= 3) by {
            assert forall|j: int| 0 <= j < na implies #[trigger] ops@[j] <= 3 by {
                assert(agg_op(view_agg(aggs@[j]), ops@[j]));
            }
        }
        assert(radseq(rad@, nk as nat) == radseq(rad@, mn@.len()));
    }
    if space > 0x1000_0000 / (na + 1) {
        return None;
    }
    proof {
        assert(space * (na + 1) <= 0x1000_0000) by (nonlinear_arith) requires space as int <= 0x1000_0000int / (na as int + 1), na >= 0;
    }
    let plan = build_plan(nk, kfs, lo, rad, space, na, ops, args, sc, checks)?;
    let ghost p = plan;
    proof {
        assert(binds(db, dom, rowf, p, kv, av));
    }
    let ap = Arc::new(plan);
    let (cnt, rep, sum, msc) = run_acc(&ap, ids, n, workers, dispatch)?;
    let pr: &GPlan = &*ap;
    proof {
        lemma_list_rows(db, env.inputs@, c, rows, kv, av, dom, rowf, p, iv, gchecks, n as int);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
    }
    let m_in = ids.len();
    let ir: &Vec<Vec<u32>> = &**ids;
    let mut tup: Vec<u32> = filled(m_in, 0u32);
    let w = nk + na;
    let mut out: Vec<Vec<SVal<'a>>> = Vec::new();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut outkeys: Seq<Row> = Seq::empty();
    let ghost mut aggrows: Seq<Row> = Seq::empty();
    let ghost mut outs: Seq<Row> = Seq::empty();
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(p),
            *pr == p,
            space == p.space,
            nk == p.nk,
            na == p.na,
            w == nk + na,
            na == aggs@.len(),
            nk == keys@.len(),
            n < NULL_ID,
            ids_len_ok(iv, n as int),
            iv == (**ids)@,
            ir@ == iv,
            m_in == iv.len(),
            tup@.len() == m_in,
            g <= space,
            acc_ok(p, iv, 0, n as int, cnt@, rep@, sum@, msc@),
            all_good(p, iv, 0, n as int),
            binds(db, dom, rowf, p, kv, av),
            space * na <= 0x1000_0000,
            ks.len() == n,
            gargs.len() == n,
            forall|q: int| 0 <= q < n ==> #[trigger] ks[q] == krow(p, ids_tuple(iv, q)),
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(p, ids_tuple(iv, q)),
            forall|j: int| 0 <= j < na ==> #[trigger] av[j] == view_agg(aggs@[j]),
            av.len() == na,
            out@.len() == pos.len(),
            outkeys.len() == pos.len(),
            aggrows.len() == pos.len(),
            outs.len() == pos.len(),
            pos.len() < NULL_ID,
            pos.len() <= g,
            forall|o: int| 0 <= o < pos.len() ==> 0 <= #[trigger] pos[o] < g && cnt@[pos[o]] > 0,
            forall|o1: int, o2: int| 0 <= o1 < o2 < pos.len() ==> #[trigger] pos[o1] < #[trigger] pos[o2],
            forall|g2: int| 0 <= g2 < g && cnt@[g2] > 0 ==> exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2,
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outkeys[o] == krow(p, ids_tuple(iv, rep@[pos[o]] as int)),
            forall|o: int| 0 <= o < pos.len() ==> (#[trigger] out@[o])@.len() == w && svals_ok(out@[o]@)
                && svals_view(out@[o]@) == outs[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] outs[o] == outkeys[o] + aggrows[o],
            forall|o: int| 0 <= o < pos.len() ==> #[trigger] agg_row(av, group_members(ks, gargs, outkeys[o]))
                == Ok::<Row, SqlError>(aggrows[o]),
        decreases space - g,
    {
        if cnt[g] > 0 {
            let r = rep[g] as usize;
            proof {
                assert(0 <= rep@[g as int] < n && ing(p, iv, g as int, rep@[g as int] as int));
            }
            load_tuple(ir, r, &mut tup, Ghost(n as int));
            let ghost rt = tup@;
            proof {
                assert(rt == ids_tuple(iv, r as int));
                assert(good(p, rt));
            }
            let ghost kr = krow(p, rt);
            let mut row: Vec<SVal<'a>> = Vec::with_capacity(w);
            let mut i: usize = 0;
            while i < nk
                invariant
                    plan_wf(p),
                    *pr == p,
                    nk == p.nk,
                    tup@ == rt,
                    good(p, rt),
                    kr == krow(p, rt),
                    i <= nk,
                    row@.len() == i,
                    svals_ok(row@),
                    forall|x: int| 0 <= x < i ==> (#[trigger] row@[x])@ == kr[x],
                decreases nk - i,
            {
                let x = match kf_eval(&pr.keys[i], &tup) {
                    Some(x) => x,
                    None => { return None; },
                };
                proof {
                    lemma_kf_rng(p.keys@[i as int], rt);
                }
                let v = match kf_value(&pr.keys[i], x, &tup) {
                    Some(v) => v,
                    None => { return None; },
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                        if y < i { assert(row@[y] == before[y]); }
                    }
                }
                i = i + 1;
            }
            // the members of this group: exactly the tuples of its dense index
            proof {
                assert forall|q: int| 0 <= q < ks.len() implies
                    #[trigger] row_not_distinct(ks[q], kr) == (gidx(p, ids_tuple(iv, q)) == g as int) by {
                    let t = ids_tuple(iv, q);
                    assert(good(p, t));
                    lemma_key_match(p, t, rt);
                }
            }
            let ghost ar: Seq<Val> = Seq::empty();
            let mut j: usize = 0;
            while j < na
                invariant
                    plan_wf(p),
                    *pr == p,
                    nk == p.nk,
                    na == p.na,
                    w == nk + na,
                    g < space,
                    space == p.space,
                    acc_ok(p, iv, 0, n as int, cnt@, rep@, sum@, msc@),
                    all_good(p, iv, 0, n as int),
                    binds(db, dom, rowf, p, kv, av),
                    space * na <= 0x1000_0000,
                    ks.len() == n,
                    gargs.len() == n,
                    forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(p, ids_tuple(iv, q)),
                    forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], kr) == (gidx(p, ids_tuple(iv, q)) == g as int),
                    forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
                    av.len() == na,
                    na == aggs@.len(),
                    j <= na,
                    row@.len() == nk + j,
                    svals_ok(row@),
                    forall|x: int| 0 <= x < nk ==> (#[trigger] row@[x])@ == kr[x],
                    forall|jj: int| 0 <= jj < j ==> agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@),
                decreases na - j,
            {
                proof {
                    lemma_grid(g as int, j as int, na as int, space as int);
                    assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(p, j as int, ids_tuple(iv, q)) by {
                        assert(gargs[q] == arow(p, ids_tuple(iv, q)));
                    }
                    lemma_dcell_prefix(p, iv, g as int, j as int, ks, gargs, kr, n as int);
                    assert(ks.take(n as int) =~= ks);
                    assert(gargs.take(n as int) =~= gargs);
                    lemma_gcnt_bound(p, iv, 0, n as int, g as int);
                    assert(cnt@[g as int] as int == gcnt(p, iv, 0, n as int, g as int));
                    assert(sum@[cix(g as int, j as int, na as int)] as int == gsum(p, iv, 0, n as int, g as int, j as int));
                    assert(msc@[cix(g as int, j as int, na as int)] as int == gmsc(p, iv, 0, n as int, g as int, j as int));
                }
                proof {
                    assert(agg_op(av[j as int], p.ops@[j as int]));
                }
                let x = g * na + j;
                let v = match fin_value(&aggs[j], pr.ops[j], cnt[g], sum[x], msc[x], pr.sc[j], &pr.pw,
                    Ghost(column(group_members(ks, gargs, kr), j as int))) {
                    Some(v) => v,
                    None => { return None; },
                };
                let ghost before = row@;
                row.push(v);
                proof {
                    assert forall|y: int| 0 <= y < row@.len() implies sval_ok(#[trigger] row@[y]) by {
                        if y < nk + j { assert(row@[y] == before[y]); }
                    }
                    assert forall|jj: int| 0 <= jj < j + 1 implies agg_value(av[jj], column(group_members(ks, gargs, kr), jj))
                        == Ok::<Val, SqlError>((#[trigger] row@[nk + jj])@) by {
                        if jj < j { assert(row@[nk + jj] == before[nk + jj]); }
                    }
                }
                j = j + 1;
            }
            let ghost arow_o = Seq::new(na as nat, |jj: int| row@[nk + jj]@);
            proof {
                let vr = agg_value_results(av, group_members(ks, gargs, kr));
                assert forall|jj: int| 0 <= jj < vr.len() implies #[trigger] vr[jj] == Ok::<Val, SqlError>(arow_o[jj]) by {}
                lemma_collect_all(vr, arow_o);
                crate::bridge::collect::lemma_collect_pointwise::<Val>();
                assert(agg_row(av, group_members(ks, gargs, kr)) == collect(vr));
                assert(svals_view(row@) =~= kr + arow_o);
            }
            let ghost op = pos;
            out.push(row);
            proof {
                pos = pos.push(g as int);
                outkeys = outkeys.push(kr);
                aggrows = aggrows.push(arow_o);
                outs = outs.push(kr + arow_o);
                assert forall|g2: int| 0 <= g2 < g + 1 && cnt@[g2] > 0 implies exists|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == g2 by {
                    if g2 < g {
                        let o = choose|o: int| 0 <= o < op.len() && #[trigger] op[o] == g2;
                        assert(pos[o] == g2);
                    } else {
                        assert(pos[op.len() as int] == g2);
                    }
                }
            }
        }
        g = g + 1;
    }
    let ghost np = pos.len();
    let m = crate::agent::relations::sources::rows_to_mrel(out, w, Ghost(outs));
    proof {
        assert forall|o: int| 0 <= o < np implies #[trigger] mrel_rows(&m)[o] == outkeys[o] + aggrows[o] by {}
        // every key of the list is an output key, every output key a key of the list, no output key twice
        assert forall|q: int| 0 <= q < n implies outkeys.contains(#[trigger] ks[q]) by {
            let t = ids_tuple(iv, q);
            assert(good(p, t));
            lemma_digs_ok(p, t);
            let gq = gidx(p, t);
            assert(ing(p, iv, gq, q));
            lemma_gcnt_pos(p, iv, 0, n as int, gq, q);
            assert(cnt@[gq] > 0);
            let o = choose|o: int| 0 <= o < pos.len() && #[trigger] pos[o] == gq;
            let rt = ids_tuple(iv, rep@[gq] as int);
            assert(ing(p, iv, gq, rep@[gq] as int));
            lemma_key_match(p, t, rt);
            assert(outkeys[o] == ks[q]);
        }
        assert forall|o: int| 0 <= o < np implies ks.contains(#[trigger] outkeys[o]) by {
            let r = rep@[pos[o]] as int;
            assert(0 <= r < n);
            assert(ks[r] == outkeys[o]);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < np && 0 <= o2 < np && o1 != o2 implies outkeys[o1] != outkeys[o2] by {
            let t1 = ids_tuple(iv, rep@[pos[o1]] as int);
            let t2 = ids_tuple(iv, rep@[pos[o2]] as int);
            assert(ing(p, iv, pos[o1], rep@[pos[o1]] as int));
            assert(ing(p, iv, pos[o2], rep@[pos[o2]] as int));
            lemma_key_match(p, t1, t2);
            if o1 < o2 { assert(pos[o1] < pos[o2]); } else { assert(pos[o2] < pos[o1]); }
        }
        let tags = Seq::new(nk as nat, |i: int| kf_tag(p.keys@[i]));
        assert(rows_tagged(ks, n as int, tags)) by {
            assert forall|q: int, i: int| 0 <= q < n && 0 <= i < tags.len() implies has_tag(#[trigger] ks[q][i], tags[i]) by {
                let t = ids_tuple(iv, q);
                assert(good(p, t));
                assert(kf_int(p.keys@[i], t) is Some);
                lemma_kf_rng(p.keys@[i], t);
                lemma_kf_tag(p.keys@[i], kf_int(p.keys@[i], t)->Some_0);
            }
        }
        assert forall|o: int| 0 <= o < np implies #[trigger] aggs_order_free(av, group_members(ks, gargs, outkeys[o])) by {
            assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(group_members(ks, gargs, outkeys[o]), j)) by {
                assert(agg_op(av[j], p.ops@[j]));
            }
        }
        if bag_ok(db, c, input, rows) {
            assert forall|q: int| 0 <= q < rows.len() implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {}
            lemma_group_link(db, c, rows, input, kv, av, tags, outkeys, aggrows, mrel_rows(&m));
        }
    }
    Some(m)
}

/// Parallel aggregation without GROUP BY (`aggs`, exactly one row) over the rows `rows` of a tuple list, as
/// `dgroup` (no key).
pub fn dagg<'a, 'b>(env: &Env<'a, 'b>, n: usize, ids: &Arc<Vec<Vec<u32>>>, aggs: &Vec<EAgg>, lv: &Vec<VLeaf<'a>>,
    checks: Vec<NExpr>, workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>,
    Ghost(dom): Ghost<spec_fn(Seq<u32>) -> bool>, Ghost(rowf): Ghost<spec_fn(Seq<u32>) -> Row>, Ghost(rows): Ghost<Seq<Row>>,
    Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == env.inputs@.len(),
        forall|q: int| 0 <= q < n ==> tuple_ok(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q)),
        n < NULL_ID,
        leaves_ok(dom, rowf, lv@),
        forall|c: int| 0 <= c < checks@.len() ==> nx_wf(#[trigger] checks@[c]),
        forall|t: Seq<u32>| #![trigger dom(t)] full_tuple(db, env.inputs@, t)
            && (forall|x: int| 0 <= x < checks@.len() ==> #[trigger] nx_spec(checks@[x], t) is Some) ==> dom(t),
        rows.len() == n,
        forall|q: int| 0 <= q < n ==> svals_view(env.ctx@) + rows[q] == rowf(#[trigger] ids_tuple((**ids)@, q)),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(m) ==> {
            &&& mrel_wf(&m)
            &&& m.width == aggs@.len()
            &&& forall|q: int| 0 <= q < n ==> full_tuple(db, env.inputs@, #[trigger] ids_tuple((**ids)@, q))
                    && dom(ids_tuple((**ids)@, q))
            &&& bag_ok(db, svals_view(env.ctx@), input, rows) ==>
                    bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m))
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost kv = Seq::<Expr>::empty();
    let ghost av = view_aggs(aggs@);
    let ghost iv = (**ids)@;
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = aggs.len();
    if na >= 0x1000 {
        return None;
    }
    let (ops, args, sc) = compile_aggs0(aggs, lv, Ghost(db), Ghost(dom), Ghost(rowf))?;
    let ghost gchecks = checks@;
    let nokeys: Vec<KFn> = Vec::new();
    let nolo: Vec<i128> = Vec::new();
    let norad: Vec<usize> = Vec::new();
    proof {
        assert(forall|j: int| 0 <= j < na ==> #[trigger] ops@[j] <= 3) by {
            assert forall|j: int| 0 <= j < na implies #[trigger] ops@[j] <= 3 by {
                assert(agg_op(view_agg(aggs@[j]), ops@[j]));
            }
        }
        assert(radseq(norad@, 0) =~= Seq::<int>::empty());
        assert(prodr(radseq(norad@, 0)) == 1);
    }
    let plan = build_plan(0, nokeys, nolo, norad, 1, na, ops, args, sc, checks)?;
    let ghost p = plan;
    proof {
        assert(rads(p) =~= Seq::<int>::empty());
        assert(binds(db, dom, rowf, p, kv, av));
    }
    let ap = Arc::new(plan);
    let (cnt, rep, sum, msc) = run_acc(&ap, ids, n, workers, dispatch)?;
    let pr: &GPlan = &*ap;
    proof {
        lemma_list_rows(db, env.inputs@, c, rows, kv, av, dom, rowf, p, iv, gchecks, n as int);
    }
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost gargs = gargs_of(db, c, rows, kv, av);
    let ghost args_r = args_of(db, c, rows, av);
    let ghost e0 = Seq::<Val>::empty();
    proof {
        assert forall|q: int| 0 <= q < n implies #[trigger] ks[q] == e0 by {
            assert(ks[q] == krow(p, ids_tuple(iv, q)));
            assert(krow(p, ids_tuple(iv, q)) =~= e0);
        }
        assert forall|q: int| 0 <= q < ks.len() implies #[trigger] row_not_distinct(ks[q], e0) == (gidx(p, ids_tuple(iv, q)) == 0) by {
            assert(ks[q] == e0);
            assert(digs(p, ids_tuple(iv, q)) =~= Seq::<int>::empty());
        }
        lemma_members_all(ks, gargs, e0, n as int);
        assert(ks.take(n as int) =~= ks);
        assert(gargs.take(n as int) =~= gargs);
        assert(args_r =~= gargs) by {
            assert forall|q: int| 0 <= q < n implies args_r[q] == gargs[q] by {
                assert(agg_args(db, c + rows[q], av) == Ok::<Row, SqlError>(arow(p, ids_tuple(iv, q))));
            }
        }
    }
    let mut out: Vec<Vec<SVal<'a>>> = Vec::with_capacity(na);
    let mut j: usize = 0;
    while j < na
        invariant
            plan_wf(p),
            *pr == p,
            na == p.na,
            p.space == 1,
            acc_ok(p, iv, 0, n as int, cnt@, rep@, sum@, msc@),
            all_good(p, iv, 0, n as int),
            binds(db, dom, rowf, p, kv, av),
            ks.len() == n,
            gargs.len() == n,
            gargs == args_r,
            group_members(ks, gargs, e0) == gargs,
            forall|q: int| 0 <= q < n ==> #[trigger] gargs[q] == arow(p, ids_tuple(iv, q)),
            forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], e0) == (gidx(p, ids_tuple(iv, q)) == 0),
            forall|jj: int| 0 <= jj < na ==> #[trigger] av[jj] == view_agg(aggs@[jj]),
            av.len() == na,
            na == aggs@.len(),
            j <= na,
            out@.len() == j,
            forall|jj: int| 0 <= jj < j ==> (#[trigger] out@[jj])@.len() == 1
                && agg_value(av[jj], column(args_r, jj)) == Ok::<Val, SqlError>(out@[jj]@[0]@) && sval_ok(out@[jj]@[0]),
        decreases na - j,
    {
        proof {
            lemma_grid(0, j as int, na as int, 1);
            assert forall|q: int| 0 <= q < ks.len() implies (#[trigger] gargs[q])[j as int] == aval(p, j as int, ids_tuple(iv, q)) by {
                assert(gargs[q] == arow(p, ids_tuple(iv, q)));
            }
            lemma_dcell_prefix(p, iv, 0, j as int, ks, gargs, e0, n as int);
            lemma_gcnt_bound(p, iv, 0, n as int, 0);
            assert(ks.take(n as int) =~= ks);
            assert(gargs.take(n as int) =~= gargs);
            assert(cnt@[0] as int == gcnt(p, iv, 0, n as int, 0));
            assert(sum@[cix(0, j as int, na as int)] as int == gsum(p, iv, 0, n as int, 0, j as int));
            assert(msc@[cix(0, j as int, na as int)] as int == gmsc(p, iv, 0, n as int, 0, j as int));
        }
        proof {
            assert(agg_op(av[j as int], p.ops@[j as int]));
            assert(cix(0, j as int, na as int) == j as int);
        }
        let v = match fin_value(&aggs[j], pr.ops[j], cnt[0], sum[j], msc[j], pr.sc[j], &pr.pw, Ghost(column(args_r, j as int))) {
            Some(v) => v,
            None => { return None; },
        };
        let mut col: Vec<SVal<'a>> = Vec::with_capacity(1);
        col.push(v);
        out.push(col);
        j = j + 1;
    }
    let m = MRel { width: na, len: 1, cols: out };
    proof {
        let fin = |g: int, jj: int| column(args_r, jj);
        assert forall|jj: int| 0 <= jj < av.len() implies #[trigger] agg_order_free(av[jj], fin(0, jj)) by {
            assert(agg_op(av[jj], p.ops@[jj]));
        }
        assert forall|q: int| 0 <= q < rows.len() implies #[trigger] agg_args(db, c + rows[q], av) is Ok by {}
        if bag_ok(db, c, input, rows) {
            crate::agent::aggregation::general_group_by::lemma_aggregate_out(db, c, rows, input, av, args_r, fin, &m);
        }
        assert(mrel_wf(&m)) by {
            assert forall|cc: int, i: int| 0 <= cc < m.width && 0 <= i < m.len implies sval_ok(#[trigger] m.cols@[cc]@[i]) by {}
        }
    }
    Some(m)
}

} // verus!
