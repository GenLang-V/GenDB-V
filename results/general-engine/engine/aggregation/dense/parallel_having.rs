//! Keys of the groups passing a HAVING comparison, decided on the chunk tasks: the fast path of
//! `dense_group_by::par_having_keys_core` for a tuple list whose dense group indices increase (a list stored or produced in key
//! order). The list is cut into chunks whose boundaries are moved to group changes (`aligned_bounds`); every chunk
//! task builds the run list of its chunk (`acc_rows_run`), evaluates the comparison on each entry from its cells
//! (`hv_eval`: an integer comparison of the accumulator with the constant brought to the value's scale, `HvTest`)
//! and keeps the passing entries' keys (`pkeys`). When the chunks' groups strictly increase from chunk to chunk,
//! the exact list of the whole list is the concatenation of the chunks' lists (kept only as ghost sequences), and
//! the keys of its passing entries are the concatenation of the chunks' keys (`lemma_pkeys_cat`). The link to
//! SQLSpec is `dense_group_by`'s: `lemma_entry` gives, from an entry's cells, `group_pass`'s facts (the aggregate values by
//! `fin_val`, the comparison by `lemma_hcmp`), and `lemma_vals_pkeys` the scan invariant `vals_inv`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::relation::*;
use crate::spec::int::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{NTy, nval};
use crate::agent::aggregation::general_group_by::{keys_of, gargs_of, gcol_of};
use crate::agent::aggregation::dense::dense_group_by::{
    ty_scale, cellv, agg_shape, Shape, KeyOut, shape_wf, rads, vcount, cix, dec, nnlen, lemma_row_base, kdec,
    lemma_enc_dec, HavingCmp, grp_cells, grp_row, grp_ok, hv_pass, grp_aggs, hv_truth, vals_inv, grp_rows,
    lemma_vals_step, cmp_ok, ids_ok, idv, prodr, dec_digit, lemma_radix_bound, MAX_SPACE, blk_groups, cmp_exact,
    lemma_exact_ent, lemma_chain_keep, lemma_chain_new, lemma_chain_join, stack_len, CHUNK_ROWS, MAX_RUN_ROWS,
    run_bufs_fresh, gcount, listed, keyout_wf, vrad, Par, shared_ok, binds, key_set_ok, lemma_ids_ok, key_bound,
    agg_bound, lemma_having_prep, lemma_having_out, rows_shift, ident_iv, rtup, lemma_cmp_shift, iv_wf, iv_rows, kn_ok,
    lemma_having_prep_iv
};
use crate::agent::aggregation::dense::columnar_accumulation::{tail_zero, zero_head, acc_rows_run};
use crate::agent::aggregation::dense::chunked_accumulation::*;
use crate::agent::filters::scan_kernels::holds;
use crate::agent::support::zeroed_buffers::{zero_i128, zero_i64, zero_i64_fresh, zero_u32, zero_u32_fresh, zero_usize};
use crate::agent::expressions::bounded_block_evaluation::BLK;

verus! {

// =========================================================================================== aggregate values

/// The aggregates whose value `fin_val` gives from the accumulators: COUNT(*), COUNT, SUM of int8 or numeric, MIN,
/// MAX (no division, no range check of an `i128` accumulator).
pub open spec fn fin_agg(a: Agg) -> bool {
    match a {
        Agg::CountStar => true,
        Agg::Count(_) => true,
        Agg::Sum { kind, arg } => !(kind is Int4),
        Agg::Min(_) => true,
        Agg::Max(_) => true,
        _ => false,
    }
}

/// The SQL value of aggregate `a` of argument type `ty` from its accumulators: `v` non-NULL arguments (rows for
/// COUNT(*)), accumulated value `s`.
pub open spec fn fin_val(a: Agg, ty: NTy, v: int, s: int) -> Val {
    match a {
        Agg::CountStar => Val::Int(v),
        Agg::Count(_) => Val::Int(v),
        Agg::Sum { kind, arg } => if v == 0 { Val::Null } else {
            match kind {
                NumKind::Numeric => Val::Num { coeff: s, scale: ty_scale(ty) },
                _ => Val::Num { coeff: s, scale: 0 },
            }
        },
        Agg::Min(_) => if v == 0 { Val::Null } else { nval(ty, s) },
        Agg::Max(_) => if v == 0 { Val::Null } else { nval(ty, s) },
        _ => Val::Null,
    }
}

/// The scale of a non-NULL value of `fin_val` (integers: 0).
pub open spec fn fin_scale(a: Agg, ty: NTy) -> nat {
    match a {
        Agg::Sum { kind, arg } => match kind {
            NumKind::Numeric => ty_scale(ty),
            _ => 0,
        },
        Agg::Min(_) => ty_scale(ty),
        Agg::Max(_) => ty_scale(ty),
        _ => 0,
    }
}

pub proof fn lemma_fin_val(a: Agg, ty: NTy, op: u8, c: int, v: int, s: int, vs: Seq<Val>)
    requires
        cellv(a, ty, c, v, s, vs),
        agg_shape(a, ty, op),
        fin_agg(a),
        v <= i64::MAX,
        -0x8000_0000_0000_0000_0000_0000_0000_0000 <= s <= 0x8000_0000_0000_0000_0000_0000_0000_0000,
    ensures
        agg_value(a, vs) == Ok::<Val, SqlError>(fin_val(a, ty, v, s)),
{
    lemma_num_in_range_small(s, ty_scale(ty));
    lemma_num_in_range_small(s, 0);
    match a {
        Agg::CountStar => {
            assert(int_in_range(IntKind::Int8, vs.len() as int));
        },
        Agg::Count(_) => {
            assert(int_in_range(IntKind::Int8, count_non_null(vs) as int));
        },
        _ => {},
    }
}

pub proof fn lemma_fin_shape(a: Agg, ty: NTy, v: int, s: int)
    requires fin_agg(a),
    ensures
        fin_val(a, ty, v, s) is Null || fin_val(a, ty, v, s) is Int || fin_val(a, ty, v, s) is Num,
        fin_val(a, ty, v, s) is Int ==> fin_scale(a, ty) == 0
            && fin_val(a, ty, v, s) == Val::Int(if a is CountStar || a is Count { v } else { s }),
        fin_val(a, ty, v, s) is Num ==> fin_val(a, ty, v, s) == (Val::Num { coeff: s, scale: fin_scale(a, ty) }),
        (a is CountStar || a is Count) ==> !(fin_val(a, ty, v, s) is Null),
        !(a is CountStar || a is Count) ==> (fin_val(a, ty, v, s) is Null <==> v == 0),
{
    match ty {
        NTy::Int => {},
        NTy::Num(_) => {},
    }
}

// =========================================================================================== the comparison

/// The HAVING comparison `op` of a group value `x` with the constant `cv` (`flip`: `cv op x`).
pub open spec fn hcmp(op: CmpOp, flip: bool, cv: Val, x: Val) -> Result<Truth, SqlError> {
    if flip { cmp_truth(op, cv, x) } else { cmp_truth(op, x, cv) }
}

pub open spec fn ccoef(cv: Val) -> int {
    match cv {
        Val::Int(k) => k,
        Val::Num { coeff, scale } => coeff,
        _ => 0,
    }
}

pub open spec fn cscale(cv: Val) -> nat {
    match cv {
        Val::Num { coeff, scale } => scale,
        _ => 0,
    }
}

/// The comparison of entries, compiled: aggregate `j` compared (`all`: no comparison, every group passes), the
/// constant NULL (`cnull`: no group passes) or of coefficient `kk` at the value's scale; the passing groups' key
/// `p`, the integer `klo + digit`.
#[derive(Clone, Copy)]
pub struct HvTest {
    pub all: bool,
    pub j: usize,
    pub cnt: bool,
    pub cnull: bool,
    pub kk: i128,
    pub op: CmpOp,
    pub flip: bool,
    pub p: usize,
    pub klo: i64,
}

/// `t` compiles the comparison `op` (`flip`) of aggregate `t.j` (`a`) with the constant `cv`, and key `t.p` of
/// the integer key values `klo + digit` (no NULL digit).
pub open spec fn hvt_ok(t: HvTest, sh: Shape, a: Agg, cv: Val, kouts: Seq<KeyOut>) -> bool {
    &&& shape_wf(sh)
    &&& t.p < sh.keys@.len()
    &&& kouts.len() == sh.keys@.len()
    &&& kouts[t.p as int] == (KeyOut::Int { lo: t.klo })
    &&& !sh.knul@[t.p as int]
    &&& t.klo + rads(sh)[t.p as int] - 1 <= i64::MAX
    &&& !t.all ==> {
        &&& t.j < sh.na
        &&& fin_agg(a)
        &&& agg_shape(a, sh.tys@[t.j as int], sh.ops@[t.j as int])
        &&& t.cnt == (a is CountStar || a is Count)
        &&& t.cnull == (cv is Null)
        &&& !t.cnull ==> {
            &&& (cv is Int || cv is Num)
            &&& if cscale(cv) <= fin_scale(a, sh.tys@[t.j as int]) {
                    t.kk as int == ccoef(cv) * pow10((fin_scale(a, sh.tys@[t.j as int]) - cscale(cv)) as nat)
                } else {
                    rnd_ok(t.op, t.flip, ccoef(cv), pow10((cscale(cv) - fin_scale(a, sh.tys@[t.j as int])) as nat), t.kk as int)
                }
        }
    }
}

/// A constant `k` of a scale finer than the value's by the factor `d` (`k / d` at the value's scale), rounded to
/// the value's scale as `kk` so that comparing an integer `x` with `kk` is comparing `x * d` with `k`: rounded down
/// when `x op kk` holds above a threshold that is a floor (`>` or `<=`, mirrored by `flip`), up otherwise, exact
/// for `=` and `<>` (opaque: its products stay out of the callers' contexts).
#[verifier::opaque]
pub open spec fn rnd_ok(op: CmpOp, flip: bool, k: int, d: int, kk: int) -> bool {
    match op {
        CmpOp::Eq | CmpOp::Ne => k == kk * d,
        _ => if (op is Gt || op is Le) != flip { kk * d <= k < kk * d + d } else { kk * d - d < k <= kk * d },
    }
}

pub proof fn lemma_rnd(op: CmpOp, flip: bool, k: int, d: int, kk: int, x: int)
    requires rnd_ok(op, flip, k, d, kk), d >= 1,
    ensures
        cmp_holds(op, if flip { sign(kk - x) } else { sign(x - kk) })
            == cmp_holds(op, if flip { sign(k - x * d) } else { sign(x * d - k) }),
{
    reveal(rnd_ok);
    // x <= kk - 1 or x >= kk + 1 move x * d by a whole step d
    if x <= kk - 1 {
        assert(x * d <= kk * d - d) by (nonlinear_arith) requires x <= kk - 1, d >= 1;
    } else if x >= kk + 1 {
        assert(x * d >= kk * d + d) by (nonlinear_arith) requires x >= kk + 1, d >= 1;
    } else {
        assert(x == kk);
    }
}

/// The compared value of entry `o`: NULL, or its coefficient.
pub open spec fn hnull(t: HvTest, sh: Shape, cnt: Seq<i64>, nn: Seq<i64>, o: int) -> bool {
    !t.cnt && vcount(sh, cnt, nn, o, t.j as int) == 0
}

pub open spec fn hx(t: HvTest, sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, o: int) -> int {
    if t.cnt { vcount(sh, cnt, nn, o, t.j as int) } else { acc[cix(o, t.j as int, sh.na as int)] as int }
}

pub open spec fn hpass(t: HvTest, sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, o: int) -> bool {
    t.all || (!t.cnull && !hnull(t, sh, cnt, nn, o)
        && cmp_holds(t.op, if t.flip { sign(t.kk - hx(t, sh, cnt, acc, nn, o)) } else { sign(hx(t, sh, cnt, acc, nn, o) - t.kk) }))
}

pub open spec fn hkey(t: HvTest, sh: Shape, pos: Seq<usize>, o: int) -> int {
    t.klo + dec(pos[o] as int, rads(sh), sh.keys@.len() as int)[t.p as int]
}

/// The keys of the passing entries among the first `m`, in entry order.
pub open spec fn pkeys(t: HvTest, sh: Shape, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, m: int) -> Seq<i64>
    decreases m,
{
    if m <= 0 {
        Seq::empty()
    } else {
        let r = pkeys(t, sh, pos, cnt, acc, nn, m - 1);
        if hpass(t, sh, cnt, acc, nn, m - 1) { r.push(hkey(t, sh, pos, m - 1) as i64) } else { r }
    }
}

pub fn cmp3(x: i128, y: i128) -> (r: i8)
    ensures r as int == sign(x - y),
    no_unwind
{
    if x < y { -1 } else if x == y { 0 } else { 1 }
}

pub fn hv_eval(t: &HvTest, sh: &Shape, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>, o: usize) -> (r: bool)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        o < cnt@.len(),
        acc@.len() == cnt@.len() * sh.na,
        nn@.len() == nnlen(*sh, cnt@.len() as int),
    ensures
        r == hpass(*t, *sh, cnt@, acc@, nn@, o as int),
    no_unwind
{
    if t.all {
        return true;
    }
    if t.cnull {
        return false;
    }
    let na = sh.na;
    let ghost m = cnt@.len() as int;
    let _al = acc.len();
    proof {
        lemma_row_base(o as int, m, na as int);
        assert(cix(o as int, t.j as int, na as int) == o * na + t.j);
        assert(o * na + t.j < m * na);
    }
    let x = o * na + t.j;
    let v: i64 = if sh.vc { nn[x] } else { cnt[o] };
    let xv: i128 = if t.cnt {
        v as i128
    } else {
        if v == 0 {
            return false;
        }
        acc[x]
    };
    let sg = if t.flip { cmp3(t.kk, xv) } else { cmp3(xv, t.kk) };
    holds(t.op, sg)
}

/// The comparison of a `fin_val` value with the constant, by `hvt_ok`: `Unknown` for a NULL value or constant,
/// else the order of the coefficients at the value's scale.
pub proof fn lemma_hcmp(t: HvTest, sh: Shape, a: Agg, cv: Val, kouts: Seq<KeyOut>, v: int, s: int)
    requires
        hvt_ok(t, sh, a, cv, kouts),
        !t.all,
    ensures
        ({
            let ty = sh.tys@[t.j as int];
            let x = fin_val(a, ty, v, s);
            let xc = if t.cnt { v } else { s };
            &&& hcmp(t.op, t.flip, cv, x) is Ok
            &&& (hcmp(t.op, t.flip, cv, x) == Ok::<Truth, SqlError>(Truth::True)) == (!t.cnull && !(!t.cnt && v == 0)
                && cmp_holds(t.op, if t.flip { sign(t.kk - xc) } else { sign(xc - t.kk) }))
        }),
{
    let ty = sh.tys@[t.j as int];
    let x = fin_val(a, ty, v, s);
    let xc = if t.cnt { v } else { s };
    lemma_fin_shape(a, ty, v, s);
    if t.cnull || x is Null {
        if !t.cnull {
            assert(!t.cnt && v == 0);
        }
    } else {
        let fs = fin_scale(a, ty);
        let ks = cscale(cv);
        let k = ccoef(cv);
        if ks > fs {
            lemma_hcmp_fine(t, sh, a, cv, kouts, v, s);
        } else {
        let d = (fs - ks) as nat;
        assert(t.kk == k * pow10(d));
        assert(pow10(0) == 1) by (compute);
        // the order of the value and the constant
        assert(compare(x, cv) == Some(sign(xc - t.kk))) by {
            assert(max_nat(fs, ks) == fs);
            if x is Int {
                assert(fs == 0);
                assert(x == Val::Int(xc));
                if cv is Int {
                    assert(ks == 0);
                    assert(t.kk == k);
                } else {
                    assert(ks == 0);
                    assert(align(xc, 0, 0) == xc);
                    assert(align(k, 0, 0) == k);
                }
            } else {
                assert(x == (Val::Num { coeff: s, scale: fs }));
                assert(xc == s);
                assert(align(s, fs, fs) == s);
                assert(align(k, ks, fs) == k * pow10(d));
                if cv is Int {
                    assert(ks == 0);
                }
            }
        }
        assert(compare(cv, x) == Some(sign(t.kk - xc))) by {
            assert(max_nat(ks, fs) == fs);
            if x is Int {
                assert(fs == 0);
                assert(x == Val::Int(xc));
                if cv is Int {
                    assert(t.kk == k);
                } else {
                    assert(ks == 0);
                    assert(align(xc, 0, 0) == xc);
                    assert(align(k, 0, 0) == k);
                }
            } else {
                assert(x == (Val::Num { coeff: s, scale: fs }));
                assert(align(s, fs, fs) == s);
                assert(align(k, ks, fs) == k * pow10(d));
            }
        }
        }
    }
}

/// `lemma_hcmp` for a constant of a finer scale than the value (`rnd_ok`).
proof fn lemma_hcmp_fine(t: HvTest, sh: Shape, a: Agg, cv: Val, kouts: Seq<KeyOut>, v: int, s: int)
    requires
        hvt_ok(t, sh, a, cv, kouts),
        !t.all,
        !t.cnull,
        cscale(cv) > fin_scale(a, sh.tys@[t.j as int]),
        !(fin_val(a, sh.tys@[t.j as int], v, s) is Null),
    ensures
        ({
            let ty = sh.tys@[t.j as int];
            let x = fin_val(a, ty, v, s);
            let xc = if t.cnt { v } else { s };
            &&& hcmp(t.op, t.flip, cv, x) is Ok
            &&& (hcmp(t.op, t.flip, cv, x) == Ok::<Truth, SqlError>(Truth::True)) == (!t.cnull && !(!t.cnt && v == 0)
                && cmp_holds(t.op, if t.flip { sign(t.kk - xc) } else { sign(xc - t.kk) }))
        }),
{
    let ty = sh.tys@[t.j as int];
    let x = fin_val(a, ty, v, s);
    let xc = if t.cnt { v } else { s };
    lemma_fin_shape(a, ty, v, s);
    let fs = fin_scale(a, ty);
    let ks = cscale(cv);
    let k = ccoef(cv);
    let d = (ks - fs) as nat;
    assert(cv is Num);
    assert(pow10(0) == 1) by (compute);
    crate::spec::numeric::lemma_pow10_positive(d);
    assert(max_nat(fs, ks) == ks);
    assert(max_nat(ks, fs) == ks);
    assert(align(k, ks, ks) == k);
    if x is Int {
        assert(fs == 0);
        assert(x == Val::Int(xc));
        assert(align(xc, 0, ks) == xc * pow10(d));
    } else {
        assert(x == (Val::Num { coeff: s, scale: fs }));
        assert(xc == s);
        assert(align(s, fs, ks) == s * pow10(d));
    }
    assert(compare(x, cv) == Some(sign(xc * pow10(d) - k)));
    assert(compare(cv, x) == Some(sign(k - xc * pow10(d))));
    lemma_rnd(t.op, t.flip, k, pow10(d), t.kk as int, xc);
    if !t.cnt && v == 0 {
        assert(x is Null);
    }
}

pub proof fn lemma_hkey(t: HvTest, sh: Shape, a: Agg, cv: Val, kouts: Seq<KeyOut>, i: int)
    requires hvt_ok(t, sh, a, cv, kouts), 0 <= i < sh.ng,
    ensures
        kdec(sh, kouts, i)[t.p as int] == Val::Int(t.klo + dec(i, rads(sh), sh.keys@.len() as int)[t.p as int]),
        i64::MIN <= t.klo + dec(i, rads(sh), sh.keys@.len() as int)[t.p as int] <= i64::MAX,
{
    let nk = sh.keys@.len() as int;
    lemma_enc_dec(i, rads(sh), nk);
    let d = dec(i, rads(sh), nk)[t.p as int];
    assert(0 <= d < rads(sh)[t.p as int]);
}

// =========================================================================================== entries and groups

/// Entry `o` of a merged exact list: `group_pass`'s facts from its cells.
pub proof fn lemma_entry<'c>(t: HvTest, s: Shape, kouts: Seq<KeyOut>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>,
    pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>, o: int, hv: Option<HavingCmp<'c>>, cval: Val)
    requires
        shape_wf(s),
        av.len() == s.na,
        forall|j: int| 0 <= j < s.na ==> #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) && fin_agg(av[j]),
        hvt_ok(t, s, if t.all { Agg::CountStar } else { av[t.j as int] }, cval, kouts),
        hv matches Some(h) ==> !t.all && h.j == t.j && h.op == t.op && h.flip == t.flip && h.c@ == cval,
        hv is None ==> t.all,
        cv.len() == pv.len(),
        avv.len() == pv.len() * s.na,
        nv.len() == nnlen(s, pv.len() as int),
        0 <= o < pv.len(),
        (pv[o] as int) < s.ng,
        grp_cells(s, av, cv, avv, nv, f, o),
    ensures
        ({
            let row = grp_row(s, kouts, pv, av, f, o);
            let nk = s.keys@.len() as int;
            &&& grp_ok(av, f, o)
            &&& hv_pass(hv, nk, row) is Ok
            &&& (hv_pass(hv, nk, row) == Ok::<Truth, SqlError>(Truth::True)) == hpass(t, s, cv, avv, nv, o)
            &&& row[t.p as int] == Val::Int(hkey(t, s, pv, o))
            &&& i64::MIN <= hkey(t, s, pv, o) <= i64::MAX
        }),
{
    let nk = s.keys@.len() as int;
    let na = s.na as int;
    let row = grp_row(s, kouts, pv, av, f, o);
    lemma_row_base(o, pv.len() as int, na);
    reveal(grp_cells);
    assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_value(av[j], f(o, j))
        == Ok::<Val, SqlError>(fin_val(av[j], s.tys@[j], vcount(s, cv, nv, o, j), avv[cix(o, j, na)] as int)) by {
        assert(cellv(av[j], s.tys@[j], cv[o] as int, vcount(s, cv, nv, o, j), avv[cix(o, j, na)] as int, f(o, j)));
        assert(agg_shape(av[j], s.tys@[j], s.ops@[j]));
        assert(fin_agg(av[j]));
        lemma_row_base(o, pv.len() as int, na);
        if s.vc {
            assert(0 <= cix(o, j, na) < nv.len());
        }
        lemma_fin_val(av[j], s.tys@[j], s.ops@[j], cv[o] as int, vcount(s, cv, nv, o, j), avv[cix(o, j, na)] as int, f(o, j));
    }
    assert(grp_ok(av, f, o));
    lemma_hkey(t, s, if t.all { Agg::CountStar } else { av[t.j as int] }, cval, kouts, pv[o] as int);
    assert(row[t.p as int] == kdec(s, kouts, pv[o] as int)[t.p as int]);
    match hv {
        None => {},
        Some(h) => {
            let j = t.j as int;
            let v = vcount(s, cv, nv, o, j);
            let sx = avv[cix(o, j, na)] as int;
            assert(row[nk + j] == grp_aggs(av, f, o)[j]);
            assert(row[nk + j] == fin_val(av[j], s.tys@[j], v, sx));
            lemma_hcmp(t, s, av[j], cval, kouts, v, sx);
            assert(hv_pass(hv, nk, row) == hv_truth(h, row[nk + h.j]));
            assert(hv_truth(h, row[nk + h.j]) == hcmp(t.op, t.flip, cval, row[nk + j]));
            assert(hx(t, s, cv, avv, nv, o) == if t.cnt { v } else { sx });
        },
    }
}

pub proof fn lemma_vals_pkeys<'c>(t: HvTest, s: Shape, kouts: Seq<KeyOut>, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>,
    pv: Seq<usize>, cv: Seq<i64>, avv: Seq<i128>, nv: Seq<i64>, hv: Option<HavingCmp<'c>>, m: int)
    requires
        0 <= m <= pv.len(),
        forall|o: int| 0 <= o < pv.len() ==> {
            let row = #[trigger] grp_row(s, kouts, pv, av, f, o);
            let nk = s.keys@.len() as int;
            &&& grp_ok(av, f, o)
            &&& hv_pass(hv, nk, row) is Ok
            &&& (hv_pass(hv, nk, row) == Ok::<Truth, SqlError>(Truth::True)) == hpass(t, s, cv, avv, nv, o)
            &&& row[t.p as int] == Val::Int(hkey(t, s, pv, o))
            &&& i64::MIN <= hkey(t, s, pv, o) <= i64::MAX
        },
    ensures
        vals_inv(grp_rows(s, kouts, pv, av, f), av, f, hv, s.keys@.len() as int, t.p as int, m, pkeys(t, s, pv, cv, avv, nv, m)),
    decreases m,
{
    let rows = grp_rows(s, kouts, pv, av, f);
    let nk = s.keys@.len() as int;
    if m == 0 {
        reveal(vals_inv);
        assert(pkeys(t, s, pv, cv, avv, nv, 0) =~= Seq::<i64>::empty());
    } else {
        lemma_vals_pkeys(t, s, kouts, av, f, pv, cv, avv, nv, hv, m - 1);
        let o = m - 1;
        let row = grp_row(s, kouts, pv, av, f, o);
        assert(rows[o] == row);
        let v0 = pkeys(t, s, pv, cv, avv, nv, m - 1);
        let v1 = pkeys(t, s, pv, cv, avv, nv, m);
        let res: Option<i64> = if hpass(t, s, cv, avv, nv, o) { Some(hkey(t, s, pv, o) as i64) } else { None };
        lemma_vals_step(rows, av, f, hv, nk, t.p as int, o, v0, v1, res);
    }
}

proof fn lemma_pkeys_prefix(t: HvTest, s: Shape, pa: Seq<usize>, ca: Seq<i64>, aa: Seq<i128>, na_: Seq<i64>,
    pb: Seq<usize>, cb: Seq<i64>, ab: Seq<i128>, nb: Seq<i64>, o: int)
    requires
        shape_wf(s),
        ca.len() == pa.len(),
        aa.len() == pa.len() * s.na,
        na_.len() == nnlen(s, pa.len() as int),
        0 <= o <= pa.len(),
        !t.all ==> t.j < s.na,
    ensures
        pkeys(t, s, pa + pb, ca + cb, aa + ab, na_ + nb, o) == pkeys(t, s, pa, ca, aa, na_, o),
    decreases o,
{
    if o > 0 {
        lemma_pkeys_prefix(t, s, pa, ca, aa, na_, pb, cb, ab, nb, o - 1);
        let e = o - 1;
        let nai = s.na as int;
        lemma_row_base(e, pa.len() as int, nai);
        if !t.all {
            assert(cix(e, t.j as int, nai) < pa.len() * nai);
            assert((aa + ab)[cix(e, t.j as int, nai)] == aa[cix(e, t.j as int, nai)]);
            if s.vc {
                assert((na_ + nb)[cix(e, t.j as int, nai)] == na_[cix(e, t.j as int, nai)]);
            }
        }
        assert((ca + cb)[e] == ca[e]);
        assert((pa + pb)[e] == pa[e]);
        assert(hpass(t, s, ca + cb, aa + ab, na_ + nb, e) == hpass(t, s, ca, aa, na_, e));
        assert(hkey(t, s, pa + pb, e) == hkey(t, s, pa, e));
    }
}

pub proof fn lemma_pkeys_cat(t: HvTest, s: Shape, pa: Seq<usize>, ca: Seq<i64>, aa: Seq<i128>, na_: Seq<i64>,
    pb: Seq<usize>, cb: Seq<i64>, ab: Seq<i128>, nb: Seq<i64>, k: int)
    requires
        shape_wf(s),
        ca.len() == pa.len(),
        aa.len() == pa.len() * s.na,
        na_.len() == nnlen(s, pa.len() as int),
        cb.len() == pb.len(),
        ab.len() == pb.len() * s.na,
        nb.len() == nnlen(s, pb.len() as int),
        0 <= k <= pb.len(),
        !t.all ==> t.j < s.na,
    ensures
        pkeys(t, s, pa + pb, ca + cb, aa + ab, na_ + nb, pa.len() + k)
            == pkeys(t, s, pa, ca, aa, na_, pa.len() as int) + pkeys(t, s, pb, cb, ab, nb, k),
    decreases k,
{
    let ma = pa.len() as int;
    if k == 0 {
        lemma_pkeys_prefix(t, s, pa, ca, aa, na_, pb, cb, ab, nb, ma);
        assert(pkeys(t, s, pb, cb, ab, nb, 0) =~= Seq::<i64>::empty());
        assert(pkeys(t, s, pa, ca, aa, na_, ma) + Seq::<i64>::empty() =~= pkeys(t, s, pa, ca, aa, na_, ma));
    } else {
        lemma_pkeys_cat(t, s, pa, ca, aa, na_, pb, cb, ab, nb, k - 1);
        let e = k - 1;
        let g = ma + e;
        let nai = s.na as int;
        lemma_row_base(e, pb.len() as int, nai);
        if !t.all {
            assert(cix(g, t.j as int, nai) == ma * nai + cix(e, t.j as int, nai)) by (nonlinear_arith)
                requires g == ma + e;
            assert((aa + ab)[cix(g, t.j as int, nai)] == ab[cix(e, t.j as int, nai)]);
            if s.vc {
                assert((na_ + nb)[cix(g, t.j as int, nai)] == nb[cix(e, t.j as int, nai)]);
            }
        }
        assert((ca + cb)[g] == cb[e]);
        assert((pa + pb)[g] == pb[e]);
        assert(hpass(t, s, ca + cb, aa + ab, na_ + nb, g) == hpass(t, s, cb, ab, nb, e));
        assert(hkey(t, s, pa + pb, g) == hkey(t, s, pb, e));
        let left = pkeys(t, s, pa, ca, aa, na_, ma);
        let r0 = pkeys(t, s, pb, cb, ab, nb, e);
        if hpass(t, s, cb, ab, nb, e) {
            assert((left + r0).push(hkey(t, s, pb, e) as i64) =~= left + r0.push(hkey(t, s, pb, e) as i64));
        }
    }
}

// =========================================================================================== chunk tasks

/// The chunk task of a HAVING scan: the run list of rows `lo .. hi` and the keys of its passing entries.
pub struct HvTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub t: HvTest,
    pub tup: Vec<u32>,
    pub gix: Vec<usize>,
    pub st: Vec<usize>,
    pub stk: Vec<i64>,
    pub vals: Vec<i128>,
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
    pub keys: Vec<i64>,
    /// Entries of an earlier run list in the arrays (their cells may be nonzero; the cells after them are zero).
    pub mz: usize,
}

/// Arrays of `cap` entries for a chunk task, reused from round to round (no fresh pages, no unmapping per round):
/// the cells after the first `mz` entries are zero.
pub struct HvBufs {
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
    pub keys: Vec<i64>,
    pub mz: usize,
}

pub open spec fn bufs_ok(sh: Shape, cap: int, b: HvBufs) -> bool {
    &&& b.pos@.len() == cap
    &&& b.cnt@.len() == cap
    &&& b.acc@.len() == cap * sh.na
    &&& b.nn@.len() == nnlen(sh, cap)
    &&& b.keys@.len() == cap
    &&& b.mz <= cap
    &&& tail_zero(sh, b.cnt@, b.acc@, b.nn@, b.mz as int)
}

/// A task output: the exact list of its rows (first `m` entries) and the keys of the passing ones (first `nk`).
pub type HvOut = (Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, Vec<i64>, usize, bool);

#[verifier::opaque]
pub open spec fn hv_out_ok(sh: Shape, iv: Seq<Seq<u32>>, t: HvTest, lo: int, hi: int, o: HvOut) -> bool {
    o.7 ==> {
        &&& cmp_ok(sh, iv, lo, hi, o.0@, o.1@, o.2@, o.3@, o.4 as int)
        &&& o.6 <= o.5@.len()
        &&& o.5@.subrange(0, o.6 as int) == pkeys(t, sh, o.0@, o.1@, o.2@, o.3@, o.4 as int)
    }
}

/// The arrays of a successful task output can serve the next round (`cap` entries, zero after its `o.4` entries).
pub open spec fn hv_reuse(sh: Shape, cap: int, o: HvOut) -> bool {
    &&& o.0@.len() == cap
    &&& o.1@.len() == cap
    &&& o.2@.len() == cap * sh.na
    &&& o.3@.len() == nnlen(sh, cap)
    &&& o.5@.len() == cap
    &&& o.4 <= cap
    &&& tail_zero(sh, o.1@, o.2@, o.3@, o.4 as int)
}

impl WorkerTask for HvTask {
    type Output = HvOut;

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& self.lo <= self.hi <= self.sh.n
        &&& (!self.t.all ==> self.t.j < self.sh.na)
        &&& self.t.p < self.sh.keys@.len()
        &&& self.t.klo + rads(*self.sh)[self.t.p as int] - 1 <= i64::MAX
        &&& self.tup@.len() == (*self.ids)@.len()
        &&& self.gix@.len() == 1024
        &&& self.st@.len() == 1024
        &&& self.vals@.len() == 1024
        &&& self.cnt@.len() == self.pos@.len()
        &&& self.acc@.len() == self.pos@.len() * self.sh.na
        &&& self.nn@.len() == nnlen(*self.sh, self.pos@.len() as int)
        &&& self.mz <= self.pos@.len()
        &&& tail_zero(*self.sh, self.cnt@, self.acc@, self.nn@, self.mz as int)
        &&& self.keys@.len() == self.pos@.len()
    }

    open spec fn post(&self, out: HvOut) -> bool {
        &&& hv_out_ok(*self.sh, idv((*self.ids)@), self.t, self.lo as int, self.hi as int, out)
        &&& (out.7 ==> hv_reuse(*self.sh, self.pos@.len() as int, out))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: HvOut) {
        let HvTask { sh, ids, lo, hi, t, tup, gix, st, stk, vals, pos, cnt, acc, nn, keys, mz } = self;
        let mut tup = tup;
        let mut gix = gix;
        let mut st = st;
        let mut stk = stk;
        let mut vals = vals;
        let mut pos = pos;
        let mut cnt = cnt;
        let mut acc = acc;
        let mut nn = nn;
        let mut keys = keys;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        zero_head(shr, &mut cnt, &mut acc, &mut nn, mz);
        let (m, ok) = acc_rows_run(shr, idr, lo, hi, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut pos, &mut cnt,
            &mut acc, &mut nn);
        if !ok {
            proof {
                reveal(hv_out_ok);
            }
            return (pos, cnt, acc, nn, 0, keys, 0, false);
        }
        let k = scan_keys(shr, &t, &pos, &cnt, &acc, &nn, m, &mut keys);
        proof {
            reveal(hv_out_ok);
        }
        (pos, cnt, acc, nn, m, keys, k, true)
    }
}

/// The keys of the passing entries among the first `m` into `keys` (returns their number).
fn scan_keys(sh: &Shape, t: &HvTest, pos: &Vec<usize>, cnt: &Vec<i64>, acc: &Vec<i128>, nn: &Vec<i64>, m: usize,
    keys: &mut Vec<i64>) -> (k: usize)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        t.p < sh.keys@.len(),
        t.klo + rads(*sh)[t.p as int] - 1 <= i64::MAX,
        m <= pos@.len(),
        cnt@.len() == pos@.len(),
        acc@.len() == pos@.len() * sh.na,
        nn@.len() == nnlen(*sh, pos@.len() as int),
        old(keys)@.len() == pos@.len(),
        forall|o: int| 0 <= o < m ==> (#[trigger] pos@[o] as int) < sh.ng,
    ensures
        final(keys)@.len() == old(keys)@.len(),
        k <= m,
        final(keys)@.subrange(0, k as int) == pkeys(*t, *sh, pos@, cnt@, acc@, nn@, m as int),
    no_unwind
{
    let ghost s = *sh;
    let nkx = sh.keys.len();
    let mut k: usize = 0;
    let mut o: usize = 0;
    while o < m
        invariant
            s == *sh,
            shape_wf(s),
            !t.all ==> t.j < s.na,
            t.p < s.keys@.len(),
            nkx == s.keys@.len(),
            t.klo + rads(s)[t.p as int] - 1 <= i64::MAX,
            m <= pos@.len(),
            cnt@.len() == pos@.len(),
            acc@.len() == pos@.len() * s.na,
            nn@.len() == nnlen(s, pos@.len() as int),
            keys@.len() == pos@.len(),
            forall|o2: int| 0 <= o2 < m ==> (#[trigger] pos@[o2] as int) < s.ng,
            o <= m,
            k <= o,
            keys@.subrange(0, k as int) == pkeys(*t, s, pos@, cnt@, acc@, nn@, o as int),
        decreases m - o,
    {
        let pass = hv_eval(t, sh, cnt, acc, nn, o);
        let ghost before = keys@.subrange(0, k as int);
        if pass {
            let i = pos[o];
            proof {
                assert(rads(s) == s.radix@.map_values(|x: usize| x as int));
                assert(i < prodr(rads(s), nkx as int));
            }
            let d = dec_digit(&sh.radix, i, t.p, Ghost(nkx as int));
            proof {
                assert(rads(s)[t.p as int] == s.radix@[t.p as int] as int);
                lemma_radix_bound(s, t.p as int);
                assert(d < MAX_SPACE);
            }
            let key = t.klo + d as i64;
            keys[k] = key;
            proof {
                assert(key as int == hkey(*t, s, pos@, o as int));
                assert(keys@.subrange(0, k + 1) =~= before.push(key));
            }
            k = k + 1;
        } else {
            proof {
                assert(keys@.subrange(0, k as int) =~= before);
            }
        }
        o = o + 1;
    }
    k
}

// =========================================================================================== chunk boundaries

/// Rows a boundary moves forward at most to reach a group change.
pub const ALIGN_ROWS: usize = 0x1_0000;

/// Largest rows of a chunk of a HAVING scan (more rounds of smaller chunks: arrays reused, fewer pages touched).
pub const HV_CHUNK_ROWS: usize = 0x10_0000;

/// Boundaries of chunks of about `rr` rows, each moved forward to a group change (where one is near).
pub fn aligned_bounds(sh: &Shape, ids: &Vec<Vec<u32>>, rr: usize) -> (bs: Vec<usize>)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        1 <= rr,
    ensures
        bounds_ok(bs@, sh.n as int),
{
    let n = sh.n;
    let mut gix = zero_usize(2);
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut b: usize = 0;
    while b < n
        invariant
            shape_wf(*sh),
            ids_ok(idv(ids@), sh.n as int),
            n == sh.n,
            1 <= rr,
            b <= n,
            gix@.len() == 2,
            bs@.len() >= 1,
            bs@[0] == 0,
            bs@[bs@.len() - 1] == b,
            forall|q: int| 0 <= q < bs@.len() - 1 ==> #[trigger] bs@[q] <= bs@[q + 1],
        decreases n - b,
    {
        let mut e = if n - b > rr { b + rr } else { n };
        let mut steps: usize = 0;
        while e < n && steps < ALIGN_ROWS
            invariant
                shape_wf(*sh),
                ids_ok(idv(ids@), sh.n as int),
                n == sh.n,
                b < e <= n,
                gix@.len() == 2,
                steps <= ALIGN_ROWS,
            decreases (n - e) + (ALIGN_ROWS - steps),
        {
            if !blk_groups(sh, ids, e - 1, 2, &mut gix, Ghost(n as int)) {
                steps = ALIGN_ROWS;
            } else if gix[0] != gix[1] {
                steps = ALIGN_ROWS;
            } else {
                e = e + 1;
                steps = steps + 1;
            }
        }
        let ghost b0 = bs@;
        bs.push(e);
        proof {
            assert forall|q: int| 0 <= q < bs@.len() - 1 implies #[trigger] bs@[q] <= bs@[q + 1] by {
                if q < b0.len() - 1 {
                    assert(bs@[q] == b0[q] && bs@[q + 1] == b0[q + 1]);
                } else {
                    assert(bs@[q] == b && bs@[q + 1] == e);
                }
            }
        }
        b = e;
    }
    if bs.len() < 2 {
        bs.push(n);
        proof {
            assert(n == 0);
        }
    }
    bs
}

// =========================================================================================== the scan

/// The merged state of the chunks so far: the exact list of rows `0 .. hi` (ghost sequences), its last group
/// (`have`), and the keys of its passing entries.
#[verifier::opaque]
pub open spec fn mstate(sh: Shape, iv: Seq<Seq<u32>>, t: HvTest, hi: int, g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>),
    out: Seq<i64>, have: bool, last: usize) -> bool {
    &&& cmp_exact(sh, iv, 0, hi, g.0, g.1, g.2, g.3)
    &&& have == (g.0.len() > 0)
    &&& have ==> last == g.0[g.0.len() - 1]
    &&& out == pkeys(t, sh, g.0, g.1, g.2, g.3, g.0.len() as int)
}

/// Append a chunk task's output (rows `mid .. hi`) to the merged state (`None`: the task failed, or its first
/// group does not follow the merged list's last one).
#[verifier::spinoff_prover]
fn absorb(sh: &Shape, t: &HvTest, o: &HvOut, out: &mut Vec<i64>, have: &mut bool, last: &mut usize,
    Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>,
    Ghost(g): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)
    -> (r: Option<Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>>)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        0 <= mid <= hi,
        hv_out_ok(*sh, iv, *t, mid, hi, *o),
        mstate(*sh, iv, *t, mid, g, old(out)@, *old(have), *old(last)),
    ensures
        r matches Some(g2) ==> o.7 && mstate(*sh, iv, *t, hi, g2@, final(out)@, *final(have), *final(last)),
{
    let ghost s = *sh;
    let ghost (pv, cv, avv, nv) = g;
    proof {
        reveal(mstate);
        reveal(hv_out_ok);
    }
    let p2: &Vec<usize> = &o.0;
    let kb: &Vec<i64> = &o.5;
    let m2 = o.4;
    let nkb = o.6;
    if !o.7 {
        return None;
    }
    // the exact list of the chunk: the first `m2` entries (ghost views, the arrays stay with the task's buffers)
    let ghost (q0, d0, b0, w0) = (o.0@.subrange(0, m2 as int), o.1@.subrange(0, m2 as int),
        o.2@.subrange(0, m2 * s.na), o.3@.subrange(0, nnlen(s, m2 as int)));
    proof {
        crate::agent::aggregation::dense::dense_group_by::lemma_trunc_view(s, iv, mid, hi, o.0@, o.1@, o.2@, o.3@, m2 as int);
        lemma_pkeys_trunc(*t, s, o.0@, o.1@, o.2@, o.3@, q0, d0, b0, w0, m2 as int);
    }
    let ml = m2;
    if ml > 0 && *have && *last >= p2[0] {
        return None;
    }
    let ghost out0 = out@;
    let mut i: usize = 0;
    while i < nkb
        invariant
            i <= nkb,
            nkb <= kb@.len(),
            out@ == out0 + kb@.subrange(0, i as int),
        decreases nkb - i,
    {
        out.push(kb[i]);
        i = i + 1;
        proof {
            assert(kb@.subrange(0, i as int) =~= kb@.subrange(0, i - 1).push(kb@[i - 1]));
        }
    }
    let ghost kv2 = kb@.subrange(0, nkb as int);
    proof {
        assert(kv2 == pkeys(*t, s, q0, d0, b0, w0, q0.len() as int));
        let k0 = pv.len() as int;
        let nai = s.na as int;
        lemma_exact_ent(s, iv, 0, mid, pv, cv, avv, nv);
        lemma_exact_ent(s, iv, mid, hi, q0, d0, b0, w0);
        assert(avv.subrange(0, k0 * nai) =~= avv);
        assert(cv.subrange(0, k0) =~= cv);
        assert(pv.subrange(0, k0) =~= pv);
        assert(nv.subrange(0, nnlen(s, k0)) =~= nv);
        if q0.len() > 0 {
            assert forall|o2: int| 0 <= o2 < k0 implies #[trigger] pv[o2] < q0[0] by {
                if o2 < k0 - 1 {
                    assert(pv[o2] < pv[k0 - 1]);
                }
            }
        }
        lemma_chain_keep(s, iv, mid, hi, pv, cv, avv, nv, q0, d0, b0, w0, k0, pv, cv, avv, nv);
        lemma_chain_new(s, iv, mid, hi, pv, cv, avv, nv, q0, d0, b0, w0, d0, b0, w0, false);
        lemma_chain_join(s, iv, mid, hi, pv, cv, avv, nv, q0, d0, b0, w0, k0, pv, cv, avv, nv, d0, b0, w0);
        lemma_pkeys_cat(*t, s, pv, cv, avv, nv, q0, d0, b0, w0, q0.len() as int);
    }
    let ghost g2 = (pv + q0, cv + d0, avv + b0, nv + w0);
    if ml > 0 {
        *last = p2[ml - 1];
        *have = true;
        proof {
            assert(g2.0[g2.0.len() - 1] == q0[q0.len() - 1]);
        }
    } else {
        proof {
            assert(g2.0 =~= pv);
        }
    }
    proof {
        reveal(mstate);
    }
    Some(Ghost(g2))
}

/// Append the outputs of the chunk tasks of chunks `q .. q1` to the merged state, in chunk order.
#[verifier::spinoff_prover]
fn absorb_round(sh: &Shape, t: &HvTest, outs: Vec<HvOut>, out: &mut Vec<i64>, have: &mut bool, last: &mut usize,
    bs: &Vec<usize>, q: usize, q1: usize, pool: &mut Vec<HvBufs>, Ghost(cap): Ghost<int>, Ghost(nb): Ghost<int>, Ghost(iv): Ghost<Seq<Seq<u32>>>,
    Ghost(g): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)
    -> (r: Option<Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>>)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        bounds_ok(bs@, nb),
        q < q1 < bs@.len(),
        outs@.len() == q1 - q,
        forall|y: int| 0 <= y < q1 - q ==> #[trigger] hv_out_ok(*sh, iv, *t, bs@[q + y] as int, bs@[q + y + 1] as int, outs@[y]),
        forall|y: int| 0 <= y < q1 - q ==> (#[trigger] outs@[y]).7 ==> hv_reuse(*sh, cap, outs@[y]),
        mstate(*sh, iv, *t, bs@[q as int] as int, g, old(out)@, *old(have), *old(last)),
        forall|i: int| 0 <= i < old(pool)@.len() ==> #[trigger] bufs_ok(*sh, cap, old(pool)@[i]),
    ensures
        forall|i: int| 0 <= i < final(pool)@.len() ==> #[trigger] bufs_ok(*sh, cap, final(pool)@[i]),
        r matches Some(g2) ==> mstate(*sh, iv, *t, bs@[q1 as int] as int, g2@, final(out)@, *final(have), *final(last))
            && final(pool)@.len() == old(pool)@.len() + (q1 - q),
{
    let ghost p0 = pool@.len();
    let ghost o0 = outs@;
    let ghost mut gg = g;
    let k = q1 - q;
    let mut outs = outs;
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q,
            q1 < bs@.len(),
            bounds_ok(bs@, nb),
            shape_wf(*sh),
            !t.all ==> t.j < sh.na,
            o0.len() == k,
            forall|y: int| 0 <= y < k ==> #[trigger] hv_out_ok(*sh, iv, *t, bs@[q + y] as int, bs@[q + y + 1] as int, o0[y]),
            forall|y: int| 0 <= y < k ==> (#[trigger] o0[y]).7 ==> hv_reuse(*sh, cap, o0[y]),
            outs@ == o0.subrange(x as int, k as int),
            mstate(*sh, iv, *t, bs@[q + x] as int, gg, out@, *have, *last),
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(*sh, cap, pool@[i]),
            pool@.len() == p0 + x,
        decreases k - x,
    {
        let o = outs.remove(0);
        proof {
            assert(o == o0[x as int]);
            assert(hv_out_ok(*sh, iv, *t, bs@[q + x] as int, bs@[q + x + 1] as int, o0[x as int]));
            assert(bs@[q + x] <= bs@[q + x + 1]);
        }
        let g2 = match absorb(sh, t, &o, out, have, last, Ghost(iv), Ghost(bs@[q + x] as int), Ghost(bs@[q + x + 1] as int),
            Ghost(gg)) {
            Some(g2) => g2,
            None => {
                return None;
            },
        };
        proof {
            gg = g2@;
            assert(hv_reuse(*sh, cap, o));
        }
        // the task's arrays go back to the pool for the next round
        let (pos, cnt, acc, nn, mz, keys, _nk, _ok) = o;
        let b = HvBufs { pos, cnt, acc, nn, keys, mz };
        let ghost pl0 = pool@;
        pool.push(b);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies #[trigger] bufs_ok(*sh, cap, pool@[i]) by {
                if i < pl0.len() {
                    assert(pool@[i] == pl0[i]);
                }
            }
        }
        x = x + 1;
    }
    Some(Ghost(gg))
}

/// The chunk tasks of chunks `q .. q1` run on threads: their outputs, each the exact list of its chunk's rows and
/// its passing keys (`None`: a chunk too long for its run list, or a failed join).
fn hv_round(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, t: HvTest, bs: &Vec<usize>, q: usize, q1: usize,
    pool: &mut Vec<HvBufs>, Ghost(cap): Ghost<int>, dispatch: &mut Dispatch) -> (r: Option<Vec<HvOut>>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok(bs@, sha.n as int),
        q < q1 < bs@.len(),
        q1 - q <= MAX_WORKERS,
        !t.all ==> t.j < sha.na,
        t.p < sha.keys@.len(),
        t.klo + rads(**sha)[t.p as int] - 1 <= i64::MAX,
        forall|i: int| 0 <= i < old(pool)@.len() ==> #[trigger] bufs_ok(**sha, cap, old(pool)@[i]),
    ensures
        forall|i: int| 0 <= i < final(pool)@.len() ==> #[trigger] bufs_ok(**sha, cap, final(pool)@[i]),
        r matches Some(outs) ==> outs@.len() == q1 - q
            && final(pool)@.len() == old(pool)@.len() - (q1 - q)
            && (forall|y: int| 0 <= y < q1 - q ==>
                #[trigger] hv_out_ok(**sha, idv((**shared)@), t, bs@[q + y] as int, bs@[q + y + 1] as int, outs@[y]))
            && (forall|y: int| 0 <= y < q1 - q ==> (#[trigger] outs@[y]).7 ==> hv_reuse(**sha, cap, outs@[y])),
{
    let ghost pl0 = pool@.len();
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let ghost ni = n as int;
    let nin = shared.len();
    let sl = stack_len(sh);
    let k = q1 - q;
    let mut tasks: Vec<HvTask> = Vec::new();
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q,
            q1 < bs@.len(),
            k <= MAX_WORKERS,
            bounds_ok(bs@, ni),
            n == s.n,
            ni == n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            nin == (**shared)@.len(),
            !t.all ==> t.j < s.na,
            t.p < s.keys@.len(),
            t.klo + rads(s)[t.p as int] - 1 <= i64::MAX,
            tasks@.len() == x,
            forall|y: int| 0 <= y < x ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& idv((*tasks@[y].ids)@) == iv
                &&& tasks@[y].t == t
                &&& tasks@[y].lo == bs@[q + y]
                &&& tasks@[y].hi == bs@[q + y + 1]
                &&& tasks@[y].pos@.len() == cap
            },
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap, pool@[i]),
            pool@.len() == pl0 - x,
        decreases k - x,
    {
        let lo = bs[q + x];
        let hi = bs[q + x + 1];
        proof {
            assert(bs@[q + x] <= bs@[q + x + 1]);
            lemma_bounds_le(bs@, ni, q + x + 1);
        }
        // arrays from the pool (reused from an earlier round, or fresh)
        let ghost pz = pool@;
        let b = match pool.pop() {
            Some(b) => b,
            None => {
                return None;
            },
        };
        proof {
            assert(b == pz[pz.len() - 1]);
            assert(bufs_ok(s, cap, b));
            assert forall|i: int| 0 <= i < pool@.len() implies #[trigger] bufs_ok(s, cap, pool@[i]) by {
                assert(pool@[i] == pz[i]);
            }
        }
        let HvBufs { pos, cnt, acc, nn, keys, mz } = b;
        let task = HvTask { sh: sha.clone(), ids: shared.clone(), lo, hi, t, tup: zero_u32(nin), gix: zero_usize(BLK),
            st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), pos, cnt, acc, nn, keys, mz };
        proof {
            assert(task.pre());
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& idv((*tasks@[y].ids)@) == iv
                &&& tasks@[y].t == t
                &&& tasks@[y].lo == bs@[q + y]
                &&& tasks@[y].hi == bs@[q + y + 1]
                &&& tasks@[y].pos@.len() == cap
            } by {
                if y < x {
                    assert(tasks@[y] == t0[y]);
                }
            }
        }
        x = x + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    proof {
        assert forall|y: int| 0 <= y < q1 - q implies
            #[trigger] hv_out_ok(s, iv, t, bs@[q + y] as int, bs@[q + y + 1] as int, outs@[y]) by {
            assert(ts[y].post(outs@[y]));
        }
        assert forall|y: int| 0 <= y < q1 - q implies (#[trigger] outs@[y]).7 ==> hv_reuse(s, cap, outs@[y]) by {
            assert(ts[y].post(outs@[y]));
        }
    }
    Some(outs)
}

/// The exact list (as ghost sequences) of the whole list and the keys of its passing entries, by rounds of chunk
/// tasks (`None`: a chunk whose groups decrease, chunks whose groups do not strictly increase, a row that cannot
/// be accumulated, or an overflow).
#[verifier::spinoff_prover]
pub fn hv_scan(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, t: HvTest, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i64>, Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        1 <= workers <= MAX_WORKERS,
        !t.all ==> t.j < sha.na,
        t.p < sha.keys@.len(),
        t.klo + rads(**sha)[t.p as int] - 1 <= i64::MAX,
    ensures
        r matches Some((v, g)) ==> {
            let (pv, cv, avv, nv) = g@;
            &&& cmp_exact(**sha, idv((**shared)@), 0, sha.n as int, pv, cv, avv, nv)
            &&& v@ == pkeys(t, **sha, pv, cv, avv, nv, pv.len() as int)
        },
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let ghost ni = n as int;
    let per = 4 * workers;
    let mut rr = n / per;
    if rr < CHUNK_ROWS {
        rr = CHUNK_ROWS;
    }
    if rr > HV_CHUNK_ROWS {
        rr = HV_CHUNK_ROWS;
    }
    let idr: &Vec<Vec<u32>> = &**shared;
    let bs = aligned_bounds(sh, idr, rr);
    let nc = bs.len() - 1;
    // the longest chunk: the entries of every task's arrays
    let mut cap: usize = 0;
    let mut y: usize = 0;
    while y < nc
        invariant
            y <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            ni == n as int,
            cap <= n,
        decreases nc - y,
    {
        proof {
            lemma_bounds_le(bs@, ni, y + 1);
            assert(bs@[y as int] <= bs@[y + 1]);
        }
        let w = bs[y + 1] - bs[y];
        if w > cap {
            cap = w;
        }
        y = y + 1;
    }
    if cap > MAX_RUN_ROWS {
        return None;
    }
    // one set of arrays per concurrent task, reused by every round
    let kp = if nc < workers { nc } else { workers };
    let mut pool: Vec<HvBufs> = Vec::new();
    let mut y: usize = 0;
    while y < kp
        invariant
            y <= kp,
            cap <= MAX_RUN_ROWS,
            shape_wf(s),
            *sh == s,
            pool@.len() == y,
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap as int, pool@[i]),
        decreases kp - y,
    {
        // a pool buffer filled by the tasks: fresh pages, not cleared by the calling thread
        let (pos, cnt, acc, nn) = run_bufs_fresh(sh, cap);
        let b = HvBufs { pos, cnt, acc, nn, keys: zero_i64_fresh(cap), mz: 0 };
        proof {
            assert(0 * s.na == 0);
            assert(nnlen(s, 0) == 0);
            assert(bufs_ok(s, cap as int, b));
        }
        let ghost pl0 = pool@;
        pool.push(b);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies #[trigger] bufs_ok(s, cap as int, pool@[i]) by {
                if i < pl0.len() {
                    assert(pool@[i] == pl0[i]);
                }
            }
        }
        y = y + 1;
    }
    let ghost mut g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>) = (Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty());
    let mut have = false;
    let mut last: usize = 0;
    let mut out: Vec<i64> = Vec::new();
    proof {
        lemma_cmp_empty(s, iv);
        assert(out@ =~= pkeys(t, s, g.0, g.1, g.2, g.3, 0));
        reveal(mstate);
    }
    let mut q: usize = 0;
    while q < nc
        invariant
            q <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            1 <= workers <= MAX_WORKERS,
            n == s.n,
            ni == n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            !t.all ==> t.j < s.na,
            t.p < s.keys@.len(),
            t.klo + rads(s)[t.p as int] - 1 <= i64::MAX,
            mstate(s, iv, t, bs@[q as int] as int, g, out@, have, last),
            kp <= workers,
            kp == nc || kp == workers,
            pool@.len() == kp,
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap as int, pool@[i]),
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let k = q1 - q;
        let outs = match hv_round(sha, shared, t, &bs, q, q1, &mut pool, Ghost(cap as int), dispatch) {
            Some(o) => o,
            None => {
                return None;
            },
        };
        let g2 = match absorb_round(sh, &t, outs, &mut out, &mut have, &mut last, &bs, q, q1, &mut pool, Ghost(cap as int),
            Ghost(ni), Ghost(iv), Ghost(g)) {
            Some(g2) => g2,
            None => {
                return None;
            },
        };
        proof {
            g = g2@;
        }
        q = q1;
    }
    proof {
        reveal(mstate);
    }
    Some((out, Ghost(g)))
}

pub proof fn lemma_cmp_empty(s: Shape, iv: Seq<Seq<u32>>)
    requires shape_wf(s),
    ensures cmp_exact(s, iv, 0, 0, Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty()),
{
    assert(nnlen(s, 0) == 0);
    assert(0 * s.na == 0);
    assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, iv, i, 0, 0) > 0 implies listed(Seq::<usize>::empty(), 0, i) by {}
}

pub proof fn lemma_pkeys_trunc(t: HvTest, s: Shape, p: Seq<usize>, c: Seq<i64>, a: Seq<i128>, v: Seq<i64>, q0: Seq<usize>,
    d0: Seq<i64>, b0: Seq<i128>, w0: Seq<i64>, m: int)
    requires
        shape_wf(s),
        !t.all ==> t.j < s.na,
        0 <= m <= p.len(),
        q0 == p.subrange(0, m),
        m <= c.len(),
        d0 == c.subrange(0, m),
        m * s.na <= a.len(),
        b0 == a.subrange(0, m * s.na),
        nnlen(s, m) <= v.len(),
        w0 == v.subrange(0, nnlen(s, m)),
    ensures
        forall|o: int| 0 <= o <= m ==> #[trigger] pkeys(t, s, q0, d0, b0, w0, o) == pkeys(t, s, p, c, a, v, o),
{
    assert forall|o: int| 0 <= o <= m implies #[trigger] pkeys(t, s, q0, d0, b0, w0, o) == pkeys(t, s, p, c, a, v, o) by {
        lemma_pkeys_trunc1(t, s, p, c, a, v, q0, d0, b0, w0, m, o);
    }
}

proof fn lemma_pkeys_trunc1(t: HvTest, s: Shape, p: Seq<usize>, c: Seq<i64>, a: Seq<i128>, v: Seq<i64>, q0: Seq<usize>,
    d0: Seq<i64>, b0: Seq<i128>, w0: Seq<i64>, m: int, o: int)
    requires
        shape_wf(s),
        !t.all ==> t.j < s.na,
        0 <= o <= m <= p.len(),
        q0 == p.subrange(0, m),
        m <= c.len(),
        d0 == c.subrange(0, m),
        m * s.na <= a.len(),
        b0 == a.subrange(0, m * s.na),
        nnlen(s, m) <= v.len(),
        w0 == v.subrange(0, nnlen(s, m)),
    ensures
        pkeys(t, s, q0, d0, b0, w0, o) == pkeys(t, s, p, c, a, v, o),
    decreases o,
{
    if o > 0 {
        lemma_pkeys_trunc1(t, s, p, c, a, v, q0, d0, b0, w0, m, o - 1);
        let e = o - 1;
        let nai = s.na as int;
        lemma_row_base(e, m, nai);
        if !t.all {
            assert(b0[cix(e, t.j as int, nai)] == a[cix(e, t.j as int, nai)]);
            if s.vc {
                assert(w0[cix(e, t.j as int, nai)] == v[cix(e, t.j as int, nai)]);
            }
        }
        assert(d0[e] == c[e]);
        assert(q0[e] == p[e]);
        assert(hpass(t, s, d0, b0, w0, e) == hpass(t, s, c, a, v, e));
        assert(hkey(t, s, q0, e) == hkey(t, s, p, e));
    }
}


// =========================================================================================== the entry

/// The aggregate's `fin_agg` and its value scale (`fin_scale`), from its executable form.
fn fin_info(a: &EAgg, ty: NTy) -> (r: Option<(bool, u32)>)
    ensures
        r matches Some((cnt, sc)) ==> fin_agg(view_agg(*a)) && sc as nat == fin_scale(view_agg(*a), ty)
            && cnt == (view_agg(*a) is CountStar || view_agg(*a) is Count),
        r is None ==> !fin_agg(view_agg(*a)),
{
    let ts: u32 = match ty {
        NTy::Int => 0,
        NTy::Num(x) => x,
    };
    match a {
        EAgg::CountStar => Some((true, 0)),
        EAgg::Count(_) => Some((true, 0)),
        EAgg::Sum { kind, arg } => match kind {
            NumKind::Int4 => None,
            NumKind::Int8 => Some((false, 0)),
            NumKind::Numeric => Some((false, ts)),
        },
        EAgg::Min(_) => Some((false, ts)),
        EAgg::Max(_) => Some((false, ts)),
        _ => None,
    }
}

/// `kk` with `rnd_ok(op, flip, k, d, kk)` (`None`: an overflow, or `=` / `<>` with a constant not at the value's
/// scale). The quotient is computed on non-negative operands, its bounds checked.
fn round_const(op: CmpOp, flip: bool, k: i128, d: i128) -> (r: Option<i128>)
    requires d >= 1,
    ensures r matches Some(kk) ==> rnd_ok(op, flip, k as int, d as int, kk as int),
{
    if k == i128::MIN {
        return None;
    }
    // a quotient within one of k / d (truncated, on the magnitude)
    let a: u128 = if k >= 0 { k as u128 } else { (-k) as u128 };
    let qa: u128 = a / (d as u128);
    if qa > i128::MAX as u128 {
        return None;
    }
    let q0: i128 = if k >= 0 { qa as i128 } else { -(qa as i128) };
    let lo = match q0.checked_sub(1) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    // the floor among q0 - 1, q0, q0 + 1: the largest c with c * d <= k
    let mut c = lo;
    let mut tries: usize = 0;
    while tries < 2
        invariant c as int >= lo as int,
        decreases 2 - tries,
    {
        let c1 = match c.checked_add(1) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        match c1.checked_mul(d) {
            Some(m) => {
                if m <= k {
                    c = c1;
                }
            },
            None => {},
        }
        tries = tries + 1;
    }
    let cd = c.checked_mul(d)?;
    let cd1 = cd.checked_add(d)?;
    if !(cd <= k && k < cd1) {
        return None;
    }
    proof {
        reveal(rnd_ok);
        assert((c as int) * (d as int) == cd as int);
        assert((c as int) * (d as int) + d as int == cd1 as int);
    }
    // the floor `c`: c * d <= k < c * d + d
    match op {
        CmpOp::Eq | CmpOp::Ne => {
            if cd == k { Some(c) } else { None }
        },
        _ => {
            let floor = match op { CmpOp::Gt | CmpOp::Le => true, _ => false };
            if floor != flip {
                Some(c)
            } else if cd == k {
                Some(c)
            } else {
                let c2 = c.checked_add(1)?;
                proof {
                    assert((c2 as int) * (d as int) == (c as int) * (d as int) + d as int) by (nonlinear_arith)
                        requires c2 as int == c as int + 1;
                }
                Some(c2)
            }
        },
    }
}

/// The comparison and key compiled for the chunk tasks (`None`: an aggregate other than COUNT(*), COUNT, SUM of
/// int8 or numeric, MIN, MAX; a key that is not an integer column without NULL digit; a constant of another type
/// or of a larger scale than the value, or out of range).
pub fn compile_hv<'a, 'c>(sh: &Shape, kouts: &Vec<KeyOut>, aggs: &'a Vec<EAgg>, p: usize, hv: &Option<HavingCmp<'c>>)
    -> (r: Option<HvTest>)
    requires
        shape_wf(*sh),
        aggs@.len() == sh.na,
        kouts@.len() == sh.keys@.len(),
        p < sh.keys@.len(),
        forall|q: int| 0 <= q < sh.keys@.len() ==> keyout_wf(#[trigger] kouts@[q], vrad(*sh, q)),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] agg_shape(view_aggs(aggs@)[j], sh.tys@[j], sh.ops@[j]),
        hv matches Some(h) ==> h.j < aggs@.len(),
    ensures
        r matches Some(t) ==> {
            let av = view_aggs(aggs@);
            &&& t.p == p
            &&& forall|j: int| 0 <= j < sh.na ==> #[trigger] fin_agg(av[j])
            &&& hvt_ok(t, *sh, if t.all { Agg::CountStar } else { av[t.j as int] }, match *hv { Some(h) => h.c@, None => Val::Null }, kouts@)
            &&& match *hv {
                Some(h) => !t.all && h.j == t.j && h.op == t.op && h.flip == t.flip,
                None => t.all,
            }
        },
{
    let ghost av = view_aggs(aggs@);
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let na = aggs.len();
    let mut j: usize = 0;
    while j < na
        invariant
            na == aggs@.len(),
            av == view_aggs(aggs@),
            av.len() == na,
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] fin_agg(av[j2]),
        decreases na - j,
    {
        let ty = NTy::Int;
        match fin_info(&aggs[j], ty) {
            Some(_) => {},
            None => {
                return None;
            },
        }
        proof {
            assert(av[j as int] == view_agg(aggs@[j as int]));
        }
        j = j + 1;
    }
    let klo = match kouts[p] {
        KeyOut::Int { lo } => lo,
        _ => {
            return None;
        },
    };
    if sh.knul[p] {
        return None;
    }
    proof {
        assert(keyout_wf(kouts@[p as int], vrad(*sh, p as int)));
        assert(rads(*sh)[p as int] == sh.radix@[p as int] as int);
    }
    match hv {
        None => {
            Some(HvTest { all: true, j: 0, cnt: false, cnull: false, kk: 0, op: CmpOp::Eq, flip: false, p, klo })
        },
        Some(h) => {
            let hj = h.j;
            let ty = sh.tys[hj];
            let (cnt, fs) = match fin_info(&aggs[hj], ty) {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            proof {
                assert(av[hj as int] == view_agg(aggs@[hj as int]));
                assert(agg_shape(av[hj as int], sh.tys@[hj as int], sh.ops@[hj as int]));
            }
            let (cnull, kk) = match h.c {
                SVal::Null => (true, 0i128),
                SVal::Int(k) => {
                    let pw = match crate::exec::numeric::pow10_exec(fs) {
                        Some(x) => x,
                        None => {
                            return None;
                        },
                    };
                    let kk = match (k as i128).checked_mul(pw) {
                        Some(x) => x,
                        None => {
                            return None;
                        },
                    };
                    (false, kk)
                },
                SVal::Num(k, ks) => {
                    if ks > fs {
                        // a finer constant, rounded to the value's scale
                        let d = match crate::exec::numeric::pow10_exec(ks - fs) {
                            Some(x) => x,
                            None => {
                                return None;
                            },
                        };
                        proof {
                            lemma_pow10_positive((ks - fs) as nat);
                        }
                        let kk = round_const(h.op, h.flip, k, d)?;
                        let t = HvTest { all: false, j: hj, cnt, cnull: false, kk, op: h.op, flip: h.flip, p, klo };
                        return Some(t);
                    }
                    let pw = match crate::exec::numeric::pow10_exec(fs - ks) {
                        Some(x) => x,
                        None => {
                            return None;
                        },
                    };
                    let kk = match k.checked_mul(pw) {
                        Some(x) => x,
                        None => {
                            return None;
                        },
                    };
                    (false, kk)
                },
                _ => {
                    return None;
                },
            };
            let t = HvTest { all: false, j: hj, cnt, cnull, kk, op: h.op, flip: h.flip, p, klo };
            Some(t)
        },
    }
}

/// `dense_group_by::par_having_keys_core` on chunk tasks (`None`: the comparison or key `compile_hv` does not handle, a list
/// without a shared copy, or a list whose groups do not increase, see `hv_scan`).
pub fn having_fast<'a, 'b, 'c>(env: &Env<'a, 'b>, Ghost(rs): Ghost<RowSet>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, p: usize,
    hv: &Option<HavingCmp<'c>>, sha: &Arc<Shape>, kouts: &Vec<KeyOut>, par: &Par, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, &rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, &rs)),
        shared_ok(par, rs.ids@),
        p < keys@.len(),
        *hv matches Some(h) ==> h.j < aggs@.len(),
        shape_wf(**sha),
        sha.n == rs.n,
        binds(db, env, **sha, kouts@, view_exprs(keys@), view_aggs(aggs@)),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& eval_query(db, svals_view(env.ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(env.ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, *hv, vals@)
        },
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, &rs);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    let ghost iv = idv(rs.ids@);
    proof {
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        lemma_ids_ok(db, env.inputs@, &rs);
        assert forall|q: int| 0 <= q < s.keys@.len() implies keyout_wf(#[trigger] kouts@[q], vrad(s, q)) by {
            assert(key_bound(db, env, kv[q], s.keys@[q], kouts@[q], vrad(s, q)));
        }
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
    }
    let shared: Arc<Vec<Vec<u32>>> = match &par.shared {
        Some(a) => a.clone(),
        None => {
            return None;
        },
    };
    let t = match compile_hv(sh, kouts, aggs, p, hv) {
        Some(t) => t,
        None => {
            return None;
        },
    };
    let ghost cval = match *hv { Some(h) => h.c@, None => Val::Null };
    proof {
        assert(idv((*shared)@) == iv);
        assert(rads(s)[t.p as int] == s.radix@[t.p as int] as int);
    }
    let (vals, g) = match hv_scan(sha, &shared, t, par.workers, dispatch) {
        Some(x) => x,
        None => {
            return None;
        },
    };
    let ghost (pv, cv, avv, nv) = g@;
    let ghost n = rs.n as int;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_having_prep(db, env, &rs, s, kouts@, kv, av, pv, cv, avv, nv);
        lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
        assert forall|o: int| 0 <= o < pv.len() implies {
            let row = #[trigger] grp_row(s, kouts@, pv, av, f, o);
            let nk = s.keys@.len() as int;
            &&& grp_ok(av, f, o)
            &&& hv_pass(*hv, nk, row) is Ok
            &&& (hv_pass(*hv, nk, row) == Ok::<Truth, SqlError>(Truth::True)) == hpass(t, s, cv, avv, nv, o)
            &&& row[t.p as int] == Val::Int(hkey(t, s, pv, o))
            &&& i64::MIN <= hkey(t, s, pv, o) <= i64::MAX
        } by {
            assert(grp_cells(s, av, cv, avv, nv, f, o));
            assert((pv[o] as int) < s.ng);
            lemma_entry(t, s, kouts@, av, f, pv, cv, avv, nv, o, *hv, cval);
        }
        lemma_vals_pkeys(t, s, kouts@, av, f, pv, cv, avv, nv, *hv, pv.len() as int);
        lemma_having_out(db, c, rows, input, kv, av, s, kouts@, pv, cv, avv, nv, n, *hv, p as int, vals@);
    }
    Some(vals)
}

// =========================================================================================== every row of one input

/// A window list of a chunk task over every row: one id list of `sh.n` entries.
pub open spec fn win_ok(sh: Shape, w: Vec<Vec<u32>>) -> bool {
    &&& w@.len() == 1
    &&& w@[0]@.len() == sh.n
}

pub open spec fn chunks_fit(bs: Seq<usize>, cap: int) -> bool {
    forall|y: int| 0 <= y < bs.len() - 1 ==> #[trigger] bs[y + 1] <= bs[y] + cap
}

fn fill_win(win: &mut Vec<Vec<u32>>, base: usize, len: usize)
    requires old(win)@.len() == 1, len <= old(win)@[0]@.len(), base + len <= 0xFFFF_FFFF,
    ensures
        final(win)@.len() == 1,
        final(win)@[0]@.len() == old(win)@[0]@.len(),
        forall|u: int| 0 <= u < len ==> #[trigger] final(win)@[0]@[u] as int == base + u,
    no_unwind
{
    let mut t: usize = 0;
    while t < len
        invariant
            t <= len,
            win@.len() == 1,
            win@[0]@.len() == old(win)@[0]@.len(),
            len <= win@[0]@.len(),
            base + len <= 0xFFFF_FFFF,
            forall|u: int| 0 <= u < t ==> #[trigger] win@[0]@[u] as int == base + u,
        decreases len - t,
    {
        win[0][t] = (base + t) as u32;
        t = t + 1;
    }
}

proof fn lemma_win_shift(w: Seq<Seq<u32>>, total: int, base: int, len: int)
    requires
        w.len() == 1,
        len <= w[0].len(),
        0 <= base,
        base + len <= total <= 0xFFFF_FFFF,
        forall|u: int| 0 <= u < len ==> #[trigger] w[0][u] as int == base + u,
    ensures
        rows_shift(w, ident_iv(total), base, 0, len),
{
    let iv = ident_iv(total);
    assert forall|r: int| 0 <= r < len implies #[trigger] rtup(w, r) == rtup(iv, r + base) by {
        assert(w[0][r] as int == base + r);
        assert(iv[0][r + base] == (r + base) as u32);
        assert(rtup(w, r) =~= rtup(iv, r + base));
    }
}

/// The chunk task of a HAVING scan over every row of one input: rows `lo .. hi` of the identity list, their ids
/// written into the task's window list (reused from round to round), then as `HvTask`.
pub struct HvWTask {
    pub sh: Arc<Shape>,
    pub total: usize,
    pub lo: usize,
    pub hi: usize,
    pub t: HvTest,
    pub win: Vec<Vec<u32>>,
    pub tup: Vec<u32>,
    pub gix: Vec<usize>,
    pub st: Vec<usize>,
    pub stk: Vec<i64>,
    pub vals: Vec<i128>,
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
    pub keys: Vec<i64>,
    pub mz: usize,
}

impl WorkerTask for HvWTask {
    type Output = (HvOut, Vec<Vec<u32>>);

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& win_ok(*self.sh, self.win)
        &&& self.lo <= self.hi <= self.total
        &&& self.hi - self.lo <= self.sh.n
        &&& self.total <= 0xFFFF_FFFF
        &&& (!self.t.all ==> self.t.j < self.sh.na)
        &&& self.t.p < self.sh.keys@.len()
        &&& self.t.klo + rads(*self.sh)[self.t.p as int] - 1 <= i64::MAX
        &&& self.tup@.len() == 1
        &&& self.gix@.len() == 1024
        &&& self.st@.len() == 1024
        &&& self.vals@.len() == 1024
        &&& self.cnt@.len() == self.pos@.len()
        &&& self.acc@.len() == self.pos@.len() * self.sh.na
        &&& self.nn@.len() == nnlen(*self.sh, self.pos@.len() as int)
        &&& self.mz <= self.pos@.len()
        &&& tail_zero(*self.sh, self.cnt@, self.acc@, self.nn@, self.mz as int)
        &&& self.keys@.len() == self.pos@.len()
    }

    open spec fn post(&self, out: (HvOut, Vec<Vec<u32>>)) -> bool {
        &&& hv_out_ok(*self.sh, ident_iv(self.total as int), self.t, self.lo as int, self.hi as int, out.0)
        &&& (out.0.7 ==> hv_reuse(*self.sh, self.pos@.len() as int, out.0))
        &&& win_ok(*self.sh, out.1)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (HvOut, Vec<Vec<u32>>)) {
        let HvWTask { sh, total, lo, hi, t, win, tup, gix, st, stk, vals, pos, cnt, acc, nn, keys, mz } = self;
        let mut win = win;
        let mut tup = tup;
        let mut gix = gix;
        let mut st = st;
        let mut stk = stk;
        let mut vals = vals;
        let mut pos = pos;
        let mut cnt = cnt;
        let mut acc = acc;
        let mut nn = nn;
        let mut keys = keys;
        let shr: &Shape = &*sh;
        let len = hi - lo;
        // a key column with equal values contiguous and bare column arguments: the run kernel over the columns
        if total < 0xFFFF_FFFF && len <= pos.len() && crate::agent::aggregation::dense::clustered_key_runs::dshape_ok(shr, hi) {
            let (m, ok) = crate::agent::aggregation::dense::clustered_key_runs::run_ident(shr, total, lo, hi, &mut pos, &mut cnt, &mut acc, &mut nn, mz);
            if !ok {
                proof {
                    reveal(hv_out_ok);
                }
                return ((pos, cnt, acc, nn, 0, keys, 0, false), win);
            }
            let k = scan_keys(shr, &t, &pos, &cnt, &acc, &nn, m, &mut keys);
            proof {
                reveal(hv_out_ok);
            }
            return ((pos, cnt, acc, nn, m, keys, k, true), win);
        }
        fill_win(&mut win, lo, len);
        zero_head(shr, &mut cnt, &mut acc, &mut nn, mz);
        proof {
            assert(idv(win@).len() == 1);
            assert(idv(win@)[0] == win@[0]@);
            assert(ids_ok(idv(win@), shr.n as int));
        }
        let (m, ok) = acc_rows_run(shr, &win, 0, len, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut pos, &mut cnt,
            &mut acc, &mut nn);
        if !ok {
            proof {
                reveal(hv_out_ok);
            }
            return ((pos, cnt, acc, nn, 0, keys, 0, false), win);
        }
        let k = scan_keys(shr, &t, &pos, &cnt, &acc, &nn, m, &mut keys);
        proof {
            let wv = idv(win@);
            assert forall|u: int| 0 <= u < len implies #[trigger] wv[0][u] as int == lo + u by {
                assert(wv[0] == win@[0]@);
            }
            lemma_win_shift(wv, total as int, lo as int, len as int);
            lemma_cmp_shift(*shr, wv, ident_iv(total as int), lo as int, 0, len as int, pos@, cnt@, acc@, nn@, m as int);
            assert(0 + lo == lo && len + lo == hi);
            reveal(hv_out_ok);
        }
        ((pos, cnt, acc, nn, m, keys, k, true), win)
    }
}

/// Boundaries of chunks of about `rr` rows of the identity list of `total` rows, each moved forward to a group change
/// (where one is near).
pub fn aligned_bounds_all(sh: &Shape, total: usize, rr: usize) -> (bs: Vec<usize>)
    requires
        shape_wf(*sh),
        1 <= rr,
        total <= 0xFFFF_FFFF,
    ensures
        bounds_ok(bs@, total as int),
{
    let n = total;
    let mut gix = zero_usize(2);
    let mut w2: Vec<Vec<u32>> = Vec::new();
    w2.push(zero_u32(2));
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut b: usize = 0;
    while b < n
        invariant
            shape_wf(*sh),
            1 <= rr,
            b <= n,
            n <= 0xFFFF_FFFF,
            gix@.len() == 2,
            w2@.len() == 1,
            w2@[0]@.len() == 2,
            bs@.len() >= 1,
            bs@[0] == 0,
            bs@[bs@.len() - 1] == b,
            forall|q: int| 0 <= q < bs@.len() - 1 ==> #[trigger] bs@[q] <= bs@[q + 1],
        decreases n - b,
    {
        let mut e = if n - b > rr { b + rr } else { n };
        let mut steps: usize = 0;
        while e < n && steps < ALIGN_ROWS
            invariant
                shape_wf(*sh),
                b < e <= n,
                n <= 0xFFFF_FFFF,
                gix@.len() == 2,
                w2@.len() == 1,
                w2@[0]@.len() == 2,
                steps <= ALIGN_ROWS,
            decreases (n - e) + (ALIGN_ROWS - steps),
        {
            // the ids of rows e - 1 and e, as a two-row window
            w2[0][0] = (e - 1) as u32;
            w2[0][1] = e as u32;
            proof {
                assert(idv(w2@).len() == 1);
                assert(idv(w2@)[0] == w2@[0]@);
                assert(ids_ok(idv(w2@), 2));
            }
            if !blk_groups(sh, &w2, 0, 2, &mut gix, Ghost(2)) {
                steps = ALIGN_ROWS;
            } else if gix[0] != gix[1] {
                steps = ALIGN_ROWS;
            } else {
                e = e + 1;
                steps = steps + 1;
            }
        }
        let ghost b0 = bs@;
        bs.push(e);
        proof {
            assert forall|q: int| 0 <= q < bs@.len() - 1 implies #[trigger] bs@[q] <= bs@[q + 1] by {
                if q < b0.len() - 1 {
                    assert(bs@[q] == b0[q] && bs@[q + 1] == b0[q + 1]);
                } else {
                    assert(bs@[q] == b && bs@[q + 1] == e);
                }
            }
        }
        b = e;
    }
    if bs.len() < 2 {
        bs.push(n);
        proof {
            assert(n == 0);
        }
    }
    bs
}

/// The chunk tasks over every row for chunks `q .. q1` run on threads: their outputs (as `hv_round`), the window lists
/// back in `wins`.
fn hv_round_all(sha: &Arc<Shape>, total: usize, t: HvTest, bs: &Vec<usize>, q: usize, q1: usize,
    pool: &mut Vec<HvBufs>, wins: &mut Vec<Vec<Vec<u32>>>, Ghost(cap): Ghost<int>, dispatch: &mut Dispatch)
    -> (r: Option<Vec<HvOut>>)
    requires
        shape_wf(**sha),
        total <= 0xFFFF_FFFF,
        bounds_ok(bs@, total as int),
        chunks_fit(bs@, sha.n as int),
        q < q1 < bs@.len(),
        q1 - q <= MAX_WORKERS,
        !t.all ==> t.j < sha.na,
        t.p < sha.keys@.len(),
        t.klo + rads(**sha)[t.p as int] - 1 <= i64::MAX,
        forall|i: int| 0 <= i < old(pool)@.len() ==> #[trigger] bufs_ok(**sha, cap, old(pool)@[i]),
        forall|i: int| 0 <= i < old(wins)@.len() ==> #[trigger] win_ok(**sha, old(wins)@[i]),
    ensures
        forall|i: int| 0 <= i < final(pool)@.len() ==> #[trigger] bufs_ok(**sha, cap, final(pool)@[i]),
        forall|i: int| 0 <= i < final(wins)@.len() ==> #[trigger] win_ok(**sha, final(wins)@[i]),
        r matches Some(outs) ==> outs@.len() == q1 - q
            && final(pool)@.len() == old(pool)@.len() - (q1 - q)
            && final(wins)@.len() == old(wins)@.len()
            && (forall|y: int| 0 <= y < q1 - q ==>
                #[trigger] hv_out_ok(**sha, ident_iv(total as int), t, bs@[q + y] as int, bs@[q + y + 1] as int, outs@[y]))
            && (forall|y: int| 0 <= y < q1 - q ==> (#[trigger] outs@[y]).7 ==> hv_reuse(**sha, cap, outs@[y])),
{
    let ghost pl0 = pool@.len();
    let ghost wl0 = wins@.len();
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = ident_iv(total as int);
    let ghost ni = total as int;
    let sl = stack_len(sh);
    let k = q1 - q;
    let mut tasks: Vec<HvWTask> = Vec::new();
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q,
            q1 < bs@.len(),
            k <= MAX_WORKERS,
            bounds_ok(bs@, ni),
            chunks_fit(bs@, s.n as int),
            ni == total as int,
            total <= 0xFFFF_FFFF,
            **sha == s,
            *sh == s,
            shape_wf(s),
            !t.all ==> t.j < s.na,
            t.p < s.keys@.len(),
            t.klo + rads(s)[t.p as int] - 1 <= i64::MAX,
            tasks@.len() == x,
            forall|y: int| 0 <= y < x ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& tasks@[y].total == total
                &&& tasks@[y].t == t
                &&& tasks@[y].lo == bs@[q + y]
                &&& tasks@[y].hi == bs@[q + y + 1]
                &&& tasks@[y].pos@.len() == cap
            },
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap, pool@[i]),
            forall|i: int| 0 <= i < wins@.len() ==> #[trigger] win_ok(s, wins@[i]),
            pool@.len() == pl0 - x,
            wins@.len() == wl0 - x,
        decreases k - x,
    {
        let lo = bs[q + x];
        let hi = bs[q + x + 1];
        proof {
            assert(bs@[q + x] <= bs@[q + x + 1]);
            assert(bs@[q + x + 1] <= bs@[q + x] + s.n);
            lemma_bounds_le(bs@, ni, q + x + 1);
        }
        // arrays and a window from the pools (reused from an earlier round)
        let ghost pz = pool@;
        let b = match pool.pop() {
            Some(b) => b,
            None => {
                return None;
            },
        };
        let ghost wz = wins@;
        let win = match wins.pop() {
            Some(w) => w,
            None => {
                return None;
            },
        };
        proof {
            assert(b == pz[pz.len() - 1]);
            assert(bufs_ok(s, cap, b));
            assert forall|i: int| 0 <= i < pool@.len() implies #[trigger] bufs_ok(s, cap, pool@[i]) by {
                assert(pool@[i] == pz[i]);
            }
            assert(win == wz[wz.len() - 1]);
            assert(win_ok(s, win));
            assert forall|i: int| 0 <= i < wins@.len() implies #[trigger] win_ok(s, wins@[i]) by {
                assert(wins@[i] == wz[i]);
            }
        }
        let HvBufs { pos, cnt, acc, nn, keys, mz } = b;
        let task = HvWTask { sh: sha.clone(), total, lo, hi, t, win, tup: zero_u32(1), gix: zero_usize(BLK),
            st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), pos, cnt, acc, nn, keys, mz };
        proof {
            assert(task.pre());
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& tasks@[y].total == total
                &&& tasks@[y].t == t
                &&& tasks@[y].lo == bs@[q + y]
                &&& tasks@[y].hi == bs@[q + y + 1]
                &&& tasks@[y].pos@.len() == cap
            } by {
                if y < x {
                    assert(tasks@[y] == t0[y]);
                }
            }
        }
        x = x + 1;
    }
    let ghost ts = tasks@;
    let wouts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    // split the outputs: the scan results, and the windows back to their pool
    let ghost w0 = wouts@;
    let mut wouts = wouts;
    let mut outs: Vec<HvOut> = Vec::new();
    let mut y: usize = 0;
    while y < k
        invariant
            y <= k,
            k == q1 - q,
            w0.len() == k,
            ts.len() == k,
            wouts@ == w0.subrange(y as int, k as int),
            outs@.len() == y,
            forall|z: int| 0 <= z < y ==> #[trigger] outs@[z] == w0[z].0,
            forall|z: int| 0 <= z < k ==> (#[trigger] ts[z]).post(w0[z]) && *ts[z].sh == s,
            forall|i: int| 0 <= i < wins@.len() ==> #[trigger] win_ok(s, wins@[i]),
            wins@.len() == wl0 - k + y,
        decreases k - y,
    {
        let (o, w) = wouts.remove(0);
        proof {
            assert((o, w) == w0[y as int]);
            assert(ts[y as int].post(w0[y as int]));
        }
        let ghost oz = outs@;
        outs.push(o);
        let ghost wz = wins@;
        wins.push(w);
        proof {
            assert forall|z: int| 0 <= z < y + 1 implies #[trigger] outs@[z] == w0[z].0 by {
                if z < y {
                    assert(outs@[z] == oz[z]);
                }
            }
            assert forall|i: int| 0 <= i < wins@.len() implies #[trigger] win_ok(s, wins@[i]) by {
                if i < wz.len() {
                    assert(wins@[i] == wz[i]);
                }
            }
        }
        y = y + 1;
    }
    proof {
        assert forall|y2: int| 0 <= y2 < q1 - q implies
            #[trigger] hv_out_ok(s, iv, t, bs@[q + y2] as int, bs@[q + y2 + 1] as int, outs@[y2]) by {
            assert(ts[y2].post(w0[y2]));
            assert(outs@[y2] == w0[y2].0);
        }
        assert forall|y2: int| 0 <= y2 < q1 - q implies (#[trigger] outs@[y2]).7 ==> hv_reuse(s, cap, outs@[y2]) by {
            assert(ts[y2].post(w0[y2]));
            assert(outs@[y2] == w0[y2].0);
        }
    }
    Some(outs)
}

/// `hv_scan` over the identity list of `total` rows, the shape's `n` the longest chunk (`cap`).
#[verifier::spinoff_prover]
fn hv_scan_all(sha: &Arc<Shape>, total: usize, t: HvTest, bs: &Vec<usize>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i64>, Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)>)
    requires
        shape_wf(**sha),
        total <= 0xFFFF_FFFF,
        bounds_ok(bs@, total as int),
        chunks_fit(bs@, sha.n as int),
        sha.n <= MAX_RUN_ROWS,
        1 <= workers <= MAX_WORKERS,
        !t.all ==> t.j < sha.na,
        t.p < sha.keys@.len(),
        t.klo + rads(**sha)[t.p as int] - 1 <= i64::MAX,
    ensures
        r matches Some((v, g)) ==> {
            let (pv, cv, avv, nv) = g@;
            &&& cmp_exact(**sha, ident_iv(total as int), 0, total as int, pv, cv, avv, nv)
            &&& v@ == pkeys(t, **sha, pv, cv, avv, nv, pv.len() as int)
        },
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = ident_iv(total as int);
    let ghost ni = total as int;
    let cap = sh.n;
    let nc = bs.len() - 1;
    // one set of arrays and one window per concurrent task, reused by every round
    let kp = if nc < workers { nc } else { workers };
    let mut pool: Vec<HvBufs> = Vec::new();
    let mut wins: Vec<Vec<Vec<u32>>> = Vec::new();
    let mut y: usize = 0;
    while y < kp
        invariant
            y <= kp,
            cap == s.n,
            cap <= MAX_RUN_ROWS,
            shape_wf(s),
            *sh == s,
            pool@.len() == y,
            wins@.len() == y,
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap as int, pool@[i]),
            forall|i: int| 0 <= i < wins@.len() ==> #[trigger] win_ok(s, wins@[i]),
        decreases kp - y,
    {
        // a pool buffer filled by the tasks: fresh pages, not cleared by the calling thread
        let (pos, cnt, acc, nn) = run_bufs_fresh(sh, cap);
        let b = HvBufs { pos, cnt, acc, nn, keys: zero_i64_fresh(cap), mz: 0 };
        proof {
            assert(0 * s.na == 0);
            assert(nnlen(s, 0) == 0);
            assert(bufs_ok(s, cap as int, b));
        }
        let ghost pl0 = pool@;
        pool.push(b);
        let mut w: Vec<Vec<u32>> = Vec::new();
        w.push(zero_u32_fresh(cap));
        let ghost wl0 = wins@;
        wins.push(w);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies #[trigger] bufs_ok(s, cap as int, pool@[i]) by {
                if i < pl0.len() {
                    assert(pool@[i] == pl0[i]);
                }
            }
            assert forall|i: int| 0 <= i < wins@.len() implies #[trigger] win_ok(s, wins@[i]) by {
                if i < wl0.len() {
                    assert(wins@[i] == wl0[i]);
                }
            }
        }
        y = y + 1;
    }
    let ghost mut g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>) = (Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty());
    let mut have = false;
    let mut last: usize = 0;
    let mut out: Vec<i64> = Vec::new();
    proof {
        lemma_cmp_empty(s, iv);
        assert(out@ =~= pkeys(t, s, g.0, g.1, g.2, g.3, 0));
        reveal(mstate);
    }
    let mut q: usize = 0;
    while q < nc
        invariant
            q <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            chunks_fit(bs@, s.n as int),
            1 <= workers <= MAX_WORKERS,
            ni == total as int,
            total <= 0xFFFF_FFFF,
            cap == s.n,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == ident_iv(total as int),
            !t.all ==> t.j < s.na,
            t.p < s.keys@.len(),
            t.klo + rads(s)[t.p as int] - 1 <= i64::MAX,
            mstate(s, iv, t, bs@[q as int] as int, g, out@, have, last),
            kp <= workers,
            kp == nc || kp == workers,
            pool@.len() == kp,
            wins@.len() == kp,
            forall|i: int| 0 <= i < pool@.len() ==> #[trigger] bufs_ok(s, cap as int, pool@[i]),
            forall|i: int| 0 <= i < wins@.len() ==> #[trigger] win_ok(s, wins@[i]),
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let outs = match hv_round_all(sha, total, t, bs, q, q1, &mut pool, &mut wins, Ghost(cap as int), dispatch) {
            Some(o) => o,
            None => {
                return None;
            },
        };
        let g2 = match absorb_round(sh, &t, outs, &mut out, &mut have, &mut last, bs, q, q1, &mut pool, Ghost(cap as int),
            Ghost(ni), Ghost(iv), Ghost(g)) {
            Some(g2) => g2,
            None => {
                return None;
            },
        };
        proof {
            g = g2@;
        }
        q = q1;
    }
    proof {
        reveal(mstate);
    }
    Some((out, Ghost(g)))
}

/// `having_fast` over every row of a one-input environment of `total` rows, as the identity tuple list: chunk bounds
/// over the rows, the shape `sh0` with `n` the longest chunk (each task's window), the scan `hv_scan_all`.
pub fn having_all<'a, 'b, 'c>(env: &Env<'a, 'b>, total: usize, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, p: usize,
    hv: &Option<HavingCmp<'c>>, sh0: Shape, kouts: &Vec<KeyOut>, workers: usize, dispatch: &mut Dispatch,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<Vec<i64>>)
    requires
        env_ok(env, db),
        1 <= workers <= MAX_WORKERS,
        total < NULL_ID,
        iv_wf(db, env.inputs@, ident_iv(total as int), total as int),
        bag_ok(db, svals_view(env.ctx@), input, iv_rows(db, env.inputs@, ident_iv(total as int), total as int)),
        p < keys@.len(),
        *hv matches Some(h) ==> h.j < aggs@.len(),
        shape_wf(sh0),
        binds(db, env, sh0, kouts@, view_exprs(keys@), view_aggs(aggs@)),
    ensures
        r matches Some(vals) ==> {
            let gq = Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) };
            &&& eval_query(db, svals_view(env.ctx@), gq) is Ok
            &&& key_set_ok(eval_query(db, svals_view(env.ctx@), gq)->Ok_0, (keys@.len() + aggs@.len()) as int, keys@.len() as int,
                    p as int, *hv, vals@)
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost n = total as int;
    let ghost iv = ident_iv(n);
    let ghost rows = iv_rows(db, env.inputs@, iv, n);
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    // chunk bounds over the rows, and the longest chunk
    let per = 4 * workers;
    let mut rr = total / per;
    if rr < CHUNK_ROWS {
        rr = CHUNK_ROWS;
    }
    if rr > HV_CHUNK_ROWS {
        rr = HV_CHUNK_ROWS;
    }
    let bs = aligned_bounds_all(&sh0, total, rr);
    let nc = bs.len() - 1;
    let mut cap: usize = 0;
    let mut y: usize = 0;
    while y < nc
        invariant
            y <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, n),
            n == total as int,
            cap <= total,
            forall|y2: int| 0 <= y2 < y ==> #[trigger] bs@[y2 + 1] <= bs@[y2] + cap,
        decreases nc - y,
    {
        proof {
            lemma_bounds_le(bs@, n, y + 1);
            assert(bs@[y as int] <= bs@[y + 1]);
        }
        let w = bs[y + 1] - bs[y];
        if w > cap {
            cap = w;
        }
        y = y + 1;
    }
    if cap > MAX_RUN_ROWS {
        return None;
    }
    // the shape whose `n` is a window's rows
    let mut sh = sh0;
    sh.n = cap;
    let ghost s = sh;
    proof {
        assert(rads(s) == rads(sh0));
        assert(shape_wf(s));
        assert forall|q: int| 0 <= q < kv.len() implies #[trigger] key_bound(db, env, kv[q], s.keys@[q], kouts@[q], vrad(s, q)) by {
            assert(key_bound(db, env, kv[q], sh0.keys@[q], kouts@[q], vrad(sh0, q)));
        }
        assert forall|q: int| 0 <= q < kv.len() implies #[trigger] kn_ok(s.knul@[q], kouts@[q]) by {
            assert(kn_ok(sh0.knul@[q], kouts@[q]));
        }
        assert forall|j: int| 0 <= j < av.len() implies
            #[trigger] agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]) by {
            assert(agg_bound(db, env, av[j], sh0.exprs@[j], sh0.tys@[j], sh0.ops@[j], sh0.anul@[j]));
        }
        assert(binds(db, env, s, kouts@, kv, av));
        assert(chunks_fit(bs@, s.n as int));
        lemma_view_exprs_index(keys@);
        lemma_view_aggs_index(aggs@);
        assert forall|q: int| 0 <= q < s.keys@.len() implies keyout_wf(#[trigger] kouts@[q], vrad(s, q)) by {
            assert(key_bound(db, env, kv[q], s.keys@[q], kouts@[q], vrad(s, q)));
        }
        assert forall|j: int| 0 <= j < s.na implies #[trigger] agg_shape(av[j], s.tys@[j], s.ops@[j]) by {
            assert(agg_bound(db, env, av[j], s.exprs@[j], s.tys@[j], s.ops@[j], s.anul@[j]));
        }
    }
    let t = match compile_hv(&sh, kouts, aggs, p, hv) {
        Some(t) => t,
        None => {
            return None;
        },
    };
    let ghost cval = match *hv { Some(h) => h.c@, None => Val::Null };
    proof {
        assert(rads(s)[t.p as int] == s.radix@[t.p as int] as int);
    }
    let sha = Arc::new(sh);
    // a direct one-aggregate shape: the fused scan over the columns, else the run lists of the chunk tasks
    let direct = crate::agent::aggregation::dense::clustered_key_having::hv_scan_direct(&sha, total, t, workers, dispatch);
    let (vals, g) = match direct {
        Some(x) => x,
        None => match hv_scan_all(&sha, total, t, &bs, workers, dispatch) {
            Some(x) => x,
            None => {
                return None;
            },
        },
    };
    let ghost (pv, cv, avv, nv) = g@;
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost outkeys = Seq::new(pv.len(), |o: int| kdec(s, kouts@, pv[o] as int));
    let ghost f = gcol_of(ks, args, outkeys, n);
    proof {
        lemma_having_prep_iv(db, env, iv, n, s, kouts@, kv, av, pv, cv, avv, nv);
        lemma_exact_ent(s, iv, 0, n, pv, cv, avv, nv);
        assert forall|o: int| 0 <= o < pv.len() implies {
            let row = #[trigger] grp_row(s, kouts@, pv, av, f, o);
            let nk = s.keys@.len() as int;
            &&& grp_ok(av, f, o)
            &&& hv_pass(*hv, nk, row) is Ok
            &&& (hv_pass(*hv, nk, row) == Ok::<Truth, SqlError>(Truth::True)) == hpass(t, s, cv, avv, nv, o)
            &&& row[t.p as int] == Val::Int(hkey(t, s, pv, o))
            &&& i64::MIN <= hkey(t, s, pv, o) <= i64::MAX
        } by {
            assert(grp_cells(s, av, cv, avv, nv, f, o));
            assert((pv[o] as int) < s.ng);
            lemma_entry(t, s, kouts@, av, f, pv, cv, avv, nv, o, *hv, cval);
        }
        lemma_vals_pkeys(t, s, kouts@, av, f, pv, cv, avv, nv, *hv, pv.len() as int);
        lemma_having_out(db, c, rows, input, kv, av, s, kouts@, pv, cv, avv, nv, n, *hv, p as int, vals@);
    }
    Some(vals)
}

} // verus!
