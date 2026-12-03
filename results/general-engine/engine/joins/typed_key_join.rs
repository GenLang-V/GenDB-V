//! Typed hash join steps between generic key values and typed key columns (`from_block.rs` join steps whose keys are
//! not integer columns on both sides, e.g. a materialized derived table's text or numeric columns against a base
//! table's dictionary-code, integer or numeric columns). Every key value of one side (read once per row as an SVal)
//! is translated into the integer key space of the other side's typed column: a text into the code of the equal
//! entry of the sorted dictionary (binary search, `dictionary_search`), an integer or date into the stored integer, a
//! numeric at the column's scale into its coefficient, a value that equals no key (NULL, a text missing from the
//! dictionary) into a key outside the column's range (`xrel`). Then the step is the integer hash join of
//! `from_block.rs` (`IProbe`, parallel `int_probe_pieces`): built over the translated side, probed by the typed side.
//! Orientation 1: the typed columns belong to joined inputs (probe = the listed tuples, build = the candidates of
//! the new input); orientation 2: they belong to the new input (build = the listed tuples, probe = the candidates of
//! the new input as a one-input list). Keys without a typed column stay residuals.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::numeric::*;
use crate::spec::text::lex_cmp;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    KCol, kc_val, kc_range, tpos_ok, kcol_len, kcol_at, kc_dict, lemma_tpos_val, lemma_tpos_dict, key_pos, kc_dk,
    kc_offs, kc_bytes, kc_count, JKey, hash_conj, CHAIN_END, mask_for, ltup, setup_ok, list_exact, cands_ok, good,
    lemma_good_shaped, lemma_cand_lt, shaped, unit_set, lemma_shaped_ok, kc_is_dk, step_ok, keys_true, cand_ok,
    kpairs_exact, lemma_map_pairs, ynid, pairs_list, finish_pairs, mview, keys_conj, lemma_cands_lt, ids_lt, resid_list,
    merge_pieces
};
use crate::agent::joins::wide_key_probe::*;
use crate::agent::storage_access::base_tables::{TCol, tcol_value, tcol_wf, table_width};
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::filters::scan_kernels::null_ids;
use crate::agent::relations::tuple_lists::{lemma_input_len_bound, single_tuple};
use crate::agent::relations::conjunct_reads::{lemma_env_col, lemma_env_same_col};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};

verus! {

/// How the integer keys of a typed column stand for SQL values: `K(date)`: as `from_block::kc_val`; `N(scale)`: numeric
/// coefficients at that scale.
#[derive(Clone, Copy)]
pub enum XM {
    K(bool),
    N(u32),
}

pub open spec fn xval(pc: KCol, m: XM, x: i64) -> Val {
    match m {
        XM::K(d) => kc_val(pc, d, x),
        XM::N(s) => Val::Num { coeff: x as int, scale: s as nat },
    }
}

pub open spec fn eq_true(a: Val, b: Val) -> bool {
    cmp_truth(CmpOp::Eq, a, b) == Ok::<Truth, SqlError>(Truth::True)
}

/// Key `b` stands for the value `v` in the key space of `pc` read as `m`: a key of the column's range equals `v`
/// (either operand order) exactly when it is `b`.
pub open spec fn xrel(pc: KCol, m: XM, v: Val, b: i64) -> bool {
    forall|x: i64| kc_range(pc, x) ==>
        (eq_true(#[trigger] xval(pc, m, x), v) == (x == b)) && (eq_true(v, xval(pc, m, x)) == (x == b))
}

pub open spec fn ncol_of(tc: TCol, pc: KCol, s: u32) -> bool {
    match tc {
        TCol::N64(v, s2) => s2 == s && pc == KCol::I64(v),
        TCol::N32(v, s2) => s2 == s && pc == KCol::I32(v),
        _ => false,
    }
}

/// Position `pos` of the environment row is a column of a non-empty base input that `pc` reads as integer keys
/// standing for its values by `m`.
pub open spec fn xpos_ok<'a, 'b>(env: &Env<'a, 'b>, pos: int, pc: KCol, m: XM) -> bool {
    match m {
        XM::K(d) => tpos_ok(env, pos, pc, d),
        XM::N(s) => {
            let c0 = env.ctx@.len();
            let xi = env.posmap@[pos - c0].0 as int;
            let c = env.posmap@[pos - c0].1 as int;
            &&& c0 <= pos < c0 + env.posmap@.len()
            &&& env.inputs@[xi] is Base
            &&& env.tabs.rows@[env.inputs@[xi]->Base_0 as int] > 0
            &&& ncol_of(env.tabs.cols@[env.inputs@[xi]->Base_0 as int][c], pc, s)
        },
    }
}

pub open spec fn pos_in<'a, 'b>(env: &Env<'a, 'b>, pos: int) -> int {
    env.posmap@[pos - env.ctx@.len()].0 as int
}

pub proof fn lemma_xpos_val<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, pos: int, pc: KCol, m: XM)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t),
        xpos_ok(env, pos, pc, m),
        t[pos_in(env, pos)] != NULL_ID,
    ensures
        0 <= pos_in(env, pos) < env.inputs@.len(),
        kcol_len(pc) == input_len(db, &env.inputs@[pos_in(env, pos)]),
        (t[pos_in(env, pos)] as int) < kcol_len(pc),
        env_row(db, env, t)[pos] == xval(pc, m, kcol_at(pc, t[pos_in(env, pos)] as int)),
        kc_range(pc, kcol_at(pc, t[pos_in(env, pos)] as int)),
        kc_dict(pc),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(xi < env.inputs@.len());
    assert(t[xi] < input_len(db, &env.inputs@[xi]));
    match m {
        XM::K(d) => {
            lemma_tpos_val(db, env, t, pos, pc, d);
        },
        XM::N(s) => {
            lemma_env_col(db, env, t, pos);
            let id = t[xi];
            assert(c < input_width(&env.inputs@[xi]));
            assert(input_wf(db, &env.inputs@[xi]));
            let tt = env.inputs@[xi]->Base_0 as int;
            assert(tt < TABLE_COUNT);
            assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
            assert(c < table_width(tt));
            let col = env.tabs.cols@[tt][c];
            assert(tcol_wf(col, env.tabs.rows@[tt] as int));
            assert(db.tables[tt][id as int][c] == tcol_value(col, id as int));
            assert(slot_row(db, &env.inputs@[xi], id) == db.tables[tt][id as int]);
        },
    }
}

pub proof fn lemma_xpos_len<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, pc: KCol, m: XM)
    requires
        env_ok(env, db),
        xpos_ok(env, pos, pc, m),
    ensures
        0 <= pos_in(env, pos) < env.inputs@.len(),
        kcol_len(pc) == input_len(db, &env.inputs@[pos_in(env, pos)]),
        kc_dict(pc),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(xi < env.inputs@.len());
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    match m {
        XM::K(d) => {
            lemma_tpos_dict(db, env, pos, pc, d);
        },
        XM::N(s) => {
            let tt = env.inputs@[xi]->Base_0 as int;
            assert(tt < TABLE_COUNT);
            assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
            assert(c < table_width(tt));
            let col = env.tabs.cols@[tt][c];
            assert(tcol_wf(col, env.tabs.rows@[tt] as int));
        },
    }
}

/// The typed reading of position `pos`, if it is an integer, date, dictionary-code or numeric (64- or 32-bit
/// coefficients) column of a non-empty base input.
pub fn xkey_pos<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<(KCol, XM)>)
    requires env_ok(env, db),
    ensures r matches Some(p) ==> xpos_ok(env, pos as int, p.0, p.1),
{
    match key_pos(env, pos, Ghost(db)) {
        Some((kc, d)) => { return Some((kc, XM::K(d))); },
        None => {},
    }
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
                TCol::N64(v, s) => Some((KCol::I64(*v), XM::N(*s))),
                TCol::N32(v, s) => Some((KCol::I32(*v), XM::N(*s))),
                _ => None,
            }
        },
        Input::Mat(_) => None,
    }
}

// ------------------------------------------------------------------------------------------- translation

pub proof fn lemma_xrel_text(pc: KCol, d: bool, s: Seq<u8>, lb: int, eh: int, b: i64)
    requires
        kc_dk(pc),
        kc_dict(pc),
        crate::agent::storage_access::dictionary_search::dk_split(kc_offs(pc), kc_bytes(pc), s, lb, eh),
        b == (if eh > lb { lb } else { -1 }),
    ensures
        xrel(pc, XM::K(d), Val::Text(s), b),
{
    assert forall|x: i64| kc_range(pc, x) implies
        (eq_true(#[trigger] xval(pc, XM::K(d), x), Val::Text(s)) == (x == b)) && (eq_true(Val::Text(s), xval(pc, XM::K(d), x)) == (x == b)) by {
        if 0 <= x < kc_count(pc) {
            let e = crate::agent::storage_access::base_tables::dk_entry(kc_offs(pc), kc_bytes(pc), x as int);
            assert(xval(pc, XM::K(d), x) == Val::Text(e));
            crate::bridge::equality::lemma_lex_cmp_zero(e, s);
            crate::bridge::equality::lemma_lex_cmp_zero(s, e);
            assert(lex_cmp(e, s) == crate::agent::storage_access::dictionary_search::dk_sign(lb, eh, x as int));
        } else {
            assert(xval(pc, XM::K(d), x) == Val::Null);
        }
    }
}

proof fn lemma_num_eq(x: int, c: int, s: nat)
    ensures
        eq_true(Val::Num { coeff: x, scale: s }, Val::Num { coeff: c, scale: s }) == (x == c),
{
    assert(max_nat(s, s) == s);
    assert(pow10((s - s) as nat) == 1);
    assert(align(x, s, s) == x);
    assert(align(c, s, s) == c);
}

/// The key standing for value `v` in the key space of `pc` read as `m` (`None`: a value kind this translation does
/// not handle).
pub fn xlate<'a>(pc: &KCol, m: XM, v: &SVal<'a>) -> (r: Option<i64>)
    requires kc_dict(*pc),
    ensures r matches Some(b) ==> xrel(*pc, m, v@, b),
{
    match m {
        XM::N(s) => {
            let narrow = match pc { KCol::I32(_) => true, KCol::I64(_) => false, _ => { return None; } };
            match v {
                SVal::Num(c, s2) => {
                    if *s2 != s {
                        return None;
                    }
                    let c = *c;
                    if c >= i64::MIN as i128 && c <= i64::MAX as i128 {
                        let b = c as i64;
                        proof {
                            assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, m, x), v@) == (x == b))
                                && (eq_true(v@, xval(*pc, m, x)) == (x == b)) by {
                                lemma_num_eq(x as int, c as int, s as nat);
                                lemma_num_eq(c as int, x as int, s as nat);
                            }
                        }
                        Some(b)
                    } else if narrow {
                        proof {
                            assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, m, x), v@) == (x == i64::MAX))
                                && (eq_true(v@, xval(*pc, m, x)) == (x == i64::MAX)) by {
                                lemma_num_eq(x as int, c as int, s as nat);
                                lemma_num_eq(c as int, x as int, s as nat);
                            }
                        }
                        Some(i64::MAX)
                    } else {
                        None
                    }
                },
                SVal::Null => if narrow { Some(i64::MAX) } else { None },
                _ => None,
            }
        },
        XM::K(d) => {
            match pc {
                KCol::D8(_, offs, bytes) => xlate_text(pc, d, *offs, *bytes, v),
                KCol::D16(_, offs, bytes) => xlate_text(pc, d, *offs, *bytes, v),
                KCol::D32(_, offs, bytes) => xlate_text(pc, d, *offs, *bytes, v),
                KCol::I32(_) => xlate_int(pc, d, v, true),
                KCol::I64(_) => xlate_int(pc, d, v, false),
                KCol::N32(..) => xlate_int(pc, d, v, true),
            }
        },
    }
}

fn xlate_text<'a>(pc: &KCol, d: bool, offs: &'static [u64], bytes: &'static [u8], v: &SVal<'a>) -> (r: Option<i64>)
    requires
        kc_dk(*pc),
        kc_dict(*pc),
        kc_offs(*pc) == offs@,
        kc_bytes(*pc) == bytes@,
    ensures r matches Some(b) ==> xrel(*pc, XM::K(d), v@, b),
{
    match v {
        SVal::Text(s) => {
            let (lb, eh) = crate::agent::storage_access::dictionary_search::dk_find(offs, bytes, s);
            proof {
                assert(kc_offs(*pc).len() <= 0xffff_ffff);
            }
            let b: i64 = if eh > lb { lb as i64 } else { -1 };
            proof { lemma_xrel_text(*pc, d, s@, lb as int, eh as int, b); }
            Some(b)
        },
        SVal::Null => {
            proof {
                assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, XM::K(d), x), v@) == (x == -1))
                    && (eq_true(v@, xval(*pc, XM::K(d), x)) == (x == -1)) by {}
            }
            Some(-1)
        },
        _ => None,
    }
}

/// `xlate` for integer, date and nullable 32-bit columns (`narrow`: the column's keys are 32-bit or `i64::MIN`).
fn xlate_int<'a>(pc: &KCol, d: bool, v: &SVal<'a>, narrow: bool) -> (r: Option<i64>)
    requires
        pc is I32 || pc is I64 || pc is N32,
        narrow == (pc is I32 || pc is N32),
    ensures r matches Some(b) ==> xrel(*pc, XM::K(d), v@, b),
{
    let nul = match pc { KCol::N32(..) => true, _ => false };
    match v {
        SVal::Null => {
            if !narrow {
                return None;
            }
            proof {
                assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, XM::K(d), x), v@) == (x == i64::MAX))
                    && (eq_true(v@, xval(*pc, XM::K(d), x)) == (x == i64::MAX)) by {}
            }
            Some(i64::MAX)
        },
        SVal::Int(i) => {
            if d {
                return None;
            }
            let i = *i;
            let b: i64 = if nul && i == i64::MIN { i64::MAX } else { i };
            proof {
                assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, XM::K(d), x), v@) == (x == b))
                    && (eq_true(v@, xval(*pc, XM::K(d), x)) == (x == b)) by {}
            }
            Some(b)
        },
        SVal::Date(dd) => {
            if !d {
                return None;
            }
            let b: i64 = *dd as i64 + 10957;
            proof {
                assert forall|x: i64| kc_range(*pc, x) implies (eq_true(#[trigger] xval(*pc, XM::K(d), x), v@) == (x == b))
                    && (eq_true(v@, xval(*pc, XM::K(d), x)) == (x == b)) by {}
            }
            Some(b)
        },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- the key conjuncts

pub proof fn lemma_xkey<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, kq: JKey, t2: Seq<u32>, tpp: bool, pc: KCol, m: XM, a: i64, b: i64)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t2),
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        kc_range(pc, a),
        env_row(db, env, t2)[if tpp { kq.pp as int } else { kq.bp as int }] == xval(pc, m, a),
        xrel(pc, m, env_row(db, env, t2)[if tpp { kq.bp as int } else { kq.pp as int }], b),
    ensures
        conj_true(db, env, t2, pv[kq.h as int]) == (a == b),
{
    let e = env_row(db, env, t2);
    let pp = kq.pp as int;
    let bp = kq.bp as int;
    lemma_env_col(db, env, t2, pp);
    lemma_env_col(db, env, t2, bp);
    assert(eval_expr(db, e, Expr::Col(pp as nat)) == Ok::<Val, SqlError>(e[pp]));
    assert(eval_expr(db, e, Expr::Col(bp as nat)) == Ok::<Val, SqlError>(e[bp]));
    let tv = xval(pc, m, a);
    if tpp {
        assert(e[pp] == tv);
        assert(eq_true(tv, e[bp]) == (a == b));
        assert(eq_true(e[bp], tv) == (a == b));
    } else {
        assert(e[bp] == tv);
        assert(eq_true(tv, e[pp]) == (a == b));
        assert(eq_true(e[pp], tv) == (a == b));
    }
    if pv[kq.h as int] == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(pp as nat), b: Expr::Col(bp as nat) }) {
        assert(eval_pred(db, e, pv[kq.h as int]) == cmp_truth(CmpOp::Eq, e[pp], e[bp]));
    } else {
        assert(eval_pred(db, e, pv[kq.h as int]) == cmp_truth(CmpOp::Eq, e[bp], e[pp]));
    }
}

// ------------------------------------------------------------------------------------------- wide numeric keys

/// A numeric column with 128-bit coefficients at scale `s` (its keys are compared after the hash join, pair by pair).
#[derive(Clone, Copy)]
pub struct WCol {
    pub v: &'static [i128],
    pub s: u32,
}

pub open spec fn wpos_ok<'a, 'b>(env: &Env<'a, 'b>, pos: int, w: WCol) -> bool {
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    &&& c0 <= pos < c0 + env.posmap@.len()
    &&& env.inputs@[xi] is Base
    &&& env.tabs.rows@[env.inputs@[xi]->Base_0 as int] > 0
    &&& env.tabs.cols@[env.inputs@[xi]->Base_0 as int][c] == TCol::N128(w.v, w.s)
}

pub proof fn lemma_wpos_val<'a, 'b>(db: Database, env: &Env<'a, 'b>, t: Seq<u32>, pos: int, w: WCol)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t),
        wpos_ok(env, pos, w),
        t[pos_in(env, pos)] != NULL_ID,
    ensures
        0 <= pos_in(env, pos) < env.inputs@.len(),
        w.v@.len() == input_len(db, &env.inputs@[pos_in(env, pos)]),
        (t[pos_in(env, pos)] as int) < w.v@.len(),
        env_row(db, env, t)[pos] == (Val::Num { coeff: w.v@[t[pos_in(env, pos)] as int] as int, scale: w.s as nat }),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(xi < env.inputs@.len());
    assert(t[xi] < input_len(db, &env.inputs@[xi]));
    lemma_env_col(db, env, t, pos);
    let id = t[xi];
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    let tt = env.inputs@[xi]->Base_0 as int;
    assert(tt < TABLE_COUNT);
    assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
    assert(c < table_width(tt));
    let col = env.tabs.cols@[tt][c];
    assert(tcol_wf(col, env.tabs.rows@[tt] as int));
    assert(db.tables[tt][id as int][c] == tcol_value(col, id as int));
    assert(slot_row(db, &env.inputs@[xi], id) == db.tables[tt][id as int]);
}

pub proof fn lemma_wpos_len<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, w: WCol)
    requires
        env_ok(env, db),
        wpos_ok(env, pos, w),
    ensures
        0 <= pos_in(env, pos) < env.inputs@.len(),
        w.v@.len() == input_len(db, &env.inputs@[pos_in(env, pos)]),
{
    let c0 = env.ctx@.len();
    let xi = env.posmap@[pos - c0].0 as int;
    let c = env.posmap@[pos - c0].1 as int;
    assert(posmap_ok(env.posmap@, env.inputs@));
    assert(env.posmap@[pos - c0] == (env.posmap@[pos - c0].0, env.posmap@[pos - c0].1));
    assert(xi < env.inputs@.len());
    assert(c < input_width(&env.inputs@[xi]));
    assert(input_wf(db, &env.inputs@[xi]));
    let tt = env.inputs@[xi]->Base_0 as int;
    assert(tt < TABLE_COUNT);
    assert(crate::agent::storage_access::base_tables::table_ok(env.tabs, db, tt));
    assert(c < table_width(tt));
    let col = env.tabs.cols@[tt][c];
    assert(tcol_wf(col, env.tabs.rows@[tt] as int));
}

pub fn wkey_pos<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<WCol>)
    requires env_ok(env, db),
    ensures r matches Some(w) ==> wpos_ok(env, pos as int, w),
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
                TCol::N128(v, s) => Some(WCol { v: *v, s: *s }),
                _ => None,
            }
        },
        Input::Mat(_) => None,
    }
}

pub open spec fn numv(x: i128, s: u32) -> Val {
    Val::Num { coeff: x as int, scale: s as nat }
}

/// `b` stands for value `v` against the coefficients of `w`: a coefficient's value equals `v` (either operand
/// order) exactly when `b` is that coefficient.
pub open spec fn wrel(w: WCol, v: Val, b: Option<i128>) -> bool {
    forall|x: i128| (eq_true(#[trigger] numv(x, w.s), v) == (b == Some(x)))
        && (eq_true(v, numv(x, w.s)) == (b == Some(x)))
}

/// The coefficient standing for value `v` against `w` (`Some(None)`: none; `None`: a value kind not handled).
pub fn wlate<'a>(w: &WCol, v: &SVal<'a>) -> (r: Option<Option<i128>>)
    ensures r matches Some(b) ==> wrel(*w, v@, b),
{
    match v {
        SVal::Num(c, s2) => {
            if *s2 != w.s {
                return None;
            }
            let c = *c;
            proof {
                assert forall|x: i128| (eq_true(#[trigger] numv(x, w.s), v@) == (Some(c) == Some(x)))
                    && (eq_true(v@, numv(x, w.s)) == (Some(c) == Some(x))) by {
                    lemma_num_eq(x as int, c as int, w.s as nat);
                    lemma_num_eq(c as int, x as int, w.s as nat);
                }
            }
            Some(Some(c))
        },
        SVal::Null => {
            proof {
                assert forall|x: i128| (eq_true(#[trigger] numv(x, w.s), v@) == (None::<i128> == Some(x)))
                    && (eq_true(v@, numv(x, w.s)) == (None::<i128> == Some(x))) by {}
            }
            Some(None)
        },
        _ => None,
    }
}

pub proof fn lemma_wkey<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, kq: JKey, t2: Seq<u32>, tpp: bool, w: WCol, a: i128, b: Option<i128>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t2),
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        env_row(db, env, t2)[if tpp { kq.pp as int } else { kq.bp as int }] == numv(a, w.s),
        wrel(w, env_row(db, env, t2)[if tpp { kq.bp as int } else { kq.pp as int }], b),
    ensures
        conj_true(db, env, t2, pv[kq.h as int]) == (b == Some(a)),
{
    let e = env_row(db, env, t2);
    let pp = kq.pp as int;
    let bp = kq.bp as int;
    lemma_env_col(db, env, t2, pp);
    lemma_env_col(db, env, t2, bp);
    assert(eval_expr(db, e, Expr::Col(pp as nat)) == Ok::<Val, SqlError>(e[pp]));
    assert(eval_expr(db, e, Expr::Col(bp as nat)) == Ok::<Val, SqlError>(e[bp]));
    let tv = numv(a, w.s);
    let ov = if tpp { e[bp] } else { e[pp] };
    assert(wrel(w, ov, b));
    assert(eq_true(tv, ov) == (b == Some(a)));
    assert(eq_true(ov, tv) == (b == Some(a)));
    if pv[kq.h as int] == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(pp as nat), b: Expr::Col(bp as nat) }) {
        assert(eval_pred(db, e, pv[kq.h as int]) == cmp_truth(CmpOp::Eq, e[pp], e[bp]));
    } else {
        assert(eval_pred(db, e, pv[kq.h as int]) == cmp_truth(CmpOp::Eq, e[bp], e[pp]));
    }
}

// ------------------------------------------------------------------------------------------- typed keys

/// The typed reading of one side of a key: an integer, code or 64-bit numeric column (`N`, its keys standing for
/// values by `XM`), or a 128-bit numeric column (`W`).
#[derive(Clone, Copy)]
pub enum XK {
    N(KCol, XM),
    W(WCol),
}

pub open spec fn xk_pos_ok<'a, 'b>(env: &Env<'a, 'b>, pos: int, k: XK) -> bool {
    match k {
        XK::N(pc, m) => xpos_ok(env, pos, pc, m),
        XK::W(w) => wpos_ok(env, pos, w),
    }
}

pub open spec fn xk_pcol(k: XK) -> PCol {
    match k {
        XK::N(pc, _) => PCol::K(pc),
        XK::W(w) => PCol::W(w.v),
    }
}

/// `b` stands for value `v` against the typed column of `k` (`ok == false`: no stored key equals `v`).
pub open spec fn xk_rel(k: XK, v: Val, b: i128, ok: bool) -> bool {
    match k {
        XK::N(pc, m) => ok && i64::MIN <= b <= i64::MAX && xrel(pc, m, v, b as i64),
        XK::W(w) => wrel(w, v, if ok { Some(b) } else { None }),
    }
}

pub fn xk_pos<'a, 'b>(env: &Env<'a, 'b>, pos: usize, Ghost(db): Ghost<Database>) -> (r: Option<XK>)
    requires env_ok(env, db),
    ensures r matches Some(k) ==> xk_pos_ok(env, pos as int, k),
{
    match xkey_pos(env, pos, Ghost(db)) {
        Some((pc, m)) => { return Some(XK::N(pc, m)); },
        None => {},
    }
    match wkey_pos(env, pos, Ghost(db)) {
        Some(w) => Some(XK::W(w)),
        None => None,
    }
}

/// The key standing for `v` against `k` (`None`: a value kind this translation does not handle).
pub fn xk_late<'a>(k: &XK, v: &SVal<'a>) -> (r: Option<(i128, bool)>)
    requires match *k { XK::N(pc, _) => kc_dict(pc), XK::W(_) => true },
    ensures r matches Some(o) ==> xk_rel(*k, v@, o.0, o.1),
{
    match k {
        XK::N(pc, m) => match xlate(pc, *m, v) {
            Some(b) => Some((b as i128, true)),
            None => None,
        },
        XK::W(w) => match wlate(w, v) {
            Some(Some(c)) => Some((c, true)),
            Some(None) => Some((0, false)),
            None => None,
        },
    }
}

pub proof fn lemma_xk_len<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, k: XK)
    requires
        env_ok(env, db),
        xk_pos_ok(env, pos, k),
    ensures
        0 <= pos_in(env, pos) < env.inputs@.len(),
        pcol_len(xk_pcol(k)) == input_len(db, &env.inputs@[pos_in(env, pos)]),
        match k { XK::N(pc, _) => kc_dict(pc), XK::W(_) => true },
{
    match k {
        XK::N(pc, m) => { lemma_xpos_len(db, env, pos, pc, m); },
        XK::W(w) => { lemma_wpos_len(db, env, pos, w); },
    }
}

pub proof fn lemma_xk_key<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, kq: JKey, t2: Seq<u32>, tpp: bool, k: XK, b: i128, ok: bool)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, t2),
        hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int),
        xk_pos_ok(env, if tpp { kq.pp as int } else { kq.bp as int }, k),
        t2[pos_in(env, if tpp { kq.pp as int } else { kq.bp as int })] != NULL_ID,
        xk_rel(k, env_row(db, env, t2)[if tpp { kq.bp as int } else { kq.pp as int }], b, ok),
    ensures
        (t2[pos_in(env, if tpp { kq.pp as int } else { kq.bp as int })] as int) < pcol_len(xk_pcol(k)),
        conj_true(db, env, t2, pv[kq.h as int])
            == (ok && pcol_at(xk_pcol(k), t2[pos_in(env, if tpp { kq.pp as int } else { kq.bp as int })] as int) == b),
{
    let tp = if tpp { kq.pp as int } else { kq.bp as int };
    let row = t2[pos_in(env, tp)] as int;
    match k {
        XK::N(pc, m) => {
            lemma_xpos_val(db, env, t2, tp, pc, m);
            lemma_xkey(db, env, pv, ms, jset, y, kq, t2, tpp, pc, m, kcol_at(pc, row), b as i64);
        },
        XK::W(w) => {
            lemma_wpos_val(db, env, t2, tp, w);
            lemma_wkey(db, env, pv, ms, jset, y, kq, t2, tpp, w, w.v@[row], if ok { Some(b) } else { None });
        },
    }
}

// ------------------------------------------------------------------------------------------- the probe

/// The probe state over build keys `bkeys` (`m` entries, `oks[k][i]`: key `k` of entry `i` can match) and probe
/// columns `pcols` read through the ids `px` of `cnt` tuples of `ids`.
fn make_wprobe(bkeys: Vec<Vec<i128>>, oks: &Vec<Vec<bool>>, m: usize, pcols: Vec<PCol>, px: Vec<usize>, cnt: usize,
    Ghost(ids): Ghost<Seq<Vec<u32>>>, workers: usize, dispatch: &mut Dispatch) -> (p: WProbe)
    requires
        1 <= workers <= MAX_WORKERS,
        bkeys@.len() == pcols@.len(),
        oks@.len() == pcols@.len(),
        px@.len() == pcols@.len(),
        forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
        forall|k: int| 0 <= k < oks@.len() ==> (#[trigger] oks@[k])@.len() == m,
        m < CHAIN_END,
        forall|k: int| 0 <= k < px@.len() ==> (#[trigger] px@[k]) < ids.len() && ids[px@[k] as int]@.len() == cnt,
        forall|k: int, r: int| 0 <= k < px@.len() && 0 <= r < cnt ==> (#[trigger] ids[px@[k] as int]@[r] as int) < pcol_len(pcols@[k]),
    ensures
        wprobe_wf(p, ids),
        p.bkeys@ == bkeys@,
        p.pcols@ == pcols@,
        p.px@ == px@,
        p.nk == pcols@.len(),
        p.m == m,
        p.cnt == cnt,
        forall|i: int| 0 <= i < m ==> #[trigger] p.valid@[i] == (forall|k: int| 0 <= k < oks@.len() ==> #[trigger] oks@[k]@[i]),
{
    let nk = pcols.len();
    let bmask = mask_for(m);
    let (bk, bh) = wkey_buckets(&bkeys, m, bmask);
    let ghost bkv = bk@;
    let bka: Arc<Vec<u32>> = Arc::new(bk);
    let (head, next) = crate::agent::joins::parallel_hash_table::build_table_par(&bka, bmask, workers, dispatch);
    let mut plens: Vec<usize> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == pcols@.len(),
            k <= nk,
            plens@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] plens@[k2] as int == pcol_len(pcols@[k2]),
        decreases nk - k,
    {
        plens.push(pcol_len_exec(&pcols[k]));
        k = k + 1;
    }
    let mut valid: Vec<bool> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            nk == oks@.len(),
            forall|k: int| 0 <= k < oks@.len() ==> (#[trigger] oks@[k])@.len() == m,
            i <= m,
            valid@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] valid@[i2] == (forall|k: int| 0 <= k < oks@.len() ==> #[trigger] oks@[k]@[i2]),
        decreases m - i,
    {
        let mut v = true;
        let mut k: usize = 0;
        while k < nk
            invariant
                nk == oks@.len(),
                forall|k: int| 0 <= k < oks@.len() ==> (#[trigger] oks@[k])@.len() == m,
                i < m,
                k <= nk,
                v == (forall|k2: int| 0 <= k2 < k ==> #[trigger] oks@[k2]@[i as int]),
            decreases nk - k,
        {
            v = v && oks[k][i];
            k = k + 1;
        }
        valid.push(v);
        i = i + 1;
    }
    let p = WProbe { nk, m, cnt, bmask, head, next, bkeys, valid, pcols, plens, px, bh };
    proof {
        assert(wbk(p) =~= bkv) by {
            assert forall|i: int| 0 <= i < m implies wbk(p)[i] == bkv[i] by {
                assert(wkv(p, i) =~= Seq::new(p.bkeys@.len() as nat, |k: int| p.bkeys@[k]@[i]));
            }
        }
        assert forall|i: int| 0 <= i < p.m implies #[trigger] p.bh@[i] == whash(wkv(p, i)) by {
            assert(wkv(p, i) =~= Seq::new(p.bkeys@.len() as nat, |k: int| p.bkeys@[k]@[i]));
        }
        assert forall|k: int, r: int| 0 <= k < nk && 0 <= r < cnt implies (#[trigger] ids[p.px@[k] as int]@[r]) < p.plens@[k] by {
            assert((ids[px@[k] as int]@[r] as int) < pcol_len(pcols@[k]));
        }
    }
    p
}

fn probe_tasks(cnt: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= MAX_WORKERS, nt == 1 || nt <= cnt,
{
    let mut nt: usize = 1;
    if workers > 1 && cnt >= 4096 {
        let w = cnt / 2048;
        // at most `worker_counts::HW_CAP` tasks below `worker_counts::HW_SMALL` tuples: with two threads per core the probe is bound by
        // memory, and every task more is one more thread started on the calling thread
        let wk = crate::agent::support::worker_counts::hg_workers(workers, cnt);
        nt = if w > wk { wk } else { w };
        if nt == 0 {
            nt = 1;
        }
    }
    nt
}

/// The typed position of key `kq` in orientation `o2` (`bp` when built over the listed tuples, else `pp`).
pub open spec fn tpos_of(kq: JKey, o2: bool) -> int {
    if o2 { kq.bp as int } else { kq.pp as int }
}

/// The other position of key `kq`: the one whose values are translated.
pub open spec fn vpos_of(kq: JKey, o2: bool) -> int {
    if o2 { kq.pp as int } else { kq.bp as int }
}

pub open spec fn src_tup<'a, 'b>(env: &Env<'a, 'b>, jset: Seq<bool>, ids: Seq<Vec<u32>>, y: int, cy: Seq<u32>, o2: bool, j: int)
    -> Seq<u32> {
    if o2 { ltup(ids, jset, j) } else { single_tuple(env.inputs@.len(), y, cy[j]) }
}

/// Slots of the text translation cache of `x_keys`, and the list length from which it is used.
pub const XC_SLOTS: usize = 0x1000;
pub const XC_MIN: usize = 0x400;

/// The cache slot of a text: a byte hash below `cs` (a power of two).
fn text_slot(a: &[u8], cs: usize) -> (r: usize)
    requires 1 <= cs,
    ensures r < cs,
{
    let n = a.len();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut i: usize = 0;
    while i < n
        invariant n == a@.len(), i <= n,
        decreases n - i,
    {
        h = (h ^ (a[i] as u64)).wrapping_mul(0x100_0000_01b3);
        i = i + 1;
    }
    let r = ((h >> 20u64) as usize) % cs;
    r
}

/// The build keys of typed key side `k` for the values at position `vp` of the source tuples `src_tup(j)`, `j < len`: the
/// candidates `cy` of `y` (`!o2`) or the listed tuples (`o2`, the values read through input `x`).
fn x_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, cy: &Vec<u32>, o2: bool, x: usize, vp: usize, k: &XK)
    -> (r: Option<(Vec<i128>, Vec<bool>)>)
    requires
        env_ok(env, db),
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
        y < env.inputs@.len(),
        cands_ok(db, env, pv, ms, y as int, cy@),
        env.ctx@.len() <= vp < env.ctx@.len() + env.posmap@.len(),
        o2 ==> x < env.inputs@.len() && jset@[x as int] && pos_in(env, vp as int) == x,
        match *k { XK::N(pc, _) => kc_dict(pc), XK::W(_) => true },
    ensures
        r matches Some(o) ==> o.0@.len() == (if o2 { cnt as int } else { cy@.len() as int }) && o.1@.len() == o.0@.len()
            && forall|j: int| 0 <= j < o.0@.len() ==>
                xk_rel(*k, env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j))[vp as int], #[trigger] o.0@[j], o.1@[j]),
{
    let n = env.inputs.len();
    let len = if o2 { cnt } else { cy.len() };
    let mut scratch = null_ids(n);
    let mut col: Vec<i128> = Vec::with_capacity(len);
    let mut okv: Vec<bool> = Vec::with_capacity(len);
    let sx = if o2 { x } else { y };
    let xs: &Vec<u32> = if o2 { &ids[x] } else { cy };
    proof {
        if o2 { assert(xs@.len() == cnt); }
    }
    // Translated texts by slot of their byte hash (equal texts are translated once while they keep their slot).
    let cs: usize = if len >= XC_MIN { XC_SLOTS } else { 1 };
    let mut cv: Vec<SVal<'a>> = Vec::new();
    let mut cb: Vec<i128> = Vec::new();
    let mut cok: Vec<bool> = Vec::new();
    let mut chave: Vec<bool> = Vec::new();
    let mut c0: usize = 0;
    while c0 < cs
        invariant
            c0 <= cs,
            cv@.len() == c0,
            cb@.len() == c0,
            cok@.len() == c0,
            chave@.len() == c0,
            forall|s2: int| 0 <= s2 < c0 ==> !(#[trigger] chave@[s2]),
        decreases cs - c0,
    {
        cv.push(SVal::Null);
        cb.push(0);
        cok.push(false);
        chave.push(false);
        c0 = c0 + 1;
    }
    let mut j: usize = 0;
    while j < len
        invariant
            1 <= cs,
            cv@.len() == cs,
            cb@.len() == cs,
            cok@.len() == cs,
            chave@.len() == cs,
            forall|s2: int| 0 <= s2 < cs && #[trigger] chave@[s2] ==> xk_rel(*k, cv@[s2]@, cb@[s2], cok@[s2]),
            env_ok(env, db),
            setup_ok(db, env, pv, ms),
            list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
            n == env.inputs@.len(),
            y < n,
            cands_ok(db, env, pv, ms, y as int, cy@),
            env.ctx@.len() <= vp < env.ctx@.len() + env.posmap@.len(),
            o2 ==> x < n && jset@[x as int] && pos_in(env, vp as int) == x,
            match *k { XK::N(pc, _) => kc_dict(pc), XK::W(_) => true },
            len == (if o2 { cnt as int } else { cy@.len() as int }),
            sx == (if o2 { x } else { y }),
            xs@ == (if o2 { ids@[x as int]@ } else { cy@ }),
            xs@.len() == len,
            j <= len,
            scratch@.len() == n,
            forall|k2: int| 0 <= k2 < n && k2 != sx ==> #[trigger] scratch@[k2] == NULL_ID,
            col@.len() == j,
            okv@.len() == j,
            forall|j2: int| 0 <= j2 < j ==>
                xk_rel(*k, env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j2))[vp as int], #[trigger] col@[j2], okv@[j2]),
        decreases len - j,
    {
        let id = xs[j];
        let ghost st = src_tup(env, jset@, ids@, y as int, cy@, o2, j as int);
        proof {
            if o2 {
                assert(good(db, env, pv, ms, jset@, st));
                lemma_good_shaped(db, env, pv, ms, jset@, st);
                assert(st[x as int] == id);
                assert(id < input_len(db, &env.inputs@[x as int]));
            } else {
                lemma_cand_lt(db, env, pv, ms, y as int, id);
            }
        }
        scratch.set(sx, id);
        proof {
            assert(scratch@ =~= single_tuple(n as nat, sx as int, id));
            assert(shaped(db, env.inputs@, unit_set(n as nat, sx as int), scratch@));
            lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, sx as int), scratch@);
            if o2 {
                lemma_env_same_col(db, env, scratch@, st, vp as int);
            } else {
                assert(scratch@ == st);
            }
        }
        let v = match read_col(env, &scratch, vp, Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        let slot: usize = match &v {
            SVal::Text(a) => text_slot(a, cs),
            _ => 0,
        };
        let hit = chave[slot] && match (&v, &cv[slot]) {
            (SVal::Text(a), SVal::Text(b)) => bytes_eq(a, b),
            _ => false,
        };
        let (b, ok) = if hit {
            (cb[slot], cok[slot])
        } else {
            match xk_late(k, &v) {
                Some(o) => o,
                None => { return None; },
            }
        };
        if !hit {
            cv.set(slot, v);
            cb.set(slot, b);
            cok.set(slot, ok);
            chave.set(slot, true);
        }
        col.push(b);
        okv.push(ok);
        j = j + 1;
    }
    Some((col, okv))
}

/// `x_keys` for a text dictionary column on worker tasks (`parallel_key_translation`): the values are read and their texts copied
/// into one owned buffer on the calling thread, then looked up in the dictionary on the tasks. `None`: too few
/// values, one worker, not a dictionary column, a value neither text nor NULL, or a failed worker (the caller
/// translates serially).
fn x_keys_par<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: &Vec<Vec<u32>>, cnt: usize, y: usize, cy: &Vec<u32>, o2: bool, x: usize, vp: usize, k: &XK,
    workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i128>, Vec<bool>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        setup_ok(db, env, pv, ms),
        list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
        y < env.inputs@.len(),
        cands_ok(db, env, pv, ms, y as int, cy@),
        env.ctx@.len() <= vp < env.ctx@.len() + env.posmap@.len(),
        o2 ==> x < env.inputs@.len() && jset@[x as int] && pos_in(env, vp as int) == x,
        match *k { XK::N(pc, _) => kc_dict(pc), XK::W(_) => true },
    ensures
        r matches Some(o) ==> o.0@.len() == (if o2 { cnt as int } else { cy@.len() as int }) && o.1@.len() == o.0@.len()
            && forall|j: int| 0 <= j < o.0@.len() ==>
                xk_rel(*k, env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j))[vp as int], #[trigger] o.0@[j], o.1@[j]),
{
    let (pc, d) = match k {
        XK::N(pc, XM::K(d)) => (*pc, *d),
        _ => { return None; },
    };
    if !kc_is_dk(&pc) || workers < 2 {
        return None;
    }
    let n = env.inputs.len();
    let len = if o2 { cnt } else { cy.len() };
    if len < crate::agent::joins::parallel_key_translation::PX_MIN || len >= NULL_ID as usize {
        return None;
    }
    let mut scratch = null_ids(n);
    let sx = if o2 { x } else { y };
    let xs: &Vec<u32> = if o2 { &ids[x] } else { cy };
    proof {
        if o2 { assert(xs@.len() == cnt); }
    }
    let mut buf: Vec<u8> = Vec::new();
    let mut bo: Vec<usize> = Vec::with_capacity(len + 1);
    let mut nul: Vec<bool> = Vec::with_capacity(len);
    bo.push(0);
    let mut j: usize = 0;
    while j < len
        invariant
            kc_dk(pc),
            env_ok(env, db),
            setup_ok(db, env, pv, ms),
            list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
            n == env.inputs@.len(),
            y < n,
            cands_ok(db, env, pv, ms, y as int, cy@),
            env.ctx@.len() <= vp < env.ctx@.len() + env.posmap@.len(),
            o2 ==> x < n && jset@[x as int] && pos_in(env, vp as int) == x,
            len == (if o2 { cnt as int } else { cy@.len() as int }),
            sx == (if o2 { x } else { y }),
            xs@ == (if o2 { ids@[x as int]@ } else { cy@ }),
            xs@.len() == len,
            j <= len,
            scratch@.len() == n,
            forall|k2: int| 0 <= k2 < n && k2 != sx ==> #[trigger] scratch@[k2] == NULL_ID,
            bo@.len() == j + 1,
            nul@.len() == j,
            bo@[j as int] == buf@.len(),
            crate::agent::joins::parallel_key_translation::buf_wf(buf@, bo@, nul@, j as int),
            forall|j2: int| 0 <= j2 < j ==> #[trigger] crate::agent::joins::parallel_key_translation::bval(buf@, bo@, nul@, j2)
                == env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j2))[vp as int],
        decreases len - j,
    {
        let id = xs[j];
        let ghost st = src_tup(env, jset@, ids@, y as int, cy@, o2, j as int);
        proof {
            if o2 {
                assert(good(db, env, pv, ms, jset@, st));
                lemma_good_shaped(db, env, pv, ms, jset@, st);
                assert(st[x as int] == id);
                assert(id < input_len(db, &env.inputs@[x as int]));
            } else {
                lemma_cand_lt(db, env, pv, ms, y as int, id);
            }
        }
        scratch.set(sx, id);
        proof {
            assert(scratch@ =~= single_tuple(n as nat, sx as int, id));
            assert(shaped(db, env.inputs@, unit_set(n as nat, sx as int), scratch@));
            lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, sx as int), scratch@);
            if o2 {
                lemma_env_same_col(db, env, scratch@, st, vp as int);
            } else {
                assert(scratch@ == st);
            }
        }
        let v = match read_col(env, &scratch, vp, Ghost(db)) {
            Some(v) => v,
            None => { return None; },
        };
        let ghost (b0, f0, z0) = (buf@, bo@, nul@);
        match v {
            SVal::Text(a) => {
                let la = a.len();
                let mut i: usize = 0;
                while i < la
                    invariant
                        la == a@.len(),
                        i <= la,
                        buf@ == b0 + a@.subrange(0, i as int),
                    decreases la - i,
                {
                    buf.push(a[i]);
                    proof { assert(buf@ =~= b0 + a@.subrange(0, i + 1)); }
                    i = i + 1;
                }
                proof { assert(a@.subrange(0, la as int) =~= a@); }
                bo.push(buf.len());
                nul.push(false);
                proof {
                    assert(buf@.subrange(b0.len() as int, buf@.len() as int) =~= a@);
                }
            },
            SVal::Null => {
                bo.push(buf.len());
                nul.push(true);
            },
            _ => { return None; },
        }
        proof {
            assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] bo@[j2] <= bo@[j2 + 1] <= buf@.len() by {
                if j2 < j { assert(bo@[j2] == f0[j2] && bo@[j2 + 1] == f0[j2 + 1]); }
            }
            assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] crate::agent::joins::parallel_key_translation::bval(buf@, bo@, nul@, j2)
                == env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j2))[vp as int] by {
                if j2 < j {
                    assert(bo@[j2] == f0[j2] && bo@[j2 + 1] == f0[j2 + 1] && nul@[j2] == z0[j2]);
                    assert(f0[j2] <= f0[j2 + 1] <= b0.len());
                    assert(buf@.subrange(bo@[j2] as int, bo@[j2 + 1] as int) =~= b0.subrange(f0[j2] as int, f0[j2 + 1] as int));
                    assert(crate::agent::joins::parallel_key_translation::bval(buf@, bo@, nul@, j2) == crate::agent::joins::parallel_key_translation::bval(b0, f0, z0, j2));
                }
            }
        }
        j = j + 1;
    }
    let ghost (bg, fg, zg) = (buf@, bo@, nul@);
    let codes = match crate::agent::joins::parallel_key_translation::px_codes(pc, Ghost(d), buf, bo, nul, len, workers, dispatch) {
        Some(c) => c,
        None => { return None; },
    };
    let mut col: Vec<i128> = Vec::with_capacity(len);
    let mut okv: Vec<bool> = Vec::with_capacity(len);
    let mut q: usize = 0;
    while q < len
        invariant
            q <= len,
            *k == XK::N(pc, XM::K(d)),
            crate::agent::joins::parallel_key_translation::px_out(pc, d, bg, fg, zg, 0, len as int, codes@),
            col@.len() == q,
            okv@.len() == q,
            forall|j2: int| 0 <= j2 < len ==> #[trigger] crate::agent::joins::parallel_key_translation::bval(bg, fg, zg, j2)
                == env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j2))[vp as int],
            forall|j2: int| 0 <= j2 < q ==>
                xk_rel(*k, env_row(db, env, src_tup(env, jset@, ids@, y as int, cy@, o2, j2))[vp as int], #[trigger] col@[j2], okv@[j2]),
        decreases len - q,
    {
        let c = codes[q];
        proof {
            assert(xrel(pc, XM::K(d), crate::agent::joins::parallel_key_translation::bval(bg, fg, zg, q as int), codes@[q - 0]));
        }
        col.push(c as i128);
        okv.push(true);
        q = q + 1;
    }
    Some((col, okv))
}

/// The build side of a step: per key `k`, the keys `bkeys[k][j]` (with `oks[k][j]`) standing for the value of
/// source tuple `j` at the key's source position (`bp` when `!o2`, `pp` when `o2`) against the typed side `xks[k]`.
pub open spec fn build_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, jset: Seq<bool>, ids: Seq<Vec<u32>>, cnt: nat, y: int,
    cy: Seq<u32>, o2: bool, ks: Seq<JKey>, xks: Seq<XK>, bkeys: Seq<Vec<i128>>, oks: Seq<Vec<bool>>) -> bool {
    &&& xks.len() == ks.len()
    &&& bkeys.len() == ks.len()
    &&& oks.len() == ks.len()
    &&& forall|k: int| 0 <= k < ks.len() ==> (#[trigger] bkeys[k])@.len() == (if o2 { cnt as int } else { cy.len() as int })
    &&& forall|k: int| 0 <= k < ks.len() ==> (#[trigger] oks[k])@.len() == (if o2 { cnt as int } else { cy.len() as int })
    &&& forall|k: int, j: int| 0 <= k < ks.len() && 0 <= j < (if o2 { cnt as int } else { cy.len() as int }) ==>
            xk_rel(xks[k], env_row(db, env, src_tup(env, jset, ids, y, cy, o2, j))[vpos_of(ks[k], o2)],
                #[trigger] bkeys[k]@[j], oks[k]@[j])
}

/// The probe state of a step: the build side (`build_ok`) and the typed probe side, `ids2` being the listed tuples
/// (`!o2`) or the candidates of `y` as a one-input list (`o2`).
pub open spec fn xprobe_for<'a, 'b>(db: Database, env: &Env<'a, 'b>, p: WProbe, jset: Seq<bool>, ids: Seq<Vec<u32>>, cnt: nat,
    y: int, cy: Seq<u32>, o2: bool, ks: Seq<JKey>, xks: Seq<XK>, oks: Seq<Vec<bool>>, ids2: Seq<Vec<u32>>) -> bool {
    &&& build_ok(db, env, jset, ids, cnt, y, cy, o2, ks, xks, p.bkeys@, oks)
    &&& p.nk == ks.len()
    &&& p.m == (if o2 { cnt as int } else { cy.len() as int })
    &&& p.cnt == (if o2 { cy.len() as int } else { cnt as int })
    &&& p.valid@.len() == p.m
    &&& forall|i: int| 0 <= i < p.m ==> #[trigger] p.valid@[i] == (forall|k: int| 0 <= k < oks.len() ==> #[trigger] oks[k]@[i])
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.pcols@[k] == xk_pcol(xks[k])
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.px@[k] == (if o2 { 0 } else { ks[k].x })
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] xk_pos_ok(env, tpos_of(ks[k], o2), xks[k])
    &&& o2 ==> ids2.len() == 1 && ids2[0]@ == cy
    &&& !o2 ==> ids2 == ids
}

proof fn lemma_x_match<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: WProbe, o2: bool, xks: Seq<XK>,
    oks: Seq<Vec<bool>>, ids2: Seq<Vec<u32>>, r: int, i: int)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        xprobe_for(db, env, p, jset, ids, cnt, y, cy, o2, ks, xks, oks, ids2),
        0 <= r < cnt,
        0 <= i < cy.len(),
    ensures
        (if o2 { wmatch(p, ids2, i, r) } else { wmatch(p, ids2, r, i) })
            == keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])),
{
    let n = env.inputs@.len();
    let t = ltup(ids, jset, r);
    let id = cy[i];
    let t2 = t.update(y, id);
    let st = single_tuple(n, y, id);
    assert(cand_ok(db, env, pv, ms, y, id));
    lemma_cand_lt(db, env, pv, ms, y, id);
    assert(good(db, env, pv, ms, jset, t));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert(shaped(db, env.inputs@, jset.update(y, true), t2));
    lemma_shaped_ok(db, env.inputs@, jset.update(y, true), t2);
    assert(shaped(db, env.inputs@, unit_set(n, y), st));
    lemma_shaped_ok(db, env.inputs@, unit_set(n, y), st);
    let pr = if o2 { i } else { r };
    let bi = if o2 { r } else { i };
    let a = wpk(p, ids2, pr);
    let b = wkv(p, bi);
    assert forall|k: int| 0 <= k < ks.len() implies
        #[trigger] conj_true(db, env, t2, pv[ks[k].h as int]) == (oks[k]@[bi] && a[k] == b[k]) by {
        let kq = ks[k];
        assert(hash_conj(env, pv, ms, jset, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
        assert(xk_pos_ok(env, tpos_of(kq, o2), xks[k]));
        let x = kq.x as int;
        assert(jset[x] && x != y);
        assert(t2[x] == t[x]);
        assert(t[x] == ids[x]@[r]);
        assert(pos_in(env, kq.pp as int) == x);
        assert(pos_in(env, kq.bp as int) == y);
        assert(p.pcols@[k] == xk_pcol(xks[k]));
        assert(b[k] == p.bkeys@[k]@[bi]);
        if o2 {
            assert(t2[y] == id);
            assert(src_tup(env, jset, ids, y, cy, o2, r) == t);
            assert(xk_rel(xks[k], env_row(db, env, t)[kq.pp as int], p.bkeys@[k]@[r], oks[k]@[r]));
            lemma_env_same_col(db, env, t2, t, kq.pp as int);
            lemma_xk_key(db, env, pv, ms, jset, y, kq, t2, false, xks[k], p.bkeys@[k]@[r], oks[k]@[r]);
            assert(p.px@[k] == 0);
            assert(ids2[0]@[i] == id);
            assert(a[k] == pcol_at(p.pcols@[k], id as int));
        } else {
            assert(src_tup(env, jset, ids, y, cy, o2, i) == st);
            assert(xk_rel(xks[k], env_row(db, env, st)[kq.bp as int], p.bkeys@[k]@[i], oks[k]@[i]));
            lemma_env_same_col(db, env, t2, st, kq.bp as int);
            assert(t2[x] < input_len(db, &env.inputs@[x]));
            lemma_xk_key(db, env, pv, ms, jset, y, kq, t2, true, xks[k], p.bkeys@[k]@[i], oks[k]@[i]);
            assert(p.px@[k] == kq.x);
            assert(a[k] == pcol_at(p.pcols@[k], ids[x]@[r] as int));
        }
    }
    let wm = if o2 { wmatch(p, ids2, i, r) } else { wmatch(p, ids2, r, i) };
    assert(wm == (p.valid@[bi] && a == b));
    if wm {
        assert forall|k: int| 0 <= k < ks.len() implies #[trigger] conj_true(db, env, t2, pv[ks[k].h as int]) by {
            assert(a[k] == b[k]);
            assert(oks[k]@[bi]);
        }
    }
    if keys_true(db, env, pv, ks, t2) {
        assert forall|k: int| 0 <= k < ks.len() implies a[k] == b[k] && #[trigger] oks[k]@[bi] by {
            assert(conj_true(db, env, t2, pv[ks[k].h as int]));
        }
        assert(a =~= b);
        assert(p.valid@[bi]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_x_pairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, cy: Seq<u32>, ks: Seq<JKey>, resid: Seq<usize>, p: WProbe, o2: bool, xks: Seq<XK>,
    oks: Seq<Vec<bool>>, ids2: Seq<Vec<u32>>, s2: Seq<usize>, c2: Seq<u32>, s: Seq<usize>, c: Seq<u32>)
    requires
        step_ok(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid),
        xprobe_for(db, env, p, jset, ids, cnt, y, cy, o2, ks, xks, oks, ids2),
        wout_ok(p, ids2, 0, p.cnt as int, s2, c2),
        s.len() == s2.len(),
        c.len() == s2.len(),
        o2 ==> forall|q: int| 0 <= q < s2.len() ==> #[trigger] s[q] == c2[q] as usize && c[q] == s2[q] as u32,
        !o2 ==> s == s2 && c == c2,
    ensures
        kpairs_exact(db, env, pv, jset, ids, cnt, y, cy, ks, s, c),
{
    assert forall|q: int| 0 <= q < s.len() implies (#[trigger] s[q]) < cnt && (c[q] as int) < cy.len()
        && keys_true(db, env, pv, ks, ltup(ids, jset, s[q] as int).update(y, cy[c[q] as int])) by {
        if o2 {
            assert(s[q] == c2[q] as usize && c[q] == s2[q] as u32);
            assert((c2[q] as int) < cnt);
            assert(s2[q] < cy.len());
            lemma_x_match(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, o2, xks, oks, ids2, c2[q] as int, s2[q] as int);
        } else {
            lemma_x_match(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, o2, xks, oks, ids2, s2[q] as int, c2[q] as int);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < s.len() && 0 <= q2 < s.len() && q1 != q2 implies
        #[trigger] s[q1] != #[trigger] s[q2] || c[q1] != c[q2] by {
        if o2 {
            assert(s[q1] == c2[q1] as usize && c[q1] == s2[q1] as u32);
            assert(s[q2] == c2[q2] as usize && c[q2] == s2[q2] as u32);
            assert((c2[q1] as int) < cnt && (c2[q2] as int) < cnt);
            assert(s2[q1] < cy.len() && s2[q2] < cy.len());
        }
        if q1 < q2 {
            assert(s2[q1] < s2[q2] || (s2[q1] == s2[q2] && c2[q1] > c2[q2]));
        } else {
            assert(s2[q2] < s2[q1] || (s2[q2] == s2[q1] && c2[q2] > c2[q1]));
        }
    }
    assert forall|r: int, i: int| 0 <= r < cnt && 0 <= i < cy.len()
        && #[trigger] keys_true(db, env, pv, ks, ltup(ids, jset, r).update(y, cy[i])) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i by {
        lemma_x_match(db, env, pv, ms, jset, ids, cnt, y, cy, ks, resid, p, o2, xks, oks, ids2, r, i);
        if o2 {
            assert(wmatch(p, ids2, i, r));
            assert(0 <= i < p.cnt && 0 <= r < p.m);
            assert(exists|q: int| 0 <= q < s2.len() && s2[q] == i && c2[q] == r);
            let q = choose|q: int| 0 <= q < s2.len() && s2[q] == i && c2[q] == r;
            assert(0 <= q < s2.len());
            assert(forall|q3: int| 0 <= q3 < s2.len() ==> #[trigger] s[q3] == c2[q3] as usize && c[q3] == s2[q3] as u32);
            assert(s[q] == c2[q] as usize);
            assert(s[q] == c2[q] as usize && c[q] == s2[q] as u32);
            lemma_input_len_bound(db, env, y);
            assert(cy.len() <= input_len(db, &env.inputs@[y]));
            assert((s2[q] as u32) as int == i);
            assert((c2[q] as usize) as int == r);
            assert(s[q] == r && c[q] == i);
        } else {
            assert(wmatch(p, ids2, r, i));
        }
    }
}

// ------------------------------------------------------------------------------------------- the step

/// The new list from the key pairs: the pairs on which the residuals are `True`.
fn x_finish<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, cy: &Vec<u32>,
    resid: &Vec<usize>, Ghost(ks): Ghost<Seq<JKey>>, s: Vec<usize>, c: Vec<u32>, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        step_ok(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat, y as int, cy@, ks, resid@),
        kpairs_exact(db, env, conj_views(conjs@), jset@, (*ida)@, cnt as nat, y as int, cy@, ks, s@, c@),
    ensures
        res matches Some(o) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let idr: &Vec<Vec<u32>> = &*ida;
    proof {
        assert forall|q2: int| 0 <= q2 < c@.len() implies (#[trigger] c@[q2] as int) < cy@.len() by {
            assert(s@[q2] < cnt);
        }
    }
    if resid.len() == 0 {
        proof {
            lemma_map_pairs(db, env, pv, ms, jset@, idr@, cnt as nat, y as int, cy@, ks, resid@, s@, c@);
        }
        let len = c.len();
        let mut nid: Vec<u32> = Vec::with_capacity(len);
        let mut q: usize = 0;
        while q < len
            invariant
                len == c@.len(),
                c@.len() == s@.len(),
                q <= len,
                nid@.len() == q,
                forall|q2: int| 0 <= q2 < len ==> (#[trigger] c@[q2] as int) < cy@.len(),
                forall|q2: int| 0 <= q2 < q ==> #[trigger] nid@[q2] == cy@[c@[q2] as int],
            decreases len - q,
        {
            nid.push(cy[c[q] as usize]);
            q = q + 1;
        }
        proof {
            assert(nid@ =~= ynid(cy@, false, c@));
        }
        pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, s, nid, workers, dispatch)
    } else {
        match finish_pairs(env, conjs, subs, Ghost(db), Ghost(ms), jset, idr, cnt, y, cy, resid, Ghost(ks), &s, &c) {
            Some((os, on)) => pairs_list(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, os, on, workers, dispatch),
            None => None,
        }
    }
}

/// Listed tuples at most this many are hashed in orientation 2.
pub const X2_MAX: usize = 0x0400_0000;

/// A join step adding input `y` (candidates `cy`) on keys `cks` that are not typed on both sides: the keys with a
/// typed column on one side become the keys of a hash join (orientation 1: typed probe columns of the joined
/// inputs, built over `y`; orientation 2: typed columns of `y`, built over the listed tuples; the side with more
/// such keys, then the smaller build side), the other keys stay residuals. `None`: no such key, or a key value the
/// translation does not handle (the caller's generic step runs instead); `Some(r)`: the step's outcome.
pub fn mx_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize,
    cy: &Vec<u32>, cks: &Vec<JKey>, workers: usize, dispatch: &mut Dispatch) -> (res: Option<Option<(Vec<Vec<u32>>, usize)>>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        jset@.len() == env.inputs@.len(),
        list_exact(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat),
        y < env.inputs@.len(),
        !jset@[y as int],
        cands_ok(db, env, conj_views(conjs@), ms, y as int, cy@),
        keys_conj(env, conj_views(conjs@), ms, jset@, y as int, cks@),
    ensures
        res matches Some(Some(o)) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    // The keys with a typed column on the joined side (1) or on `y` (2).
    let mut k1: Vec<JKey> = Vec::new();
    let mut x1: Vec<XK> = Vec::new();
    let mut k2: Vec<JKey> = Vec::new();
    let mut x2: Vec<XK> = Vec::new();
    let mut k: usize = 0;
    while k < cks.len()
        invariant
            env_ok(env, db),
            k <= cks@.len(),
            keys_conj(env, pv, ms, jset@, y as int, cks@),
            keys_conj(env, pv, ms, jset@, y as int, k1@),
            keys_conj(env, pv, ms, jset@, y as int, k2@),
            x1@.len() == k1@.len(),
            x2@.len() == k2@.len(),
            forall|q: int| 0 <= q < k1@.len() ==> #[trigger] xk_pos_ok(env, k1@[q].pp as int, x1@[q]),
            forall|q: int| 0 <= q < k2@.len() ==> #[trigger] xk_pos_ok(env, k2@[q].bp as int, x2@[q]),
        decreases cks@.len() - k,
    {
        let kq = cks[k];
        proof {
            assert(hash_conj(env, pv, ms, jset@, y as int, cks@[k as int].h as int, cks@[k as int].pp as int,
                cks@[k as int].bp as int, cks@[k as int].x as int));
        }
        match xk_pos(env, kq.pp, Ghost(db)) {
            Some(xk) => {
                let ghost (q0, a0) = (k1@, x1@);
                k1.push(kq);
                x1.push(xk);
                proof {
                    assert forall|q: int| 0 <= q < k1@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                        k1@[q].h as int, k1@[q].pp as int, k1@[q].bp as int, k1@[q].x as int) by {
                        if q < q0.len() { assert(k1@[q] == q0[q]); }
                    }
                    assert forall|q: int| 0 <= q < k1@.len() implies #[trigger] xk_pos_ok(env, k1@[q].pp as int, x1@[q]) by {
                        if q < q0.len() { assert(k1@[q] == q0[q] && x1@[q] == a0[q]); }
                    }
                }
            },
            None => {},
        }
        match xk_pos(env, kq.bp, Ghost(db)) {
            Some(xk) => {
                let ghost (q0, a0) = (k2@, x2@);
                k2.push(kq);
                x2.push(xk);
                proof {
                    assert forall|q: int| 0 <= q < k2@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                        k2@[q].h as int, k2@[q].pp as int, k2@[q].bp as int, k2@[q].x as int) by {
                        if q < q0.len() { assert(k2@[q] == q0[q]); }
                    }
                    assert forall|q: int| 0 <= q < k2@.len() implies #[trigger] xk_pos_ok(env, k2@[q].bp as int, x2@[q]) by {
                        if q < q0.len() { assert(k2@[q] == q0[q] && x2@[q] == a0[q]); }
                    }
                }
            },
            None => {},
        }
        k = k + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < masks@.len() implies (#[trigger] masks@[j])@.len() == jset@.len() by {
            assert(ms[j] == masks@[j]@);
        }
    }
    let ok1 = k1.len() > 0 && cy.len() < CHAIN_END as usize;
    let ok2 = k2.len() > 0 && cnt < X2_MAX;
    let first1 = ok1 && (!ok2 || k1.len() > k2.len() || (k1.len() == k2.len() && cy.len() <= cnt));
    if first1 {
        match x_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, ida.clone(), cnt, y, cy, false, &k1, &x1, workers, dispatch) {
            Some(r) => { return Some(r); },
            None => {},
        }
    }
    if ok2 {
        match x_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, ida.clone(), cnt, y, cy, true, &k2, &x2, workers, dispatch) {
            Some(r) => { return Some(r); },
            None => {},
        }
    }
    if ok1 && !first1 {
        match x_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, jset, ida.clone(), cnt, y, cy, false, &k1, &x1, workers, dispatch) {
            Some(r) => { return Some(r); },
            None => {},
        }
    }
    None
}

/// One orientation of `mx_step` (`o2`: built over the listed tuples, probed by the candidates of `y`): `None` when
/// a value is not translated.
fn x_step<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize,
    cy: &Vec<u32>, o2: bool, ks: &Vec<JKey>, xks: &Vec<XK>, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<Option<(Vec<Vec<u32>>, usize)>>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
        jset@.len() == env.inputs@.len(),
        list_exact(db, env, conj_views(conjs@), ms, jset@, (*ida)@, cnt as nat),
        y < env.inputs@.len(),
        !jset@[y as int],
        cands_ok(db, env, conj_views(conjs@), ms, y as int, cy@),
        !o2 ==> cy@.len() < CHAIN_END,
        o2 ==> cnt < X2_MAX,
        keys_conj(env, conj_views(conjs@), ms, jset@, y as int, ks@),
        xks@.len() == ks@.len(),
        forall|q: int| 0 <= q < ks@.len() ==> #[trigger] xk_pos_ok(env, tpos_of(ks@[q], o2), xks@[q]),
    ensures
        res matches Some(Some(o)) ==> list_exact(db, env, conj_views(conjs@), ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let idr: &Vec<Vec<u32>> = &*ida;
    let ghost ig = idr@;
    let nk = ks.len();
    let m = if o2 { cnt } else { cy.len() };
    let mut bkeys: Vec<Vec<i128>> = Vec::with_capacity(nk);
    let mut oks: Vec<Vec<bool>> = Vec::with_capacity(nk);
    let mut pcols: Vec<PCol> = Vec::with_capacity(nk);
    let mut px: Vec<usize> = Vec::with_capacity(nk);
    proof { lemma_cands_lt(db, env, pv, ms, y as int, cy@); }
    let mut k: usize = 0;
    while k < nk
        invariant
            1 <= workers <= MAX_WORKERS,
            env_ok(env, db),
            setup_ok(db, env, pv, ms),
            list_exact(db, env, pv, ms, jset@, ig, cnt as nat),
            idr@ == ig,
            y < env.inputs@.len(),
            !jset@[y as int],
            jset@.len() == env.inputs@.len(),
            cands_ok(db, env, pv, ms, y as int, cy@),
            ids_lt(db, env, y as int, cy@),
            nk == ks@.len(),
            xks@.len() == nk,
            m == (if o2 { cnt as int } else { cy@.len() as int }),
            keys_conj(env, pv, ms, jset@, y as int, ks@),
            forall|q: int| 0 <= q < nk ==> #[trigger] xk_pos_ok(env, tpos_of(ks@[q], o2), xks@[q]),
            k <= nk,
            build_ok(db, env, jset@, ig, cnt as nat, y as int, cy@, o2, ks@.subrange(0, k as int), xks@.subrange(0, k as int), bkeys@, oks@),
            pcols@.len() == k,
            px@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] pcols@[k2] == xk_pcol(xks@[k2]),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] px@[k2] == (if o2 { 0 } else { ks@[k2].x }),
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] px@[k2]) < (if o2 { 1 } else { ig.len() as int }),
            !o2 ==> forall|k2: int, r: int| 0 <= k2 < k && 0 <= r < cnt ==>
                (#[trigger] ig[px@[k2] as int]@[r] as int) < pcol_len(pcols@[k2]),
            o2 ==> forall|k2: int, r: int| 0 <= k2 < k && 0 <= r < cy@.len() ==>
                ((#[trigger] cy@[r]) as int) < pcol_len(#[trigger] pcols@[k2]),
            forall|k2: int| 0 <= k2 < k && !o2 ==> (#[trigger] ig[px@[k2] as int])@.len() == cnt,
        decreases nk - k,
    {
        let kq = ks[k];
        let xk = xks[k];
        let tp = if o2 { kq.bp } else { kq.pp };
        let vp = if o2 { kq.pp } else { kq.bp };
        proof {
            assert(hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            assert(xk_pos_ok(env, tpos_of(ks@[k as int], o2), xks@[k as int]));
            assert(tp as int == tpos_of(ks@[k as int], o2));
            assert(xk_pos_ok(env, tp as int, xk));
            lemma_xk_len(db, env, tp as int, xk);
        }
        let xr = match x_keys_par(env, Ghost(db), Ghost(pv), Ghost(ms), jset, idr, cnt, y, cy, o2, kq.x, vp, &xk, workers, dispatch) {
            Some(o) => Some(o),
            None => x_keys(env, Ghost(db), Ghost(pv), Ghost(ms), jset, idr, cnt, y, cy, o2, kq.x, vp, &xk),
        };
        let (col, okv) = match xr {
            Some(o) => o,
            None => { return None; },
        };
        let pc = match xk { XK::N(c, _) => PCol::K(c), XK::W(w) => PCol::W(w.v) };
        let ghost (b0, o0) = (bkeys@, oks@);
        bkeys.push(col);
        oks.push(okv);
        pcols.push(pc);
        px.push(if o2 { 0 } else { kq.x });
        proof {
            let ksk = ks@.subrange(0, k + 1);
            let xsk = xks@.subrange(0, k + 1);
            assert(ksk.len() == k + 1);
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] bkeys@[k2])@.len() == m && oks@[k2]@.len() == m by {
                if k2 < k {
                    assert(bkeys@[k2] == b0[k2] && oks@[k2] == o0[k2]);
                    assert(ks@.subrange(0, k as int)[k2] == ks@[k2]);
                }
            }
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] oks@[k2])@.len() == m by {
                if k2 < k { assert(oks@[k2] == o0[k2]); assert(ks@.subrange(0, k as int)[k2] == ks@[k2]); }
            }
            assert forall|k2: int, j: int| 0 <= k2 < ksk.len() && 0 <= j < (if o2 { cnt as int } else { cy@.len() as int }) implies
                xk_rel(xsk[k2], env_row(db, env, src_tup(env, jset@, ig, y as int, cy@, o2, j))[vpos_of(ksk[k2], o2)],
                    #[trigger] bkeys@[k2]@[j], oks@[k2]@[j]) by {
                assert(ksk[k2] == ks@[k2] && xsk[k2] == xks@[k2]);
                if k2 < k {
                    assert(bkeys@[k2] == b0[k2] && oks@[k2] == o0[k2]);
                    assert(ks@.subrange(0, k as int)[k2] == ks@[k2]);
                    assert(xks@.subrange(0, k as int)[k2] == xks@[k2]);
                }
            }
            assert(build_ok(db, env, jset@, ig, cnt as nat, y as int, cy@, o2, ksk, xsk, bkeys@, oks@));
            assert(pos_in(env, kq.bp as int) == y);
            assert(pos_in(env, kq.pp as int) == kq.x);
            assert(jset@[kq.x as int]);
            if o2 {
                assert forall|k2: int, r: int| 0 <= k2 < k + 1 && 0 <= r < cy@.len() implies
                    ((#[trigger] cy@[r]) as int) < pcol_len(#[trigger] pcols@[k2]) by {
                    if k2 == k {
                        assert(pcols@[k2] == xk_pcol(xk));
                    }
                }
            } else {
                assert forall|k2: int, r: int| 0 <= k2 < k + 1 && 0 <= r < cnt implies
                    (#[trigger] ig[px@[k2] as int]@[r] as int) < pcol_len(pcols@[k2]) by {
                    if k2 == k {
                        assert(pcols@[k2] == xk_pcol(xk));
                        let t = ltup(ig, jset@, r);
                        assert(good(db, env, pv, ms, jset@, t));
                        lemma_good_shaped(db, env, pv, ms, jset@, t);
                        assert(t[kq.x as int] == ig[kq.x as int]@[r]);
                    }
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert(ks@.subrange(0, nk as int) =~= ks@);
        assert(xks@.subrange(0, nk as int) =~= xks@);
    }
    // The probe list: the listed tuples, or the candidates of `y` as a one-input list.
    let ida2: Arc<Vec<Vec<u32>>> = if o2 {
        let mut ids2: Vec<Vec<u32>> = Vec::with_capacity(1);
        ids2.push(copy_ids(cy));
        Arc::new(ids2)
    } else {
        ida.clone()
    };
    let ghost i2 = (*ida2)@;
    let pn = if o2 { cy.len() } else { cnt };
    proof {
        assert forall|k2: int| 0 <= k2 < px@.len() implies (#[trigger] px@[k2]) < i2.len() && i2[px@[k2] as int]@.len() == pn by {}
        assert forall|k2: int, r: int| 0 <= k2 < px@.len() && 0 <= r < pn implies (#[trigger] i2[px@[k2] as int]@[r] as int) < pcol_len(pcols@[k2]) by {
            if o2 {
                assert(px@[k2] == 0);
                assert(i2[0]@ == cy@);
                assert(((cy@[r]) as int) < pcol_len(pcols@[k2]));
            }
        }
        assert(m < CHAIN_END);
    }
    let p = make_wprobe(bkeys, &oks, m, pcols, px, pn, Ghost(i2), workers, dispatch);
    let resid = resid_list(masks, jset, y, ks);
    proof {
        assert(step_ok(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cy@, ks@, resid@));
        assert(xprobe_for(db, env, p, jset@, ig, cnt as nat, y as int, cy@, o2, ks@, xks@, oks@, i2));
    }
    let ghost pg = p;
    let nt = probe_tasks(pn, workers);
    let pa: Arc<WProbe> = Arc::new(p);
    let ps = match w_probe_pieces(pa, ida2, nt, 1, dispatch) {
        Some(o) => o,
        None => { return Some(None); },
    };
    let (s2, c2) = merge_pieces(&ps);
    let (s, c) = if o2 {
        // Swap the pairs into (listed tuple, candidate index).
        let len = s2.len();
        let mut s: Vec<usize> = Vec::with_capacity(len);
        let mut c: Vec<u32> = Vec::with_capacity(len);
        let mut q: usize = 0;
        while q < len
            invariant
                len == s2@.len(),
                s2@.len() == c2@.len(),
                wout_ok(pg, i2, 0, pn as int, s2@, c2@),
                pn == cy@.len(),
                pn < NULL_ID,
                q <= len,
                s@.len() == q,
                c@.len() == q,
                forall|q2: int| 0 <= q2 < q ==> #[trigger] s@[q2] == c2@[q2] as usize && c@[q2] == s2@[q2] as u32,
            decreases len - q,
        {
            proof { assert(s2@[q as int] < pn); }
            s.push(c2[q] as usize);
            c.push(s2[q] as u32);
            q = q + 1;
        }
        proof {
            assert(forall|q2: int| 0 <= q2 < s2@.len() ==> #[trigger] s@[q2] == c2@[q2] as usize && c@[q2] == s2@[q2] as u32);
        }
        (s, c)
    } else {
        (s2, c2)
    };
    proof {
        lemma_x_pairs(db, env, pv, ms, jset@, ig, cnt as nat, y as int, cy@, ks@, resid@, pg, o2, xks@, oks@, i2, s2@, c2@, s@, c@);
    }
    Some(x_finish(env, conjs, subs, Ghost(db), Ghost(ms), jset, ida, cnt, y, cy, &resid, Ghost(ks@), s, c, workers, dispatch))
}

fn bp_in(ks: &Vec<JKey>, n: usize, pos: usize) -> (r: bool)
    requires n <= ks@.len(),
{
    let mut k: usize = 0;
    while k < n
        invariant n <= ks@.len(), k <= n,
        decreases n - k,
    {
        if ks[k].bp == pos {
            return true;
        }
        k = k + 1;
    }
    false
}

/// The step of `mx_step` constrains more columns of the new input than the keys `tks` typed on both sides: more
/// distinct build positions of keys of `cks` with a typed column on one side (the same side for all of them) than
/// distinct build positions of `tks` (a key on a column that a typed key already constrains adds a residual check
/// only, e.g. an implied equality).
pub fn mx_gain<'a, 'b>(env: &Env<'a, 'b>, cks: &Vec<JKey>, tks: &Vec<JKey>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    let mut nt: usize = 0;
    let mut k: usize = 0;
    while k < tks.len()
        invariant k <= tks@.len(), nt <= k,
        decreases tks@.len() - k,
    {
        if !bp_in(tks, k, tks[k].bp) {
            nt = nt + 1;
        }
        k = k + 1;
    }
    let mut n1: usize = 0;
    let mut n2: usize = 0;
    let mut k: usize = 0;
    while k < cks.len()
        invariant env_ok(env, db), k <= cks@.len(), n1 <= k, n2 <= k,
        decreases cks@.len() - k,
    {
        if !bp_in(cks, k, cks[k].bp) {
            if xk_pos(env, cks[k].pp, Ghost(db)).is_some() {
                n1 = n1 + 1;
            }
            if xk_pos(env, cks[k].bp, Ghost(db)).is_some() {
                n2 = n2 + 1;
            }
        }
        k = k + 1;
    }
    n1 > nt || n2 > nt
}

fn copy_ids(v: &Vec<u32>) -> (r: Vec<u32>)
    ensures r@ == v@,
{
    let n = v.len();
    let mut r: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant n == v@.len(), i <= n, r@ == v@.subrange(0, i as int),
        decreases n - i,
    {
        r.push(v[i]);
        proof { assert(r@ =~= v@.subrange(0, i + 1)); }
        i = i + 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

} // verus!
