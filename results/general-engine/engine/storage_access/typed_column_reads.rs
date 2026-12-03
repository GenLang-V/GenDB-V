//! Typed reads for the lazy subquery scans of `subquery_plans`: an integer-family column of a base table (integers, dates,
//! numerics of one scale) is read as integer keys straight from its stored slice, without building values; keys of
//! one family compare like their SQL values (`lemma_kval_cmp`). A compiled check `a op b` has sides that are such
//! columns or constant keys of the same family; `chk_eval` evaluates it on one row. Everything here reads `&'static`
//! slices only and the per-row functions are `no_unwind`, so worker tasks may call them.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::numeric::{sign, pow10, align, max_nat, num_sub_coeff, num_cmp};
use crate::spec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::flat_tables::TABLE_COUNT;
use crate::gendb_entry::source_check::date32_val;
use crate::spec::datetime::{date_as_usecs, usecs_per_day};

verus! {

// ------------------------------------------------------------------------------------------- keys

/// The value family of a key: integers, dates (stored days since 1970), numerics of one scale.
#[derive(Clone, Copy)]
pub enum TyFam {
    Int,
    Date,
    Num(u32),
}

pub open spec fn kval(f: TyFam, k: int) -> Val {
    match f {
        TyFam::Int => Val::Int(k),
        TyFam::Date => Val::Date(k - 10957),
        TyFam::Num(s) => Val::Num { coeff: k, scale: s as nat },
    }
}

pub open spec fn key_cmp(op: CmpOp, a: int, b: int) -> bool {
    cmp_holds(op, sign(a - b))
}

pub proof fn lemma_kval_cmp(f: TyFam, op: CmpOp, a: int, b: int)
    ensures cmp_truth(op, kval(f, a), kval(f, b)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, a, b))),
{
    match f {
        TyFam::Int => {},
        TyFam::Date => {
            assert((a - 10957) - (b - 10957) == a - b);
        },
        TyFam::Num(s) => {
            let sn = s as nat;
            assert(max_nat(sn, sn) == sn);
            assert(pow10(0) == 1);
            assert(align(a, sn, sn) == a * pow10(0));
            assert(align(b, sn, sn) == b * pow10(0));
            assert(num_sub_coeff(a, sn, b, sn) == a - b);
            assert(num_cmp(a, sn, b, sn) == sign(a - b));
        },
    }
}

pub fn key_cmp_exec(op: CmpOp, a: i128, b: i128) -> (r: bool)
    ensures r == key_cmp(op, a as int, b as int),
    no_unwind
{
    match op {
        CmpOp::Eq => a == b,
        CmpOp::Ne => a != b,
        CmpOp::Lt => a < b,
        CmpOp::Le => a <= b,
        CmpOp::Gt => a > b,
        CmpOp::Ge => a >= b,
    }
}

pub fn fam_eq(f: TyFam, g: TyFam) -> (r: bool)
    ensures r ==> f == g,
{
    match (f, g) {
        (TyFam::Int, TyFam::Int) => true,
        (TyFam::Date, TyFam::Date) => true,
        (TyFam::Num(a), TyFam::Num(b)) => a == b,
        _ => false,
    }
}

/// The key of value `v` in family `f`: `Some(Some(k))` when `v` is `kval(f, k)`, `Some(None)` for NULL, `None` for a
/// value of another family.
pub fn sval_key<'a>(v: SVal<'a>, f: TyFam) -> (r: Option<Option<i128>>)
    ensures
        r matches Some(Some(k)) ==> v@ == kval(f, k as int),
        r matches Some(None) ==> v@ is Null,
{
    match (v, f) {
        (SVal::Null, _) => Some(None),
        (SVal::Int(x), TyFam::Int) => Some(Some(x as i128)),
        (SVal::Date(d), TyFam::Date) => Some(Some(d as i128 + 10957)),
        (SVal::Num(c, s), TyFam::Num(t)) => if s == t { Some(Some(c)) } else { None },
        _ => None,
    }
}

// ------------------------------------------------------------------------------------------- typed columns

/// The stored words of an integer-family column.
#[derive(Clone, Copy)]
pub enum TyData {
    W32(&'static [i32]),
    W64(&'static [i64]),
    W128(&'static [i128]),
}

pub open spec fn ty_raw(d: TyData, i: int) -> int {
    match d {
        TyData::W32(v) => v@[i] as int,
        TyData::W64(v) => v@[i] as int,
        TyData::W128(v) => v@[i] as int,
    }
}

pub open spec fn ty_len(d: TyData) -> nat {
    match d {
        TyData::W32(v) => v@.len(),
        TyData::W64(v) => v@.len(),
        TyData::W128(v) => v@.len(),
    }
}

/// An integer-family column: row `i` has the key `ty_raw(data, i)` of family `fam`; `n` rows.
#[derive(Clone, Copy)]
pub struct TyCol {
    pub data: TyData,
    pub fam: TyFam,
    pub n: usize,
}

pub open spec fn tycol_wf(c: TyCol) -> bool {
    c.n == ty_len(c.data)
}

pub open spec fn ty_val(c: TyCol, i: int) -> Val {
    kval(c.fam, ty_raw(c.data, i))
}

pub open spec fn tycol_of(db: Database, c: TyCol, t: int, col: int) -> bool {
    &&& tycol_wf(c)
    &&& c.n == db.tables[t].len()
    &&& forall|i: int| 0 <= i < c.n ==> #[trigger] ty_val(c, i) == db.tables[t][i][col]
}

pub fn ty_get(c: &TyCol, i: usize) -> (r: i128)
    requires
        tycol_wf(*c),
        i < c.n,
    ensures
        r as int == ty_raw(c.data, i as int),
    no_unwind
{
    match c.data {
        TyData::W32(v) => v[i] as i128,
        TyData::W64(v) => v[i] as i128,
        TyData::W128(v) => v[i],
    }
}

/// Column `col` of table `t` as a typed column, when it is an integer-family column of a non-empty table.
pub fn ty_col(tb: &Tables, t: usize, col: usize, Ghost(db): Ghost<Database>) -> (r: Option<TyCol>)
    requires
        tables_ok(tb, db),
        t < TABLE_COUNT,
        col < table_width(t as int),
    ensures
        r matches Some(c) ==> tycol_of(db, c, t as int, col as int),
{
    proof {
        assert(table_ok(tb, db, t as int));
    }
    let n = tb.rows[t];
    if n == 0 {
        return None;
    }
    proof {
        assert(tcol_wf(tb.cols@[t as int][col as int], n as int));
    }
    let s = &tb.cols[t][col];
    let r = match s {
        TCol::I32(v) => TyCol { data: TyData::W32(v), fam: TyFam::Int, n },
        TCol::I64(v) => TyCol { data: TyData::W64(v), fam: TyFam::Int, n },
        TCol::N32(v, sc) => TyCol { data: TyData::W32(v), fam: TyFam::Num(*sc), n },
        TCol::N64(v, sc) => TyCol { data: TyData::W64(v), fam: TyFam::Num(*sc), n },
        TCol::N128(v, sc) => TyCol { data: TyData::W128(v), fam: TyFam::Num(*sc), n },
        TCol::Date(v) => TyCol { data: TyData::W32(v), fam: TyFam::Date, n },
        _ => { return None; },
    };
    proof {
        assert forall|i: int| 0 <= i < r.n implies #[trigger] ty_val(r, i) == db.tables[t as int][i][col as int] by {
            assert(db.tables[t as int][i][col as int] == tcol_value(*s, i));
            match s {
                TCol::Date(v) => { assert(date32_val(v@[i]) == Val::Date(v@[i] as int - 10957)); },
                _ => {},
            }
        }
    }
    Some(r)
}

// ------------------------------------------------------------------------------------------- compiled checks

/// One side of a compiled check: a typed column, a constant key, or (date family) the constant timestamp at
/// midnight of the date of key `k`.
#[derive(Clone, Copy)]
pub enum TySide {
    Col(TyCol),
    Key(i128),
    TsKey(i128),
}

pub open spec fn side_key(s: TySide, i: int) -> int {
    match s {
        TySide::Col(c) => ty_raw(c.data, i),
        TySide::Key(k) => k as int,
        TySide::TsKey(k) => k as int,
    }
}

pub open spec fn side_wf(s: TySide, f: TyFam, n: nat) -> bool {
    match s {
        TySide::Col(c) => tycol_wf(c) && c.n == n && c.fam == f,
        TySide::Key(_) => true,
        TySide::TsKey(_) => f == TyFam::Date,
    }
}

pub open spec fn side_val(s: TySide, f: TyFam, i: int) -> Val {
    match s {
        TySide::TsKey(k) => Val::Ts(date_as_usecs(k - 10957)),
        _ => kval(f, side_key(s, i)),
    }
}

proof fn lemma_sign_scaled(a: int, b: int, u: int)
    requires u > 0,
    ensures sign(a * u - b * u) == sign(a - b),
{
    assert(a * u - b * u == (a - b) * u) by (nonlinear_arith);
    if a > b {
        assert((a - b) * u > 0) by (nonlinear_arith) requires a - b > 0, u > 0;
    } else if a < b {
        assert((a - b) * u < 0) by (nonlinear_arith) requires a - b < 0, u > 0;
    } else {
        assert((a - b) * u == 0) by (nonlinear_arith) requires a - b == 0;
    }
}

pub proof fn lemma_side_cmp(f: TyFam, op: CmpOp, sa: TySide, sb: TySide, n: nat, i: int)
    requires
        side_wf(sa, f, n),
        side_wf(sb, f, n),
    ensures
        cmp_truth(op, side_val(sa, f, i), side_val(sb, f, i)) == Ok::<Truth, SqlError>(truth_of(key_cmp(op, side_key(sa, i), side_key(sb, i)))),
{
    let a = side_key(sa, i);
    let b = side_key(sb, i);
    let u = usecs_per_day();
    assert(u > 0);
    match (sa, sb) {
        (TySide::TsKey(_), TySide::TsKey(_)) => {
            lemma_sign_scaled(a - 10957, b - 10957, u);
            assert((a - 10957) - (b - 10957) == a - b);
        },
        (TySide::TsKey(_), _) => {
            assert(side_val(sb, f, i) == Val::Date(b - 10957));
            lemma_sign_scaled(a - 10957, b - 10957, u);
            assert((a - 10957) - (b - 10957) == a - b);
        },
        (_, TySide::TsKey(_)) => {
            assert(side_val(sa, f, i) == Val::Date(a - 10957));
            lemma_sign_scaled(a - 10957, b - 10957, u);
            assert((a - 10957) - (b - 10957) == a - b);
        },
        _ => {
            lemma_kval_cmp(f, op, a, b);
        },
    }
}

/// The comparison `a op b` of two keys of family `fam` per row.
#[derive(Clone, Copy)]
pub struct TyChk {
    pub op: CmpOp,
    pub a: TySide,
    pub b: TySide,
    pub fam: TyFam,
}

pub open spec fn chk_wf(ch: TyChk, n: nat) -> bool {
    side_wf(ch.a, ch.fam, n) && side_wf(ch.b, ch.fam, n)
}

pub open spec fn chk_holds(ch: TyChk, i: int) -> bool {
    key_cmp(ch.op, side_key(ch.a, i), side_key(ch.b, i))
}

pub fn side_get(s: &TySide, i: usize, Ghost(f): Ghost<TyFam>, Ghost(n): Ghost<nat>) -> (r: i128)
    requires
        side_wf(*s, f, n),
        i < n,
    ensures
        r as int == side_key(*s, i as int),
    no_unwind
{
    match s {
        TySide::Col(c) => ty_get(c, i),
        TySide::Key(k) => *k,
        TySide::TsKey(k) => *k,
    }
}

pub fn chk_eval(ch: &TyChk, i: usize, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        chk_wf(*ch, n),
        i < n,
    ensures
        r == chk_holds(*ch, i as int),
    no_unwind
{
    let a = side_get(&ch.a, i, Ghost(ch.fam), Ghost(n));
    let b = side_get(&ch.b, i, Ghost(ch.fam), Ghost(n));
    key_cmp_exec(ch.op, a, b)
}

pub open spec fn chks_hold(chks: Seq<TyChk>, i: int) -> bool {
    forall|k: int| 0 <= k < chks.len() ==> #[trigger] chk_holds(chks[k], i)
}

pub open spec fn chks_wf(chks: Seq<TyChk>, n: nat) -> bool {
    forall|k: int| 0 <= k < chks.len() ==> #[trigger] chk_wf(chks[k], n)
}

pub fn chks_eval(chks: &Vec<TyChk>, i: usize, Ghost(n): Ghost<nat>) -> (r: bool)
    requires
        chks_wf(chks@, n),
        i < n,
    ensures
        r == chks_hold(chks@, i as int),
    no_unwind
{
    let m = chks.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == chks@.len(),
            chks_wf(chks@, n),
            i < n,
            k <= m,
            forall|y: int| 0 <= y < k ==> #[trigger] chk_holds(chks@[y], i as int),
        decreases m - k,
    {
        proof { assert(chk_wf(chks@[k as int], n)); }
        if !chk_eval(&chks[k], i, Ghost(n)) {
            return false;
        }
        k = k + 1;
    }
    true
}

/// An integer-valued column slice: stored integers, or numeric coefficients.
pub enum NCol {
    I32(&'static [i32]),
    I64(&'static [i64]),
    N(&'static [i128]),
}

pub open spec fn ncol_len(c: NCol) -> nat {
    match c {
        NCol::I32(v) => v@.len(),
        NCol::I64(v) => v@.len(),
        NCol::N(v) => v@.len(),
    }
}

pub open spec fn ncol_val(c: NCol, j: int) -> int {
    match c {
        NCol::I32(v) => v@[j] as int,
        NCol::I64(v) => v@[j] as int,
        NCol::N(v) => v@[j] as int,
    }
}

pub fn ncol_copy(c: &NCol) -> (r: NCol)
    ensures r == *c,
{
    match c {
        NCol::I32(v) => NCol::I32(*v),
        NCol::I64(v) => NCol::I64(*v),
        NCol::N(v) => NCol::N(*v),
    }
}

} // verus!
