//! Borrowed SQL values: `SVal<'a>` is the interpreter's `EVal` with text borrowed (from stored columns or query
//! literals) instead of owned, so operators read and pass values without allocating. Its view is
//! `spec::value::Val`; the scalar operations here (comparison, arithmetic, casts, intervals, EXTRACT) are the
//! interpreter's verified ones on the copied scalar, or proved directly against SQLSpec for text.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::spec::text::lex_cmp;
use crate::spec::ast::ScalarFn;
use crate::spec::fns::extract::apply_extract;
use crate::exec::value::*;
use crate::exec::domain::val_ts_ok;
use crate::exec::scalar::{arith_exec, neg_exec, cast_exec, add_interval_exec, compare_exec, cmp_holds_exec};
use crate::exec::datetime::{civil_from_date_exec, ts_day_and_time_exec};
use crate::spec::aggs::minmax::*;
use crate::engine_link::order_free::*;
use crate::engine_link::congruence::*;

verus! {

/// A SQL value whose text is borrowed for `'a`.
#[derive(Clone, Copy)]
pub enum SVal<'a> {
    Null,
    Bool(bool),
    Int(i64),
    Num(i128, u32),
    /// Days since 2000-01-01 (the spec's epoch, as `EVal::Date`).
    Date(i32),
    Ts(i64),
    Text(&'a [u8]),
}

impl<'a> View for SVal<'a> {
    type V = Val;

    open spec fn view(&self) -> Val {
        match self {
            SVal::Null => Val::Null,
            SVal::Bool(b) => Val::Bool(*b),
            SVal::Int(x) => Val::Int(*x as int),
            SVal::Num(c, s) => Val::Num { coeff: *c as int, scale: *s as nat },
            SVal::Date(d) => Val::Date(*d as int),
            SVal::Ts(t) => Val::Ts(*t as int),
            SVal::Text(b) => Val::Text(b@),
        }
    }
}

pub open spec fn svals_view<'a>(s: Seq<SVal<'a>>) -> Row {
    s.map_values(|v: SVal<'a>| v@)
}

/// Representation invariant: a timestamp is inside PostgreSQL's range (as the interpreter's `val_ts_ok`).
pub open spec fn sval_ok<'a>(v: SVal<'a>) -> bool {
    val_ts_ok(v@)
}

pub open spec fn svals_ok<'a>(s: Seq<SVal<'a>>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> sval_ok(#[trigger] s[i])
}

pub fn is_text<'a>(v: SVal<'a>) -> (r: bool)
    ensures r == (v is Text),
{
    match v {
        SVal::Text(_) => true,
        _ => false,
    }
}

pub fn is_ts<'a>(v: SVal<'a>) -> (r: bool)
    ensures r == (v is Ts),
{
    match v {
        SVal::Ts(_) => true,
        _ => false,
    }
}

/// The interpreter value of a non-text value (no allocation).
pub fn scalar_to_eval<'a>(v: SVal<'a>) -> (r: EVal)
    requires !(v is Text),
    ensures r@ == v@,
{
    match v {
        SVal::Null => EVal::Null,
        SVal::Bool(b) => EVal::Bool(b),
        SVal::Int(x) => EVal::Int(x),
        SVal::Num(c, s) => EVal::Num { coeff: c, scale: s },
        SVal::Date(d) => EVal::Date(d),
        SVal::Ts(t) => EVal::Ts(t),
        SVal::Text(_) => EVal::Null,
    }
}

pub fn scalar_from_eval(e: &EVal) -> (r: Option<SVal<'static>>)
    ensures
        r matches Some(v) ==> v@ == e@,
        !(e is Text) ==> r is Some,
{
    match e {
        EVal::Null => Some(SVal::Null),
        EVal::Bool(b) => Some(SVal::Bool(*b)),
        EVal::Int(x) => Some(SVal::Int(*x)),
        EVal::Num { coeff, scale } => Some(SVal::Num(*coeff, *scale)),
        EVal::Date(d) => Some(SVal::Date(*d)),
        EVal::Ts(t) => Some(SVal::Ts(*t)),
        EVal::Text(_) => None,
    }
}

/// An owned copy (text bytes copied).
pub fn to_eval<'a>(v: SVal<'a>) -> (r: EVal)
    ensures r@ == v@,
{
    match v {
        SVal::Text(b) => {
            let mut out: Vec<u8> = Vec::with_capacity(b.len());
            let n = b.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    n == b@.len(),
                    i <= n,
                    out@ == b@.subrange(0, i as int),
                decreases n - i,
            {
                out.push(b[i]);
                i = i + 1;
            }
            assert(out@ =~= b@);
            EVal::Text(out)
        },
        _ => scalar_to_eval(v),
    }
}

pub fn lex_cmp_slice(a: &[u8], b: &[u8]) -> (r: i8)
    ensures r as int == lex_cmp(a@, b@),
{
    let na = a.len();
    let nb = b.len();
    let mut i: usize = 0;
    assert(a@.subrange(0, na as int) =~= a@);
    assert(b@.subrange(0, nb as int) =~= b@);
    while i < na && i < nb
        invariant
            na == a@.len(),
            nb == b@.len(),
            i <= na,
            i <= nb,
            lex_cmp(a@.subrange(i as int, na as int), b@.subrange(i as int, nb as int)) == lex_cmp(a@, b@),
        decreases na - i,
    {
        let x = a[i];
        let y = b[i];
        let ghost sa = a@.subrange(i as int, na as int);
        let ghost sb = b@.subrange(i as int, nb as int);
        assert(sa[0] == x && sb[0] == y);
        if x < y {
            return -1;
        }
        if x > y {
            return 1;
        }
        assert(sa.drop_first() =~= a@.subrange(i + 1, na as int));
        assert(sb.drop_first() =~= b@.subrange(i + 1, nb as int));
        i = i + 1;
    }
    let ghost sa = a@.subrange(i as int, na as int);
    let ghost sb = b@.subrange(i as int, nb as int);
    if i == na {
        if i == nb {
            assert(sa.len() == 0 && sb.len() == 0);
            0
        } else {
            assert(sa.len() == 0 && sb.len() > 0);
            -1
        }
    } else {
        assert(sa.len() > 0 && sb.len() == 0);
        1
    }
}

pub fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@),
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
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    assert(a@ =~= b@);
    true
}

pub fn compare_sval<'a, 'b>(a: SVal<'a>, b: SVal<'b>) -> (r: Option<i8>)
    ensures
        match r {
            Some(c) => compare(a@, b@) == Some(c as int),
            None => compare(a@, b@) is None,
        },
{
    match (a, b) {
        (SVal::Text(x), SVal::Text(y)) => Some(lex_cmp_slice(x, y)),
        (SVal::Text(_), _) => None,
        (_, SVal::Text(_)) => None,
        _ => {
            let ea = scalar_to_eval(a);
            let eb = scalar_to_eval(b);
            compare_exec(&ea, &eb)
        },
    }
}

pub fn cmp_truth_sval<'a, 'b>(op: CmpOp, a: SVal<'a>, b: SVal<'b>) -> (r: Result<Truth, SqlError>)
    ensures r == cmp_truth(op, a@, b@),
{
    match (a, b) {
        (SVal::Null, _) => Ok(Truth::Unknown),
        (_, SVal::Null) => Ok(Truth::Unknown),
        _ => match compare_sval(a, b) {
            Some(c) => if cmp_holds_exec(op, c) { Ok(Truth::True) } else { Ok(Truth::False) },
            None => Err(SqlError::TypeError),
        },
    }
}

/// Structural equality of the values (the same `Val`).
pub fn sval_same<'a, 'b>(a: SVal<'a>, b: SVal<'b>) -> (r: bool)
    ensures r == (a@ == b@),
{
    match (a, b) {
        (SVal::Null, SVal::Null) => true,
        (SVal::Bool(x), SVal::Bool(y)) => x == y,
        (SVal::Int(x), SVal::Int(y)) => x == y,
        (SVal::Num(c1, s1), SVal::Num(c2, s2)) => c1 == c2 && s1 == s2,
        (SVal::Date(x), SVal::Date(y)) => x == y,
        (SVal::Ts(x), SVal::Ts(y)) => x == y,
        (SVal::Text(x), SVal::Text(y)) => bytes_eq(x, y),
        _ => false,
    }
}

pub open spec fn two64() -> int { 0x1_0000_0000_0000_0000 }

pub open spec fn hash_mix(u: int) -> int {
    ((u * 0x9e37_79b9_7f4a_7c15) / 0x2000_0000) % two64()
}

pub open spec fn bytes_hash(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 7 } else { (bytes_hash(s.drop_last()) * 0x100_0000_01b3 + s.last() as int + 1) % two64() }
}

/// The hash of a value: a function of the value, so structurally equal values hash equally.
pub open spec fn val_hash(v: Val) -> u64 {
    match v {
        Val::Null => 1,
        Val::Bool(b) => if b { 2 } else { 3 },
        Val::Int(x) => hash_mix((x + 0x8000_0000_0000_0000) % two64()) as u64,
        Val::Num { coeff, scale } => hash_mix(((coeff + 0x8000_0000_0000_0000_0000_0000_0000_0000) % two64() + scale * 0x9e37_79b9) % two64()) as u64,
        Val::Date(d) => hash_mix((d + 0x8000_0000 + 11) % two64()) as u64,
        Val::Ts(t) => hash_mix((t + 0x8000_0000_0000_0000 + 17) % two64()) as u64,
        Val::Text(b) => hash_mix(bytes_hash(b)) as u64,
    }
}

proof fn lemma_shr29(p: u128)
    ensures p >> 29u32 == p / 0x2000_0000u128,
{
    assert(p >> 29u32 == p / 0x2000_0000u128) by (bit_vector);
}

proof fn lemma_trunc64(q: u128)
    ensures (q as u64) as int == (q as int) % two64(),
{
    assert((q as u64) as u128 == q % 0x1_0000_0000_0000_0000u128) by (bit_vector);
}

fn hash_mix_exec(u: u64) -> (r: u64)
    ensures r as int == hash_mix(u as int),
{
    let p: u128 = u as u128 * 0x9e37_79b9_7f4a_7c15u128;
    let q: u128 = p >> 29u32;
    proof {
        lemma_shr29(p);
        lemma_trunc64(q);
    }
    #[verifier::truncate]
    let r = q as u64;
    r
}

pub fn sval_hash<'a>(v: SVal<'a>) -> (r: u64)
    ensures r == val_hash(v@),
{
    match v {
        SVal::Null => 1,
        SVal::Bool(b) => if b { 2 } else { 3 },
        SVal::Int(x) => {
            let u: u64 = (x as i128 + 0x8000_0000_0000_0000i128) as u64;
            hash_mix_exec(u)
        },
        SVal::Num(c, sc) => {
            let x: u128 = if c >= 0 { (c as u128) + 0x8000_0000_0000_0000_0000_0000_0000_0000u128 } else { (c + 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffi128 + 1) as u128 };
            proof { lemma_trunc64(x); }
            #[verifier::truncate]
            let lo = x as u64;
            let y: u128 = lo as u128 + (sc as u128) * 0x9e37_79b9u128;
            proof { lemma_trunc64(y); }
            #[verifier::truncate]
            let u = y as u64;
            hash_mix_exec(u)
        },
        SVal::Date(d) => {
            let u: u64 = (d as i128 + 0x8000_0000i128 + 11) as u64;
            hash_mix_exec(u)
        },
        SVal::Ts(t) => {
            let x: u128 = (t as i128 + 0x8000_0000_0000_0000i128) as u128 + 17;
            proof { lemma_trunc64(x); }
            #[verifier::truncate]
            let u = x as u64;
            hash_mix_exec(u)
        },
        SVal::Text(b) => {
            let n = b.len();
            let mut h: u64 = 7;
            let mut i: usize = 0;
            while i < n
                invariant
                    n == b@.len(),
                    i <= n,
                    h as int == bytes_hash(b@.subrange(0, i as int)),
                decreases n - i,
            {
                proof {
                    let s = b@.subrange(0, i as int + 1);
                    assert(s.drop_last() =~= b@.subrange(0, i as int));
                    assert(s.last() == b@[i as int]);
                }
                let x: u128 = (h as u128) * 0x100_0000_01b3u128 + (b[i] as u128) + 1;
                proof { lemma_trunc64(x); }
                #[verifier::truncate]
                let hn = x as u64;
                h = hn;
                i = i + 1;
            }
            proof {
                assert(b@.subrange(0, n as int) =~= b@);
            }
            hash_mix_exec(h)
        },
    }
}

/// `spec::scalar::arith` when it is a value inside the executable domain; `None` otherwise (an SQL error or
/// `Capacity`: the caller falls back).
pub fn arith_sval<'a, 'b>(op: ArithOp, kind: NumKind, a: SVal<'a>, b: SVal<'b>) -> (r: Option<SVal<'static>>)
    ensures
        r matches Some(v) ==> arith(op, kind, a@, b@) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    if is_text(a) || is_text(b) {
        return None;
    }
    let ea = scalar_to_eval(a);
    let eb = scalar_to_eval(b);
    match arith_exec(op, kind, &ea, &eb) {
        Ok(Ok(v)) => {
            match scalar_from_eval(&v) {
                Some(s) => if is_ts(s) { None } else { Some(s) },
                None => None,
            }
        },
        _ => None,
    }
}

pub fn neg_sval<'a>(kind: NumKind, a: SVal<'a>) -> (r: Option<SVal<'static>>)
    ensures
        r matches Some(v) ==> neg(kind, a@) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    if is_text(a) {
        return None;
    }
    let ea = scalar_to_eval(a);
    match neg_exec(kind, &ea) {
        Ok(Ok(v)) => match scalar_from_eval(&v) {
            Some(s) => if is_ts(s) { None } else { Some(s) },
            None => None,
        },
        _ => None,
    }
}

pub fn cast_sval<'a>(op: CastOp, a: SVal<'a>) -> (r: Option<SVal<'static>>)
    ensures
        r matches Some(v) ==> cast(op, a@) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    if is_text(a) {
        return None;
    }
    let ea = scalar_to_eval(a);
    match cast_exec(op, &ea) {
        Ok(v) => match scalar_from_eval(&v) {
            Some(s) => match s {
                SVal::Ts(t) => if crate::exec::datetime::ts_valid_exec(t as i128) { Some(s) } else { None },
                _ => Some(s),
            },
            None => None,
        },
        Err(_) => None,
    }
}

pub fn add_interval_sval<'a>(a: SVal<'a>, months: i32, days: i32, micros: i64) -> (r: Option<SVal<'static>>)
    requires sval_ok(a),
    ensures
        r matches Some(v) ==> add_interval(a@, months, days, micros) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    if is_text(a) {
        return None;
    }
    let ea = scalar_to_eval(a);
    match add_interval_exec(&ea, months, days, micros) {
        Ok(v) => match scalar_from_eval(&v) {
            Some(s) => match s {
                SVal::Ts(t) => if crate::exec::datetime::ts_valid_exec(t as i128) { Some(s) } else { None },
                _ => Some(s),
            },
            None => None,
        },
        Err(_) => None,
    }
}

pub fn extract_sval<'a>(f: ScalarFn, a: SVal<'a>) -> (r: Option<SVal<'static>>)
    requires
        f is ExtractYear || f is ExtractMonth || f is ExtractDay,
        sval_ok(a),
    ensures
        r matches Some(v) ==> apply_extract(f, seq![a@]) == Ok::<Val, SqlError>(v@) && sval_ok(v),
{
    match a {
        SVal::Null => Some(SVal::Null),
        SVal::Date(d) => {
            let ymd = civil_from_date_exec(d as i64);
            let c: i128 = match f {
                ScalarFn::ExtractYear => if ymd.0 > 0 { ymd.0 as i128 } else { ymd.0 as i128 - 1 },
                ScalarFn::ExtractMonth => ymd.1 as i128,
                _ => ymd.2 as i128,
            };
            Some(SVal::Num(c, 0))
        },
        SVal::Ts(t) => {
            let (day, _tod) = ts_day_and_time_exec(t);
            let ymd = civil_from_date_exec(day);
            let c: i128 = match f {
                ScalarFn::ExtractYear => if ymd.0 > 0 { ymd.0 as i128 } else { ymd.0 as i128 - 1 },
                ScalarFn::ExtractMonth => ymd.1 as i128,
                _ => ymd.2 as i128,
            };
            Some(SVal::Num(c, 0))
        },
        _ => None,
    }
}

/// The type tag of a value: its variant (0 for NULL) and, for a numeric, its scale.
pub open spec fn vtag(v: Val) -> (int, int) {
    match v {
        Val::Null => (0, 0),
        Val::Bool(_) => (1, 0),
        Val::Int(_) => (2, 0),
        Val::Num { coeff, scale } => (3, scale as int),
        Val::Date(_) => (4, 0),
        Val::Ts(_) => (5, 0),
        Val::Text(_) => (6, 0),
    }
}

pub open spec fn tag_view(t: (u8, u32)) -> (int, int) {
    (t.0 as int, t.1 as int)
}

pub open spec fn has_tag(v: Val, t: (u8, u32)) -> bool {
    v is Null || vtag(v) == tag_view(t)
}

} // verus!
