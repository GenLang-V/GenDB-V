//! `no_unwind` copies of the calendar helpers of `exec::datetime` (`floor_divmod`, `civil_from_date_exec`) and of
//! `nations::day_year_exec`, so that worker tasks can compute the year of an order date.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::datetime::*;
use crate::exec::datetime::day_bound;
use crate::gendb_entry::source_check::date32_val;
use crate::spec::fns::extract::extract_field;
use crate::spec::ast::ScalarFn;
use crate::agent::lines::day_year;

verus! {

/// `a / b` for `a >= 0` (unsigned division, which cannot unwind).
pub fn udiv(a: i64, b: i64) -> (r: i64)
    requires a >= 0, b > 0,
    ensures r as int == a as int / b as int, 0 <= r <= a,
    no_unwind
{
    proof { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(a as int, b as int); vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(a as int, 1, b as int); }
    ((a as u64) / (b as u64)) as i64
}

/// `a % b` for `a >= 0`.
pub fn urem(a: i64, b: i64) -> (r: i64)
    requires a >= 0, b > 0,
    ensures r as int == a as int % b as int, 0 <= r < b,
    no_unwind
{
    ((a as u64) % (b as u64)) as i64
}

pub fn floor_divmod_nu(x: i64, d: i64) -> (r: (i64, i64))
    requires
        0 < d,
    ensures
        r.0 as int == x as int / d as int,
        r.1 as int == x as int % d as int,
        r.0 * d + r.1 == x,
        0 <= r.1 < d,
        x >= 0 ==> 0 <= r.0 <= x,
        x < 0 ==> x <= r.0 < 0,
    no_unwind
{
    if x >= 0 {
        let q = udiv(x, d);
        let m = urem(x, d);
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, d as int);
            assert(q * d + m == x) by (nonlinear_arith) requires d * q + m == x;
            assert(q <= x) by (nonlinear_arith) requires q * d + m == x, m >= 0, d >= 1, q >= 0;
        }
        (q, m)
    } else {
        let u = -(x + 1);
        let a = udiv(u, d);
        let b = urem(u, d);
        let q = -a - 1;
        let m = d - b - 1;
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u as int, d as int);
            assert(q * d + m == x) by (nonlinear_arith)
                requires d * a + b == u, q == -a - 1, m == d - b - 1, u == -(x + 1);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x as int, d as int, q as int, m as int);
            assert(a <= u) by (nonlinear_arith) requires d * a + b == u, b >= 0, d >= 1, a >= 0;
        }
        (q, m)
    }
}

pub fn civil_from_date_nu(day: i64) -> (r: (i64, i64, i64))
    requires -day_bound() <= day <= day_bound(),
    ensures
        (r.0 as int, r.1 as int, r.2 as int) == civil_from_date(day as int),
        -0x1000_0000 <= r.0 <= 0x1000_0000,
        -0x10_0000 <= r.1 <= 0x10_0000,
        -0x10_0000 <= r.2 <= 0x10_0000,
    no_unwind
{
    let z1 = day + 10957 + 719468;
    let (era, doe) = floor_divmod_nu(z1, 146097);
    assert(era * 146097 + doe == z1);
    assert(-0x10_0000 <= era <= 0x10_0000);
    let d1 = udiv(doe, 1460);
    let d2 = udiv(doe, 36524);
    let d3 = udiv(doe, 146096);
    proof {
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(doe as int, 36524, 146096);
        assert(d3 <= d2);
    }
    let yoe = udiv(doe - d1 + d2 - d3, 365);
    assert(0 <= yoe <= 400);
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + udiv(yoe, 4) - udiv(yoe, 100));
    assert(-200000 <= doy <= 200000);
    let (mp, _) = floor_divmod_nu(5 * doy + 2, 153);
    assert(-10000 <= mp <= 10000);
    let (q5, _) = floor_divmod_nu(153 * mp + 2, 5);
    let d = doy - q5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    (if m <= 2 { y + 1 } else { y }, m, d)
}

/// `EXTRACT(YEAR ..)` of stored day `x` (days since 1970-01-01).
pub fn day_year_nu(x: i32) -> (y: i64)
    ensures y as int == day_year(x),
    no_unwind
{
    proof { assert(day_bound() == 0x1_0000_0000); }
    let (cy, _, _) = civil_from_date_nu(x as i64 - 10957);
    proof {
        assert(date32_val(x) == Val::Date(x as int - 10957));
        assert(civil_from_date(x as int - 10957).0 == cy as int);
    }
    if cy > 0 { cy } else { cy - 1 }
}

} // verus!
