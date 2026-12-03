//! Checked 128-bit integer arithmetic (`None` on overflow) and the product facts its proofs use.
use vstd::prelude::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;

verus! {

pub open spec fn i128_ok(x: int) -> bool {
    -0x8000_0000_0000_0000_0000_0000_0000_0000 <= x <= 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff
}

pub fn add_ck(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int + y as int, r is None ==> !i128_ok(x as int + y as int),
    no_unwind
{
    if y >= 0 { if x <= i128::MAX - y { Some(x + y) } else { None } } else { if x >= i128::MIN - y { Some(x + y) } else { None } }
}

pub fn sub_ck(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int - y as int, r is None ==> !i128_ok(x as int - y as int),
    no_unwind
{
    if y >= 0 { if x >= i128::MIN + y { Some(x - y) } else { None } } else { if x <= i128::MAX + y { Some(x - y) } else { None } }
}

pub fn mul_ck(x: i128, y: i128) -> (r: Option<i128>)
    ensures r matches Some(z) ==> z as int == x as int * y as int, r is None ==> !i128_ok(x as int * y as int),
    no_unwind
{
    if x == 0 || y == 0 {
        proof { vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(x as int); vstd::arithmetic::mul::lemma_mul_by_zero_is_zero(y as int); }
        return Some(0);
    }
    // both factors within 64 bits: the product fits without a division check
    if -0x8000_0000_0000_0000i128 < x && x < 0x8000_0000_0000_0000i128 && -0x8000_0000_0000_0000i128 < y
        && y < 0x8000_0000_0000_0000i128 {
        proof {
            lemma_small_prod(x as int, y as int);
        }
        return Some(x * y);
    }
    let ax: u128 = if x >= 0 { x as u128 } else { (-(x + 1)) as u128 + 1 };
    let ay: u128 = if y >= 0 { y as u128 } else { (-(y + 1)) as u128 + 1 };
    let neg = (x < 0) != (y < 0);
    let lim: u128 = if neg { 0x8000_0000_0000_0000_0000_0000_0000_0000u128 } else { 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 };
    if ax > lim / ay {
        proof {
            assert(ax as int * ay as int > lim as int) by (nonlinear_arith)
                requires ax as int > (lim as int) / (ay as int), ay > 0;
            lemma_abs_prod(x as int, y as int);
        }
        return None;
    }
    proof {
        assert(ax as int * ay as int <= lim as int) by (nonlinear_arith)
            requires ax as int <= (lim as int) / (ay as int), ay > 0;
        lemma_abs_prod(x as int, y as int);
    }
    let p: u128 = ax * ay;
    if neg {
        if p == 0x8000_0000_0000_0000_0000_0000_0000_0000u128 {
            Some(i128::MIN)
        } else {
            Some(-(p as i128))
        }
    } else {
        Some(p as i128)
    }
}

pub proof fn lemma_small_prod(x: int, y: int)
    requires
        -0x8000_0000_0000_0000 < x < 0x8000_0000_0000_0000,
        -0x8000_0000_0000_0000 < y < 0x8000_0000_0000_0000,
    ensures
        -0x4000_0000_0000_0000_0000_0000_0000_0000 < x * y < 0x4000_0000_0000_0000_0000_0000_0000_0000,
{
    let b = 0x8000_0000_0000_0000int;
    lemma_abs_prod(x, y);
    assert(abs(x) < b && abs(y) < b);
    assert(abs(x) * abs(y) <= abs(x) * b) by (nonlinear_arith) requires abs(x) >= 0, abs(y) < b;
    assert(abs(x) * b < b * b) by (nonlinear_arith) requires abs(x) < b, b > 0;
    assert(b * b == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (compute);
}

pub proof fn lemma_abs_prod(x: int, y: int)
    ensures
        abs(x * y) == abs(x) * abs(y),
        (x < 0) != (y < 0) && x != 0 && y != 0 ==> x * y < 0,
        (x < 0) == (y < 0) ==> x * y >= 0,
{
    if x >= 0 && y >= 0 {
        assert(x * y >= 0) by (nonlinear_arith) requires x >= 0, y >= 0;
    } else if x < 0 && y >= 0 {
        assert(x * y == -((-x) * y)) by (nonlinear_arith);
        assert((-x) * y >= 0) by (nonlinear_arith) requires -x > 0, y >= 0;
        if y != 0 { assert((-x) * y > 0) by (nonlinear_arith) requires -x > 0, y > 0; }
    } else if x >= 0 && y < 0 {
        assert(x * y == -(x * (-y))) by (nonlinear_arith);
        assert(x * (-y) >= 0) by (nonlinear_arith) requires x >= 0, -y > 0;
        if x != 0 { assert(x * (-y) > 0) by (nonlinear_arith) requires x > 0, -y > 0; }
    } else {
        assert(x * y == (-x) * (-y)) by (nonlinear_arith);
        assert((-x) * (-y) > 0) by (nonlinear_arith) requires -x > 0, -y > 0;
    }
}

pub fn mul_fits(a: usize, b: usize) -> (r: bool)
    ensures r ==> (a as int) * (b as int) <= usize::MAX,
{
    match a.checked_mul(b) {
        Some(_) => true,
        None => false,
    }
}

} // verus!
