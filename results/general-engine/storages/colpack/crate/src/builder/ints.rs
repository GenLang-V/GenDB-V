//! Narrowing of integer and numeric columns (ported from the admitted `narrowpack` builder): whether every value
//! of a whole column fits `i32`, and the column as `i32` when it does.
use vstd::prelude::*;

verus! {

/// Every value of `v` lies in the `i32` range.
pub open spec fn all_i32(v: Seq<i64>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> i32::MIN <= #[trigger] v[i] <= i32::MAX
}

/// Every coefficient of `v` lies in the `i32` range.
pub open spec fn all_i32_wide(v: Seq<i128>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> i32::MIN <= #[trigger] v[i] <= i32::MAX
}

/// Whether every value fits `i32`.
pub fn fits_i32(v: &[i64]) -> (b: bool)
    ensures b == all_i32(v@),
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> i32::MIN <= #[trigger] v@[j] <= i32::MAX,
        decreases n - i,
    {
        let x = v[i];
        if x < i32::MIN as i64 || x > i32::MAX as i64 {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether every coefficient fits `i32`.
pub fn fits_i32_wide(v: &[i128]) -> (b: bool)
    ensures b == all_i32_wide(v@),
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> i32::MIN <= #[trigger] v@[j] <= i32::MAX,
        decreases n - i,
    {
        let x = v[i];
        if x < i32::MIN as i128 || x > i32::MAX as i128 {
            return false;
        }
        i += 1;
    }
    true
}

/// The values of `v`, all in the `i32` range, as `i32`.
pub fn narrow_to_i32(v: &[i64]) -> (r: Vec<i32>)
    requires all_i32(v@),
    ensures
        r@.len() == v@.len(),
        forall|i: int| 0 <= i < v@.len() ==> #[trigger] r@[i] as int == v@[i] as int,
{
    let n = v.len();
    let mut r: Vec<i32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            all_i32(v@),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] as int == v@[j] as int,
        decreases n - i,
    {
        let x = v[i];
        assert(i32::MIN <= v@[i as int] <= i32::MAX);
        r.push(x as i32);
        i += 1;
    }
    r
}

/// The coefficients of `v`, all in the `i32` range, as `i32`.
pub fn narrow_wide_to_i32(v: &[i128]) -> (r: Vec<i32>)
    requires all_i32_wide(v@),
    ensures
        r@.len() == v@.len(),
        forall|i: int| 0 <= i < v@.len() ==> #[trigger] r@[i] as int == v@[i] as int,
{
    let n = v.len();
    let mut r: Vec<i32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == v@.len(),
            i <= n,
            all_i32_wide(v@),
            r@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] r@[j] as int == v@[j] as int,
        decreases n - i,
    {
        let x = v[i];
        assert(i32::MIN <= v@[i as int] <= i32::MAX);
        r.push(x as i32);
        i += 1;
    }
    r
}

} // verus!
