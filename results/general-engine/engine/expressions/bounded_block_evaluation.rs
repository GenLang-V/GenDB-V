//! Tight block evaluation of a compiled numeric expression (`compiled_expressions::NExpr`) over `i64` for the fused scan's fast
//! path (`fused_scan_aggregation::fast_eval`): the expression's value on up to 1024 rows, column-wise into slots of one buffer, with
//! a magnitude bound per slot.
//!
//! Every node returns, besides its values, a bound `m` with `|value| <= m` on all rows of the block (leaves: the
//! largest magnitude of the loaded values, constants: their magnitude). A binary node whose operand bounds keep the
//! result inside `i64` (`ma + mb`, or `ma * mb` for products) runs an unchecked loop over contiguous slots (no
//! per-row test, vectorizable); only a node whose bound may leave `i64` runs the checked loop (an actual overflow
//! fails the block, which the caller then evaluates in `i128`). An `INT8` result check is free in `i64`, an `INT4`
//! check is skipped when the bound is inside its range.
//!
//! Leaves load the rows' column values either through the block's row ids (`dense == false`: slot `t` is row
//! `ids[t]`) or from a contiguous row range (`dense`: slot `t` is row `b0 + t`, a plain vectorizable copy).
//! Meaning: `eslots(e, ids, dense, b0, len, s, base)`: slot `base + t` holds `nx_spec(e, [row of t])`, and
//! `ebound(s, base, len, m)`: every such slot lies in `[-m, m]`.
use vstd::prelude::*;
use crate::spec::int::*;
use crate::agent::expressions::compiled_expressions::{NExpr, nx_spec, nx_wf, NCond};
use crate::agent::relations::tuple_lists::rt;
use crate::agent::expressions::compiled_expressions::bop;
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val};

verus! {

/// The bound of an arbitrary `i64`: `2^63`.
pub const MAG_ANY: i128 = 0x8000_0000_0000_0000;
pub const MAG_I64: i128 = 0x7fff_ffff_ffff_ffff;

pub open spec fn srow(ids: Seq<u32>, dense: bool, b0: int, t: int) -> u32 {
    if dense { (b0 + t) as u32 } else { ids[t] }
}

pub open spec fn eslots(e: NExpr, ids: Seq<u32>, dense: bool, b0: int, len: int, s: Seq<i64>, base: int) -> bool {
    forall|t: int| 0 <= t < len ==> #[trigger] nx_spec(e, rt(srow(ids, dense, b0, t))) == Some(s[base + t] as int)
}

pub open spec fn ebound(s: Seq<i64>, base: int, len: int, m: int) -> bool {
    forall|t: int| 0 <= t < len ==> -m <= #[trigger] s[base + t] <= m
}

pub open spec fn rows_ok(ids: Seq<u32>, dense: bool, b0: int, len: int) -> bool {
    &&& 0 <= len <= 1024
    &&& !dense ==> len <= ids.len()
    &&& dense ==> b0 + len < 0xffff_ffff
}

pub proof fn lemma_mul_mag(x: int, y: int, a: int, b: int)
    requires -a <= x <= a, -b <= y <= b, 0 <= a, 0 <= b,
    ensures -(a * b) <= x * y <= a * b,
{
    let ax = if x >= 0 { x } else { -x };
    let ay = if y >= 0 { y } else { -y };
    assert(ax * ay <= a * b) by (nonlinear_arith) requires 0 <= ax <= a, 0 <= ay <= b;
    assert(ax * ay >= 0) by (nonlinear_arith) requires ax >= 0, ay >= 0;
    assert(x * y == ax * ay || x * y == -(ax * ay)) by (nonlinear_arith)
        requires (ax == x || ax == -x), (ay == y || ay == -y);
}

pub open spec fn obound(op: u8, a: int, b: int) -> int {
    if op == 0 || op == 1 { a + b } else { a * b }
}

proof fn lemma_bop_mag(op: u8, x: int, y: int, a: int, b: int)
    requires -a <= x <= a, -b <= y <= b, 0 <= a, 0 <= b,
    ensures -obound(op, a, b) <= bop(op, x, y) <= obound(op, a, b),
{
    if op != 0 && op != 1 {
        lemma_mul_mag(x, y, a, b);
    }
}

fn obound_exec(op: u8, a: i128, b: i128) -> (r: i128)
    requires 0 <= a <= MAG_ANY, 0 <= b <= MAG_ANY,
    ensures r as int == obound(op, a as int, b as int), r >= 0,
    no_unwind
{
    if op != 0 && op != 1 {
        assert(a * b <= MAG_ANY * MAG_ANY) by (nonlinear_arith) requires 0 <= a <= MAG_ANY, 0 <= b <= MAG_ANY;
        assert(a * b >= 0) by (nonlinear_arith) requires 0 <= a, 0 <= b;
        a * b
    } else {
        a + b
    }
}

// =========================================================================================== leaves

fn mag_of(mn: i64, mx: i64) -> (m: i128)
    ensures 0 <= m <= MAG_ANY, -m <= mn as int || mn as int > mx as int, mx as int <= m || mn as int > mx as int,
        mn as int <= mx as int ==> -m <= mn && mx <= m,
    no_unwind
{
    if mn > mx {
        return 0;
    }
    let a = mx as i128;
    let b = -(mn as i128);
    let m = if a >= b { a } else { b };
    if m < 0 { 0 } else { m }
}

/// `load` of the contiguous rows `b0 .. b0 + len` of an `i32` column: the block's slice of the column, read without
/// per-row tests (`None`: rows beyond the column).
#[verifier::spinoff_prover]
fn load_d32(v: &'static [i32], cl: usize, b0: usize, len: usize, s: &mut Vec<i64>, base: usize) -> (r: Option<i128>)
    requires
        cl == v@.len(),
        base + len <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && b0 + len <= cl
            && forall|t: int| #![trigger final(s)@[base + t]] 0 <= t < len ==> final(s)@[base + t] as int == v@[b0 + t] as int,
    no_unwind
{
    if b0 > cl || len > cl - b0 {
        return None;
    }
    let (h, _) = v.split_at(b0 + len);
    let (_, cs) = h.split_at(b0);
    let ghost s0 = s@;
    let sl = s.len();
    let mut mn: i64 = i64::MAX;
    let mut mx: i64 = i64::MIN;
    let mut t: usize = 0;
    while t < len
        invariant
            cs@ == v@.subrange(b0 as int, (b0 + len) as int), b0 + len <= cl, cl == v@.len(),
            s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), s@.len() == s0.len(), t <= len,
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
            forall|u: int| #![trigger s@[base + u]] 0 <= u < t ==> s@[base + u] as int == v@[b0 + u] as int,
            forall|u: int| 0 <= u < t ==> mn <= #[trigger] s@[base + u] <= mx,
        decreases len - t,
    {
        let x = cs[t] as i64;
        s[base + t] = x;
        mn = if x < mn { x } else { mn };
        mx = if x > mx { x } else { mx };
        t = t + 1;
    }
    let m = mag_of(mn, mx);
    proof {
        assert forall|u: int| 0 <= u < len implies -(m as int) <= #[trigger] s@[base + u] <= m as int by {
            assert(mn <= s@[base + u] <= mx);
        }
    }
    Some(m)
}

#[verifier::spinoff_prover]
fn load_d64(v: &'static [i64], cl: usize, b0: usize, len: usize, s: &mut Vec<i64>, base: usize) -> (r: Option<i128>)
    requires
        cl == v@.len(),
        base + len <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && b0 + len <= cl
            && forall|t: int| #![trigger final(s)@[base + t]] 0 <= t < len ==> final(s)@[base + t] as int == v@[b0 + t] as int,
    no_unwind
{
    if b0 > cl || len > cl - b0 {
        return None;
    }
    let (h, _) = v.split_at(b0 + len);
    let (_, cs) = h.split_at(b0);
    let ghost s0 = s@;
    let sl = s.len();
    let mut mn: i64 = i64::MAX;
    let mut mx: i64 = i64::MIN;
    let mut t: usize = 0;
    while t < len
        invariant
            cs@ == v@.subrange(b0 as int, (b0 + len) as int), b0 + len <= cl, cl == v@.len(),
            s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), s@.len() == s0.len(), t <= len,
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
            forall|u: int| #![trigger s@[base + u]] 0 <= u < t ==> s@[base + u] as int == v@[b0 + u] as int,
            forall|u: int| 0 <= u < t ==> mn <= #[trigger] s@[base + u] <= mx,
        decreases len - t,
    {
        let x = cs[t];
        s[base + t] = x;
        mn = if x < mn { x } else { mn };
        mx = if x > mx { x } else { mx };
        t = t + 1;
    }
    let m = mag_of(mn, mx);
    proof {
        assert forall|u: int| 0 <= u < len implies -(m as int) <= #[trigger] s@[base + u] <= m as int by {
            assert(mn <= s@[base + u] <= mx);
        }
    }
    Some(m)
}

/// Column values of the block's rows into `s[base .. base + len]` and their bound (`None`: a row out of range or a
/// value outside `i64`).
#[verifier::spinoff_prover]
fn load(col: &NCol, cl: usize, ids: &Vec<u32>, dense: bool, b0: usize, len: usize, s: &mut Vec<i64>, base: usize)
    -> (r: Option<i128>)
    requires
        cl == ncol_len(*col),
        rows_ok(ids@, dense, b0 as int, len as int),
        base + len <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && forall|t: int| 0 <= t < len ==> (#[trigger] srow(ids@, dense, b0 as int, t) as int) < cl
                && final(s)@[base + t] as int == ncol_val(*col, srow(ids@, dense, b0 as int, t) as int),
    no_unwind
{
    // a dense block of a 32/64-bit column: one straight pass over the block's slice of the column
    if dense {
        match col {
            NCol::I32(v) => {
                let r = load_d32(*v, cl, b0, len, s, base);
                proof {
                    if r is Some {
                        assert forall|t: int| 0 <= t < len implies (#[trigger] srow(ids@, dense, b0 as int, t) as int) < cl
                            && s@[base + t] as int == ncol_val(*col, srow(ids@, dense, b0 as int, t) as int) by {
                            assert(b0 + t < 0xffff_ffff);
                            assert(srow(ids@, dense, b0 as int, t) as int == b0 + t);
                            assert(s@[base + t] as int == v@[b0 + t] as int);
                        }
                    }
                }
                return r;
            },
            NCol::I64(v) => {
                let r = load_d64(*v, cl, b0, len, s, base);
                proof {
                    if r is Some {
                        assert forall|t: int| 0 <= t < len implies (#[trigger] srow(ids@, dense, b0 as int, t) as int) < cl
                            && s@[base + t] as int == ncol_val(*col, srow(ids@, dense, b0 as int, t) as int) by {
                            assert(b0 + t < 0xffff_ffff);
                            assert(srow(ids@, dense, b0 as int, t) as int == b0 + t);
                            assert(s@[base + t] as int == v@[b0 + t] as int);
                        }
                    }
                }
                return r;
            },
            _ => {},
        }
    }
    let ghost s0 = s@;
    let sl = s.len();
    let il = ids.len();
    let mut mn: i64 = i64::MAX;
    let mut mx: i64 = i64::MIN;
    let mut t: usize = 0;
    match col {
        NCol::I32(v) => {
            let vl = cl;
            if dense && (b0 > vl || len > vl - b0) {
                return None;
            }
            while t < len
                invariant
                    cl == v@.len(), vl == v@.len(), *col == NCol::I32(*v),
                    s0 == old(s)@, sl == s0.len(), il == ids@.len(),
                    rows_ok(ids@, dense, b0 as int, len as int),
                    dense ==> b0 + len <= vl,
                    base + len <= s0.len(),
                    t <= len,
                    s@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                    forall|u: int| 0 <= u < t ==> (#[trigger] srow(ids@, dense, b0 as int, u) as int) < cl
                        && s@[base + u] as int == ncol_val(*col, srow(ids@, dense, b0 as int, u) as int),
                    forall|u: int| 0 <= u < t ==> mn <= #[trigger] s@[base + u] <= mx,
                decreases len - t,
            {
                let id: usize = if dense { b0 + t } else { ids[t] as usize };
                if id >= vl {
                    return None;
                }
                let x = v[id] as i64;
                s[base + t] = x;
                mn = if x < mn { x } else { mn };
                mx = if x > mx { x } else { mx };
                proof {
                    assert(srow(ids@, dense, b0 as int, t as int) as int == id as int);
                }
                t = t + 1;
            }
        },
        NCol::I64(v) => {
            let vl = cl;
            if dense && (b0 > vl || len > vl - b0) {
                return None;
            }
            while t < len
                invariant
                    cl == v@.len(), vl == v@.len(), *col == NCol::I64(*v),
                    s0 == old(s)@, sl == s0.len(), il == ids@.len(),
                    rows_ok(ids@, dense, b0 as int, len as int),
                    dense ==> b0 + len <= vl,
                    base + len <= s0.len(),
                    t <= len,
                    s@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                    forall|u: int| 0 <= u < t ==> (#[trigger] srow(ids@, dense, b0 as int, u) as int) < cl
                        && s@[base + u] as int == ncol_val(*col, srow(ids@, dense, b0 as int, u) as int),
                    forall|u: int| 0 <= u < t ==> mn <= #[trigger] s@[base + u] <= mx,
                decreases len - t,
            {
                let id: usize = if dense { b0 + t } else { ids[t] as usize };
                if id >= vl {
                    return None;
                }
                let x = v[id];
                s[base + t] = x;
                mn = if x < mn { x } else { mn };
                mx = if x > mx { x } else { mx };
                proof {
                    assert(srow(ids@, dense, b0 as int, t as int) as int == id as int);
                }
                t = t + 1;
            }
        },
        NCol::N(v) => {
            let vl = cl;
            while t < len
                invariant
                    cl == v@.len(), vl == v@.len(), *col == NCol::N(*v),
                    s0 == old(s)@, sl == s0.len(), il == ids@.len(),
                    rows_ok(ids@, dense, b0 as int, len as int),
                    base + len <= s0.len(),
                    t <= len,
                    s@.len() == s0.len(),
                    forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                    forall|u: int| 0 <= u < t ==> (#[trigger] srow(ids@, dense, b0 as int, u) as int) < cl
                        && s@[base + u] as int == ncol_val(*col, srow(ids@, dense, b0 as int, u) as int),
                    forall|u: int| 0 <= u < t ==> mn <= #[trigger] s@[base + u] <= mx,
                decreases len - t,
            {
                let id: usize = if dense { b0 + t } else { ids[t] as usize };
                if id >= vl {
                    return None;
                }
                let y = v[id];
                if y < -0x8000_0000_0000_0000i128 || y > 0x7fff_ffff_ffff_ffffi128 {
                    return None;
                }
                let x = y as i64;
                s[base + t] = x;
                mn = if x < mn { x } else { mn };
                mx = if x > mx { x } else { mx };
                proof {
                    assert(srow(ids@, dense, b0 as int, t as int) as int == id as int);
                }
                t = t + 1;
            }
        },
    }
    let m = mag_of(mn, mx);
    proof {
        assert forall|u: int| 0 <= u < len implies -(m as int) <= #[trigger] s@[base + u] <= m as int by {
            assert(mn <= s@[base + u] <= mx);
        }
    }
    Some(m)
}

// =========================================================================================== loops

/// `s[base + t] = s[base + t] op s[base + 1024 + t]` for `t < len`, without tests: the operands' bounds keep every
/// result inside `obound(op, ma, mb) <= i64::MAX`.
#[verifier::spinoff_prover]
fn vv_fast(op: u8, s: &mut Vec<i64>, base: usize, len: usize, Ghost(ma): Ghost<int>, Ghost(mb): Ghost<int>)
    requires
        base + 1024 + len <= old(s)@.len(),
        len <= 1024,
        0 <= ma, 0 <= mb,
        obound(op, ma, mb) <= MAG_I64,
        ebound(old(s)@, base as int, len as int, ma),
        ebound(old(s)@, base + 1024, len as int, mb),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] as int
            == bop(op, old(s)@[base + t] as int, old(s)@[base + 1024 + t] as int),
        ebound(final(s)@, base as int, len as int, obound(op, ma, mb)),
    no_unwind
{
    let ghost s0 = s@;
    let sl = s.len();
    let mut t: usize = 0;
    if op == 0 {
        while t < len
            invariant
                op == 0, s0 == old(s)@, sl == s0.len(), base + 1024 + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, 0 <= mb, obound(op, ma, mb) <= MAG_I64,
                ebound(s0, base as int, len as int, ma), ebound(s0, base + 1024, len as int, mb),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == bop(op, s0[base + u] as int, s0[base + 1024 + u] as int),
                forall|u: int| 0 <= u < t ==> -obound(op, ma, mb) <= #[trigger] s@[base + u] <= obound(op, ma, mb),
            decreases len - t,
        {
            let x = s[base + t];
            let y = s[base + BLK + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
                assert(-mb <= s0[base + 1024 + t] <= mb);
            }
            s[base + t] = x + y;
            t = t + 1;
        }
    } else if op == 1 {
        while t < len
            invariant
                op == 1, s0 == old(s)@, sl == s0.len(), base + 1024 + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, 0 <= mb, obound(op, ma, mb) <= MAG_I64,
                ebound(s0, base as int, len as int, ma), ebound(s0, base + 1024, len as int, mb),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == bop(op, s0[base + u] as int, s0[base + 1024 + u] as int),
                forall|u: int| 0 <= u < t ==> -obound(op, ma, mb) <= #[trigger] s@[base + u] <= obound(op, ma, mb),
            decreases len - t,
        {
            let x = s[base + t];
            let y = s[base + BLK + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
                assert(-mb <= s0[base + 1024 + t] <= mb);
            }
            s[base + t] = x - y;
            t = t + 1;
        }
    } else {
        while t < len
            invariant
                op != 0, op != 1, s0 == old(s)@, sl == s0.len(), base + 1024 + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, 0 <= mb, obound(op, ma, mb) <= MAG_I64,
                ebound(s0, base as int, len as int, ma), ebound(s0, base + 1024, len as int, mb),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == bop(op, s0[base + u] as int, s0[base + 1024 + u] as int),
                forall|u: int| 0 <= u < t ==> -obound(op, ma, mb) <= #[trigger] s@[base + u] <= obound(op, ma, mb),
            decreases len - t,
        {
            let x = s[base + t];
            let y = s[base + BLK + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
                assert(-mb <= s0[base + 1024 + t] <= mb);
                lemma_mul_mag(x as int, y as int, ma, mb);
            }
            s[base + t] = x * y;
            t = t + 1;
        }
    }
    proof {
        assert forall|u: int| 0 <= u < len implies -obound(op, ma, mb) <= #[trigger] s@[base + u] <= obound(op, ma, mb) by {
            assert(-ma <= s0[base + u] <= ma);
            assert(-mb <= s0[base + 1024 + u] <= mb);
            lemma_bop_mag(op, s0[base + u] as int, s0[base + 1024 + u] as int, ma, mb);
        }
    }
}

pub open spec fn cop(op: u8, c: int, x: int, cfirst: bool) -> int {
    if cfirst { bop(op, c, x) } else { bop(op, x, c) }
}

/// `s[base + t] = c op s[base + t]` (`cfirst`) or `s[base + t] op c` for `t < len`, without tests: the bounds keep
/// every result inside `obound(op, ma, |c|) <= i64::MAX`.
#[verifier::spinoff_prover]
fn vc_fast(op: u8, s: &mut Vec<i64>, base: usize, len: usize, c: i64, cfirst: bool, Ghost(ma): Ghost<int>,
    Ghost(mc): Ghost<int>)
    requires
        base + len <= old(s)@.len(),
        len <= 1024,
        0 <= ma,
        mc == if c >= 0 { c as int } else { -(c as int) },
        obound(op, ma, mc) <= MAG_I64,
        ebound(old(s)@, base as int, len as int, ma),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] as int == cop(op, c as int, old(s)@[base + t] as int, cfirst),
        ebound(final(s)@, base as int, len as int, obound(op, ma, mc)),
    no_unwind
{
    let ghost s0 = s@;
    let sl = s.len();
    let mut t: usize = 0;
    if op == 0 {
        while t < len
            invariant
                op == 0, s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, mc == if c >= 0 { c as int } else { -(c as int) }, obound(op, ma, mc) <= MAG_I64,
                ebound(s0, base as int, len as int, ma),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == cop(op, c as int, s0[base + u] as int, cfirst),
            decreases len - t,
        {
            let x = s[base + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
            }
            s[base + t] = x + c;
            t = t + 1;
        }
    } else if op == 1 && !cfirst {
        while t < len
            invariant
                op == 1, !cfirst, s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, mc == if c >= 0 { c as int } else { -(c as int) }, obound(op, ma, mc) <= MAG_I64,
                ebound(s0, base as int, len as int, ma),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == cop(op, c as int, s0[base + u] as int, cfirst),
            decreases len - t,
        {
            let x = s[base + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
            }
            s[base + t] = x - c;
            t = t + 1;
        }
    } else if op == 1 {
        while t < len
            invariant
                op == 1, cfirst, s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, mc == if c >= 0 { c as int } else { -(c as int) }, obound(op, ma, mc) <= MAG_I64,
                ebound(s0, base as int, len as int, ma),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == cop(op, c as int, s0[base + u] as int, cfirst),
            decreases len - t,
        {
            let x = s[base + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
            }
            s[base + t] = c - x;
            t = t + 1;
        }
    } else {
        while t < len
            invariant
                op != 0, op != 1, s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), len <= 1024, t <= len,
                0 <= ma, mc == if c >= 0 { c as int } else { -(c as int) }, obound(op, ma, mc) <= MAG_I64,
                ebound(s0, base as int, len as int, ma),
                s@.len() == s0.len(),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
                forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int == cop(op, c as int, s0[base + u] as int, cfirst),
            decreases len - t,
        {
            let x = s[base + t];
            proof {
                assert(-ma <= s0[base + t] <= ma);
                lemma_mul_mag(x as int, c as int, ma, mc);
                assert(c as int * x as int == x as int * c as int) by (nonlinear_arith);
            }
            s[base + t] = x * c;
            t = t + 1;
        }
    }
    proof {
        assert forall|u: int| 0 <= u < len implies -obound(op, ma, mc) <= #[trigger] s@[base + u] <= obound(op, ma, mc) by {
            let x = s0[base + u] as int;
            assert(-ma <= x <= ma);
            lemma_bop_mag(op, x, c as int, ma, mc);
            if cfirst {
                lemma_bop_mag(op, c as int, x, mc, ma);
                assert(mc * ma == ma * mc) by (nonlinear_arith);
            }
        }
    }
}

#[inline(always)]
pub fn bop_ck(op: u8, x: i64, y: i64) -> (r: Option<i64>)
    ensures r matches Some(z) ==> z as int == bop(op, x as int, y as int),
    no_unwind
{
    if op == 0 {
        x.checked_add(y)
    } else if op == 1 {
        x.checked_sub(y)
    } else {
        x.checked_mul(y)
    }
}

/// `s[base + t] = s[base + t] op s[base + off + t]` (`off > 0`), or `s[base + t] = c op s[base + t]` / `s[base + t]
/// op c` (`off == 0`: constant `c`), with an overflow test per row (`false`: an overflow).
fn ck_loop(op: u8, s: &mut Vec<i64>, base: usize, len: usize, off: usize, c: i64, cfirst: bool) -> (ok: bool)
    requires base + off + len <= old(s)@.len(), len <= 1024, off == 0 || off == 1024,
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        ok && off > 0 ==> forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] as int
            == bop(op, old(s)@[base + t] as int, old(s)@[base + 1024 + t] as int),
        ok && off == 0 ==> forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] as int
            == cop(op, c as int, old(s)@[base + t] as int, cfirst),
    no_unwind
{
    let ghost s0 = s@;
    let sl = s.len();
    let mut t: usize = 0;
    while t < len
        invariant
            s0 == old(s)@, sl == s0.len(), base + off + len <= s0.len(), len <= 1024, t <= len,
            off == 0 || off == 1024,
            s@.len() == s0.len(),
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
            off > 0 ==> forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int
                == bop(op, s0[base + u] as int, s0[base + 1024 + u] as int),
            off == 0 ==> forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] as int
                == cop(op, c as int, s0[base + u] as int, cfirst),
        decreases len - t,
    {
        let x = s[base + t];
        let r = if off > 0 {
            let y = s[base + off + t];
            bop_ck(op, x, y)
        } else if cfirst {
            bop_ck(op, c, x)
        } else {
            bop_ck(op, x, c)
        };
        match r {
            Some(z) => {
                s[base + t] = z;
            },
            None => {
                return false;
            },
        }
        t = t + 1;
    }
    true
}

pub fn fill(s: &mut Vec<i64>, base: usize, len: usize, c: i64)
    requires base + len <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] == c,
    no_unwind
{
    let ghost s0 = s@;
    let sl = s.len();
    let mut t: usize = 0;
    while t < len
        invariant
            s0 == old(s)@, sl == s0.len(), base + len <= s0.len(), t <= len,
            s@.len() == s0.len(),
            forall|x: int| 0 <= x < s0.len() && !(base <= x < base + t) ==> #[trigger] s@[x] == s0[x],
            forall|u: int| 0 <= u < t ==> #[trigger] s@[base + u] == c,
        decreases len - t,
    {
        s[base + t] = c;
        t = t + 1;
    }
}

fn kind_loop(kind: IntKind, s: &Vec<i64>, base: usize, len: usize) -> (ok: bool)
    requires base + len <= s@.len(),
    ensures ok ==> forall|t: int| 0 <= t < len ==> int_in_range(kind, #[trigger] s@[base + t] as int),
    no_unwind
{
    let sl = s.len();
    let mut t: usize = 0;
    while t < len
        invariant
            sl == s@.len(), base + len <= s@.len(), t <= len,
            forall|u: int| 0 <= u < t ==> int_in_range(kind, #[trigger] s@[base + u] as int),
        decreases len - t,
    {
        let x = s[base + t];
        let ok = match kind {
            IntKind::Int4 => -0x8000_0000i64 <= x && x <= 0x7fff_ffffi64,
            IntKind::Int8 => true,
        };
        if !ok {
            return false;
        }
        t = t + 1;
    }
    true
}

// =========================================================================================== evaluation

/// The constant value of an expression without columns (`None`: another form, or outside `i64`).
pub fn cval(e: &NExpr) -> (r: Option<i64>)
    ensures r matches Some(k) ==> forall|tup: Seq<u32>| #[trigger] nx_spec(*e, tup) == Some(k as int),
    decreases e,
    no_unwind
{
    match e {
        NExpr::Const(c) => {
            if *c < -0x8000_0000_0000_0000i128 || *c > 0x7fff_ffff_ffff_ffffi128 {
                return None;
            }
            Some(*c as i64)
        },
        NExpr::Scale(a, f) => {
            let k = cval(a)?;
            if *f < -0x8000_0000_0000_0000i128 || *f > 0x7fff_ffff_ffff_ffffi128 {
                return None;
            }
            let r = k.checked_mul(*f as i64)?;
            proof {
                assert forall|tup: Seq<u32>| #[trigger] nx_spec(*e, tup) == Some(r as int) by {
                    assert(nx_spec(**a, tup) == Some(k as int));
                }
            }
            Some(r)
        },
        NExpr::Neg(a) => {
            let k = cval(a)?;
            let r = 0i64.checked_sub(k)?;
            proof {
                assert forall|tup: Seq<u32>| #[trigger] nx_spec(*e, tup) == Some(r as int) by {
                    assert(nx_spec(**a, tup) == Some(k as int));
                }
            }
            Some(r)
        },
        _ => None,
    }
}

fn cmag(c: i64) -> (m: i128)
    ensures m as int == if c >= 0 { c as int } else { -(c as int) }, 0 <= m <= MAG_ANY,
    no_unwind
{
    if c >= 0 { c as i128 } else { -(c as i128) }
}

/// `x op c` / `c op x` applied to the slot of an operand evaluated with bound `ma`: unchecked when the bound allows,
/// else checked (`None`: an overflow); returns the result's bound.
fn apply_c(op: u8, s: &mut Vec<i64>, base: usize, len: usize, c: i64, cfirst: bool, ma: i128) -> (r: Option<i128>)
    requires base + len <= old(s)@.len(), len <= 1024, 0 <= ma <= MAG_ANY, ebound(old(s)@, base as int, len as int, ma as int),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < old(s)@.len() && !(base <= x < base + len) ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && forall|t: int| 0 <= t < len ==> #[trigger] final(s)@[base + t] as int == cop(op, c as int, old(s)@[base + t] as int, cfirst),
    no_unwind
{
    let mc = cmag(c);
    let rb = obound_exec(op, ma, mc);
    if rb <= MAG_I64 {
        vc_fast(op, s, base, len, c, cfirst, Ghost(ma as int), Ghost(mc as int));
        Some(rb)
    } else {
        if !ck_loop(op, s, base, len, 0, c, cfirst) {
            return None;
        }
        proof {
            assert forall|t: int| 0 <= t < len implies -(MAG_ANY as int) <= #[trigger] s@[base + t] <= MAG_ANY as int by {}
        }
        Some(MAG_ANY)
    }
}

/// The value of `e` on the block's rows, column-wise in `i64` into `s[base .. base + len]` (the slots below `base`
/// kept), and a bound of its magnitude (`None`: a row without the value, an overflow, or a column of another input).
#[verifier::spinoff_prover]
pub fn eval64(e: &NExpr, ids: &Vec<u32>, dense: bool, b0: usize, len: usize, s: &mut Vec<i64>, base: usize)
    -> (r: Option<i128>)
    requires
        nx_wf(*e),
        rows_ok(ids@, dense, b0 as int, len as int),
        base + nx_span(*e) <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < base ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && eslots(*e, ids@, dense, b0 as int, len as int, final(s)@, base as int),
    decreases e, 1int,
    no_unwind
{
    proof {
        lemma_span_ge(*e);
    }
    match e {
        NExpr::Col { k, col, len: cl } => {
            if *k != 0 {
                return None;
            }
            let r = load(col, *cl, ids, dense, b0, len, s, base);
            proof {
                if r is Some {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        let x = srow(ids@, dense, b0 as int, t);
                        assert(rt(x)[0] == x);
                        assert((x as int) < *cl);
                    }
                }
            }
            r
        },
        NExpr::Const(c) => {
            if *c < -0x8000_0000_0000_0000i128 || *c > 0x7fff_ffff_ffff_ffffi128 {
                return None;
            }
            let k = *c as i64;
            fill(s, base, len, k);
            let m = cmag(k);
            proof {
                assert forall|t: int| 0 <= t < len implies -(m as int) <= #[trigger] s@[base + t] <= m as int by {
                    assert(s@[base + t] == k);
                }
            }
            Some(m)
        },
        NExpr::Add(a, c) => bin64(e, 0, a, c, ids, dense, b0, len, s, base),
        NExpr::Sub(a, c) => bin64(e, 1, a, c, ids, dense, b0, len, s, base),
        NExpr::Mul(a, c) => bin64(e, 2, a, c, ids, dense, b0, len, s, base),
        NExpr::Neg(a) => {
            let ma = eval64(a, ids, dense, b0, len, s, base)?;
            let ghost s1 = s@;
            let r = apply_c(1, s, base, len, 0, true, ma);
            proof {
                if r is Some {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        assert(nx_spec(**a, rt(srow(ids@, dense, b0 as int, t))) == Some(s1[base + t] as int));
                        assert(s@[base + t] as int == cop(1, 0, s1[base + t] as int, true));
                    }
                }
            }
            r
        },
        NExpr::Scale(a, f) => {
            let ma = eval64(a, ids, dense, b0, len, s, base)?;
            let ghost s1 = s@;
            if *f == 1 {
                proof {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        let x = s1[base + t] as int;
                        assert(nx_spec(**a, rt(srow(ids@, dense, b0 as int, t))) == Some(x));
                        assert(x * (*f as int) == x) by (nonlinear_arith) requires *f == 1;
                    }
                }
                return Some(ma);
            }
            if *f < -0x8000_0000_0000_0000i128 || *f > 0x7fff_ffff_ffff_ffffi128 {
                return None;
            }
            let r = apply_c(2, s, base, len, *f as i64, false, ma);
            proof {
                if r is Some {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        assert(nx_spec(**a, rt(srow(ids@, dense, b0 as int, t))) == Some(s1[base + t] as int));
                        assert(s@[base + t] as int == bop(2, s1[base + t] as int, *f as int));
                    }
                }
            }
            r
        },
        NExpr::IntCheck(a, kind) => {
            let ma = eval64(a, ids, dense, b0, len, s, base)?;
            // INT8 holds every i64; INT4 holds the block when its bound is inside INT4
            let free = match kind {
                IntKind::Int4 => ma <= 0x7fff_ffffi128,
                IntKind::Int8 => true,
            };
            if !free {
                if !kind_loop(*kind, s, base, len) {
                    return None;
                }
            }
            proof {
                assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                    == Some(s@[base + t] as int) by {
                    assert(nx_spec(**a, rt(srow(ids@, dense, b0 as int, t))) == Some(s@[base + t] as int));
                    assert(-ma <= s@[base + t] <= ma);
                    assert(int_in_range(*kind, s@[base + t] as int));
                }
            }
            Some(ma)
        },
    }
}

/// The binary node `e = a op c`: a constant operand applied in place, else the operands in this slot and the one
/// above it.
#[verifier::spinoff_prover]
fn bin64(e: &NExpr, op: u8, a: &NExpr, c: &NExpr, ids: &Vec<u32>, dense: bool, b0: usize, len: usize,
    s: &mut Vec<i64>, base: usize) -> (r: Option<i128>)
    requires
        crate::agent::expressions::compiled_expressions::bin_of(*e, op, *a, *c),
        nx_wf(*e),
        rows_ok(ids@, dense, b0 as int, len as int),
        base + nx_span(*e) <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < base ==> #[trigger] final(s)@[x] == old(s)@[x],
        r matches Some(m) ==> 0 <= m <= MAG_ANY && ebound(final(s)@, base as int, len as int, m as int)
            && eslots(*e, ids@, dense, b0 as int, len as int, final(s)@, base as int),
    decreases e, 0int,
    no_unwind
{
    let _sl = s.len();
    proof {
        lemma_span_ge(*a);
        lemma_span_ge(*c);
        assert(nx_wf(*a) && nx_wf(*c));
        assert(nx_span(*a) + 1024 <= nx_span(*e));
        assert(nx_span(*c) + 1024 <= nx_span(*e));
    }
    match cval(c) {
        Some(k) => {
            let ma = eval64(a, ids, dense, b0, len, s, base)?;
            let ghost s1 = s@;
            let r = apply_c(op, s, base, len, k, false, ma);
            proof {
                if r is Some {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        let tup = rt(srow(ids@, dense, b0 as int, t));
                        assert(nx_spec(*a, tup) == Some(s1[base + t] as int));
                        assert(nx_spec(*c, tup) == Some(k as int));
                    }
                }
            }
            return r;
        },
        None => {},
    }
    match cval(a) {
        Some(k) => {
            let mc = eval64(c, ids, dense, b0, len, s, base)?;
            let ghost s1 = s@;
            let r = apply_c(op, s, base, len, k, true, mc);
            proof {
                if r is Some {
                    assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
                        == Some(s@[base + t] as int) by {
                        let tup = rt(srow(ids@, dense, b0 as int, t));
                        assert(nx_spec(*c, tup) == Some(s1[base + t] as int));
                        assert(nx_spec(*a, tup) == Some(k as int));
                    }
                }
            }
            return r;
        },
        None => {},
    }
    let ma = eval64(a, ids, dense, b0, len, s, base)?;
    let ghost s1 = s@;
    let mb = eval64(c, ids, dense, b0, len, s, base + BLK)?;
    let ghost s2 = s@;
    proof {
        assert forall|t: int| 0 <= t < len implies -(ma as int) <= #[trigger] s2[base + t] <= ma as int by {
            assert(s2[base + t] == s1[base + t]);
        }
    }
    let rb = obound_exec(op, ma, mb);
    let m = if rb <= MAG_I64 {
        vv_fast(op, s, base, len, Ghost(ma as int), Ghost(mb as int));
        rb
    } else {
        if !ck_loop(op, s, base, len, BLK, 0, false) {
            return None;
        }
        proof {
            assert forall|t: int| 0 <= t < len implies -(MAG_ANY as int) <= #[trigger] s@[base + t] <= MAG_ANY as int by {}
        }
        MAG_ANY
    };
    proof {
        assert forall|t: int| 0 <= t < len implies #[trigger] nx_spec(*e, rt(srow(ids@, dense, b0 as int, t)))
            == Some(s@[base + t] as int) by {
            let tup = rt(srow(ids@, dense, b0 as int, t));
            assert(nx_spec(*a, tup) == Some(s1[base + t] as int));
            assert(nx_spec(*c, tup) == Some(s2[base + 1024 + t] as int));
            assert(s2[base + t] == s1[base + t]);
            assert(s@[base + t] as int == bop(op, s2[base + t] as int, s2[base + 1024 + t] as int));
        }
    }
    Some(m)
}

/// `eval64` over the rows `ids[0 .. len]` (gathered), stated per row: slot `base + i` holds `e` on row `ids[i]`
/// (`false`: a row without the value or an overflow).
pub fn eval_rows(e: &NExpr, ids: &Vec<u32>, len: usize, s: &mut Vec<i64>, base: usize) -> (ok: bool)
    requires
        nx_wf(*e),
        len <= 1024,
        len <= ids@.len(),
        base + nx_span(*e) <= old(s)@.len(),
    ensures
        final(s)@.len() == old(s)@.len(),
        forall|x: int| 0 <= x < base ==> #[trigger] final(s)@[x] == old(s)@[x],
        ok ==> forall|i: int| 0 <= i < len ==> #[trigger] nx_spec(*e, rt(ids@[i])) == Some(final(s)@[base + i] as int),
    no_unwind
{
    let r = eval64(e, ids, false, 0, len, s, base);
    proof {
        if r is Some {
            assert forall|i: int| 0 <= i < len implies #[trigger] nx_spec(*e, rt(ids@[i])) == Some(s@[base + i] as int) by {
                assert(srow(ids@, false, 0, i) == ids@[i]);
            }
        }
    }
    r.is_some()
}

/// Tuples per block of the column-at-a-time evaluation (the specs write it as the literal 1024).
pub const BLK: usize = 1024;

pub open spec fn max2(x: int, y: int) -> int {
    if x >= y { x } else { y }
}

/// The stack a compiled expression needs when evaluated block-wise: one block slot, one more per pending operand.
pub open spec fn nx_span(e: NExpr) -> int
    decreases e,
{
    match e {
        NExpr::Col { k, col, len } => 1024,
        NExpr::Const(_) => 1024,
        NExpr::Add(a, b) => 1024 + max2(nx_span(*a), nx_span(*b)),
        NExpr::Sub(a, b) => 1024 + max2(nx_span(*a), nx_span(*b)),
        NExpr::Mul(a, b) => 1024 + max2(nx_span(*a), nx_span(*b)),
        NExpr::Neg(a) => nx_span(*a),
        NExpr::Scale(a, _) => nx_span(*a),
        NExpr::IntCheck(a, _) => nx_span(*a),
    }
}

pub proof fn lemma_span_ge(e: NExpr)
    ensures nx_span(e) >= 1024,
    decreases e,
{
    match e {
        NExpr::Add(a, c) => { lemma_span_ge(*a); lemma_span_ge(*c); },
        NExpr::Sub(a, c) => { lemma_span_ge(*a); lemma_span_ge(*c); },
        NExpr::Mul(a, c) => { lemma_span_ge(*a); lemma_span_ge(*c); },
        NExpr::Neg(a) => { lemma_span_ge(*a); },
        NExpr::Scale(a, _) => { lemma_span_ge(*a); },
        NExpr::IntCheck(a, _) => { lemma_span_ge(*a); },
        _ => {},
    }
}

/// Largest stack need of a tree, in blocks.
pub const MAX_SPAN: usize = 64;

/// The stack need of a compiled tree, in blocks.
pub open spec fn nspan(e: NExpr) -> nat
    decreases e,
{
    match e {
        NExpr::Col { .. } | NExpr::Const(_) => 1,
        NExpr::Add(a, b) | NExpr::Sub(a, b) | NExpr::Mul(a, b) => {
            let x = nspan(*a);
            let y = 1 + nspan(*b);
            if x >= y { x } else { y }
        },
        NExpr::Neg(a) | NExpr::Scale(a, _) | NExpr::IntCheck(a, _) => nspan(*a),
    }
}

/// The stack need of a compiled condition, in blocks.
pub open spec fn cspan(c: NCond) -> nat
    decreases c,
{
    match c {
        NCond::Const(_) | NCond::Codes { .. } | NCond::Txt { .. } => 1,
        NCond::Cmp { op, a, b } => {
            let x = nspan(a);
            let y = 1 + nspan(b);
            if x >= y { x } else { y }
        },
        NCond::And(a, b) | NCond::Or(a, b) => {
            let x = cspan(*a);
            let y = 1 + cspan(*b);
            if x >= y { x } else { y }
        },
        NCond::Not(a) => cspan(*a),
    }
}

} // verus!
