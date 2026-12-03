//! Block evaluation of compiled expressions: a compiled tree (`compiled_expressions::NExpr`), condition (`NCond`) or CASE value
//! (`AExpr`) evaluated over a block of `len` consecutive tuples of an id list at once, one node at a time into slots
//! of a preallocated stack (`stk[base .. base + len]` holds a node's values; a binary node evaluates its right operand
//! one block higher, so a tree needs `span` blocks). Loops over a block are tight and independent per tuple (no
//! per-tuple tree walk), which is what makes the worker evaluation fast. A block either gets every value or fails as a
//! whole (`false`: some tuple has no value), exactly as the row-at-a-time evaluation would fail on that tuple.
//!
//! `bslots`, `cslots` and `aslots` state that the slots hold `nx_spec`, `nc_spec` and the aligned `ax_spec` of every
//! tuple of the block; slots below `base` are never written.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::int::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::expressions::compiled_expressions::{
    NExpr, nx_spec, nx_wf, NCond, nc_spec, TPred, flat_text, bytes_fit, tp_wf, tp_spec, txt_bounds_nu, range_eq_nu,
    nc_wf, AExpr, ax_spec, ax_wf, ax_typed, NTy, year_nu
};
use crate::agent::expressions::text::literal_like_matcher::like_range;
use crate::agent::expressions::bounded_block_evaluation::{lemma_mul_mag, obound, MAX_SPAN, cspan, nspan};
use crate::agent::support::checked_arithmetic::{add_ck, i128_ok, mul_ck, sub_ck};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};
use crate::agent::expressions::compiled_expressions::{bop, bin_of};
use crate::agent::expressions::key_expressions::{KFn, kf_int, kf_wf, tscale, case_from};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len};

verus! {

pub const BW: usize = 0x100;

/// Extra capacity of a worker's scratch buffer: buffers that tasks write per tuple are allocated with room past
/// their length, so two tasks' small buffers never share a cache line (no false sharing between workers).
pub const PAD: usize = 64;

/// `n` copies of `x` in an allocation of `n + PAD` elements (on the calling thread).
pub fn padded<T: Copy>(n: usize, x: T) -> (v: Vec<T>)
    ensures v@ == Seq::new(n as nat, |_i: int| x),
{
    let cap = if n <= usize::MAX - PAD { n + PAD } else { n };
    let mut v: Vec<T> = Vec::with_capacity(cap);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            v@ == Seq::new(i as nat, |_i: int| x),
        decreases n - i,
    {
        v.push(x);
        i = i + 1;
        proof {
            assert(v@ =~= Seq::new(i as nat, |_i: int| x));
        }
    }
    v
}

pub open spec fn bt(iv: Seq<Vec<u32>>, b: int, i: int) -> Seq<u32> {
    ids_tuple(iv, b + i)
}

/// `n` zeros of a large buffer in one zeroed allocation (no per-element fill); small buffers are `padded`.
pub fn zeros_u32(n: usize) -> (v: Vec<u32>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0u32),
{
    if n < 0x1000 {
        return padded(n, 0u32);
    }
    let v: Vec<u32> = vec![0u32; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0u32 by {
            assert(vstd::pervasive::cloned::<u32>(0u32, v@[i]));
        }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0u32));
    }
    v
}

/// `n` zeros of a large buffer in one zeroed allocation (small buffers are `padded`).
pub fn zeros_i64(n: usize) -> (v: Vec<i64>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0i64),
{
    if n < 0x1000 {
        return padded(n, 0i64);
    }
    let v: Vec<i64> = vec![0i64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0i64 by {
            assert(vstd::pervasive::cloned::<i64>(0i64, v@[i]));
        }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0i64));
    }
    v
}

/// `n` zeros of a large buffer in one zeroed allocation (small buffers are `padded`).
pub fn zeros_usize(n: usize) -> (v: Vec<usize>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0usize),
{
    if n < 0x1000 {
        return padded(n, 0usize);
    }
    let v: Vec<usize> = vec![0usize; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0usize by {
            assert(vstd::pervasive::cloned::<usize>(0usize, v@[i]));
        }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0usize));
    }
    v
}

pub proof fn lemma_nspan_pos(e: NExpr)
    ensures nspan(e) >= 1,
    decreases e,
{
    match e {
        NExpr::Col { .. } | NExpr::Const(_) => {},
        NExpr::Add(a, b) | NExpr::Sub(a, b) | NExpr::Mul(a, b) => { lemma_nspan_pos(*a); },
        NExpr::Neg(a) | NExpr::Scale(a, _) | NExpr::IntCheck(a, _) => { lemma_nspan_pos(*a); },
    }
}

pub fn nx_span(e: &NExpr) -> (r: Option<usize>)
    ensures r matches Some(s) ==> s == nspan(*e) && s <= MAX_SPAN,
    decreases e,
{
    match e {
        NExpr::Col { .. } | NExpr::Const(_) => Some(1),
        NExpr::Add(a, b) | NExpr::Sub(a, b) | NExpr::Mul(a, b) => {
            let x = nx_span(a)?;
            let y = nx_span(b)?;
            let y1 = y + 1;
            let s = if x >= y1 { x } else { y1 };
            if s > MAX_SPAN { None } else { Some(s) }
        },
        NExpr::Neg(a) | NExpr::Scale(a, _) | NExpr::IntCheck(a, _) => nx_span(a),
    }
}

pub open spec fn bslots(e: NExpr, iv: Seq<Vec<u32>>, b: int, len: int, s: Seq<i128>, base: int) -> bool {
    forall|i: int| 0 <= i < len ==> nx_spec(e, bt(iv, b, i)) == Some(#[trigger] s[base + i] as int)
}

proof fn lemma_bin_room(sa: nat, sb: nat, s: nat, base: int, len: int, cap: int)
    requires s == (if sa >= 1 + sb { sa } else { 1 + sb }), base + s * len <= cap, len >= 0, base >= 0, sb >= 1,
    ensures base + sa * len <= cap, base + len + sb * len <= cap, sb * len >= 0, sa * len >= 0, base + len <= cap,
        base + 2 * len <= cap,
{
    assert(sb * len >= len) by (nonlinear_arith) requires sb >= 1, len >= 0;
    assert(sb * len >= 0) by (nonlinear_arith) requires len >= 0;
    assert(sa * len >= 0) by (nonlinear_arith) requires len >= 0;
    assert(sa * len <= s * len) by (nonlinear_arith) requires sa <= s, len >= 0;
    assert((1 + sb) * len <= s * len) by (nonlinear_arith) requires 1 + sb <= s, len >= 0;
    assert((1 + sb) * len == len + sb * len) by (nonlinear_arith);
}

// ------------------------------------------------------------------------------------------- bounded evaluation
//
// Every node returns, besides its slots, a magnitude bound `m` (`|value| <= m` on every tuple of the block): leaves
// the largest magnitude of the gathered values, constants their magnitude. A node whose operand bounds keep every
// result inside `i128` runs an unchecked loop (no per-tuple test; products of operands inside `i64` are one 64x64
// multiplication); only a node whose bound may leave the representation runs the checked loop.

/// The bound of an arbitrary `i128`: `2^127`.
pub const MB_ALL: u128 = 0x8000_0000_0000_0000_0000_0000_0000_0000;
pub const MB_I64: u128 = 0x7fff_ffff_ffff_ffff;
pub const MB_I128: u128 = 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;

pub open spec fn mbound(s: Seq<i128>, base: int, len: int, m: int) -> bool {
    forall|i: int| 0 <= i < len ==> -m <= #[trigger] s[base + i] <= m
}

fn mag1(x: i128) -> (m: u128)
    ensures m as int == (if x >= 0 { x as int } else { -(x as int) }), m <= MB_ALL,
    no_unwind
{
    if x >= 0 { x as u128 } else { ((-(x + 1)) as u128) + 1 }
}

fn mag2(mn: i128, mx: i128) -> (m: u128)
    ensures m <= MB_ALL, -(m as int) <= mn as int, mx as int <= m as int,
    no_unwind
{
    let a = mag1(mn);
    let c = mag1(mx);
    if a >= c { a } else { c }
}

proof fn lemma_mul64(x: int, y: int, a: int, c: int)
    requires -a <= x <= a, -c <= y <= c, 0 <= a <= MB_I64, 0 <= c <= MB_I64,
    ensures -(a * c) <= x * y <= a * c, a * c <= MB_I64 * MB_I64, MB_I64 * MB_I64 < MB_I128,
{
    lemma_mul_mag(x, y, a, c);
    assert(a * c <= MB_I64 * MB_I64) by (nonlinear_arith) requires 0 <= a <= MB_I64, 0 <= c <= MB_I64;
    assert(MB_I64 * MB_I64 < MB_I128) by (compute);
}

/// Gather column `col` (`cl` rows) of input `k` at the block's ids into `stk[base ..]`, with a bound of the values.
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
fn gather_m(k: usize, col: &NCol, cl: usize, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>,
    base: usize) -> (r: Option<u128>)
    requires
        ncol_len(*col) == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        r matches Some(m) ==> m <= MB_ALL
            && bslots(NExpr::Col { k, col: *col, len: cl }, ids@, b as int, len as int, final(stk)@, base as int)
            && mbound(final(stk)@, base as int, len as int, m as int),
    no_unwind
{
    let ghost e = NExpr::Col { k, col: *col, len: cl };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return None;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut mn: i128 = i128::MAX;
    let mut mx: i128 = i128::MIN;
    let mut i: usize = 0;
    match col {
        NCol::I32(c) => {
            while i < len
                invariant
                    ncol_len(*col) == cl,
                    *col == NCol::I32(*c),
                    k < ids@.len(),
                    l@ == ids@[k as int]@,
                    l@.len() == n,
                    b + len <= n,
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                    forall|q: int| 0 <= q < i ==> mn <= #[trigger] stk@[base + q] <= mx,
                decreases len - i,
            {
                let id = l[b + i] as usize;
                if id >= cl {
                    return None;
                }
                let v = c[id] as i128;
                let ghost before = stk@;
                stk[base + i] = v;
                mn = if v < mn { v } else { mn };
                mx = if v > mx { v } else { mx };
                proof {
                    let t = bt(ids@, b as int, i as int);
                    assert(t[k as int] == ids@[k as int]@[b + i]);
                    assert(nx_spec(e, t) == Some(v as int));
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && mn <= stk@[base + q] <= mx by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
        },
        NCol::I64(c) => {
            while i < len
                invariant
                    ncol_len(*col) == cl,
                    *col == NCol::I64(*c),
                    k < ids@.len(),
                    l@ == ids@[k as int]@,
                    l@.len() == n,
                    b + len <= n,
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                    forall|q: int| 0 <= q < i ==> mn <= #[trigger] stk@[base + q] <= mx,
                decreases len - i,
            {
                let id = l[b + i] as usize;
                if id >= cl {
                    return None;
                }
                let v = c[id] as i128;
                let ghost before = stk@;
                stk[base + i] = v;
                mn = if v < mn { v } else { mn };
                mx = if v > mx { v } else { mx };
                proof {
                    let t = bt(ids@, b as int, i as int);
                    assert(t[k as int] == ids@[k as int]@[b + i]);
                    assert(nx_spec(e, t) == Some(v as int));
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && mn <= stk@[base + q] <= mx by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
        },
        NCol::N(c) => {
            while i < len
                invariant
                    ncol_len(*col) == cl,
                    *col == NCol::N(*c),
                    k < ids@.len(),
                    l@ == ids@[k as int]@,
                    l@.len() == n,
                    b + len <= n,
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                    forall|q: int| 0 <= q < i ==> mn <= #[trigger] stk@[base + q] <= mx,
                decreases len - i,
            {
                let id = l[b + i] as usize;
                if id >= cl {
                    return None;
                }
                let v = c[id];
                let ghost before = stk@;
                stk[base + i] = v;
                mn = if v < mn { v } else { mn };
                mx = if v > mx { v } else { mx };
                proof {
                    let t = bt(ids@, b as int, i as int);
                    assert(t[k as int] == ids@[k as int]@[b + i]);
                    assert(nx_spec(e, t) == Some(v as int));
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && mn <= stk@[base + q] <= mx by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
        },
    }
    let m = mag2(mn, mx);
    proof {
        assert forall|q: int| 0 <= q < len implies -(m as int) <= #[trigger] stk@[base + q] <= m as int by {
            assert(mn <= stk@[base + q] <= mx);
        }
    }
    Some(m)
}

pub open spec fn bfast(op: u8, ma: int, mb: int) -> bool {
    if op == 0 || op == 1 { ma + mb <= MB_I128 } else { ma <= MB_I64 && mb <= MB_I64 }
}

/// `stk[base + q] = stk[base + q] op stk[base + len + q]` for `q < len`: unchecked when `fast` (`bfast` holds),
/// else with an overflow test per tuple (`false`: an overflow).
#[verifier::spinoff_prover]
fn bin_loop(op: u8, stk: &mut Vec<i128>, base: usize, len: usize, fast: bool, Ghost(ma): Ghost<int>, Ghost(mb): Ghost<int>)
    -> (ok: bool)
    requires
        base + len + len <= old(stk)@.len(),
        0 <= ma, 0 <= mb,
        mbound(old(stk)@, base as int, len as int, ma),
        mbound(old(stk)@, base + len, len as int, mb),
        fast ==> bfast(op, ma, mb),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < old(stk)@.len() && !(base <= x < base + len) ==> #[trigger] final(stk)@[x] == old(stk)@[x],
        ok ==> forall|q: int| 0 <= q < len ==> #[trigger] final(stk)@[base + q] as int
            == bop(op, old(stk)@[base + q] as int, old(stk)@[base + len + q] as int),
        ok && fast ==> mbound(final(stk)@, base as int, len as int, obound(op, ma, mb)),
    no_unwind
{
    let ghost s0 = stk@;
    let sl = stk.len();
    let mut i: usize = 0;
    if fast && op == 0 {
        while i < len
            invariant
                s0 == old(stk)@, sl == s0.len(), op == 0, fast, base + len + len <= s0.len(), stk@.len() == s0.len(), i <= len,
                0 <= ma, 0 <= mb, bfast(op, ma, mb),
                mbound(s0, base as int, len as int, ma), mbound(s0, base + len, len as int, mb),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + i) ==> #[trigger] stk@[x] == s0[x],
                forall|q: int| 0 <= q < i ==> #[trigger] stk@[base + q] as int == bop(op, s0[base + q] as int, s0[base + len + q] as int),
                forall|q: int| 0 <= q < i ==> -(ma + mb) <= #[trigger] stk@[base + q] <= ma + mb,
            decreases len - i,
        {
            let u = stk[base + i];
            let v = stk[base + len + i];
            proof {
                assert(-ma <= s0[base + i] <= ma);
                assert(-mb <= s0[base + len + i] <= mb);
            }
            stk[base + i] = u + v;
            i = i + 1;
        }
    } else if fast && op == 1 {
        while i < len
            invariant
                s0 == old(stk)@, sl == s0.len(), op == 1, fast, base + len + len <= s0.len(), stk@.len() == s0.len(), i <= len,
                0 <= ma, 0 <= mb, bfast(op, ma, mb),
                mbound(s0, base as int, len as int, ma), mbound(s0, base + len, len as int, mb),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + i) ==> #[trigger] stk@[x] == s0[x],
                forall|q: int| 0 <= q < i ==> #[trigger] stk@[base + q] as int == bop(op, s0[base + q] as int, s0[base + len + q] as int),
                forall|q: int| 0 <= q < i ==> -(ma + mb) <= #[trigger] stk@[base + q] <= ma + mb,
            decreases len - i,
        {
            let u = stk[base + i];
            let v = stk[base + len + i];
            proof {
                assert(-ma <= s0[base + i] <= ma);
                assert(-mb <= s0[base + len + i] <= mb);
            }
            stk[base + i] = u - v;
            i = i + 1;
        }
    } else if fast {
        while i < len
            invariant
                s0 == old(stk)@, sl == s0.len(), op != 0, op != 1, fast, base + len + len <= s0.len(), stk@.len() == s0.len(), i <= len,
                0 <= ma, 0 <= mb, bfast(op, ma, mb),
                mbound(s0, base as int, len as int, ma), mbound(s0, base + len, len as int, mb),
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + i) ==> #[trigger] stk@[x] == s0[x],
                forall|q: int| 0 <= q < i ==> #[trigger] stk@[base + q] as int == bop(op, s0[base + q] as int, s0[base + len + q] as int),
                forall|q: int| 0 <= q < i ==> -(ma * mb) <= #[trigger] stk@[base + q] <= ma * mb,
            decreases len - i,
        {
            let u = stk[base + i];
            let v = stk[base + len + i];
            proof {
                assert(-ma <= s0[base + i] <= ma);
                assert(-mb <= s0[base + len + i] <= mb);
                lemma_mul64(u as int, v as int, ma, mb);
            }
            // both operands inside i64: one 64x64 -> 128 multiplication
            let x = u as i64;
            let y = v as i64;
            stk[base + i] = (x as i128) * (y as i128);
            i = i + 1;
        }
    } else {
        while i < len
            invariant
                s0 == old(stk)@, sl == s0.len(), !fast, base + len + len <= s0.len(), stk@.len() == s0.len(), i <= len,
                forall|x: int| 0 <= x < s0.len() && !(base <= x < base + i) ==> #[trigger] stk@[x] == s0[x],
                forall|q: int| 0 <= q < i ==> #[trigger] stk@[base + q] as int == bop(op, s0[base + q] as int, s0[base + len + q] as int),
            decreases len - i,
        {
            let u = stk[base + i];
            let v = stk[base + len + i];
            let r = if op == 0 { add_ck(u, v) } else if op == 1 { sub_ck(u, v) } else { mul_ck(u, v) };
            match r {
                Some(w) => { stk[base + i] = w; },
                None => { return false; },
            }
            i = i + 1;
        }
    }
    proof {
        if fast {
            assert(op == 0 || op == 1 ==> obound(op, ma, mb) == ma + mb);
            assert(op != 0 && op != 1 ==> obound(op, ma, mb) == ma * mb);
        }
    }
    true
}

pub proof fn lemma_bin_val(e: NExpr, op: u8, x: NExpr, y: NExpr, t: Seq<u32>, u: int, v: int)
    requires
        bin_of(e, op, x, y),
        nx_spec(x, t) == Some(u),
        nx_spec(y, t) == Some(v),
        i128_ok(bop(op, u, v)),
    ensures nx_spec(e, t) == Some(bop(op, u, v)),
{
}

/// Evaluate a compiled tree over the block's tuples into `stk[base .. base + len]`, with a bound of the values
/// (`None`: some tuple has no value).
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
pub fn bxm(e: &NExpr, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize)
    -> (r: Option<u128>)
    requires
        nx_wf(*e),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + nspan(*e) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        r matches Some(m) ==> m <= MB_ALL && bslots(*e, ids@, b as int, len as int, final(stk)@, base as int)
            && mbound(final(stk)@, base as int, len as int, m as int),
    decreases e,
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    proof {
        lemma_nspan_pos(*e);
        assert(nspan(*e) * len >= len) by (nonlinear_arith) requires nspan(*e) >= 1, len >= 0;
    }
    match e {
        NExpr::Col { k, col, len: cl } => gather_m(*k, col, *cl, ids, n, b, len, stk, base),
        NExpr::Const(c) => {
            let mut i: usize = 0;
            while i < len
                invariant
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && stk@[base + q] == *c,
                decreases len - i,
            {
                let ghost before = stk@;
                stk[base + i] = *c;
                proof {
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && stk@[base + q] == *c by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
            let m = mag1(*c);
            proof {
                assert forall|q: int| 0 <= q < len implies -(m as int) <= #[trigger] stk@[base + q] <= m as int by {
                    assert(stk@[base + q] == *c);
                }
            }
            Some(m)
        },
        NExpr::Add(x, y) | NExpr::Sub(x, y) | NExpr::Mul(x, y) => {
            let op: u8 = match e { NExpr::Add(_, _) => 0, NExpr::Sub(_, _) => 1, _ => 2 };
            proof {
                assert(bin_of(*e, op, **x, **y));
                lemma_nspan_pos(**y);
                lemma_bin_room(nspan(**x), nspan(**y), nspan(*e), base as int, len as int, s0.len() as int);
            }
            let ma = bxm(x, ids, n, b, len, stk, base)?;
            let ghost s1 = stk@;
            let mb = bxm(y, ids, n, b, len, stk, base + len)?;
            let ghost s2 = stk@;
            proof {
                assert forall|q: int| 0 <= q < len implies #[trigger] s2[base + q] == s1[base + q] by {}
                assert forall|q: int| 0 <= q < len implies -(ma as int) <= #[trigger] s2[base + q] <= ma as int by {
                    assert(s2[base + q] == s1[base + q]);
                }
            }
            let fast = if op == 2 { ma <= MB_I64 && mb <= MB_I64 } else { ma <= MB_I128 && mb <= MB_I128 - ma };
            if !bin_loop(op, stk, base, len, fast, Ghost(ma as int), Ghost(mb as int)) {
                return None;
            }
            let m: u128 = if !fast {
                MB_ALL
            } else if op == 2 {
                proof {
                    assert(ma * mb <= MB_I64 * MB_I64) by (nonlinear_arith) requires ma <= MB_I64, mb <= MB_I64;
                    assert(MB_I64 * MB_I64 < MB_I128) by (compute);
                }
                ma * mb
            } else {
                ma + mb
            };
            proof {
                assert forall|q: int| 0 <= q < len implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                    let t = bt(ids@, b as int, q);
                    assert(nx_spec(**x, t) == Some(s1[base + q] as int));
                    assert(nx_spec(**y, t) == Some(s2[base + len + q] as int));
                    assert(s2[base + q] == s1[base + q]);
                    let w = stk@[base + q];
                    assert(w as int == bop(op, s2[base + q] as int, s2[base + len + q] as int));
                    lemma_bin_val(*e, op, **x, **y, t, s2[base + q] as int, s2[base + len + q] as int);
                }
                if fast {
                    assert(obound(op, ma as int, mb as int) == m as int);
                }
                assert forall|q: int| 0 <= q < len implies -(m as int) <= #[trigger] stk@[base + q] <= m as int by {
                    if fast {
                        assert(mbound(stk@, base as int, len as int, obound(op, ma as int, mb as int)));
                    }
                }
            }
            Some(m)
        },
        NExpr::Neg(x) => {
            let ma = bxm(x, ids, n, b, len, stk, base)?;
            let ghost s1 = stk@;
            let fast = ma <= MB_I128;
            let mut i: usize = 0;
            while i < len
                invariant
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
                    i <= len,
                    fast ==> ma <= MB_I128,
                    mbound(s1, base as int, len as int, ma as int),
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    bslots(**x, ids@, b as int, len as int, s1, base as int),
                    forall|q: int| 0 <= q < i ==> nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && -(ma as int) <= stk@[base + q] <= ma as int,
                decreases len - i,
            {
                let u = stk[base + i];
                proof {
                    assert(u == s1[base + i]);
                    assert(nx_spec(**x, bt(ids@, b as int, i as int)) == Some(u as int));
                    assert(-(ma as int) <= u <= ma as int);
                }
                let w = if fast {
                    -u
                } else {
                    match sub_ck(0, u) {
                        Some(w) => w,
                        None => { return None; },
                    }
                };
                let ghost before = stk@;
                stk[base + i] = w;
                proof {
                    assert(nx_spec(*e, bt(ids@, b as int, i as int)) == Some(w as int));
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && -(ma as int) <= stk@[base + q] <= ma as int by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            Some(ma)
        },
        NExpr::Scale(x, f) => {
            let ma = bxm(x, ids, n, b, len, stk, base)?;
            let ghost s1 = stk@;
            if *f == 1 {
                proof {
                    assert forall|q: int| 0 <= q < len implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                        let u = stk@[base + q] as int;
                        assert(nx_spec(**x, bt(ids@, b as int, q)) == Some(u));
                        assert(u * 1 == u);
                    }
                }
                return Some(ma);
            }
            let mf = mag1(*f);
            let fast = ma <= MB_I64 && mf <= MB_I64;
            let m: u128 = if fast {
                proof {
                    assert(ma * mf <= MB_I64 * MB_I64) by (nonlinear_arith) requires ma <= MB_I64, mf <= MB_I64;
                    assert(MB_I64 * MB_I64 < MB_I128) by (compute);
                }
                ma * mf
            } else {
                MB_ALL
            };
            let mut i: usize = 0;
            while i < len
                invariant
                    base + len <= stk@.len(),
                    stk@.len() == s0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
                    i <= len,
                    mf as int == (if *f >= 0 { *f as int } else { -(*f as int) }),
                    fast ==> ma <= MB_I64 && mf <= MB_I64 && m as int == ma as int * mf as int,
                    !fast ==> m == MB_ALL,
                    mbound(s1, base as int, len as int, ma as int),
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    bslots(**x, ids@, b as int, len as int, s1, base as int),
                    forall|q: int| 0 <= q < i ==> nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && -(m as int) <= stk@[base + q] <= m as int,
                decreases len - i,
            {
                let u = stk[base + i];
                proof {
                    assert(u == s1[base + i]);
                    assert(nx_spec(**x, bt(ids@, b as int, i as int)) == Some(u as int));
                    assert(-(ma as int) <= u <= ma as int);
                }
                let w = if fast {
                    proof {
                        lemma_mul64(u as int, *f as int, ma as int, mf as int);
                    }
                    let p = u as i64;
                    let g = *f as i64;
                    (p as i128) * (g as i128)
                } else {
                    match mul_ck(u, *f) {
                        Some(w) => w,
                        None => { return None; },
                    }
                };
                let ghost before = stk@;
                stk[base + i] = w;
                proof {
                    assert(w as int == u as int * *f as int);
                    assert(nx_spec(*e, bt(ids@, b as int, i as int)) == Some(w as int));
                    assert forall|q: int| 0 <= q < i + 1 implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int)
                        && -(m as int) <= stk@[base + q] <= m as int by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            Some(m)
        },
        NExpr::IntCheck(x, kind) => {
            let ma = bxm(x, ids, n, b, len, stk, base)?;
            // the bound settles the check for the whole block
            let free = match kind {
                IntKind::Int4 => ma <= 0x7fff_ffffu128,
                IntKind::Int8 => ma <= MB_I64,
            };
            let mut i: usize = 0;
            if !free {
                while i < len
                    invariant
                        base + len <= stk@.len(),
                        i <= len,
                        forall|q: int| 0 <= q < i ==> int_in_range(*kind, #[trigger] stk@[base + q] as int),
                    decreases len - i,
                {
                    let u = stk[base + i];
                    let okk = match kind {
                        IntKind::Int4 => -0x8000_0000i128 <= u && u <= 0x7fff_ffffi128,
                        IntKind::Int8 => -0x8000_0000_0000_0000i128 <= u && u <= 0x7fff_ffff_ffff_ffffi128,
                    };
                    if !okk {
                        return None;
                    }
                    i = i + 1;
                }
            }
            proof {
                assert forall|q: int| 0 <= q < len implies nx_spec(*e, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                    let u = stk@[base + q] as int;
                    assert(nx_spec(**x, bt(ids@, b as int, q)) == Some(u));
                    assert(-(ma as int) <= u <= ma as int);
                    assert(int_in_range(*kind, u));
                }
            }
            Some(ma)
        },
    }
}

/// Evaluate a compiled tree over the block's tuples into `stk[base .. base + len]` (`false`: some tuple has no value).
pub fn bx_eval(e: &NExpr, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        nx_wf(*e),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + nspan(*e) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> bslots(*e, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    bxm(e, ids, n, b, len, stk, base).is_some()
}

// ------------------------------------------------------------------------------------------- conditions

pub proof fn lemma_cspan_pos(c: NCond)
    ensures cspan(c) >= 1,
    decreases c,
{
    match c {
        NCond::Cmp { op, a, b } => { lemma_nspan_pos(a); },
        NCond::And(a, b) | NCond::Or(a, b) => { lemma_cspan_pos(*a); },
        NCond::Not(a) => { lemma_cspan_pos(*a); },
        _ => {},
    }
}

pub fn nc_span(c: &NCond) -> (r: Option<usize>)
    ensures r matches Some(s) ==> s == cspan(*c) && s <= MAX_SPAN,
    decreases c,
{
    match c {
        NCond::Const(_) | NCond::Codes { .. } | NCond::Txt { .. } => Some(1),
        NCond::Cmp { op, a, b } => {
            let x = nx_span(a)?;
            let y = nx_span(b)?;
            let y1 = y + 1;
            let s = if x >= y1 { x } else { y1 };
            if s > MAX_SPAN { None } else { Some(s) }
        },
        NCond::And(a, b) | NCond::Or(a, b) => {
            let x = nc_span(a)?;
            let y = nc_span(b)?;
            let y1 = y + 1;
            let s = if x >= y1 { x } else { y1 };
            if s > MAX_SPAN { None } else { Some(s) }
        },
        NCond::Not(a) => nc_span(a),
    }
}

/// The slots hold the condition's truths (non-zero: true) on the block's tuples.
pub open spec fn cslots(c: NCond, iv: Seq<Vec<u32>>, b: int, len: int, s: Seq<i128>, base: int) -> bool {
    forall|i: int| 0 <= i < len ==> nc_spec(c, bt(iv, b, i)) == Some(#[trigger] s[base + i] != 0)
}

fn txt_at(col: &TCol, cl: usize, tp: &TPred, id: usize) -> (r: Option<bool>)
    requires tcol_wf(*col, cl as int), flat_text(*col), bytes_fit(*col), tp_wf(*tp), id < cl,
    ensures r matches Some(x) ==> tcol_value(*col, id as int) is Text && x == tp_spec(*tp, tcol_value(*col, id as int)->Text_0),
    no_unwind
{
    let (b, lo, hi) = txt_bounds_nu(col, id, Ghost(cl as int))?;
    match tp {
        TPred::Eq(l) => Some(range_eq_nu(b, lo, hi, l)),
        TPred::Ne(l) => Some(!range_eq_nu(b, lo, hi, l)),
        TPred::Like(lp) => like_range(lp, b, lo, hi),
    }
}

/// The per-tuple truths of a leaf condition (`Codes` or `Txt`) of input `k` (`cl` rows) at the block's ids.
#[verifier::loop_isolation(false)]
fn bc_leaf(c: &NCond, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        nc_wf(*c),
        c is Codes || c is Txt,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> cslots(*c, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    let k = match c { NCond::Codes { k, .. } => *k, NCond::Txt { k, .. } => *k, _ => 0 };
    let cl = match c { NCond::Codes { len, .. } => *len, NCond::Txt { len, .. } => *len, _ => 0 };
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            stk@.len() == s0.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = bt(ids@, b as int, i as int);
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
        }
        let h: bool = match c {
            NCond::Codes { k, codes, len, tab } => {
                proof {
                    assert((codes@[id as int] as int) < tab@.len());
                }
                tab[codes[id] as usize]
            },
            NCond::Txt { k, col, len, tp } => {
                match txt_at(col, *len, tp, id) {
                    Some(x) => x,
                    None => { return false; },
                }
            },
            _ => { return false; },
        };
        let ghost before = stk@;
        stk[base + i] = if h { 1 } else { 0 };
        proof {
            assert(nc_spec(*c, t) == Some(h));
            assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

fn nx_closed(e: &NExpr) -> (r: Option<i128>)
    ensures r matches Some(x) ==> forall|t: Seq<u32>| #[trigger] nx_spec(*e, t) == Some(x as int),
    no_unwind
{
    match e {
        NExpr::Const(x) => Some(*x),
        NExpr::Scale(a, f) => match &**a {
            NExpr::Const(x) => {
                let r = mul_ck(*x, *f);
                proof {
                    if r is Some {
                        assert forall|t: Seq<u32>| #[trigger] nx_spec(*e, t) == Some(r->Some_0 as int) by {
                            assert(nx_spec(**a, t) == Some(*x as int));
                        }
                    }
                }
                r
            },
            _ => None,
        },
        _ => None,
    }
}

fn col32(e: &NExpr) -> (r: bool)
    no_unwind
{
    match e {
        NExpr::Col { col: NCol::I32(_), .. } => true,
        _ => false,
    }
}

/// A comparison of a 32-bit column with a constant (`nx_closed`): one pass over the column at the block's ids, the
/// operands never written to slots.
fn bc_colc(c: &NCond, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        nc_wf(*c),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> cslots(*c, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    let (op, k, v, cl, e2) = match c {
        NCond::Cmp { op, a: NExpr::Col { k, col: NCol::I32(v), len }, b: e2 } => (*op, *k, *v, *len, e2),
        _ => { return false; },
    };
    let x = match nx_closed(e2) {
        Some(x) => x,
        None => { return false; },
    };
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
        assert(cl == v@.len());
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            cl == v@.len(),
            *c == (NCond::Cmp { op, a: NExpr::Col { k, col: NCol::I32(v), len: cl }, b: *e2 }),
            forall|t: Seq<u32>| #[trigger] nx_spec(*e2, t) == Some(x as int),
            s0 == old(stk)@,
            _sl == s0.len(),
            _sl == s0.len(),
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
            i <= len,
            forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let ghost t = bt(ids@, b as int, i as int);
        let u = v[id] as i128;
        proof {
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(nx_spec(NExpr::Col { k, col: NCol::I32(v), len: cl }, t) == Some(u as int));
            assert(nx_spec(*e2, t) == Some(x as int));
        }
        let o: i8 = if u < x { -1 } else if u == x { 0 } else { 1 };
        let h = match op {
            CmpOp::Eq => o == 0,
            CmpOp::Ne => o != 0,
            CmpOp::Lt => o < 0,
            CmpOp::Le => o <= 0,
            CmpOp::Gt => o > 0,
            CmpOp::Ge => o >= 0,
        };
        let ghost before = stk@;
        stk[base + i] = if h { 1 } else { 0 };
        proof {
            assert(nc_spec(*c, t) == Some(h));
            assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// Evaluate a compiled condition over the block's tuples into `stk[base .. base + len]` (non-zero: true).
#[verifier::loop_isolation(false)]
#[verifier::spinoff_prover]
pub fn bc_eval(c: &NCond, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        nc_wf(*c),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + cspan(*c) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> cslots(*c, ids@, b as int, len as int, final(stk)@, base as int),
    decreases c,
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    proof {
        lemma_cspan_pos(*c);
        assert(cspan(*c) * len >= len) by (nonlinear_arith) requires cspan(*c) >= 1, len >= 0;
    }
    match c {
        NCond::Const(v) => {
            let w: i128 = if *v { 1 } else { 0 };
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
                decreases len - i,
            {
                let ghost before = stk@;
                stk[base + i] = w;
                proof {
                    assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
            true
        },
        NCond::Codes { .. } | NCond::Txt { .. } => bc_leaf(c, ids, n, b, len, stk, base),
        NCond::Cmp { op, a, b: e2 } => {
            if col32(a) && nx_closed(e2).is_some() {
                return bc_colc(c, ids, n, b, len, stk, base);
            }
            proof {
                lemma_nspan_pos(*e2);
                lemma_bin_room(nspan(*a), nspan(*e2), cspan(*c), base as int, len as int, s0.len() as int);
            }
            if !bx_eval(a, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost s1 = stk@;
            if !bx_eval(e2, ids, n, b, len, stk, base + len) {
                return false;
            }
            let ghost s2 = stk@;
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
                    i <= len,
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] stk@[base + len + q] == s2[base + len + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] s2[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
                decreases len - i,
            {
                let u = stk[base + i];
                let v = stk[base + len + i];
                proof {
                    assert(nx_spec(*a, bt(ids@, b as int, i as int)) == Some(u as int));
                    assert(nx_spec(*e2, bt(ids@, b as int, i as int)) == Some(v as int));
                }
                let o: i8 = if u < v { -1 } else if u == v { 0 } else { 1 };
                let h = match op {
                    CmpOp::Eq => o == 0,
                    CmpOp::Ne => o != 0,
                    CmpOp::Lt => o < 0,
                    CmpOp::Le => o <= 0,
                    CmpOp::Gt => o > 0,
                    CmpOp::Ge => o >= 0,
                };
                let ghost before = stk@;
                stk[base + i] = if h { 1 } else { 0 };
                proof {
                    assert(nc_spec(*c, bt(ids@, b as int, i as int)) == Some(h));
                    assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                    assert forall|q: int| 0 <= q < len implies #[trigger] stk@[base + len + q] == s2[base + len + q] by {
                        assert(stk@[base + len + q] == before[base + len + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
        NCond::And(x, y) | NCond::Or(x, y) => {
            let is_and = match c { NCond::And(_, _) => true, _ => false };
            proof {
                lemma_cspan_pos(**y);
                lemma_bin_room(cspan(**x), cspan(**y), cspan(*c), base as int, len as int, s0.len() as int);
            }
            if !bc_eval(x, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost s1 = stk@;
            if !bc_eval(y, ids, n, b, len, stk, base + len) {
                return false;
            }
            let ghost s2 = stk@;
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
                    is_and ==> *c == NCond::And(*x, *y),
                    !is_and ==> *c == NCond::Or(*x, *y),
                    i <= len,
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] stk@[base + len + q] == s2[base + len + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] s2[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
                decreases len - i,
            {
                let u = stk[base + i] != 0;
                let v = stk[base + len + i] != 0;
                proof {
                    assert(nc_spec(**x, bt(ids@, b as int, i as int)) == Some(u));
                    assert(nc_spec(**y, bt(ids@, b as int, i as int)) == Some(v));
                }
                let h = if is_and { u && v } else { u || v };
                let ghost before = stk@;
                stk[base + i] = if h { 1 } else { 0 };
                proof {
                    assert(nc_spec(*c, bt(ids@, b as int, i as int)) == Some(h));
                    assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                    assert forall|q: int| 0 <= q < len implies #[trigger] stk@[base + len + q] == s2[base + len + q] by {
                        assert(stk@[base + len + q] == before[base + len + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
        NCond::Not(x) => {
            if !bc_eval(x, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost s1 = stk@;
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z],
                    i <= len,
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < i ==> nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0),
                decreases len - i,
            {
                let u = stk[base + i] != 0;
                proof {
                    assert(nc_spec(**x, bt(ids@, b as int, i as int)) == Some(u));
                }
                let ghost before = stk@;
                stk[base + i] = if u { 0 } else { 1 };
                proof {
                    assert forall|q: int| 0 <= q < i + 1 implies nc_spec(*c, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] != 0) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
    }
}

// ------------------------------------------------------------------------------------------- CASE values

/// The stack need of a compiled CASE value, in blocks.
pub open spec fn aspan(a: AExpr) -> nat
    decreases a,
{
    match a {
        AExpr::N(ne, _) => nspan(ne),
        AExpr::Case(c, x, y) => {
            let p = cspan(c);
            let q = 1 + aspan(*x);
            let r = 2 + aspan(*y);
            let m = if p >= q { p } else { q };
            if m >= r { m } else { r }
        },
    }
}

pub proof fn lemma_aspan_pos(a: AExpr)
    ensures aspan(a) >= 1,
    decreases a,
{
    match a {
        AExpr::N(ne, _) => { lemma_nspan_pos(ne); },
        AExpr::Case(c, x, y) => { lemma_cspan_pos(c); },
    }
}

pub fn ax_span(a: &AExpr) -> (r: Option<usize>)
    ensures r matches Some(s) ==> s == aspan(*a) && s <= MAX_SPAN,
    decreases a,
{
    match a {
        AExpr::N(ne, _) => nx_span(ne),
        AExpr::Case(c, x, y) => {
            let p = nc_span(c)?;
            let q = ax_span(x)? + 1;
            let r = ax_span(y)? + 2;
            let m = if p >= q { p } else { q };
            let s = if m >= r { m } else { r };
            if s > MAX_SPAN { None } else { Some(s) }
        },
    }
}

/// The value of a CASE value as accumulated: aligned to scale `sc` for numerics (`num`), the integer otherwise.
pub open spec fn a_al(a: AExpr, t: Seq<u32>, num: bool, sc: nat) -> int {
    let (c, ty) = ax_spec(a, t)->Some_0;
    if num { c * pow10((sc - tscale(ty)) as nat) } else { c }
}

/// The scale of a CASE value as accumulated (0 for integers).
pub open spec fn a_sc(a: AExpr, t: Seq<u32>, num: bool) -> int {
    if num { tscale(ax_spec(a, t)->Some_0.1) } else { 0 }
}

/// The slots hold the accumulated values (`s`) and scales (`ss`) of the CASE value on the block's tuples.
pub open spec fn aslots(a: AExpr, iv: Seq<Vec<u32>>, b: int, len: int, s: Seq<i128>, ss: Seq<u32>, base: int, num: bool,
    sc: nat) -> bool {
    forall|i: int| 0 <= i < len ==> #[trigger] aok(a, iv, b, s, ss, base, num, sc, i)
}

pub open spec fn aok(a: AExpr, iv: Seq<Vec<u32>>, b: int, s: Seq<i128>, ss: Seq<u32>, base: int, num: bool, sc: nat, q: int) -> bool {
    &&& ax_spec(a, bt(iv, b, q)) is Some
    &&& s[base + q] as int == a_al(a, bt(iv, b, q), num, sc)
    &&& ss[base + q] as int == a_sc(a, bt(iv, b, q), num)
}

/// Room for a CASE node: its condition at `base`, the THEN value a block higher, the ELSE value two blocks higher.
proof fn lemma_case_room(sc: nat, sx: nat, sy: nat, s: nat, base: int, len: int, cap: int)
    requires
        s == (if (if sc >= 1 + sx { sc } else { 1 + sx }) >= 2 + sy { (if sc >= 1 + sx { sc } else { 1 + sx }) } else { 2 + sy }),
        base + s * len <= cap, len >= 0, base >= 0, sx >= 1, sy >= 1,
    ensures
        base + sc * len <= cap, base + len + sx * len <= cap, base + 2 * len + sy * len <= cap, base + 3 * len <= cap,
{
    assert(sc * len <= s * len) by (nonlinear_arith) requires sc <= s, len >= 0;
    assert((1 + sx) * len <= s * len) by (nonlinear_arith) requires 1 + sx <= s, len >= 0;
    assert((2 + sy) * len <= s * len) by (nonlinear_arith) requires 2 + sy <= s, len >= 0;
    assert((1 + sx) * len == len + sx * len) by (nonlinear_arith);
    assert((2 + sy) * len == 2 * len + sy * len) by (nonlinear_arith);
    assert(sy * len >= len) by (nonlinear_arith) requires sy >= 1, len >= 0;
}

/// Evaluate a CASE value over the block's tuples: accumulated values into `stk[base ..]`, scales into `sst[base ..]`
/// (`num`: numerics of scale at most `sc`, aligned to `sc` with the powers of ten `pw`; otherwise integers).
#[verifier::loop_isolation(false)]
pub fn ba_eval(a: &AExpr, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, sst: &mut Vec<u32>,
    base: usize, num: bool, sc: u32, pw: &Vec<i128>) -> (ok: bool)
    requires
        ax_wf(*a),
        ax_typed(*a, num, sc as nat),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + aspan(*a) * len <= old(stk)@.len(),
        old(sst)@.len() == old(stk)@.len(),
        sc <= 38,
        pw@.len() == 39,
        forall|e: int| 0 <= e < 39 ==> #[trigger] pw@[e] as int == pow10(e as nat),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        final(sst)@.len() == old(sst)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x] && final(sst)@[x] == old(sst)@[x],
        ok ==> aslots(*a, ids@, b as int, len as int, final(stk)@, final(sst)@, base as int, num, sc as nat),
    decreases a,
    no_unwind
{
    let ghost s0 = stk@;
    let ghost t0 = sst@;
    let _sl = stk.len();
    proof {
        lemma_aspan_pos(*a);
        assert(aspan(*a) * len >= len) by (nonlinear_arith) requires aspan(*a) >= 1, len >= 0;
    }
    match a {
        AExpr::N(ne, ty) => {
            let mv = match bxm(ne, ids, n, b, len, stk, base) {
                Some(m) => m,
                None => { return false; },
            };
            let ghost s1 = stk@;
            let sct: u32 = match ty { NTy::Int => 0, NTy::Num(s) => *s };
            if num && sct > sc {
                return false;
            }
            let f: i128 = if num { pw[(sc - sct) as usize] } else { 1 };
            proof {
                if num {
                    assert(f as int == pow10((sc - sct) as nat));
                    assert(*ty is Num);
                }
            }
            // the value bound and the factor inside i64: one 64x64 multiplication per tuple
            let fast = num && mv <= MB_I64 && 0 <= f && f <= 0x7fff_ffff_ffff_ffffi128;
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    sst@.len() == t0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z] && sst@[z] == t0[z],
                    i <= len,
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    bslots(*ne, ids@, b as int, len as int, s1, base as int),
                    num ==> f as int == pow10((sc - sct) as nat) && sct <= sc,
                    fast ==> num && mv <= MB_I64 && 0 <= f <= 0x7fff_ffff_ffff_ffffi128,
                    mbound(s1, base as int, len as int, mv as int),
                    sct as int == tscale(*ty),
                    aslots(*a, ids@, b as int, i as int, stk@, sst@, base as int, num, sc as nat),
                decreases len - i,
            {
                let u = stk[base + i];
                proof {
                    assert(nx_spec(*ne, bt(ids@, b as int, i as int)) == Some(u as int));
                }
                let v = if fast {
                    proof {
                        assert(-(mv as int) <= u <= mv as int);
                        lemma_mul64(u as int, f as int, mv as int, f as int);
                    }
                    let p = u as i64;
                    let g = f as i64;
                    (p as i128) * (g as i128)
                } else if num {
                    match mul_ck(u, f) {
                        Some(v) => v,
                        None => { return false; },
                    }
                } else {
                    u
                };
                let ghost before = stk@;
                let ghost bs = sst@;
                stk[base + i] = v;
                sst[base + i] = if num { sct } else { 0 };
                proof {
                    let t = bt(ids@, b as int, i as int);
                    assert(ax_spec(*a, t) == Some((u as int, *ty)));
                    if num {
                        assert(a_al(*a, t, num, sc as nat) == (u as int) * pow10((sc - sct) as nat));
                        assert(v as int == (u as int) * (f as int));
                    }
                    assert(stk@[base + i] as int == a_al(*a, t, num, sc as nat));
                    assert(sst@[base + i] as int == a_sc(*a, t, num));
                    assert forall|q: int| 0 <= q < i + 1 implies
                        #[trigger] aok(*a, ids@, b as int, stk@, sst@, base as int, num, sc as nat, q) by {
                        if q < i {
                            assert(stk@[base + q] == before[base + q]);
                            assert(sst@[base + q] == bs[base + q]);
                            assert(aok(*a, ids@, b as int, before, bs, base as int, num, sc as nat, q));
                        }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
        AExpr::Case(c, x, y) => {
            proof {
                lemma_aspan_pos(**x);
                lemma_aspan_pos(**y);
                lemma_case_room(cspan(*c), aspan(**x), aspan(**y), aspan(*a), base as int, len as int, s0.len() as int);
            }
            if !bc_eval(c, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost s1 = stk@;
            if !ba_eval(x, ids, n, b, len, stk, sst, base + len, num, sc, pw) {
                return false;
            }
            let ghost s2 = stk@;
            let ghost t2 = sst@;
            if !ba_eval(y, ids, n, b, len, stk, sst, base + 2 * len, num, sc, pw) {
                return false;
            }
            let ghost s3 = stk@;
            let ghost t3 = sst@;
            let mut i: usize = 0;
            while i < len
                invariant
                    stk@.len() == s0.len(),
                    sst@.len() == t0.len(),
                    forall|z: int| 0 <= z < base ==> stk@[z] == s0[z] && sst@[z] == t0[z],
                    i <= len,
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] stk@[base + len + q] == s2[base + len + q]
                        && sst@[base + len + q] == t2[base + len + q],
                    forall|q: int| 0 <= q < len ==> #[trigger] stk@[base + 2 * len + q] == s3[base + 2 * len + q]
                        && sst@[base + 2 * len + q] == t3[base + 2 * len + q],
                    cslots(*c, ids@, b as int, len as int, s1, base as int),
                    aslots(**x, ids@, b as int, len as int, s2, t2, (base + len) as int, num, sc as nat),
                    aslots(**y, ids@, b as int, len as int, s3, t3, (base + 2 * len) as int, num, sc as nat),
                    aslots(*a, ids@, b as int, i as int, stk@, sst@, base as int, num, sc as nat),
                decreases len - i,
            {
                let h = stk[base + i] != 0;
                let ghost t = bt(ids@, b as int, i as int);
                proof {
                    assert(nc_spec(*c, t) == Some(h));
                    assert(stk@[base + len + i] == s2[base + len + i]);
                    assert(stk@[base + 2 * len + i] == s3[base + 2 * len + i]);
                }
                let (v, w) = if h {
                    (stk[base + len + i], sst[base + len + i])
                } else {
                    (stk[base + 2 * len + i], sst[base + 2 * len + i])
                };
                let ghost before = stk@;
                let ghost bs = sst@;
                stk[base + i] = v;
                sst[base + i] = w;
                proof {
                    if h {
                        assert(aok(**x, ids@, b as int, s2, t2, (base + len) as int, num, sc as nat, i as int));
                        assert(ax_spec(*a, t) == ax_spec(**x, t));
                        assert(v == s2[base + len + i] && w == t2[base + len + i]);
                        assert(a_al(*a, t, num, sc as nat) == a_al(**x, t, num, sc as nat));
                        assert(a_sc(*a, t, num) == a_sc(**x, t, num));
                    } else {
                        assert(aok(**y, ids@, b as int, s3, t3, (base + 2 * len) as int, num, sc as nat, i as int));
                        assert(ax_spec(*a, t) == ax_spec(**y, t));
                        assert(v == s3[base + 2 * len + i] && w == t3[base + 2 * len + i]);
                        assert(a_al(*a, t, num, sc as nat) == a_al(**y, t, num, sc as nat));
                        assert(a_sc(*a, t, num) == a_sc(**y, t, num));
                    }
                    assert(stk@[base + i] as int == a_al(*a, t, num, sc as nat));
                    assert forall|q: int| 0 <= q < i + 1 implies
                        #[trigger] aok(*a, ids@, b as int, stk@, sst@, base as int, num, sc as nat, q) by {
                        if q < i {
                            assert(stk@[base + q] == before[base + q]);
                            assert(sst@[base + q] == bs[base + q]);
                            assert(aok(*a, ids@, b as int, before, bs, base as int, num, sc as nat, q));
                        }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                    assert forall|q: int| 0 <= q < len implies #[trigger] stk@[base + len + q] == s2[base + len + q]
                        && sst@[base + len + q] == t2[base + len + q] by {
                        assert(stk@[base + len + q] == before[base + len + q]);
                        assert(sst@[base + len + q] == bs[base + len + q]);
                    }
                    assert forall|q: int| 0 <= q < len implies #[trigger] stk@[base + 2 * len + q] == s3[base + 2 * len + q]
                        && sst@[base + 2 * len + q] == t3[base + 2 * len + q] by {
                        assert(stk@[base + 2 * len + q] == before[base + 2 * len + q]);
                        assert(sst@[base + 2 * len + q] == bs[base + 2 * len + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
    }
}

// ------------------------------------------------------------------------------------------- keys

/// The stack need of a key, in blocks.
pub open spec fn kspan(kf: KFn) -> nat {
    match kf {
        KFn::Num { ne, ty } => nspan(ne),
        KFn::Tab { ne, .. } => nspan(ne),
        KFn::Case { sp, .. } => sp as nat + 1,
        _ => 1,
    }
}

pub proof fn lemma_kspan_pos(kf: KFn)
    ensures kspan(kf) >= 1,
{
    match kf {
        KFn::Num { ne, ty } => { lemma_nspan_pos(ne); },
        KFn::Tab { ne, .. } => { lemma_nspan_pos(ne); },
        _ => {},
    }
}

pub fn kf_span(kf: &KFn) -> (r: Option<usize>)
    ensures r matches Some(s) ==> s == kspan(*kf) && s <= MAX_SPAN,
{
    match kf {
        KFn::Num { ne, ty } => nx_span(ne),
        KFn::Tab { ne, .. } => nx_span(ne),
        KFn::Case { sp, .. } => if *sp < MAX_SPAN { Some(*sp + 1) } else { None },
        _ => Some(1),
    }
}

/// The branches of a CASE key over the block's tuples: the result slots `stk[base .. base + len]` start at the
/// ELSE branch, then each condition from the last to the first (evaluated a block higher) sets the slots of its
/// tuples where it holds, so the first condition that holds wins.
#[verifier::loop_isolation(false)]
fn case_blk(cs: &Vec<NCond>, sp: usize, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>,
    base: usize) -> (ok: bool)
    requires
        forall|i: int| 0 <= i < cs@.len() ==> nc_wf(#[trigger] cs@[i]) && cspan(cs@[i]) <= sp,
        cs@.len() < 0x1_0000,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + (sp + 1) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> forall|i: int| 0 <= i < len ==> case_from(cs@, bt(ids@, b as int, i), 0) == Some(#[trigger] final(stk)@[base + i] as int),
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    let m = cs.len();
    proof {
        assert((sp + 1) * len == len + sp * len) by (nonlinear_arith);
        assert(sp * len >= 0) by (nonlinear_arith);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> #[trigger] stk@[base + q] == m as i128,
        decreases len - i,
    {
        stk[base + i] = m as i128;
        i = i + 1;
    }
    // the slots of tuple q hold case_from(cs, t_q, k)
    let mut k: usize = m;
    while k > 0
        invariant
            m == cs@.len(),
            m < 0x1_0000,
            k <= m,
            forall|i2: int| 0 <= i2 < cs@.len() ==> nc_wf(#[trigger] cs@[i2]) && cspan(cs@[i2]) <= sp,
            ids_len_ok(ids@, n as int),
            b + len <= n,
            base + len + sp * len <= stk@.len(),
            stk@.len() == s0.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            forall|q: int| 0 <= q < len ==> case_from(cs@, bt(ids@, b as int, q), k as int) == Some(#[trigger] stk@[base + q] as int),
        decreases k,
    {
        let c = k - 1;
        proof {
            assert(cspan(cs@[c as int]) * len <= sp * len) by (nonlinear_arith) requires cspan(cs@[c as int]) <= sp, len >= 0;
            lemma_cspan_pos(cs@[c as int]);
            assert(sp * len >= len) by (nonlinear_arith) requires sp >= 1, len >= 0;
        }
        if !bc_eval(&cs[c], ids, n, b, len, stk, base + len) {
            return false;
        }
        let mut q: usize = 0;
        while q < len
            invariant
                m == cs@.len(),
                c < m,
                stk@.len() == s0.len(),
                base + len + len <= stk@.len(),
                forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                cslots(cs@[c as int], ids@, b as int, len as int, stk@, (base + len) as int),
                q <= len,
                forall|q2: int| 0 <= q2 < q ==> case_from(cs@, bt(ids@, b as int, q2), c as int) == Some(#[trigger] stk@[base + q2] as int),
                forall|q2: int| q <= q2 < len ==> case_from(cs@, bt(ids@, b as int, q2), c as int + 1) == Some(#[trigger] stk@[base + q2] as int),
            decreases len - q,
        {
            let h = stk[base + len + q];
            if h != 0 {
                stk[base + q] = c as i128;
            }
            proof {
                let t = bt(ids@, b as int, q as int);
                assert(nc_spec(cs@[c as int], t) == Some(h != 0));
                assert forall|q2: int| 0 <= q2 < q + 1 implies case_from(cs@, bt(ids@, b as int, q2), c as int) == Some(#[trigger] stk@[base + q2] as int) by {}
            }
            q = q + 1;
        }
        k = c;
    }
    true
}

pub open spec fn kslots(kf: KFn, iv: Seq<Vec<u32>>, b: int, len: int, s: Seq<i128>, base: int) -> bool {
    forall|i: int| 0 <= i < len ==> kf_int(kf, bt(iv, b, i)) == Some(#[trigger] s[base + i] as int)
}

/// The stored days of date column `col` (`cl` rows) of input `k` at the block's ids into `stk[base .. base + len]`: one
/// tight loop of independent loads, so many cache misses of a randomly reached column are in flight at once.
#[verifier::loop_isolation(false)]
fn day_gather(k: usize, col: &'static [i32], cl: usize, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize,
    stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        col@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(KFn::Date { k, col, len: cl }, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost kf = KFn::Date { k, col, len: cl };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let v = col[id] as i128;
        let ghost before = stk@;
        stk[base + i] = v;
        proof {
            let t = bt(ids@, b as int, i as int);
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(kf, t) == Some(v as int));
            assert forall|q: int| 0 <= q < i + 1 implies kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// A dictionary-coded key (`KFn::Dict`, 8-bit codes) over the block's tuples: one typed gather loop.
fn dict_gather(k: usize, cv: &'static [u8], cl: usize, offs: &'static [u32], bytes: &'static [u8], ids: &Vec<Vec<u32>>,
    n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        cv@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(KFn::Dict { k, codes: cv, len: cl, offs, bytes }, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost kf = KFn::Dict { k, codes: cv, len: cl, offs, bytes };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            cv@.len() == cl,
            s0 == old(stk)@,
            _sl == s0.len(),
            kf == (KFn::Dict { k, codes: cv, len: cl, offs, bytes }),
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let v = cv[id] as i128;
        let ghost before = stk@;
        stk[base + i] = v;
        proof {
            let t = bt(ids@, b as int, i as int);
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(kf, t) == Some(v as int));
            assert forall|q: int| 0 <= q < i + 1 implies kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// A sorted-dictionary key (`KFn::Dk`, u8 codes) over the block's tuples: one typed gather loop.
fn dk_gather_u8(k: usize, cv: &'static [u8], cl: usize, offs: &'static [u64], bytes: &'static [u8], ids: &Vec<Vec<u32>>,
    n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        cv@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(KFn::Dk { k, codes: Codes::U8(cv), len: cl, offs, bytes }, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost kf = KFn::Dk { k, codes: Codes::U8(cv), len: cl, offs, bytes };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            cv@.len() == cl,
            s0 == old(stk)@,
            _sl == s0.len(),
            kf == (KFn::Dk { k, codes: Codes::U8(cv), len: cl, offs, bytes }),
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let v = cv[id] as i128;
        let ghost before = stk@;
        stk[base + i] = v;
        proof {
            let t = bt(ids@, b as int, i as int);
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(kf, t) == Some(v as int));
            assert forall|q: int| 0 <= q < i + 1 implies kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// A sorted-dictionary key (`KFn::Dk`, u16 codes) over the block's tuples: one typed gather loop.
fn dk_gather_u16(k: usize, cv: &'static [u16], cl: usize, offs: &'static [u64], bytes: &'static [u8], ids: &Vec<Vec<u32>>,
    n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        cv@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(KFn::Dk { k, codes: Codes::U16(cv), len: cl, offs, bytes }, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost kf = KFn::Dk { k, codes: Codes::U16(cv), len: cl, offs, bytes };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            cv@.len() == cl,
            s0 == old(stk)@,
            _sl == s0.len(),
            kf == (KFn::Dk { k, codes: Codes::U16(cv), len: cl, offs, bytes }),
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let v = cv[id] as i128;
        let ghost before = stk@;
        stk[base + i] = v;
        proof {
            let t = bt(ids@, b as int, i as int);
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(kf, t) == Some(v as int));
            assert forall|q: int| 0 <= q < i + 1 implies kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// A sorted-dictionary key (`KFn::Dk`, u32 codes) over the block's tuples: one typed gather loop.
fn dk_gather_u32(k: usize, cv: &'static [u32], cl: usize, offs: &'static [u64], bytes: &'static [u8], ids: &Vec<Vec<u32>>,
    n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        cv@.len() == cl,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(KFn::Dk { k, codes: Codes::U32(cv), len: cl, offs, bytes }, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost kf = KFn::Dk { k, codes: Codes::U32(cv), len: cl, offs, bytes };
    let ghost s0 = stk@;
    let _sl = stk.len();
    if k >= ids.len() {
        return false;
    }
    let l = &ids[k];
    proof {
        assert(l@.len() == n);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            k < ids@.len(),
            l@ == ids@[k as int]@,
            l@.len() == n,
            b + len <= n,
            cv@.len() == cl,
            s0 == old(stk)@,
            _sl == s0.len(),
            kf == (KFn::Dk { k, codes: Codes::U32(cv), len: cl, offs, bytes }),
            stk@.len() == s0.len(),
            base + len <= stk@.len(),
            forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
            i <= len,
            forall|q: int| 0 <= q < i ==> kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
        decreases len - i,
    {
        let id = l[b + i] as usize;
        if id >= cl {
            return false;
        }
        let v = cv[id] as i128;
        let ghost before = stk@;
        stk[base + i] = v;
        proof {
            let t = bt(ids@, b as int, i as int);
            assert(t[k as int] == ids@[k as int]@[b + i]);
            assert(kf_int(kf, t) == Some(v as int));
            assert forall|q: int| 0 <= q < i + 1 implies kf_int(kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                if q < i { assert(stk@[base + q] == before[base + q]); }
            }
        }
        i = i + 1;
    }
    true
}

/// A table-coded key over the block's tuples: the values, then their codes in place.
#[verifier::loop_isolation(false)]
fn tab_blk(kf: &KFn, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        kf_wf(*kf),
        kf is Tab,
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + kspan(*kf) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(*kf, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    match kf {
        KFn::Tab { ne, ty, lo, tab, vals } => {
            proof {
                lemma_nspan_pos(*ne);
                assert(nspan(*ne) * len >= len) by (nonlinear_arith) requires nspan(*ne) >= 1, len >= 0;
            }
            if !bx_eval(ne, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost s1 = stk@;
            let nv = vals.len();
            let tl = tab.len();
            let tr: &Vec<u32> = &**tab;
            let mut i: usize = 0;
            while i < len
                invariant
                    *kf == (KFn::Tab { ne: *ne, ty: *ty, lo: *lo, tab: *tab, vals: *vals }),
                    kf_wf(*kf),
                    tr@ == (**tab)@,
                    tl == tr@.len(),
                    nv == (**vals)@.len(),
                    stk@.len() == s0.len(),
                    base + len <= stk@.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    bslots(*ne, ids@, b as int, len as int, s1, base as int),
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < i ==> kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                decreases len - i,
            {
                let v = stk[base + i];
                let x = match crate::agent::expressions::key_expressions::tab_eval(*lo, tr, nv, v) {
                    Some(x) => x,
                    None => { return false; },
                };
                let ghost before = stk@;
                stk[base + i] = x;
                proof {
                    assert(nx_spec(*ne, bt(ids@, b as int, i as int)) == Some(s1[base + i] as int));
                    assert forall|q: int| 0 <= q < i + 1 implies kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            true
        
        },
        _ => false,
    }
}

#[verifier::loop_isolation(false)]
pub fn bk_eval(kf: &KFn, ids: &Vec<Vec<u32>>, n: usize, b: usize, len: usize, stk: &mut Vec<i128>, base: usize) -> (ok: bool)
    requires
        kf_wf(*kf),
        ids_len_ok(ids@, n as int),
        b + len <= n,
        base + kspan(*kf) * len <= old(stk)@.len(),
    ensures
        final(stk)@.len() == old(stk)@.len(),
        forall|x: int| 0 <= x < base ==> final(stk)@[x] == old(stk)@[x],
        ok ==> kslots(*kf, ids@, b as int, len as int, final(stk)@, base as int),
    no_unwind
{
    let ghost s0 = stk@;
    let _sl = stk.len();
    match kf {
        KFn::Num { ne, ty } => {
            let ok = bx_eval(ne, ids, n, b, len, stk, base);
            proof {
                if ok {
                    assert forall|i: int| 0 <= i < len implies kf_int(*kf, bt(ids@, b as int, i)) == Some(#[trigger] stk@[base + i] as int) by {
                        assert(nx_spec(*ne, bt(ids@, b as int, i)) == Some(stk@[base + i] as int));
                    }
                }
            }
            ok
        },
        KFn::Date { k, col, len: cl } => day_gather(*k, *col, *cl, ids, n, b, len, stk, base),
        KFn::Case { cs, n: nb, tag, sp, vals } => case_blk(&**cs, *sp, ids, n, b, len, stk, base),
        KFn::Tab { ne, ty, lo, tab, vals } => tab_blk(kf, ids, n, b, len, stk, base),
        KFn::Dict { k, codes, len: cl, offs, bytes } => {
            proof { assert(tcol_wf(TCol::Dict { codes: *codes, offs: *offs, bytes: *bytes }, *cl as int)); }
            dict_gather(*k, *codes, *cl, *offs, *bytes, ids, n, b, len, stk, base)
        },
        KFn::Dk { k, codes: Codes::U8(cv), len: cl, offs, bytes } => {
            proof { lemma_dk_wf(Codes::U8(*cv), offs@, bytes@, *cl as int); }
            dk_gather_u8(*k, *cv, *cl, *offs, *bytes, ids, n, b, len, stk, base)
        },
        KFn::Dk { k, codes: Codes::U16(cv), len: cl, offs, bytes } => {
            proof { lemma_dk_wf(Codes::U16(*cv), offs@, bytes@, *cl as int); }
            dk_gather_u16(*k, *cv, *cl, *offs, *bytes, ids, n, b, len, stk, base)
        },
        KFn::Dk { k, codes: Codes::U32(cv), len: cl, offs, bytes } => {
            proof { lemma_dk_wf(Codes::U32(*cv), offs@, bytes@, *cl as int); }
            dk_gather_u32(*k, *cv, *cl, *offs, *bytes, ids, n, b, len, stk, base)
        },
        KFn::Year { k, col, len: cl } => {
            // first every stored day (independent loads only), then the years from the gathered days
            if !day_gather(*k, *col, *cl, ids, n, b, len, stk, base) {
                return false;
            }
            let ghost dk = KFn::Date { k: *k, col: *col, len: *cl };
            let ghost s1 = stk@;
            let mut i: usize = 0;
            while i < len
                invariant
                    *kf == (KFn::Year { k: *k, col: *col, len: *cl }),
                    stk@.len() == s0.len(),
                    s1.len() == s0.len(),
                    base + len <= stk@.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    kslots(dk, ids@, b as int, len as int, s1, base as int),
                    forall|q: int| i <= q < len ==> #[trigger] stk@[base + q] == s1[base + q],
                    forall|q: int| 0 <= q < i ==> kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                decreases len - i,
            {
                let d = stk[base + i];
                proof {
                    assert(kf_int(dk, bt(ids@, b as int, i as int)) == Some(s1[base + i] as int));
                }
                let y = year_nu(d as i32);
                let ghost before = stk@;
                stk[base + i] = y;
                proof {
                    assert forall|q: int| 0 <= q < i + 1 implies kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                    assert forall|q: int| i + 1 <= q < len implies #[trigger] stk@[base + q] == s1[base + q] by {
                        assert(stk@[base + q] == before[base + q]);
                    }
                }
                i = i + 1;
            }
            true
        },
        _ => {
            let k = match kf { KFn::Date { k, .. } => *k, KFn::Year { k, .. } => *k, KFn::YearT { k, .. } => *k, KFn::Dict { k, .. } => *k,
                KFn::Rid { k, .. } => *k, KFn::Sub { k, .. } => *k, KFn::Dk { k, .. } => *k, _ => 0 };
            let cl = match kf { KFn::Date { len, .. } => *len, KFn::Year { len, .. } => *len, KFn::YearT { len, .. } => *len, KFn::Dict { len, .. } => *len,
                KFn::Rid { len, .. } => *len, KFn::Sub { len, .. } => *len, KFn::Dk { len, .. } => *len, _ => 0 };
            if k >= ids.len() {
                return false;
            }
            let l = &ids[k];
            proof {
                assert(l@.len() == n);
                assert(kspan(*kf) == 1);
            }
            let mut i: usize = 0;
            while i < len
                invariant
                    k < ids@.len(),
                    l@ == ids@[k as int]@,
                    l@.len() == n,
                    stk@.len() == s0.len(),
                    base + len <= stk@.len(),
                    forall|x: int| 0 <= x < base ==> stk@[x] == s0[x],
                    i <= len,
                    forall|q: int| 0 <= q < i ==> kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int),
                decreases len - i,
            {
                let id = l[b + i] as usize;
                if id >= cl {
                    return false;
                }
                let ghost t = bt(ids@, b as int, i as int);
                proof {
                    assert(t[k as int] == ids@[k as int]@[b + i]);
                }
                let v: i128 = match kf {
                    KFn::Date { k, col, len } => col[id] as i128,
                    KFn::Year { k, col, len } => year_nu(col[id]),
                    KFn::YearT { k, col, len, .. } => year_nu(col[id]),
                    KFn::Dict { k, codes, len, offs, bytes } => codes[id] as i128,
                    KFn::Rid { k, col, len } => id as i128,
                    KFn::Dk { k, codes, len, offs, bytes } => {
                        proof { lemma_dk_wf(*codes, offs@, bytes@, *len as int); }
                        codes_get(codes, id) as i128
                    },
                    KFn::Sub { k, col, len, start, end } => {
                        match crate::agent::expressions::text::substring_keys::sub_key(col, id, *start, *end, Ghost(*len as int)) {
                            Some(v) => v,
                            None => { return false; },
                        }
                    },
                    _ => { return false; },
                };
                let ghost before = stk@;
                stk[base + i] = v;
                proof {
                    assert(kf_int(*kf, t) == Some(v as int));
                    assert forall|q: int| 0 <= q < i + 1 implies kf_int(*kf, bt(ids@, b as int, q)) == Some(#[trigger] stk@[base + q] as int) by {
                        if q < i { assert(stk@[base + q] == before[base + q]); }
                    }
                }
                i = i + 1;
            }
            true
        },
    }
}

} // verus!
