//! MIN / MAX of the fused scan's groups (`fused_scan_aggregation`): an aggregate `MIN(e)` / `MAX(e)` whose argument compiles to one
//! value tree of one type (`compiled_expressions::AExpr::N(ne, ty)`) is planned as `COUNT(e)` (`computed_key_group_by::xview`: the plan checks
//! and evaluates every argument value exactly like a COUNT's), and its extreme coefficient per dense group is kept
//! here, beside the plan's accumulators: one `i128` cell per group and extreme aggregate, `i128::MIN` (MAX) or
//! `i128::MAX` (MIN) while the group has no row.
//!
//! Meaning: `hext(p, j, mx, s, g)` is the running extreme (`None`: no row) of aggregate `j`'s argument coefficients
//! over the rows of `s` in group `g`, in row order; adjacent row lists merge by `xcomb` (`lemma_hext_merge`). All
//! values of the argument have the type `ty`, so their order is the order of their coefficients
//! (`dense_group_by::lemma_nval_cmp`) and the running extreme of SQLSpec (`spec::aggs::minmax::extremum`, first of equal values
//! kept) over a group's argument values is `nval(ty, hext)` (`lemma_xcell_prefix`); equal values of one type are
//! identical, so the result does not depend on the order of the rows (`engine_link::order_free`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::eval::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::aggs::minmax::*;
use crate::spec::numeric::pow10;
use crate::spec::ast::*;
use crate::agent::expressions::compiled_expressions::{ax_spec, AExpr, NTy, nval};
use crate::agent::expressions::block_evaluation::{BW, a_al};
use crate::agent::aggregation::dense::computed_key_group_by::{GPlan, plan_wf, good, aval, args_good, gidx};
use crate::agent::aggregation::scan::fused_scan_aggregation::{hing, hgood, hcnt, blk_hing};
use crate::agent::aggregation::general_group_by::{
    lemma_tag_not_distinct, lemma_grid, lemma_members_step, lemma_column_push
};
use crate::engine_link::order_free::{vals_exact, vals_ordered, agg_order_free};
use crate::agent::relations::tuple_lists::rt;
use crate::agent::values::sql_values::has_tag;

verus! {

// =========================================================================================== specs

pub open spec fn xc(p: GPlan, j: int, x: u32) -> int {
    ax_spec(p.args@[j], rt(x))->Some_0.0
}

/// The cell of a group without a row.
pub open spec fn xinit(mx: bool) -> int {
    if mx { i128::MIN as int } else { i128::MAX as int }
}

/// The extreme of two coefficients (the first of equal ones).
pub open spec fn xpick(mx: bool, a: int, b: int) -> int {
    if mx { if b > a { b } else { a } } else { if b < a { b } else { a } }
}

pub open spec fn hext(p: GPlan, j: int, mx: bool, s: Seq<u32>, g: int) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        let r = hext(p, j, mx, s.drop_last(), g);
        let x = s.last();
        if hing(p, g, x) {
            Some(match r { None => xc(p, j, x), Some(v) => xpick(mx, v, xc(p, j, x)) })
        } else {
            r
        }
    }
}

pub open spec fn xcomb(mx: bool, a: Option<int>, b: Option<int>) -> Option<int> {
    match (a, b) {
        (None, _) => b,
        (_, None) => a,
        (Some(x), Some(y)) => Some(xpick(mx, x, y)),
    }
}

pub open spec fn ecell(mx: bool, o: Option<int>) -> int {
    match o {
        None => xinit(mx),
        Some(v) => v,
    }
}

/// The extreme aggregates of a plan: aggregate `xj[e]` planned as a COUNT of one value tree of one type `ty`, whose
/// block evaluation gives the coefficient itself.
pub open spec fn xplan_ok(p: GPlan, xj: Seq<usize>, xm: Seq<bool>) -> bool {
    &&& xj.len() == xm.len()
    &&& xj.len() < 0x1000
    &&& p.space * (xj.len() + 1) <= 0x1000_0000
    &&& forall|e: int| 0 <= e < xj.len() ==> #[trigger] xj[e] < p.na && p.ops@[xj[e] as int] == 1
            && p.args@[xj[e] as int] is N
            && match p.args@[xj[e] as int] {
                AExpr::N(ne, ty) => match ty {
                    NTy::Int => !p.tnum@[xj[e] as int],
                    NTy::Num(s) => p.tnum@[xj[e] as int] && p.tsc@[xj[e] as int] == s,
                },
                _ => false,
            }
}

pub open spec fn xcol_ok(p: GPlan, xj: Seq<usize>, xm: Seq<bool>, e: int, s: Seq<u32>, ext: Seq<i128>) -> bool {
    forall|g: int| 0 <= g < p.space ==> #[trigger] ext[g * xj.len() + e] as int == ecell(xm[e], hext(p, xj[e] as int, xm[e], s, g))
}

pub open spec fn xok(p: GPlan, xj: Seq<usize>, xm: Seq<bool>, s: Seq<u32>, ext: Seq<i128>) -> bool {
    &&& ext.len() == p.space * xj.len()
    &&& forall|e: int| 0 <= e < xj.len() ==> #[trigger] xcol_ok(p, xj, xm, e, s, ext)
}

// =========================================================================================== lemmas

pub proof fn lemma_xpick_assoc(mx: bool, a: int, b: int, c: int)
    ensures xpick(mx, xpick(mx, a, b), c) == xpick(mx, a, xpick(mx, b, c)),
{
}

pub proof fn lemma_hext_merge(p: GPlan, j: int, mx: bool, a: Seq<u32>, b: Seq<u32>, g: int)
    ensures hext(p, j, mx, a + b, g) == xcomb(mx, hext(p, j, mx, a, g), hext(p, j, mx, b, g)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        let b0 = b.drop_last();
        lemma_hext_merge(p, j, mx, a, b0, g);
        assert((a + b).drop_last() =~= a + b0);
        assert((a + b).last() == b.last());
        let x = b.last();
        if hing(p, g, x) {
            match (hext(p, j, mx, a, g), hext(p, j, mx, b0, g)) {
                (Some(u), Some(v)) => { lemma_xpick_assoc(mx, u, v, xc(p, j, x)); },
                _ => {},
            }
        }
    }
}

pub proof fn lemma_hext_push(p: GPlan, j: int, mx: bool, s: Seq<u32>, x: u32, g: int)
    ensures hext(p, j, mx, s.push(x), g) == if hing(p, g, x) {
            Some(match hext(p, j, mx, s, g) { None => xc(p, j, x), Some(v) => xpick(mx, v, xc(p, j, x)) })
        } else {
            hext(p, j, mx, s, g)
        },
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_hext_none(p: GPlan, j: int, mx: bool, s: Seq<u32>, g: int)
    ensures (hext(p, j, mx, s, g) is None) == (hcnt(p, s, g) == 0),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_hext_none(p, j, mx, s.drop_last(), g);
        crate::agent::aggregation::scan::fused_scan_aggregation::lemma_hcnt_bound(p, s.drop_last(), g);
    }
}

pub proof fn lemma_ecell_step(mx: bool, o: Option<int>, c: int)
    requires i128::MIN <= c <= i128::MAX, o matches Some(v) ==> i128::MIN <= v <= i128::MAX,
    ensures xpick(mx, ecell(mx, o), c) == ecell(mx, Some(match o { None => c, Some(v) => xpick(mx, v, c) })),
{
}

pub proof fn lemma_ecell_comb(mx: bool, a: Option<int>, b: Option<int>)
    requires
        a matches Some(v) ==> i128::MIN <= v <= i128::MAX,
        b matches Some(v) ==> i128::MIN <= v <= i128::MAX,
    ensures xpick(mx, ecell(mx, a), ecell(mx, b)) == ecell(mx, xcomb(mx, a, b)),
{
}

pub proof fn lemma_xval(p: GPlan, xj: Seq<usize>, xm: Seq<bool>, e: int, x: u32)
    requires plan_wf(p), xplan_ok(p, xj, xm), 0 <= e < xj.len(), good(p, rt(x)),
    ensures
        ax_spec(p.args@[xj[e] as int], rt(x)) is Some,
        match p.args@[xj[e] as int] {
            AExpr::N(ne, ty) => aval(p, xj[e] as int, rt(x)) == nval(ty, xc(p, xj[e] as int, x))
                && a_al(p.args@[xj[e] as int], rt(x), p.tnum@[xj[e] as int], p.tsc@[xj[e] as int] as nat) == xc(p, xj[e] as int, x),
            _ => false,
        },
{
    let j = xj[e] as int;
    assert(xj[e] < p.na && p.ops@[j] == 1);
    assert(args_good(p, rt(x)));
    assert(ax_spec(p.args@[j], rt(x)) is Some);
    match p.args@[j] {
        AExpr::N(ne, ty) => {
            match ty {
                NTy::Int => {},
                NTy::Num(s) => {
                    assert(pow10(0) == 1) by (compute);
                    assert(((s as nat) - (s as int)) as nat == 0);
                },
            }
        },
        _ => {},
    }
}

pub proof fn lemma_xcell_prefix(p: GPlan, xj: Seq<usize>, xm: Seq<bool>, e: int, l: Seq<u32>, g: int, ks: Seq<Row>,
    args: Seq<Row>, k: Row, r: int)
    requires
        plan_wf(p),
        xplan_ok(p, xj, xm),
        0 <= e < xj.len(),
        ks.len() == args.len(),
        ks.len() == l.len(),
        0 <= r <= ks.len(),
        hgood(p, l),
        forall|q: int| 0 <= q < ks.len() ==> #[trigger] row_not_distinct(ks[q], k) == (gidx(p, rt(l[q])) == g),
        forall|q: int| 0 <= q < ks.len() ==> (#[trigger] args[q])[xj[e] as int] == aval(p, xj[e] as int, rt(l[q])),
    ensures
        match p.args@[xj[e] as int] {
            AExpr::N(ne, ty) => {
                let vs = column(group_members(ks.take(r), args.take(r), k), xj[e] as int);
                &&& extremum(xm[e], vs) == Ok::<Val, SqlError>(match hext(p, xj[e] as int, xm[e], l.take(r), g) {
                        None => Val::Null,
                        Some(v) => nval(ty, v),
                    })
                &&& forall|i: int| 0 <= i < vs.len() ==> exists|c: int| #[trigger] vs[i] == nval(ty, c)
            },
            _ => false,
        },
    decreases r,
{
    let j = xj[e] as int;
    let mx = xm[e];
    match p.args@[j] {
        AExpr::N(ne, ty) => {
            if r == 0 {
                assert(ks.take(0).len() == 0);
                assert(l.take(0) =~= Seq::<u32>::empty());
                assert(column(group_members(ks.take(0), args.take(0), k), j) =~= Seq::<Val>::empty());
            } else {
                lemma_xcell_prefix(p, xj, xm, e, l, g, ks, args, k, r - 1);
                lemma_members_step(ks, args, r - 1, k);
                let m0 = group_members(ks.take(r - 1), args.take(r - 1), k);
                let vs0 = column(m0, j);
                let x = l[r - 1];
                assert(l.take(r) =~= l.take(r - 1).push(x));
                lemma_hext_push(p, j, mx, l.take(r - 1), x, g);
                assert(good(p, rt(l[r - 1])));
                if row_not_distinct(ks[r - 1], k) {
                    lemma_column_push(m0, args[r - 1], j);
                    assert(hing(p, g, x));
                    lemma_xval(p, xj, xm, e, x);
                    let c = xc(p, j, x);
                    let w = nval(ty, c);
                    assert(args[r - 1][j] == w);
                    let vs = column(group_members(ks.take(r), args.take(r), k), j);
                    assert(vs == vs0.push(w));
                    assert(vs.drop_last() =~= vs0);
                    assert(extremum(mx, vs) == extremum_step(mx, extremum(mx, vs0)->Ok_0, w));
                    match hext(p, j, mx, l.take(r - 1), g) {
                        None => {},
                        Some(v) => {
                            crate::agent::aggregation::dense::dense_group_by::lemma_nval_cmp(ty, c, v);
                        },
                    }
                    assert forall|i: int| 0 <= i < vs.len() implies exists|c2: int| #[trigger] vs[i] == nval(ty, c2) by {
                        if i < vs0.len() {
                            assert(vs[i] == vs0[i]);
                        } else {
                            assert(vs[i] == nval(ty, c));
                        }
                    }
                } else {
                    assert(!hing(p, g, x));
                }
            }
        },
        _ => {},
    }
}

/// Values of one compiled type are exact and of one comparison family: MIN and MAX over them are order-free.
pub proof fn lemma_xorder_free(a: Agg, ty: NTy, vs: Seq<Val>)
    requires a is Min || a is Max, forall|i: int| 0 <= i < vs.len() ==> exists|c: int| #[trigger] vs[i] == nval(ty, c),
    ensures agg_order_free(a, vs),
{
    let tg: (u8, u32) = match ty { NTy::Int => (2u8, 0u32), NTy::Num(s) => (3u8, s) };
    assert forall|i: int| 0 <= i < vs.len() implies has_tag(#[trigger] vs[i], tg) && !(vs[i] is Null) && !(vs[i] is Bool)
        && crate::bridge::typing::val_family(vs[i]) == 1 by {
        let c = choose|c: int| vs[i] == nval(ty, c);
    }
    assert(vals_exact(vs)) by {
        assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && val_not_distinct(#[trigger] vs[i], #[trigger] vs[j])
            implies vs[i] == vs[j] by {
            lemma_tag_not_distinct(vs[i], vs[j], tg);
        }
    }
    assert(vals_ordered(vs));
}

// =========================================================================================== execution

pub fn ext_fresh(xm: &Vec<bool>, space: usize, Ghost(p): Ghost<GPlan>, Ghost(xj): Ghost<Seq<usize>>) -> (ext: Vec<i128>)
    requires xj.len() == xm@.len(), space == p.space, p.space * (xj.len() + 1) <= 0x1000_0000,
    ensures xok(p, xj, xm@, Seq::<u32>::empty(), ext@),
{
    let nx = xm.len();
    proof {
        assert(space * nx <= 0x1000_0000) by (nonlinear_arith) requires space * (nx + 1) <= 0x1000_0000;
    }
    let total = space * nx;
    let mut ext: Vec<i128> = Vec::with_capacity(total);
    if nx == 0 {
        proof {
            assert(total == 0) by (nonlinear_arith) requires total == space * nx, nx == 0;
        }
        return ext;
    }
    let mut i: usize = 0;
    while i < total
        invariant
            total == space * nx,
            nx == xm@.len(),
            i <= total,
            ext@.len() == i,
            nx > 0,
            forall|g: int, e: int| 0 <= g < space && 0 <= e < nx && g * nx + e < i ==>
                #[trigger] ext@[g * nx + e] as int == xinit(xm@[e]),
        decreases total - i,
    {
        // cell i is (g, e) with e = i % nx
        let e = i % nx;
        let v: i128 = if xm[e] { i128::MIN } else { i128::MAX };
        ext.push(v);
        proof {
            assert forall|g: int, e2: int| 0 <= g < space && 0 <= e2 < nx && g * nx + e2 < i + 1 implies
                #[trigger] ext@[g * nx + e2] as int == xinit(xm@[e2]) by {
                if g * nx + e2 == i {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i as int, nx as int, g, e2);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|e: int| 0 <= e < xj.len() implies #[trigger] xcol_ok(p, xj, xm@, e, Seq::<u32>::empty(), ext@) by {
            assert forall|g: int| 0 <= g < p.space implies #[trigger] ext@[g * xj.len() + e] as int
                == ecell(xm@[e], hext(p, xj[e] as int, xm@[e], Seq::<u32>::empty(), g)) by {
                lemma_grid(g, e, nx as int, space as int);
            }
        }
    }
    ext
}

/// The cells of extreme `e` after the block's selected rows `bl = xs[0 .. c]`, whose groups are `gix` and whose
/// argument coefficients of aggregate `xj[e]` are `bv[xj[e] * BW ..]`.
#[verifier::loop_isolation(false)]
fn ext_col(p: &GPlan, xj: &Vec<usize>, xm: &Vec<bool>, e: usize, gix: &Vec<usize>, bv: &Vec<i128>, c: usize,
    ext: &mut Vec<i128>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj@, xm@),
        e < xj@.len(),
        bl.len() == c,
        c <= BW,
        blk_hing(*p, bl, gix@),
        bv@.len() >= p.na * BW,
        forall|i: int| 0 <= i < c ==> #[trigger] bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]),
        old(ext)@.len() == p.space * xj@.len(),
        xcol_ok(*p, xj@, xm@, e as int, cur, old(ext)@),
        forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
    ensures
        final(ext)@.len() == old(ext)@.len(),
        xcol_ok(*p, xj@, xm@, e as int, cur + bl, final(ext)@),
        forall|x: int| 0 <= x < final(ext)@.len() && x % (xj@.len() as int) != e as int ==> final(ext)@[x] == old(ext)@[x],
    no_unwind
{
    let nx = xj.len();
    let j = xj[e];
    let mx = xm[e];
    let ghost gp = *p;
    let ghost e0 = old(ext)@;
    proof {
        assert(j < p.na);
        assert(j * BW + BW <= p.na * BW) by (nonlinear_arith) requires j < p.na;
    }
    let base = j * BW;
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(gp),
            *p == gp,
            xplan_ok(gp, xj@, xm@),
            nx == xj@.len(),
            e < nx,
            j == xj@[e as int],
            mx == xm@[e as int],
            base == j * BW,
            base + BW <= bv@.len(),
            bl.len() == c,
            c <= BW,
            blk_hing(gp, bl, gix@),
            forall|q: int| 0 <= q < c ==> #[trigger] bv@[base + q] as int == xc(gp, j as int, bl[q]),
            ext@.len() == gp.space * nx,
            i <= c,
            xcol_ok(gp, xj@, xm@, e as int, cur + bl.take(i as int), ext@),
            forall|x: int| 0 <= x < ext@.len() && x % (nx as int) != e as int ==> ext@[x] == e0[x],
        decreases c - i,
    {
        let g = gix[i];
        proof {
            assert(g < gp.space && hing(gp, g as int, bl[i as int]));
            lemma_grid(g as int, e as int, nx as int, gp.space as int);
            assert(gp.space * nx <= 0x1000_0000) by (nonlinear_arith) requires gp.space * (nx + 1) <= 0x1000_0000;
        }
        let y = g * nx + e;
        let v = bv[base + i];
        let old_c = ext[y];
        let nc = if mx { if v > old_c { v } else { old_c } } else { if v < old_c { v } else { old_c } };
        let ghost before = ext@;
        ext[y] = nc;
        proof {
            let s0 = cur + bl.take(i as int);
            let x = bl[i as int];
            assert(cur + bl.take(i + 1) =~= s0.push(x));
            assert(before[y as int] as int == ecell(mx, hext(gp, j as int, mx, s0, g as int)));
            lemma_hext_push(gp, j as int, mx, s0, x, g as int);
            lemma_ecell_step(mx, hext(gp, j as int, mx, s0, g as int), v as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y as int, nx as int, g as int, e as int);
            assert forall|g2: int| 0 <= g2 < gp.space implies #[trigger] ext@[g2 * xj@.len() + e] as int
                == ecell(xm@[e as int], hext(gp, xj@[e as int] as int, xm@[e as int], s0.push(x), g2)) by {
                lemma_hext_push(gp, j as int, mx, s0, x, g2);
                if g2 != g as int {
                    lemma_grid(g2, e as int, nx as int, gp.space as int);
                    if g2 * nx + e == y as int {
                        crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, e as int, g as int, e as int, nx as int);
                    }
                    assert(before[g2 * nx + e] == ext@[g2 * nx + e]);
                    assert(!hing(gp, g2, x));
                }
            }
            assert forall|x2: int| 0 <= x2 < ext@.len() && x2 % (nx as int) != e as int implies ext@[x2] == e0[x2] by {
                if x2 == y as int {
                    assert(x2 % (nx as int) == e as int);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
    }
}

pub fn ext_block(p: &GPlan, xj: &Vec<usize>, xm: &Vec<bool>, gix: &Vec<usize>, bv: &Vec<i128>, c: usize,
    ext: &mut Vec<i128>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj@, xm@),
        bl.len() == c,
        c <= BW,
        blk_hing(*p, bl, gix@),
        bv@.len() >= p.na * BW,
        forall|i: int, e: int| 0 <= i < c && 0 <= e < xj@.len() ==>
            #[trigger] bv@[xj@[e] * BW + i] as int == xc(*p, xj@[e] as int, #[trigger] bl[i]),
        xok(*p, xj@, xm@, cur, old(ext)@),
        forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
    ensures
        xok(*p, xj@, xm@, cur + bl, final(ext)@),
    no_unwind
{
    let nx = xj.len();
    let ghost e0 = old(ext)@;
    let mut e: usize = 0;
    while e < nx
        invariant
            plan_wf(*p),
            xplan_ok(*p, xj@, xm@),
            nx == xj@.len(),
            bl.len() == c,
            c <= BW,
            blk_hing(*p, bl, gix@),
            bv@.len() >= p.na * BW,
            forall|i: int, e2: int| 0 <= i < c && 0 <= e2 < xj@.len() ==>
                #[trigger] bv@[xj@[e2] * BW + i] as int == xc(*p, xj@[e2] as int, #[trigger] bl[i]),
            ext@.len() == p.space * nx,
            e <= nx,
            forall|e2: int| 0 <= e2 < e ==> #[trigger] xcol_ok(*p, xj@, xm@, e2, cur + bl, ext@),
            forall|e2: int| e <= e2 < nx ==> #[trigger] xcol_ok(*p, xj@, xm@, e2, cur, ext@),
            forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
        decreases nx - e,
    {
        let ghost before = ext@;
        proof {
            assert forall|i: int| 0 <= i < c implies #[trigger] bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]) by {
                assert(bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]));
            }
        }
        ext_col(p, xj, xm, e, gix, bv, c, ext, Ghost(cur), Ghost(bl));
        proof {
            assert forall|e2: int| 0 <= e2 < e implies #[trigger] xcol_ok(*p, xj@, xm@, e2, cur + bl, ext@) by {
                assert forall|g: int| 0 <= g < p.space implies #[trigger] ext@[g * xj@.len() + e2] as int
                    == ecell(xm@[e2], hext(*p, xj@[e2] as int, xm@[e2], cur + bl, g)) by {
                    lemma_grid(g, e2, nx as int, p.space as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * nx + e2, nx as int, g, e2);
                    assert(ext@[g * nx + e2] == before[g * nx + e2]);
                    assert(xcol_ok(*p, xj@, xm@, e2, cur + bl, before));
                }
            }
            assert forall|e2: int| e < e2 < nx implies #[trigger] xcol_ok(*p, xj@, xm@, e2, cur, ext@) by {
                assert forall|g: int| 0 <= g < p.space implies #[trigger] ext@[g * xj@.len() + e2] as int
                    == ecell(xm@[e2], hext(*p, xj@[e2] as int, xm@[e2], cur, g)) by {
                    lemma_grid(g, e2, nx as int, p.space as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * nx + e2, nx as int, g, e2);
                    assert(ext@[g * nx + e2] == before[g * nx + e2]);
                    assert(xcol_ok(*p, xj@, xm@, e2, cur, before));
                }
            }
        }
        e = e + 1;
    }
}

/// `ext_col` over `i64` argument coefficients.
#[verifier::loop_isolation(false)]
fn ext_col64(p: &GPlan, xj: &Vec<usize>, xm: &Vec<bool>, e: usize, gix: &Vec<usize>, bv: &Vec<i64>, c: usize,
    ext: &mut Vec<i128>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj@, xm@),
        e < xj@.len(),
        bl.len() == c,
        c <= BW,
        blk_hing(*p, bl, gix@),
        bv@.len() >= p.na * BW,
        forall|i: int| 0 <= i < c ==> #[trigger] bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]),
        old(ext)@.len() == p.space * xj@.len(),
        xcol_ok(*p, xj@, xm@, e as int, cur, old(ext)@),
        forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
    ensures
        final(ext)@.len() == old(ext)@.len(),
        xcol_ok(*p, xj@, xm@, e as int, cur + bl, final(ext)@),
        forall|x: int| 0 <= x < final(ext)@.len() && x % (xj@.len() as int) != e as int ==> final(ext)@[x] == old(ext)@[x],
    no_unwind
{
    let nx = xj.len();
    let j = xj[e];
    let mx = xm[e];
    let ghost gp = *p;
    let ghost e0 = old(ext)@;
    proof {
        assert(j < p.na);
        assert(j * BW + BW <= p.na * BW) by (nonlinear_arith) requires j < p.na;
    }
    let base = j * BW;
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(gp),
            *p == gp,
            xplan_ok(gp, xj@, xm@),
            nx == xj@.len(),
            e < nx,
            j == xj@[e as int],
            mx == xm@[e as int],
            base == j * BW,
            base + BW <= bv@.len(),
            bl.len() == c,
            c <= BW,
            blk_hing(gp, bl, gix@),
            forall|q: int| 0 <= q < c ==> #[trigger] bv@[base + q] as int == xc(gp, j as int, bl[q]),
            ext@.len() == gp.space * nx,
            i <= c,
            xcol_ok(gp, xj@, xm@, e as int, cur + bl.take(i as int), ext@),
            forall|x: int| 0 <= x < ext@.len() && x % (nx as int) != e as int ==> ext@[x] == e0[x],
        decreases c - i,
    {
        let g = gix[i];
        proof {
            assert(g < gp.space && hing(gp, g as int, bl[i as int]));
            lemma_grid(g as int, e as int, nx as int, gp.space as int);
            assert(gp.space * nx <= 0x1000_0000) by (nonlinear_arith) requires gp.space * (nx + 1) <= 0x1000_0000;
        }
        let y = g * nx + e;
        let v = bv[base + i] as i128;
        let old_c = ext[y];
        let nc = if mx { if v > old_c { v } else { old_c } } else { if v < old_c { v } else { old_c } };
        let ghost before = ext@;
        ext[y] = nc;
        proof {
            let s0 = cur + bl.take(i as int);
            let x = bl[i as int];
            assert(cur + bl.take(i + 1) =~= s0.push(x));
            assert(before[y as int] as int == ecell(mx, hext(gp, j as int, mx, s0, g as int)));
            lemma_hext_push(gp, j as int, mx, s0, x, g as int);
            lemma_ecell_step(mx, hext(gp, j as int, mx, s0, g as int), v as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(y as int, nx as int, g as int, e as int);
            assert forall|g2: int| 0 <= g2 < gp.space implies #[trigger] ext@[g2 * xj@.len() + e] as int
                == ecell(xm@[e as int], hext(gp, xj@[e as int] as int, xm@[e as int], s0.push(x), g2)) by {
                lemma_hext_push(gp, j as int, mx, s0, x, g2);
                if g2 != g as int {
                    lemma_grid(g2, e as int, nx as int, gp.space as int);
                    if g2 * nx + e == y as int {
                        crate::agent::aggregation::general_group_by::lemma_grid_inj(g2, e as int, g as int, e as int, nx as int);
                    }
                    assert(before[g2 * nx + e] == ext@[g2 * nx + e]);
                    assert(!hing(gp, g2, x));
                }
            }
            assert forall|x2: int| 0 <= x2 < ext@.len() && x2 % (nx as int) != e as int implies ext@[x2] == e0[x2] by {
                if x2 == y as int {
                    assert(x2 % (nx as int) == e as int);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
    }
}

/// `ext_block` over `i64` argument coefficients.
pub fn ext_block64(p: &GPlan, xj: &Vec<usize>, xm: &Vec<bool>, gix: &Vec<usize>, bv: &Vec<i64>, c: usize,
    ext: &mut Vec<i128>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj@, xm@),
        bl.len() == c,
        c <= BW,
        blk_hing(*p, bl, gix@),
        bv@.len() >= p.na * BW,
        forall|i: int, e: int| 0 <= i < c && 0 <= e < xj@.len() ==>
            #[trigger] bv@[xj@[e] * BW + i] as int == xc(*p, xj@[e] as int, #[trigger] bl[i]),
        xok(*p, xj@, xm@, cur, old(ext)@),
        forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
    ensures
        xok(*p, xj@, xm@, cur + bl, final(ext)@),
    no_unwind
{
    let nx = xj.len();
    let ghost e0 = old(ext)@;
    let mut e: usize = 0;
    while e < nx
        invariant
            plan_wf(*p),
            xplan_ok(*p, xj@, xm@),
            nx == xj@.len(),
            bl.len() == c,
            c <= BW,
            blk_hing(*p, bl, gix@),
            bv@.len() >= p.na * BW,
            forall|i: int, e2: int| 0 <= i < c && 0 <= e2 < xj@.len() ==>
                #[trigger] bv@[xj@[e2] * BW + i] as int == xc(*p, xj@[e2] as int, #[trigger] bl[i]),
            ext@.len() == p.space * nx,
            e <= nx,
            forall|e2: int| 0 <= e2 < e ==> #[trigger] xcol_ok(*p, xj@, xm@, e2, cur + bl, ext@),
            forall|e2: int| e <= e2 < nx ==> #[trigger] xcol_ok(*p, xj@, xm@, e2, cur, ext@),
            forall|i: int| 0 <= i < cur.len() ==> #[trigger] good(*p, rt(cur[i])),
        decreases nx - e,
    {
        let ghost before = ext@;
        proof {
            assert forall|i: int| 0 <= i < c implies #[trigger] bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]) by {
                assert(bv@[xj@[e as int] * BW + i] as int == xc(*p, xj@[e as int] as int, bl[i]));
            }
        }
        ext_col64(p, xj, xm, e, gix, bv, c, ext, Ghost(cur), Ghost(bl));
        proof {
            assert forall|e2: int| 0 <= e2 < e implies #[trigger] xcol_ok(*p, xj@, xm@, e2, cur + bl, ext@) by {
                assert forall|g: int| 0 <= g < p.space implies #[trigger] ext@[g * xj@.len() + e2] as int
                    == ecell(xm@[e2], hext(*p, xj@[e2] as int, xm@[e2], cur + bl, g)) by {
                    lemma_grid(g, e2, nx as int, p.space as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * nx + e2, nx as int, g, e2);
                    assert(ext@[g * nx + e2] == before[g * nx + e2]);
                    assert(xcol_ok(*p, xj@, xm@, e2, cur + bl, before));
                }
            }
            assert forall|e2: int| e < e2 < nx implies #[trigger] xcol_ok(*p, xj@, xm@, e2, cur, ext@) by {
                assert forall|g: int| 0 <= g < p.space implies #[trigger] ext@[g * xj@.len() + e2] as int
                    == ecell(xm@[e2], hext(*p, xj@[e2] as int, xm@[e2], cur, g)) by {
                    lemma_grid(g, e2, nx as int, p.space as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * nx + e2, nx as int, g, e2);
                    assert(ext@[g * nx + e2] == before[g * nx + e2]);
                    assert(xcol_ok(*p, xj@, xm@, e2, cur, before));
                }
            }
        }
        e = e + 1;
    }
}

pub fn ext_merge(xm: &Vec<bool>, ta: &mut Vec<i128>, tb: &Vec<i128>, Ghost(p): Ghost<GPlan>, Ghost(xj): Ghost<Seq<usize>>,
    Ghost(a): Ghost<Seq<u32>>, Ghost(b): Ghost<Seq<u32>>)
    requires
        xj.len() == xm@.len(),
        xok(p, xj, xm@, a, old(ta)@),
        xok(p, xj, xm@, b, tb@),
    ensures
        xok(p, xj, xm@, a + b, final(ta)@),
    no_unwind
{
    let nx = xm.len();
    let total = ta.len();
    let ghost t0 = old(ta)@;
    if nx == 0 {
        return;
    }
    let mut i: usize = 0;
    while i < total
        invariant
            nx == xj.len(),
            nx == xm@.len(),
            total == ta@.len(),
            total == p.space * nx,
            tb@.len() == total,
            i <= total,
            forall|x: int| i <= x < total ==> ta@[x] == t0[x],
            forall|g: int, e: int| 0 <= g < p.space && 0 <= e < nx && g * nx + e < i ==>
                #[trigger] ta@[g * nx + e] as int == ecell(xm@[e], hext(p, xj[e] as int, xm@[e], a + b, g)),
            xok(p, xj, xm@, a, t0),
            xok(p, xj, xm@, b, tb@),
            nx > 0,
        decreases total - i,
    {
        let e = i % nx;
        let u = ta[i];
        let v = tb[i];
        let nc = if xm[e] { if v > u { v } else { u } } else { if v < u { v } else { u } };
        ta[i] = nc;
        proof {
            assert forall|g: int, e2: int| 0 <= g < p.space && 0 <= e2 < nx && g * nx + e2 < i + 1 implies
                #[trigger] ta@[g * nx + e2] as int == ecell(xm@[e2], hext(p, xj[e2] as int, xm@[e2], a + b, g)) by {
                if g * nx + e2 == i {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i as int, nx as int, g, e2);
                    assert(xcol_ok(p, xj, xm@, e2, a, t0));
                    assert(xcol_ok(p, xj, xm@, e2, b, tb@));
                    let j = xj[e2] as int;
                    lemma_hext_merge(p, j, xm@[e2], a, b, g);
                    lemma_grid(g, e2, nx as int, p.space as int);
                    assert(t0[i as int] as int == ecell(xm@[e2], hext(p, j, xm@[e2], a, g)));
                    assert(tb@[i as int] as int == ecell(xm@[e2], hext(p, j, xm@[e2], b, g)));
                    lemma_ecell_comb(xm@[e2], hext(p, j, xm@[e2], a, g), hext(p, j, xm@[e2], b, g));
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|e: int| 0 <= e < xj.len() implies #[trigger] xcol_ok(p, xj, xm@, e, a + b, ta@) by {
            assert forall|g: int| 0 <= g < p.space implies #[trigger] ta@[g * xj.len() + e] as int
                == ecell(xm@[e], hext(p, xj[e] as int, xm@[e], a + b, g)) by {
                lemma_grid(g, e, nx as int, p.space as int);
            }
        }
    }
}

} // verus!
