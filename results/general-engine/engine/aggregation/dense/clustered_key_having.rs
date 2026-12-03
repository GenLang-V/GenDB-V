//! The HAVING scan of `parallel_having` for a direct shape with one aggregate (`clustered_key_runs::dshape`: one stored integer key
//! column whose equal values are contiguous, a bare column or COUNT argument) over the identity list: each chunk
//! task walks its rows once, reading the key and the argument column, keeping only the open run's count and
//! accumulator; when a run ends its comparison is decided and its key kept when it passes. No entry arrays are
//! written: the run list the task stands for (`dense_group_by::cmp_exact` of its rows) exists only as ghost sequences, the
//! virtual arrays `run_ident` would have written. The chunks' outputs are chained on the calling thread as in
//! `parallel_having::hv_scan_all` (`absorb_d`, the merged state `parallel_having::mstate`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::scalar::*;
use crate::spec::numeric::*;
use crate::spec::int::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::NExpr;
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, cix, vcount, shape_wf, rads, dec, cmp_exact, ident_iv, nnlen, gacc, gnn, prodr, rval, astep, gidx, rtup,
    rgood, anull, ingv, KeyCol, kc_wf, lemma_exact_ent, lemma_chain_keep, lemma_chain_new, lemma_chain_join
};
use crate::agent::aggregation::dense::chunked_accumulation::{bounds_ok, lemma_bounds_le};
use crate::agent::aggregation::dense::parallel_having::{
    HvTest, pkeys, hpass, hkey, mstate, chunks_fit, aligned_bounds_all, lemma_pkeys_cat, lemma_pkeys_trunc,
    lemma_cmp_empty, cmp3
};
use crate::agent::aggregation::dense::clustered_key_runs::{
    runs_ok, dshape, kraw, kbase, lemma_drow, lemma_dargs, darg, lemma_runs_push, lemma_runs_extend, lemma_gacc_noop,
    lemma_runs_cmp, lemma_runs_empty, kget, cget, dshape_ok
};
use crate::agent::filters::scan_kernels::holds;
use crate::agent::support::zeroed_buffers::zero_i64_fresh;
use crate::agent::support::checked_arithmetic::{add_ck, i128_ok};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len};

verus! {

/// Largest rows of a chunk of the direct scan (its keys buffer: virtual pages, touched where keys are written).
pub const DIRECT_ROWS: usize = 0x200_0000;

// =========================================================================================== one aggregate

pub open spec fn hv1(t: HvTest, c: int, x: int) -> bool {
    let xv = if t.cnt { c } else { x };
    t.all || (!t.cnull && !(!t.cnt && c == 0) && cmp_holds(t.op, if t.flip { sign(t.kk - xv) } else { sign(xv - t.kk) }))
}

proof fn lemma_hpass1(t: HvTest, sh: Shape, cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, o: int)
    requires
        sh.na == 1,
        !t.all ==> t.j < sh.na,
        0 <= o < cnt.len(),
        o < acc.len(),
        sh.vc ==> o < nn.len() && nn[o] == cnt[o],
    ensures
        hpass(t, sh, cnt, acc, nn, o) == hv1(t, cnt[o] as int, acc[o] as int),
{
    assert(cix(o, 0, 1) == o);
    if !t.all {
        assert(t.j == 0);
        assert(vcount(sh, cnt, nn, o, 0) == cnt[o] as int);
    }
}

fn hv_one(t: &HvTest, c: i64, x: i128) -> (r: bool)
    ensures r == hv1(*t, c as int, x as int),
    no_unwind
{
    if t.all {
        return true;
    }
    if t.cnull {
        return false;
    }
    if !t.cnt && c == 0 {
        return false;
    }
    let xv: i128 = if t.cnt { c as i128 } else { x };
    let sg = if t.flip { cmp3(t.kk, xv) } else { cmp3(xv, t.kk) };
    holds(t.op, sg)
}

proof fn lemma_pkeys_same(t: HvTest, sh: Shape, p1: Seq<usize>, c1: Seq<i64>, a1: Seq<i128>, n1: Seq<i64>,
    p2: Seq<usize>, c2: Seq<i64>, a2: Seq<i128>, n2: Seq<i64>, m: int)
    requires
        sh.na == 1,
        !t.all ==> t.j < sh.na,
        0 <= m,
        m <= p1.len() && m <= p2.len() && m <= c1.len() && m <= c2.len() && m <= a1.len() && m <= a2.len(),
        sh.vc ==> m <= n1.len() && m <= n2.len(),
        forall|o: int| 0 <= o < m ==> p1[o] == p2[o] && c1[o] == c2[o] && a1[o] == a2[o] && (sh.vc ==> n1[o] == n2[o]),
    ensures
        pkeys(t, sh, p1, c1, a1, n1, m) == pkeys(t, sh, p2, c2, a2, n2, m),
    decreases m,
{
    if m > 0 {
        lemma_pkeys_same(t, sh, p1, c1, a1, n1, p2, c2, a2, n2, m - 1);
        let e = m - 1;
        assert(cix(e, 0, 1) == e);
        if !t.all {
            assert(t.j == 0);
        }
        assert(hpass(t, sh, c1, a1, n1, e) == hpass(t, sh, c2, a2, n2, e));
        assert(hkey(t, sh, p1, e) == hkey(t, sh, p2, e));
    }
}

proof fn lemma_hkey1(t: HvTest, sh: Shape, pos: Seq<usize>, o: int)
    requires
        shape_wf(sh),
        sh.keys@.len() == 1,
        t.p == 0,
        0 <= o < pos.len(),
        (pos[o] as int) < sh.radix@[0],
    ensures
        hkey(t, sh, pos, o) == t.klo + pos[o] as int,
{
    let rad = rads(sh);
    assert(rad[0] == sh.radix@[0] as int);
    let i = pos[o] as int;
    reveal_with_fuel(dec, 2);
    assert(i / rad[0] == 0) by (nonlinear_arith) requires 0 <= i < rad[0];
    assert(i % rad[0] == i) by (nonlinear_arith) requires 0 <= i < rad[0];
    assert(dec(i, rad, 1) == dec(i / rad[0], rad, 0).push(i % rad[0]));
    assert(dec(i, rad, 1)[0] == i);
}

// =========================================================================================== one chunk

/// The facts of the task output `(keys, nk, first, last, m, ok)` over rows `lo .. hi` and the run list `g` it stands
/// for.
pub open spec fn dk_ok(sh: Shape, n: int, t: HvTest, lo: int, hi: int, o: (Vec<i64>, usize, usize, usize, usize, bool),
    g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)) -> bool {
    &&& cmp_exact(sh, ident_iv(n), lo, hi, g.0, g.1, g.2, g.3)
    &&& g.0.len() == o.4
    &&& o.4 > 0 ==> o.2 == g.0[0] && o.3 == g.0[o.4 - 1]
    &&& o.1 <= o.0@.len()
    &&& o.0@.subrange(0, o.1 as int) == pkeys(t, sh, g.0, g.1, g.2, g.3, o.4 as int)
}

/// The state of a chunk scan before row `t`: `m` runs (the last one open: its count `c`, accumulator `s`), the
/// virtual arrays `gp`, `gc`, `ga`, `gn` of `cap` entries (the closed entries final), `k` passing keys of the closed
/// entries in `keys`.
pub open spec fn fz_ok(sh: Shape, n: int, tt: HvTest, lo: int, hi: int, cap: int, t: int, m: int, c: int, s: int,
    gp: Seq<usize>, gc: Seq<i64>, ga: Seq<i128>, gn: Seq<i64>, rs: Seq<int>, keys: Seq<i64>, k: int) -> bool {
    let iv = ident_iv(n);
    &&& gp.len() == cap && gc.len() == cap && ga.len() == cap && gn.len() == nnlen(sh, cap)
    &&& m <= t - lo
    &&& (m == 0) == (t == lo)
    &&& runs_ok(sh, iv, lo, gp, gc, rs, m)
    &&& rs[m] == t
    &&& m > 0 ==> c == gc[m - 1] && s == gacc(sh, iv, 0, gp[m - 1] as int, rs[m - 1], t)
        && gnn(sh, iv, 0, gp[m - 1] as int, rs[m - 1], t) == t - rs[m - 1]
    &&& forall|o: int| 0 <= o < m - 1 ==> #[trigger] ga[o] as int == gacc(sh, iv, 0, gp[o] as int, rs[o], rs[o + 1])
        && (sh.vc ==> gn[o] == gc[o])
    &&& 0 <= k <= keys.len()
    &&& keys.subrange(0, k) == pkeys(tt, sh, gp, gc, ga, gn, if m > 0 { m - 1 } else { 0 })
}

proof fn lemma_fz_close(sh: Shape, n: int, tt: HvTest, lo: int, hi: int, cap: int, t: int, m: int, c: int, s: int,
    gp: Seq<usize>, gc: Seq<i64>, ga: Seq<i128>, gn: Seq<i64>, rs: Seq<int>, keys: Seq<i64>, k: int,
    ga2: Seq<i128>, gn2: Seq<i64>, keys2: Seq<i64>, k2: int)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        sh.na == 1,
        tt.p == 0,
        !tt.all ==> tt.j < sh.na,
        fz_ok(sh, n, tt, lo, hi, cap, t, m, c, s, gp, gc, ga, gn, rs, keys, k),
        m > 0,
        i128_ok(s),
        ga2 == ga.update(m - 1, s as i128),
        gn2 == if sh.vc { gn.update(m - 1, c as i64) } else { gn },
        keys2.len() == keys.len(),
        forall|x: int| 0 <= x < k ==> keys2[x] == keys[x],
        k < keys.len() ==> keys2[k] as int == tt.klo + gp[m - 1] as int,
        k2 == if hv1(tt, c, s) { k + 1 } else { k },
        k2 <= keys.len(),
    ensures
        forall|o: int| 0 <= o < m ==> #[trigger] ga2[o] as int == gacc(sh, ident_iv(n), 0, gp[o] as int, rs[o], rs[o + 1])
            && (sh.vc ==> gn2[o] == gc[o]),
        keys2.subrange(0, k2) == pkeys(tt, sh, gp, gc, ga2, gn2, m),
        ga2.len() == cap,
        gn2.len() == nnlen(sh, cap),
{
    let iv = ident_iv(n);
    let e = m - 1;
    assert(cix(e, 0, 1) == e);
    assert(rs[e] < rs[m]);
    assert(gc[e] as int == rs[m] - rs[e]);
    assert forall|o: int| 0 <= o < m implies #[trigger] ga2[o] as int == gacc(sh, iv, 0, gp[o] as int, rs[o], rs[o + 1])
        && (sh.vc ==> gn2[o] == gc[o]) by {
        if o < e {
            assert(ga2[o] == ga[o]);
            if sh.vc {
                assert(gn2[o] == gn[o]);
            }
        }
    }
    // the passing keys of the first `e` entries stay
    lemma_pkeys_same(tt, sh, gp, gc, ga, gn, gp, gc, ga2, gn2, e);
    assert(gc[e] as int == c);
    lemma_hpass1(tt, sh, gc, ga2, gn2, e);
    assert(hpass(tt, sh, gc, ga2, gn2, e) == hv1(tt, c, s));
    assert((gp[e] as int) < sh.ng);
    reveal_with_fuel(prodr, 2);
    assert(sh.ng as int == prodr(rads(sh), 1));
    assert(rads(sh)[0] == sh.radix@[0] as int);
    lemma_hkey1(tt, sh, gp, e);
    if hv1(tt, c, s) {
        assert(keys2.subrange(0, k2) =~= keys.subrange(0, k).push(keys2[k]));
    } else {
        assert(keys2.subrange(0, k2) =~= keys.subrange(0, k));
    }
}

/// The accumulator after row `t` of the run list: the row's value when it opens a run, else the open run's
/// accumulator stepped (zero for the counts).
pub open spec fn s_next(sh: Shape, n: int, t: int, nw: bool, s: int) -> int {
    let op = sh.ops@[0];
    if !(op == 1 || op == 2 || op == 3) { 0 }
    else if nw { rval(sh, ident_iv(n), 0, t) }
    else { astep(op, false, s, rval(sh, ident_iv(n), 0, t)) }
}

#[verifier::spinoff_prover]
proof fn lemma_fz_step(sh: Shape, n: int, tt: HvTest, lo: int, hi: int, cap: int, t: int, m: int, c: int, s: int,
    gp: Seq<usize>, gc: Seq<i64>, ga: Seq<i128>, gn: Seq<i64>, rs: Seq<int>, keys: Seq<i64>, k: int,
    d: int, nw: bool, s2: int, keys2: Seq<i64>, k2: int)
    -> (r: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>, Seq<int>))
    requires
        shape_wf(sh),
        dshape(sh, hi),
        sh.na == 1,
        tt.p == 0,
        !tt.all ==> tt.j < sh.na,
        0 <= lo <= t < hi,
        hi <= n < NULL_ID,
        cap == hi - lo,
        fz_ok(sh, n, tt, lo, hi, cap, t, m, c, s, gp, gc, ga, gn, rs, keys, k),
        k <= m,
        d == kraw(sh.keys@[0], t) - kbase(sh.keys@[0]),
        0 <= d < sh.radix@[0],
        m > 0 ==> kraw(sh.keys@[0], t - 1) <= kraw(sh.keys@[0], t) && gp[m - 1] as int == kraw(sh.keys@[0], t - 1) - kbase(sh.keys@[0]),
        nw == (m == 0 || kraw(sh.keys@[0], t) != kraw(sh.keys@[0], t - 1)),
        keys2.len() == keys.len(),
        forall|x: int| 0 <= x < k ==> keys2[x] == keys[x],
        k < keys.len() ==> keys2[k] as int == tt.klo + (if m > 0 { gp[m - 1] as int } else { 0 }),
        k2 == if m > 0 && nw && hv1(tt, c, s) { k + 1 } else { k },
        k2 <= keys.len(),
        i128_ok(s),
        i128_ok(s2),
        s2 == s_next(sh, n, t, nw, s),
        c + 1 <= i64::MAX,
    ensures
        fz_ok(sh, n, tt, lo, hi, cap, t + 1, if nw { m + 1 } else { m }, if nw { 1 } else { c + 1 }, s2, r.0, r.1, r.2, r.3, r.4,
            keys2, k2),
        r.0[if nw { m } else { m - 1 }] as int == d,
        m > 0 ==> r.0[0] == gp[0],
{
    let s0 = sh;
    let iv = ident_iv(n);
    let op = sh.ops@[0];
    lemma_drow(s0, n, hi, t);
    lemma_dargs(s0, n, hi, t);
    assert(fz_ok(s0, n, tt, lo, hi, cap, t, m, c, s, gp, gc, ga, gn, rs, keys, k));
    assert forall|o: int| 0 <= o < m - 1 implies (s0.vc ==> gn[o] == gc[o]) by {
        assert(ga[o] as int == gacc(s0, iv, 0, gp[o] as int, rs[o], rs[o + 1]));
    }
    reveal_with_fuel(prodr, 2);
    assert(s0.ng as int == prodr(rads(s0), 1));
    assert(rads(s0)[0] == s0.radix@[0] as int);
    assert(s0.ng as int == s0.radix@[0] as int);
    if m > 0 {
        assert(gc[m - 1] as int == rs[m] - rs[m - 1]);
        assert((gp[m - 1] as int) < s0.ng);
    }
    assert(darg(s0.exprs@[0], s0.ops@[0], hi));
    // the open run closes when this row opens a new one
    let ga1 = if m > 0 && nw { ga.update(m - 1, s as i128) } else { ga };
    let gn1 = if m > 0 && nw && s0.vc { gn.update(m - 1, c as i64) } else { gn };
    if m > 0 && nw {
        lemma_fz_close(s0, n, tt, lo, hi, cap, t, m, c, s, gp, gc, ga, gn, rs, keys, k, ga1, gn1, keys2, k2);
    } else {
        assert(keys2.subrange(0, k) =~= keys.subrange(0, k));
    }
    let dd = d as usize;
    let gp2 = if nw { gp.update(m, dd) } else { gp };
    let gc2 = if nw { gc.update(m, 1) } else { gc.update(m - 1, (c + 1) as i64) };
    if nw {
        assert forall|t2: int| t <= t2 < t + 1 implies #[trigger] gidx(s0, rtup(iv, t2)) == Some(d) && rgood(s0, iv, t2) by {
            assert(t2 == t);
        }
        assert forall|t2: int, j: int| t <= t2 < t + 1 && 0 <= j < s0.na implies !#[trigger] anull(s0, j, rtup(iv, t2)) by {
            assert(t2 == t);
        }
        if m > 0 {
            assert(gp[m - 1] < dd);
        }
        lemma_runs_push(s0, iv, lo, gp, gc, rs, m, gp2, gc2, t + 1, d);
        let rs2 = rs.push(t + 1);
        // the new run's first row
        assert(ingv(s0, iv, 0, d, t));
        assert(gacc(s0, iv, 0, d, t, t) == 0);
        assert(gnn(s0, iv, 0, d, t, t) == 0);
        assert(gacc(s0, iv, 0, d, t, t + 1) == s2);
        assert(gnn(s0, iv, 0, d, t, t + 1) == 1);
        lemma_pkeys_same(tt, s0, gp, gc, ga1, gn1, gp2, gc2, ga1, gn1, m);
        assert forall|o: int| 0 <= o < m implies #[trigger] ga1[o] as int == gacc(s0, iv, 0, gp2[o] as int, rs2[o], rs2[o + 1])
            && (s0.vc ==> gn1[o] == gc2[o]) by {
            if m > 0 && o == m - 1 {
                assert(ga1[o] as int == gacc(s0, iv, 0, gp[o] as int, rs[o], rs[o + 1]) && (s0.vc ==> gn1[o] == gc[o]));
            } else {
                assert(ga1[o] == ga[o]);
                assert(gn1[o] == gn[o]);
                assert(ga[o] as int == gacc(s0, iv, 0, gp[o] as int, rs[o], rs[o + 1]) && (s0.vc ==> gn[o] == gc[o]));
            }
            assert(rs2[o] == rs[o] && rs2[o + 1] == rs[o + 1]);
            assert(gp2[o] == gp[o]);
            assert(gc2[o] == gc[o]);
            if m > 0 && o == m - 1 {
                assert(rs[o + 1] == t);
            }
        }
        assert(rs2[m + 1] == t + 1);
        assert(rs2[m] == t);
        (gp2, gc2, ga1, gn1, rs2)
    } else {
        assert(m > 0);
        assert(gidx(s0, rtup(iv, t)) == Some(gp[m - 1] as int));
        lemma_runs_extend(s0, iv, lo, gp, gc, rs, m, gp2, gc2);
        let rs2 = rs.update(m, t + 1);
        assert(ingv(s0, iv, 0, gp[m - 1] as int, t));
        if !(op == 1 || op == 2 || op == 3) {
            lemma_gacc_noop(s0, iv, 0, gp[m - 1] as int, rs[m - 1], t + 1);
        }
        assert(gacc(s0, iv, 0, gp[m - 1] as int, rs[m - 1], t + 1) == s2);
        assert(gnn(s0, iv, 0, gp[m - 1] as int, rs[m - 1], t + 1) == t + 1 - rs[m - 1]);
        lemma_pkeys_same(tt, s0, gp, gc, ga1, gn1, gp2, gc2, ga1, gn1, m - 1);
        assert forall|o: int| 0 <= o < m - 1 implies #[trigger] ga1[o] as int == gacc(s0, iv, 0, gp2[o] as int, rs2[o], rs2[o + 1])
            && (s0.vc ==> gn1[o] == gc2[o]) by {
            assert(rs2[o] == rs[o] && rs2[o + 1] == rs[o + 1]);
            assert(gc2[o] == gc[o]);
            assert(gp2[o] == gp[o]);
            assert(ga[o] as int == gacc(s0, iv, 0, gp[o] as int, rs[o], rs[o + 1]) && (s0.vc ==> gn[o] == gc[o]));
            assert(ga1[o] == ga[o]);
            assert(gn1[o] == gn[o]);
        }
        assert(rs2[m] == t + 1);
        (gp2, gc2, ga1, gn1, rs2)
    }
}

proof fn lemma_fz_end(sh: Shape, n: int, tt: HvTest, lo: int, hi: int, cap: int, m: int, c: int, s: int,
    gp: Seq<usize>, gc: Seq<i64>, ga: Seq<i128>, gn: Seq<i64>, rs: Seq<int>, keys: Seq<i64>, k: int,
    keys2: Seq<i64>, k2: int)
    -> (g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>))
    requires
        shape_wf(sh),
        dshape(sh, hi),
        sh.na == 1,
        tt.p == 0,
        !tt.all ==> tt.j < sh.na,
        0 <= lo <= hi,
        hi <= n < NULL_ID,
        fz_ok(sh, n, tt, lo, hi, cap, hi, m, c, s, gp, gc, ga, gn, rs, keys, k),
        k <= m,
        i128_ok(s),
        m > 0 ==> {
            &&& keys2.len() == keys.len()
            &&& (forall|x: int| 0 <= x < k ==> keys2[x] == keys[x])
            &&& (k < keys.len() ==> keys2[k] as int == tt.klo + gp[m - 1] as int)
            &&& k2 == if hv1(tt, c, s) { k + 1 } else { k }
            &&& k2 <= keys.len()
        },
        m == 0 ==> keys2 == keys && k2 == k,
    ensures
        cmp_exact(sh, ident_iv(n), lo, hi, g.0, g.1, g.2, g.3),
        g.0.len() == m,
        m > 0 ==> g.0[0] == gp[0] && g.0[m - 1] == gp[m - 1],
        k2 <= keys2.len(),
        keys2.subrange(0, k2) == pkeys(tt, sh, g.0, g.1, g.2, g.3, m),
{
    let s0 = sh;
    let iv = ident_iv(n);
    let ga2 = if m > 0 { ga.update(m - 1, s as i128) } else { ga };
    let gn2 = if m > 0 && s0.vc { gn.update(m - 1, c as i64) } else { gn };
    assert(fz_ok(s0, n, tt, lo, hi, cap, hi, m, c, s, gp, gc, ga, gn, rs, keys, k));
    if m > 0 {
        lemma_fz_close(s0, n, tt, lo, hi, cap, hi, m, c, s, gp, gc, ga, gn, rs, keys, k, ga2, gn2, keys2, k2);
    }
    assert(rs[m] == hi);
    assert(gc.len() == gp.len());
    assert(ga2.len() == gp.len() * s0.na);
    assert forall|o: int, j: int| 0 <= o < m && 0 <= j < s0.na implies
        #[trigger] ga2[cix(o, j, s0.na as int)] as int == gacc(s0, iv, j, gp[o] as int, rs[o], rs[o + 1]) by {
        assert(j == 0);
        assert(cix(o, 0, 1) == o);
    }
    if s0.vc {
        assert forall|o: int, j: int| 0 <= o < m && 0 <= j < s0.na implies
            #[trigger] gn2[cix(o, j, s0.na as int)] == gc[o] by {
            assert(j == 0);
            assert(cix(o, 0, 1) == o);
            assert(ga2[o] as int == gacc(s0, iv, 0, gp[o] as int, rs[o], rs[o + 1]));
        }
    }
    lemma_runs_cmp(s0, iv, lo, hi, gp, gc, ga2, gn2, rs, m);
    crate::agent::aggregation::dense::dense_group_by::lemma_trunc_view(s0, iv, lo, hi, gp, gc, ga2, gn2, m);
    lemma_pkeys_trunc(tt, s0, gp, gc, ga2, gn2, gp.subrange(0, m), gc.subrange(0, m),
        ga2.subrange(0, m * s0.na), gn2.subrange(0, nnlen(s0, m)), m);
    if m > 0 {
        assert(rs[0] < rs[m]);
    } else {
        assert(keys2.subrange(0, k2) =~= Seq::<i64>::empty());
    }
    (gp.subrange(0, m), gc.subrange(0, m), ga2.subrange(0, m * s0.na), gn2.subrange(0, nnlen(s0, m)))
}

/// Rows `lo .. hi` of the identity list of `n` rows of a direct one-aggregate shape: the passing keys into
/// `keys[0 .. nk]`, the first and last groups and the number `m` of runs, the run list as ghost sequences (`false`:
/// a key outside the radix, a key below the previous row's, or an overflow). One pass, no branch on run ends: each
/// row closes the open run when it opens a new one (its key written at `k`, kept when it passes); a SUM of a 32-bit
/// column (or a count) runs in `i64`, any other aggregate in `i128`.
#[verifier::spinoff_prover]
pub fn fused_chunk(sh: &Shape, tt: &HvTest, n: usize, lo: usize, hi: usize, keys: &mut Vec<i64>)
    -> (r: (usize, usize, usize, usize, bool, Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>))
    requires
        shape_wf(*sh),
        dshape(*sh, hi as int),
        sh.na == 1,
        tt.p == 0,
        !tt.all ==> tt.j < sh.na,
        tt.klo + rads(*sh)[0] - 1 <= i64::MAX,
        lo <= hi <= n,
        n < NULL_ID,
        hi - lo < old(keys)@.len(),
    ensures
        final(keys)@.len() == old(keys)@.len(),
        r.4 ==> {
            let g = r.5@;
            &&& cmp_exact(*sh, ident_iv(n as int), lo as int, hi as int, g.0, g.1, g.2, g.3)
            &&& g.0.len() == r.3
            &&& r.3 > 0 ==> r.1 == g.0[0] && r.2 == g.0[r.3 - 1]
            &&& r.0 <= final(keys)@.len()
            &&& final(keys)@.subrange(0, r.0 as int) == pkeys(*tt, *sh, g.0, g.1, g.2, g.3, r.3 as int)
        },
    no_unwind
{
    let ghost s0 = *sh;
    let ghost iv = ident_iv(n as int);
    let ghost cap = (hi - lo) as int;
    let ghost e0: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>) = (Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty());
    let kcl: KeyCol = sh.keys[0];
    let kc = &kcl;
    let ghost kcs = *kc;
    let rad = sh.radix[0];
    let klo = match kc {
        KeyCol::I32 { lo, .. } => *lo,
        KeyCol::I64 { lo, .. } => *lo,
        _ => 0,
    };
    // the key values with a digit: klo ..= kmax
    let kmax128: i128 = klo as i128 + rad as i128 - 1;
    let kmax: i64 = if kmax128 > i64::MAX as i128 { i64::MAX } else { kmax128 as i64 };
    let op = sh.ops[0];
    let tkl = tt.klo;
    proof {
        assert(kc_wf(kcs));
        assert(klo as int == kbase(kcs));
        assert(rads(s0)[0] == rad as int);
        reveal_with_fuel(prodr, 2);
        assert(s0.ng as int == prodr(rads(s0), 1));
        assert(prodr(rads(s0), 0) == 1);
        assert(s0.ng as int == rad as int);
        assert(darg(s0.exprs@[0], s0.ops@[0], hi as int));
    }
    // the argument column (none for a constant of the counts)
    let cl: Option<NCol> = match &sh.exprs[0] {
        NExpr::Col { col, .. } => Some(match col {
            NCol::I32(v) => NCol::I32(v),
            NCol::I64(v) => NCol::I64(v),
            NCol::N(v) => NCol::N(v),
        }),
        _ => None,
    };
    let nocol = match &cl {
        Some(_) => false,
        None => true,
    };
    if (op == 1 || op == 2 || op == 3) && nocol {
        return (0, 0, 0, 0, false, Ghost(e0));
    }
    let accum = op == 1 || op == 2 || op == 3;
    // a count, or a SUM of a 32-bit column: the fast loop in i64
    let o32: Option<&'static [i32]> = match &cl {
        Some(NCol::I32(v)) => Some(*v),
        _ => None,
    };
    let fast = !accum || (op == 1 && match &cl { Some(NCol::I32(_)) => true, _ => false });
    let ghost mut gp: Seq<usize> = Seq::new(cap as nat, |i: int| 0usize);
    let ghost mut gc: Seq<i64> = Seq::new(cap as nat, |i: int| 0i64);
    let ghost mut ga: Seq<i128> = Seq::new(cap as nat, |i: int| 0i128);
    let ghost mut gn: Seq<i64> = Seq::new(nnlen(s0, cap) as nat, |i: int| 0i64);
    let ghost mut rs: Seq<int> = seq![lo as int];
    let mut m: usize = 0;
    let mut c: i64 = 0;
    let mut sv: i128 = 0;
    let mut prev: i64 = 0;
    let mut pd: usize = 0;
    let mut first: usize = 0;
    let mut k: usize = 0;
    let mut t: usize = lo;
    proof {
        lemma_runs_empty(s0, iv, lo as int, gp, gc);
        assert(keys@.subrange(0, 0) =~= Seq::<i64>::empty());
    }
    if fast {
        let mut s64: i64 = 0;
        while t < hi
            invariant
                s0 == *sh,
                shape_wf(s0),
                dshape(s0, hi as int),
                s0.na == 1,
                tt.p == 0,
                !tt.all ==> tt.j < s0.na,
                tkl == tt.klo,
                tt.klo + rads(s0)[0] - 1 <= i64::MAX,
                kcs == s0.keys@[0],
                *kc == kcs,
                kc_wf(kcs),
                klo as int == kbase(kcs),
                kmax as int == if klo + rad - 1 > i64::MAX { i64::MAX as int } else { klo + rad - 1 },
                rad as int == s0.radix@[0],
                rads(s0)[0] == rad as int,
                s0.ng as int == rad as int,
                op == s0.ops@[0],
                accum == (op == 1 || op == 2 || op == 3),
                accum ==> op == 1 && s0.exprs@[0] is Col && o32 is Some && NCol::I32(o32->Some_0) == s0.exprs@[0]->col
                    && hi <= o32->Some_0@.len(),
                iv == ident_iv(n as int),
                lo <= t <= hi,
                hi <= n,
                n < NULL_ID,
                cap == (hi - lo) as int,
                hi - lo < keys@.len(),
                keys@.len() == old(keys)@.len(),
                fz_ok(s0, n as int, *tt, lo as int, hi as int, cap, t as int, m as int, c as int, s64 as int, gp, gc, ga, gn,
                    rs, keys@, k as int),
                k <= m,
                c <= t - lo,
                !accum ==> s64 == 0,
                m > 0 ==> -(c as int) * 0x8000_0000 <= s64 <= (c as int) * 0x8000_0000,
                m > 0 ==> prev as int == kraw(kcs, t - 1) && gp[m - 1] as int == prev - klo && pd == gp[m - 1]
                    && first == gp[0],
                (pd as int) < rad as int,
                m == 0 ==> pd == 0,
            decreases hi - t,
        {
            let x = kget(kc, t);
            if x < klo || x > kmax {
                return (0, 0, 0, 0, false, Ghost(e0));
            }
            if m > 0 && x < prev {
                return (0, 0, 0, 0, false, Ghost(e0));
            }
            let d = (x - klo) as usize;
            let nw = m == 0 || x != prev;
            let w: i64 = match o32 {
                Some(v) => if accum { v[t] as i64 } else { 0 },
                None => 0,
            };
            // the open run ends before this row: its comparison, its key written at `k` (kept when it passes)
            let ghost kz = keys@;
            let pass = if m > 0 && nw { hv_one(tt, c, s64 as i128) } else { false };
            keys[k] = tkl + pd as i64;
            let k2: usize = if pass { k + 1 } else { k };
            let s2: i64 = if !accum { 0 } else if nw { w } else { s64 + w };
            let m2: usize = if nw { m + 1 } else { m };
            let c2: i64 = if nw { 1 } else { c + 1 };
            let first2: usize = if m == 0 { d } else { first };
            proof {
                lemma_dargs(s0, n as int, hi as int, t as int);
                if accum {
                    assert(rval(s0, iv, 0, t as int) == w);
                }
                let r = lemma_fz_step(s0, n as int, *tt, lo as int, hi as int, cap, t as int, m as int, c as int, s64 as int,
                    gp, gc, ga, gn, rs, kz, k as int, d as int, nw, s2 as int, keys@, k2 as int);
                gp = r.0;
                gc = r.1;
                ga = r.2;
                gn = r.3;
                rs = r.4;
            }
            m = m2;
            c = c2;
            s64 = s2;
            prev = x;
            pd = d;
            first = first2;
            k = k2;
            t = t + 1;
        }
        sv = s64 as i128;
    } else {
        while t < hi
            invariant
                s0 == *sh,
                shape_wf(s0),
                dshape(s0, hi as int),
                s0.na == 1,
                tt.p == 0,
                !tt.all ==> tt.j < s0.na,
                tkl == tt.klo,
                tt.klo + rads(s0)[0] - 1 <= i64::MAX,
                kcs == s0.keys@[0],
                *kc == kcs,
                kc_wf(kcs),
                klo as int == kbase(kcs),
                kmax as int == if klo + rad - 1 > i64::MAX { i64::MAX as int } else { klo + rad - 1 },
                rad as int == s0.radix@[0],
                rads(s0)[0] == rad as int,
                s0.ng as int == rad as int,
                op == s0.ops@[0],
                accum == (op == 1 || op == 2 || op == 3),
                cl matches Some(cc) ==> s0.exprs@[0] is Col && cc == s0.exprs@[0]->col && hi <= ncol_len(cc),
                cl is None ==> !accum,
                s0.exprs@[0] is Col ==> cl is Some,
                iv == ident_iv(n as int),
                lo <= t <= hi,
                hi <= n,
                n < NULL_ID,
                cap == (hi - lo) as int,
                hi - lo < keys@.len(),
                keys@.len() == old(keys)@.len(),
                fz_ok(s0, n as int, *tt, lo as int, hi as int, cap, t as int, m as int, c as int, sv as int, gp, gc, ga, gn,
                    rs, keys@, k as int),
                k <= m,
                c <= t - lo,
                m > 0 ==> prev as int == kraw(kcs, t - 1) && gp[m - 1] as int == prev - klo && pd == gp[m - 1]
                    && first == gp[0],
                (pd as int) < rad as int,
                m == 0 ==> pd == 0,
            decreases hi - t,
        {
            let x = kget(kc, t);
            if x < klo || x > kmax {
                return (0, 0, 0, 0, false, Ghost(e0));
            }
            if m > 0 && x < prev {
                return (0, 0, 0, 0, false, Ghost(e0));
            }
            let d = (x - klo) as usize;
            let nw = m == 0 || x != prev;
            let w: i128 = match &cl {
                Some(cc) => cget(cc, t),
                None => 0,
            };
            let ghost kz = keys@;
            let pass = if m > 0 && nw { hv_one(tt, c, sv) } else { false };
            keys[k] = tkl + pd as i64;
            let k2: usize = if pass { k + 1 } else { k };
            let s2: i128 = if !accum {
                0
            } else if nw {
                w
            } else if op == 1 {
                match add_ck(sv, w) {
                    Some(z) => z,
                    None => {
                        return (0, 0, 0, 0, false, Ghost(e0));
                    },
                }
            } else if (op == 2 && w < sv) || (op == 3 && w > sv) {
                w
            } else {
                sv
            };
            let m2: usize = if nw { m + 1 } else { m };
            let c2: i64 = if nw { 1 } else { c + 1 };
            let first2: usize = if m == 0 { d } else { first };
            proof {
                lemma_dargs(s0, n as int, hi as int, t as int);
                if s0.exprs@[0] is Col {
                    assert(rval(s0, iv, 0, t as int) == w);
                }
                let r = lemma_fz_step(s0, n as int, *tt, lo as int, hi as int, cap, t as int, m as int, c as int, sv as int,
                    gp, gc, ga, gn, rs, kz, k as int, d as int, nw, s2 as int, keys@, k2 as int);
                gp = r.0;
                gc = r.1;
                ga = r.2;
                gn = r.3;
                rs = r.4;
            }
            m = m2;
            c = c2;
            sv = s2;
            prev = x;
            pd = d;
            first = first2;
            k = k2;
            t = t + 1;
        }
    }
    // the last run ends with the chunk
    let ghost kz = keys@;
    let ghost kk = k;
    if m > 0 {
        let pass = hv_one(tt, c, sv);
        keys[k] = tkl + pd as i64;
        k = if pass { k + 1 } else { k };
    }
    let ghost g = lemma_fz_end(s0, n as int, *tt, lo as int, hi as int, cap, m as int, c as int, sv as int,
        gp, gc, ga, gn, rs, kz, kk as int, keys@, k as int);
    (k, first, pd, m, true, Ghost(g))
}

// =========================================================================================== chunk tasks

/// The task output: the passing keys (`nk` of them), the first and last groups, the number of runs.
pub type DOut = (Vec<i64>, usize, usize, usize, usize, bool);

/// The chunk task of the direct HAVING scan: rows `lo .. hi` of the identity list of `n` rows, keys into its own
/// buffer (reused from round to round).
pub struct DTask {
    pub sh: Arc<Shape>,
    pub t: HvTest,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub keys: Vec<i64>,
}

impl WorkerTask for DTask {
    type Output = DOut;

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& dshape(*self.sh, self.hi as int)
        &&& self.sh.na == 1
        &&& self.t.p == 0
        &&& (!self.t.all ==> self.t.j < self.sh.na)
        &&& self.t.klo + rads(*self.sh)[0] - 1 <= i64::MAX
        &&& self.lo <= self.hi <= self.n
        &&& self.n < NULL_ID
        &&& self.hi - self.lo < self.keys@.len()
    }

    open spec fn post(&self, out: DOut) -> bool {
        &&& out.0@.len() == self.keys@.len()
        &&& out.5 ==> exists|g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)|
                #[trigger] dk_ok(*self.sh, self.n as int, self.t, self.lo as int, self.hi as int, out, g)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: DOut) {
        let DTask { sh, t, n, lo, hi, keys } = self;
        let mut keys = keys;
        let (k, first, last, m, ok, g) = fused_chunk(&*sh, &t, n, lo, hi, &mut keys);
        let out = (keys, k, first, last, m, ok);
        proof {
            if ok {
                assert(dk_ok(*sh, n as int, t, lo as int, hi as int, out, g@));
            }
        }
        out
    }
}

// =========================================================================================== the scan

/// Append a chunk task's output (rows `mid .. hi`) to the merged state (`None`: the task failed, or its first group
/// does not follow the merged list's last one).
#[verifier::spinoff_prover]
fn absorb_d(sh: &Shape, t: &HvTest, o: &DOut, out: &mut Vec<i64>, have: &mut bool, last: &mut usize,
    Ghost(n): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>,
    Ghost(g): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>, Ghost(q): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)
    -> (r: Option<Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>>)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        0 <= mid <= hi,
        o.5 ==> dk_ok(*sh, n, *t, mid, hi, *o, q),
        mstate(*sh, ident_iv(n), *t, mid, g, old(out)@, *old(have), *old(last)),
    ensures
        r matches Some(g2) ==> o.5 && mstate(*sh, ident_iv(n), *t, hi, g2@, final(out)@, *final(have), *final(last)),
{
    let ghost s = *sh;
    let ghost iv = ident_iv(n);
    let ghost (pv, cv, avv, nv) = g;
    let ghost (q0, d0, b0, w0) = q;
    proof {
        reveal(mstate);
    }
    if !o.5 {
        return None;
    }
    let kb: &Vec<i64> = &o.0;
    let nkb = o.1;
    let ml = o.4;
    if ml > 0 && *have && *last >= o.2 {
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
    proof {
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
        *last = o.3;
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

/// A task output of the chunk `lo .. hi`: its buffer of `cap` keys back, and when it succeeded a run list it stands
/// for.
#[verifier::opaque]
pub open spec fn dout_ok(s: Shape, n: int, t: HvTest, lo: int, hi: int, cap: int, o: DOut) -> bool {
    &&& o.0@.len() == cap
    &&& o.5 ==> exists|g: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)| #[trigger] dk_ok(s, n, t, lo, hi, o, g)
}

/// The chunk tasks of chunks `q .. q1` on threads, each with a keys buffer of the pool.
#[verifier::spinoff_prover]
fn round_d(sha: &Arc<Shape>, total: usize, t: HvTest, bs: &Vec<usize>, q: usize, q1: usize, pool: &mut Vec<Vec<i64>>,
    cap: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<DOut>>)
    requires
        shape_wf(**sha),
        dshape(**sha, total as int),
        sha.na == 1,
        total < NULL_ID,
        bounds_ok(bs@, total as int),
        chunks_fit(bs@, cap - 1),
        1 <= cap,
        q < q1 < bs@.len(),
        q1 - q <= MAX_WORKERS,
        q1 - q <= old(pool)@.len(),
        !t.all ==> t.j < sha.na,
        t.p == 0,
        t.klo + rads(**sha)[0] - 1 <= i64::MAX,
        forall|i: int| 0 <= i < old(pool)@.len() ==> (#[trigger] old(pool)@[i])@.len() == cap,
    ensures
        forall|i: int| 0 <= i < final(pool)@.len() ==> (#[trigger] final(pool)@[i])@.len() == cap,
        final(pool)@.len() == old(pool)@.len() - (q1 - q),
        r matches Some(outs) ==> outs@.len() == q1 - q
            && forall|z: int| 0 <= z < q1 - q ==>
                #[trigger] dout_ok(**sha, total as int, t, bs@[q + z] as int, bs@[q + z + 1] as int, cap as int, outs@[z]),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost ni = total as int;
    let ghost pl0 = pool@.len();
    let k = q1 - q;
    let mut tasks: Vec<DTask> = Vec::new();
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q,
            q < q1 < bs@.len(),
            k <= MAX_WORKERS,
            bounds_ok(bs@, ni),
            chunks_fit(bs@, cap - 1),
            1 <= cap,
            ni == total as int,
            total < NULL_ID,
            **sha == s,
            shape_wf(s),
            dshape(s, total as int),
            s.na == 1,
            !t.all ==> t.j < s.na,
            t.p == 0,
            t.klo + rads(s)[0] - 1 <= i64::MAX,
            tasks@.len() == x,
            forall|y2: int| 0 <= y2 < x ==> {
                &&& (#[trigger] tasks@[y2]).pre()
                &&& *tasks@[y2].sh == s
                &&& tasks@[y2].t == t
                &&& tasks@[y2].n == total
                &&& tasks@[y2].lo == bs@[q + y2]
                &&& tasks@[y2].hi == bs@[q + y2 + 1]
                &&& tasks@[y2].keys@.len() == cap
            },
            pool@.len() == pl0 - x,
            k <= pl0,
            forall|i: int| 0 <= i < pool@.len() ==> (#[trigger] pool@[i])@.len() == cap,
        decreases k - x,
    {
        let lo = bs[q + x];
        let hi = bs[q + x + 1];
        proof {
            assert(bs@[q + x] <= bs@[q + x + 1]);
            assert(bs@[q + x + 1] <= bs@[q + x] + (cap - 1));
            lemma_bounds_le(bs@, ni, q + x + 1);
            assert(dshape(s, hi as int)) by {
                assert forall|j: int| 0 <= j < s.na implies darg(#[trigger] s.exprs@[j], s.ops@[j], hi as int) by {
                    assert(darg(s.exprs@[j], s.ops@[j], total as int));
                }
            }
        }
        let ghost pz = pool@;
        let kb = match pool.pop() {
            Some(b) => b,
            None => {
                return None;
            },
        };
        proof {
            assert(kb == pz[pz.len() - 1]);
            assert forall|i: int| 0 <= i < pool@.len() implies (#[trigger] pool@[i])@.len() == cap by {
                assert(pool@[i] == pz[i]);
            }
        }
        let task = DTask { sh: sha.clone(), t, n: total, lo, hi, keys: kb };
        proof {
            assert(task.pre());
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|y2: int| 0 <= y2 < x + 1 implies {
                &&& (#[trigger] tasks@[y2]).pre()
                &&& *tasks@[y2].sh == s
                &&& tasks@[y2].t == t
                &&& tasks@[y2].n == total
                &&& tasks@[y2].lo == bs@[q + y2]
                &&& tasks@[y2].hi == bs@[q + y2 + 1]
                &&& tasks@[y2].keys@.len() == cap
            } by {
                if y2 < x {
                    assert(tasks@[y2] == t0[y2]);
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
        assert forall|z: int| 0 <= z < q1 - q implies
            #[trigger] dout_ok(s, total as int, t, bs@[q + z] as int, bs@[q + z + 1] as int, cap as int, outs@[z]) by {
            assert(ts[z].post(outs@[z]));
            reveal(dout_ok);
        }
    }
    Some(outs)
}

/// One task output appended to the merged state (`absorb_d` with the run list the output stands for).
fn absorb_one(sh: &Shape, t: &HvTest, o: &DOut, out: &mut Vec<i64>, have: &mut bool, last: &mut usize,
    Ghost(n): Ghost<int>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>, Ghost(cap): Ghost<int>,
    Ghost(g): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)
    -> (r: Option<Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>>)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        0 <= lo <= hi,
        dout_ok(*sh, n, *t, lo, hi, cap, *o),
        mstate(*sh, ident_iv(n), *t, lo, g, old(out)@, *old(have), *old(last)),
    ensures
        o.0@.len() == cap,
        r matches Some(g2) ==> mstate(*sh, ident_iv(n), *t, hi, g2@, final(out)@, *final(have), *final(last)),
{
    proof {
        reveal(dout_ok);
    }
    let ghost qg: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>) = if o.5 {
        choose|g3: (Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)| #[trigger] dk_ok(*sh, n, *t, lo, hi, *o, g3)
    } else {
        (Seq::empty(), Seq::empty(), Seq::empty(), Seq::empty())
    };
    absorb_d(sh, t, o, out, have, last, Ghost(n), Ghost(lo), Ghost(hi), Ghost(g), Ghost(qg))
}

/// Append the outputs of the chunk tasks of chunks `q .. q1` to the merged state in chunk order, their buffers back
/// to the pool.
#[verifier::spinoff_prover]
fn merge_d(sh: &Shape, t: &HvTest, outs: Vec<DOut>, out: &mut Vec<i64>, have: &mut bool, last: &mut usize,
    bs: &Vec<usize>, q: usize, q1: usize, pool: &mut Vec<Vec<i64>>, cap: usize, total: usize,
    Ghost(g): Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)
    -> (r: Option<Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>>)
    requires
        shape_wf(*sh),
        !t.all ==> t.j < sh.na,
        bounds_ok(bs@, total as int),
        q < q1 < bs@.len(),
        outs@.len() == q1 - q,
        forall|z: int| 0 <= z < q1 - q ==>
            #[trigger] dout_ok(*sh, total as int, *t, bs@[q + z] as int, bs@[q + z + 1] as int, cap as int, outs@[z]),
        mstate(*sh, ident_iv(total as int), *t, bs@[q as int] as int, g, old(out)@, *old(have), *old(last)),
        forall|i: int| 0 <= i < old(pool)@.len() ==> (#[trigger] old(pool)@[i])@.len() == cap,
    ensures
        forall|i: int| 0 <= i < final(pool)@.len() ==> (#[trigger] final(pool)@[i])@.len() == cap,
        r matches Some(g2) ==> mstate(*sh, ident_iv(total as int), *t, bs@[q1 as int] as int, g2@, final(out)@,
            *final(have), *final(last)) && final(pool)@.len() == old(pool)@.len() + (q1 - q),
{
    let ghost s = *sh;
    let ghost iv = ident_iv(total as int);
    let ghost ni = total as int;
    let ghost p0 = pool@.len();
    let ghost o0 = outs@;
    let ghost mut gg = g;
    let k = q1 - q;
    let mut outs = outs;
    let mut y: usize = 0;
    while y < k
        invariant
            y <= k,
            k == q1 - q,
            q < q1 < bs@.len(),
            bounds_ok(bs@, ni),
            ni == total as int,
            o0.len() == k,
            outs@ == o0.subrange(y as int, k as int),
            forall|z: int| 0 <= z < k ==>
                #[trigger] dout_ok(s, ni, *t, bs@[q + z] as int, bs@[q + z + 1] as int, cap as int, o0[z]),
            shape_wf(s),
            *sh == s,
            !t.all ==> t.j < s.na,
            iv == ident_iv(ni),
            mstate(s, iv, *t, bs@[q + y] as int, gg, out@, *have, *last),
            pool@.len() == p0 + y,
            forall|i: int| 0 <= i < pool@.len() ==> (#[trigger] pool@[i])@.len() == cap,
        decreases k - y,
    {
        let o = outs.remove(0);
        let ghost lo = bs@[q + y] as int;
        let ghost hi = bs@[q + y + 1] as int;
        proof {
            assert(o == o0[y as int]);
            assert(dout_ok(s, ni, *t, lo, hi, cap as int, o));
            lemma_bounds_le(bs@, ni, q + y + 1);
            assert(bs@[q + y] <= bs@[q + y + 1]);
            assert(0 <= lo);
        }
        let g2 = match absorb_one(sh, t, &o, out, have, last, Ghost(ni), Ghost(lo), Ghost(hi), Ghost(cap as int), Ghost(gg)) {
            Some(g2) => g2,
            None => {
                return None;
            },
        };
        proof {
            gg = g2@;
        }
        let (kb, _nk, _f, _l, _m, _ok) = o;
        let ghost pl0 = pool@;
        pool.push(kb);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies (#[trigger] pool@[i])@.len() == cap by {
                if i < pl0.len() {
                    assert(pool@[i] == pl0[i]);
                }
            }
        }
        y = y + 1;
    }
    Some(Ghost(gg))
}

/// The keys of the passing groups of `GROUP BY` over the identity list of `total` rows of a direct one-aggregate
/// shape, with the exact list as ghost sequences, by rounds of fused chunk tasks over the chunks `bs` (`None`: not
/// such a shape, or a chunk the fused scan does not handle; as `parallel_having::hv_scan_all`).
#[verifier::spinoff_prover]
pub fn hv_scan_direct(sha: &Arc<Shape>, total: usize, t: HvTest, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<i64>, Ghost<(Seq<usize>, Seq<i64>, Seq<i128>, Seq<i64>)>)>)
    requires
        shape_wf(**sha),
        total < NULL_ID,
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
    if sh.na != 1 || !dshape_ok(sh, total) {
        return None;
    }
    proof {
        assert(t.p == 0);
    }
    // one chunk per worker (no arrays per chunk: only the keys buffer, touched where keys are written), at most
    // DIRECT_ROWS rows, each boundary moved to a key change
    let mut rr = total / workers + 1;
    if rr > DIRECT_ROWS {
        rr = DIRECT_ROWS;
    }
    let bs = aligned_bounds_all(sh, total, rr);
    let nc = bs.len() - 1;
    let mut cap0: usize = 0;
    let mut y0: usize = 0;
    while y0 < nc
        invariant
            y0 <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            ni == total as int,
            cap0 <= total,
            forall|y2: int| 0 <= y2 < y0 ==> #[trigger] bs@[y2 + 1] <= bs@[y2] + cap0,
        decreases nc - y0,
    {
        proof {
            lemma_bounds_le(bs@, ni, y0 + 1);
            assert(bs@[y0 as int] <= bs@[y0 + 1]);
        }
        let w = bs[y0 + 1] - bs[y0];
        if w > cap0 {
            cap0 = w;
        }
        y0 = y0 + 1;
    }
    proof {
        assert(chunks_fit(bs@, cap0 as int));
    }
    let cap = cap0 + 1;
    // one keys buffer per concurrent task, reused by every round (fresh pages: only written keys touch them)
    let kp = if nc < workers { nc } else { workers };
    let mut pool: Vec<Vec<i64>> = Vec::new();
    let mut y: usize = 0;
    while y < kp
        invariant
            y <= kp,
            pool@.len() == y,
            forall|i: int| 0 <= i < pool@.len() ==> (#[trigger] pool@[i])@.len() == cap,
        decreases kp - y,
    {
        let ghost p0 = pool@;
        pool.push(zero_i64_fresh(cap));
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies (#[trigger] pool@[i])@.len() == cap by {
                if i < p0.len() {
                    assert(pool@[i] == p0[i]);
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
            chunks_fit(bs@, cap - 1),
            1 <= cap,
            1 <= workers <= MAX_WORKERS,
            ni == total as int,
            total < NULL_ID,
            **sha == s,
            *sh == s,
            shape_wf(s),
            dshape(s, total as int),
            s.na == 1,
            iv == ident_iv(total as int),
            !t.all ==> t.j < s.na,
            t.p == 0,
            t.klo + rads(s)[0] - 1 <= i64::MAX,
            mstate(s, iv, t, bs@[q as int] as int, g, out@, have, last),
            kp <= workers,
            kp == nc || kp == workers,
            pool@.len() == kp,
            forall|i: int| 0 <= i < pool@.len() ==> (#[trigger] pool@[i])@.len() == cap,
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let outs = match round_d(sha, total, t, &bs, q, q1, &mut pool, cap, dispatch) {
            Some(o) => o,
            None => {
                return None;
            },
        };
        let g2 = match merge_d(sh, &t, outs, &mut out, &mut have, &mut last, &bs, q, q1, &mut pool, cap, total, Ghost(g)) {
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

} // verus!
