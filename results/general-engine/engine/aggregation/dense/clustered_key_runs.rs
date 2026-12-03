//! Run kernel of `dense_group_by` over a key column whose equal values are contiguous (stored sorted or clustered): the run
//! list of rows `lo .. hi` of the identity tuple list (tuple `t` is row `t` of the one input) read straight from
//! the typed column slices, without id lists, group-index blocks or per-tuple argument evaluation. The shape must
//! have one key, a stored integer column of the input (`KeyCol::I32` / `I64`, no NULL digit), and aggregates whose
//! arguments are bare columns of the input or (COUNT(*) / COUNT) constants (`dshape`).
//!
//! Pass 1 (`runs_key`) walks the key column: a run is a maximal stretch of equal values; each run appends one entry
//! (its dense group, the value minus `lo`, and its row count) and its group must exceed the last entry's (a smaller
//! one stops the kernel: the key is not clustered). The runs are kept as ghost boundaries `rs` (`runs_ok`: every row
//! before entry `o`'s run has a smaller group, every row inside it its group, every row after it a larger one).
//! Pass 2 (`run_col`), one per aggregate, walks the argument column run by run (the run lengths are the counts) and
//! writes each entry's accumulator. `lemma_runs_cmp` turns the runs and cells into `dense_group_by::cmp_ok`, the exact list of
//! the rows, so the kernel's output stands wherever `columnar_accumulation::acc_rows_run` 's does.
use vstd::prelude::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{NExpr, nx_spec};
use crate::agent::aggregation::dense::dense_group_by::{
    KeyCol, Shape, kc_k, shape_wf, rtup, ident_iv, gidx, rads, vrad, kc_wf, kdigit, kd, alldig, digits, enc, rfull,
    anull, rgood, gcount, ing, gnn, ingv, gacc, lemma_gzero, lemma_merge, nnlen, cix, cmp_ok, cells_at, listed,
    lemma_gcount_witness, prodr, rval, astep, lemma_cix, lemma_row_base
};
use crate::agent::aggregation::dense::columnar_accumulation::tail_zero;
use crate::agent::support::checked_arithmetic::{add_ck, i128_ok};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val};

verus! {

// =========================================================================================== the direct shape

pub open spec fn klen(kc: KeyCol) -> int {
    match kc {
        KeyCol::Dict { len, .. } => len as int,
        KeyCol::I32 { len, .. } => len as int,
        KeyCol::I64 { len, .. } => len as int,
        KeyCol::Rid { len, .. } => len as int,
        KeyCol::C16 { len, .. } => len as int,
        KeyCol::C32 { len, .. } => len as int,
    }
}

pub open spec fn kraw(kc: KeyCol, t: int) -> int {
    match kc {
        KeyCol::I32 { v, .. } => v@[t] as int,
        KeyCol::I64 { w, .. } => w@[t] as int,
        _ => 0,
    }
}

/// The value subtracted for the digit.
pub open spec fn kbase(kc: KeyCol) -> int {
    match kc {
        KeyCol::I32 { lo, .. } => lo as int,
        KeyCol::I64 { lo, .. } => lo as int,
        _ => 0,
    }
}

/// One key: a stored integer column of input 0 with at least `hi` rows, no NULL digit.
pub open spec fn dkey(sh: Shape, hi: int) -> bool {
    &&& sh.keys@.len() == 1
    &&& !sh.knul@[0]
    &&& (sh.keys@[0] is I32 || sh.keys@[0] is I64)
    &&& kc_k(sh.keys@[0]) == 0
    &&& hi <= klen(sh.keys@[0])
}

/// The argument of an aggregate of accumulation `op`: a column of input 0 with at least `hi` rows, or a constant
/// of COUNT(*) / COUNT.
pub open spec fn darg(e: NExpr, op: u8, hi: int) -> bool {
    match e {
        NExpr::Col { k, col, len } => k == 0 && hi <= len,
        NExpr::Const(_) => op == 0 || op == 4,
        _ => false,
    }
}

pub open spec fn dshape(sh: Shape, hi: int) -> bool {
    &&& dkey(sh, hi)
    &&& forall|j: int| 0 <= j < sh.na ==> darg(#[trigger] sh.exprs@[j], sh.ops@[j], hi)
}

pub fn dshape_ok(sh: &Shape, hi: usize) -> (r: bool)
    requires shape_wf(*sh),
    ensures r ==> dshape(*sh, hi as int),
    no_unwind
{
    if sh.keys.len() != 1 || sh.knul.len() != 1 || sh.knul[0] {
        return false;
    }
    let ok = match &sh.keys[0] {
        KeyCol::I32 { k, len, .. } => *k == 0 && hi <= *len,
        KeyCol::I64 { k, len, .. } => *k == 0 && hi <= *len,
        _ => false,
    };
    if !ok {
        return false;
    }
    let na = sh.na;
    let mut j: usize = 0;
    while j < na
        invariant
            shape_wf(*sh),
            na == sh.na,
            j <= na,
            forall|j2: int| 0 <= j2 < j ==> darg(#[trigger] sh.exprs@[j2], sh.ops@[j2], hi as int),
        decreases na - j,
    {
        let op = sh.ops[j];
        let a = match &sh.exprs[j] {
            NExpr::Col { k, len, .. } => *k == 0 && hi <= *len,
            NExpr::Const(_) => op == 0 || op == 4,
            _ => false,
        };
        if !a {
            return false;
        }
        j = j + 1;
    }
    true
}

// =========================================================================================== rows of the identity list

pub proof fn lemma_itup(n: int, t: int)
    requires 0 <= t < n,
    ensures rtup(ident_iv(n), t) == seq![t as u32],
{
    let iv = ident_iv(n);
    assert(iv.len() == 1);
    assert(iv[0][t] == t as u32);
    assert(rtup(iv, t) =~= seq![t as u32]);
}

pub proof fn lemma_dgidx(sh: Shape, n: int, hi: int, t: int)
    requires
        shape_wf(sh),
        dkey(sh, hi),
        0 <= t < hi,
        hi <= n < NULL_ID,
        0 <= kraw(sh.keys@[0], t) - kbase(sh.keys@[0]) < sh.radix@[0],
    ensures
        gidx(sh, rtup(ident_iv(n), t)) == Some(kraw(sh.keys@[0], t) - kbase(sh.keys@[0])),
{
    lemma_itup(n, t);
    let tup = rtup(ident_iv(n), t);
    let kc = sh.keys@[0];
    let d = kraw(kc, t) - kbase(kc);
    assert(rads(sh)[0] == sh.radix@[0] as int);
    assert(vrad(sh, 0) == rads(sh)[0]);
    assert(kc_wf(kc));
    assert(tup[0] == t as u32);
    assert(tup[0] as int == t);
    match kc {
        KeyCol::I32 { k, v, len, lo } => {
            assert(v@.len() == len);
            assert(t < len);
        },
        KeyCol::I64 { k, w, len, lo } => {
            assert(w@.len() == len);
            assert(t < len);
        },
        _ => {},
    }
    assert(kdigit(kc, vrad(sh, 0), tup) == Some(d));
    assert(kd(sh, 0, tup) == Some(d));
    assert(alldig(sh, tup));
    let ds = digits(sh, tup);
    assert(ds =~= seq![d]);
    reveal_with_fuel(enc, 2);
    assert(ds.drop_last() =~= Seq::<int>::empty());
    assert(enc(ds.drop_last(), rads(sh)) == 0);
    assert(enc(ds, rads(sh)) == d);
}

pub proof fn lemma_dargs(sh: Shape, n: int, hi: int, t: int)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        0 <= t < hi,
        hi <= n < NULL_ID,
    ensures
        rfull(ident_iv(n), t),
        forall|j: int| 0 <= j < sh.na ==> !#[trigger] anull(sh, j, rtup(ident_iv(n), t)),
        forall|j: int| 0 <= j < sh.na ==> #[trigger] nx_spec(sh.exprs@[j], rtup(ident_iv(n), t)) is Some,
        forall|j: int| 0 <= j < sh.na && sh.exprs@[j] is Col ==>
            #[trigger] nx_spec(sh.exprs@[j], rtup(ident_iv(n), t)) == Some(ncol_val(sh.exprs@[j]->col, t)),
{
    let iv = ident_iv(n);
    lemma_itup(n, t);
    let tup = rtup(iv, t);
    assert(tup[0] == t as u32);
    assert forall|k: int| 0 <= k < iv.len() implies #[trigger] iv[k][t] != NULL_ID by {
        assert(k == 0);
        assert(iv[0][t] == t as u32);
    }
    assert forall|j: int| 0 <= j < sh.na implies !#[trigger] anull(sh, j, tup) by {
        assert(darg(sh.exprs@[j], sh.ops@[j], hi));
    }
    assert forall|j: int| 0 <= j < sh.na implies #[trigger] nx_spec(sh.exprs@[j], tup) is Some by {
        assert(darg(sh.exprs@[j], sh.ops@[j], hi));
    }
    assert forall|j: int| 0 <= j < sh.na && sh.exprs@[j] is Col implies
        #[trigger] nx_spec(sh.exprs@[j], tup) == Some(ncol_val(sh.exprs@[j]->col, t)) by {
        assert(darg(sh.exprs@[j], sh.ops@[j], hi));
    }
}

pub proof fn lemma_drow(sh: Shape, n: int, hi: int, t: int)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        0 <= t < hi,
        hi <= n < NULL_ID,
        0 <= kraw(sh.keys@[0], t) - kbase(sh.keys@[0]) < sh.radix@[0],
    ensures
        gidx(sh, rtup(ident_iv(n), t)) == Some(kraw(sh.keys@[0], t) - kbase(sh.keys@[0])),
        rgood(sh, ident_iv(n), t),
        forall|j: int| 0 <= j < sh.na ==> !#[trigger] anull(sh, j, rtup(ident_iv(n), t)),
{
    lemma_dgidx(sh, n, hi, t);
    lemma_dargs(sh, n, hi, t);
}

// =========================================================================================== runs

pub open spec fn gof(sh: Shape, iv: Seq<Seq<u32>>, t: int) -> int {
    gidx(sh, rtup(iv, t))->Some_0
}

/// Row `t` against entry `o`: before the entry's run a smaller group, inside it the entry's, after it a larger one.
pub open spec fn rrel(sh: Shape, iv: Seq<Seq<u32>>, pos: Seq<usize>, rs: Seq<int>, o: int, t: int) -> bool {
    &&& t < rs[o] ==> gof(sh, iv, t) < pos[o] as int
    &&& rs[o] <= t < rs[o + 1] ==> gof(sh, iv, t) == pos[o] as int
    &&& rs[o + 1] <= t ==> gof(sh, iv, t) > pos[o] as int
}

/// The rows `lo .. rs[m]` as `m` runs: entry `o` is run `rs[o] .. rs[o + 1]` of group `pos[o]` with `cnt[o]` rows;
/// every row accumulated, no argument NULL.
pub open spec fn runs_ok(sh: Shape, iv: Seq<Seq<u32>>, lo: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int) -> bool {
    &&& 0 <= m
    &&& rs.len() == m + 1
    &&& m <= pos.len()
    &&& m <= cnt.len()
    &&& rs[0] == lo
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 <= m ==> #[trigger] rs[o1] < #[trigger] rs[o2]
    &&& forall|o: int| 0 <= o < m ==> (#[trigger] pos[o] as int) < sh.ng && cnt[o] as int == rs[o + 1] - rs[o]
    &&& forall|t: int| lo <= t < rs[m] ==> #[trigger] rgood(sh, iv, t)
    &&& forall|t: int, j: int| lo <= t < rs[m] && 0 <= j < sh.na ==> !#[trigger] anull(sh, j, rtup(iv, t))
    &&& forall|o: int, t: int| 0 <= o < m && lo <= t < rs[m] ==> #[trigger] rrel(sh, iv, pos, rs, o, t)
}

pub proof fn lemma_runs_empty(sh: Shape, iv: Seq<Seq<u32>>, lo: int, pos: Seq<usize>, cnt: Seq<i64>)
    ensures runs_ok(sh, iv, lo, pos, cnt, seq![lo], 0),
{
}

pub proof fn lemma_runs_push(sh: Shape, iv: Seq<Seq<u32>>, lo: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    pos2: Seq<usize>, cnt2: Seq<i64>, e: int, d: int)
    requires
        runs_ok(sh, iv, lo, pos, cnt, rs, m),
        m < pos.len(),
        m < cnt.len(),
        pos2.len() == pos.len(),
        cnt2.len() == cnt.len(),
        forall|o: int| 0 <= o < m ==> pos2[o] == pos[o] && cnt2[o] == cnt[o],
        pos2[m] as int == d,
        cnt2[m] as int == e - rs[m],
        0 <= d < sh.ng,
        rs[m] < e,
        m > 0 ==> (pos[m - 1] as int) < d,
        forall|t: int| rs[m] <= t < e ==> #[trigger] gidx(sh, rtup(iv, t)) == Some(d) && rgood(sh, iv, t),
        forall|t: int, j: int| rs[m] <= t < e && 0 <= j < sh.na ==> !#[trigger] anull(sh, j, rtup(iv, t)),
    ensures
        runs_ok(sh, iv, lo, pos2, cnt2, rs.push(e), m + 1),
{
    let rs2 = rs.push(e);
    let r = rs[m];
    assert forall|o1: int, o2: int| 0 <= o1 < o2 <= m + 1 implies #[trigger] rs2[o1] < #[trigger] rs2[o2] by {
        if o2 <= m {
            assert(rs2[o1] == rs[o1] && rs2[o2] == rs[o2]);
        } else {
            assert(rs2[o1] == rs[o1]);
            if o1 < m {
                assert(rs[o1] < rs[m]);
            }
        }
    }
    assert forall|o: int| 0 <= o < m + 1 implies (#[trigger] pos2[o] as int) < sh.ng && cnt2[o] as int == rs2[o + 1] - rs2[o] by {
        if o < m {
            assert(pos2[o] == pos[o] && cnt2[o] == cnt[o]);
            assert(rs2[o] == rs[o] && rs2[o + 1] == rs[o + 1]);
        }
    }
    assert(rs2[m + 1] == e);
    assert forall|t: int| lo <= t < rs2[m + 1] implies #[trigger] rgood(sh, iv, t) by {
        if t < r {
        } else {
            assert(gidx(sh, rtup(iv, t)) == Some(d) && rgood(sh, iv, t));
        }
    }
    assert forall|t: int, j: int| lo <= t < rs2[m + 1] && 0 <= j < sh.na implies !#[trigger] anull(sh, j, rtup(iv, t)) by {
    }
    // the last entry's group is the largest so far
    if m > 0 {
        assert forall|o: int| 0 <= o < m implies (#[trigger] pos[o] as int) <= pos[m - 1] as int by {
            if o < m - 1 {
                let q = rs[m - 1];
                assert(rs[0] <= rs[m - 1]) by {
                    if m - 1 > 0 {
                        assert(rs[0] < rs[m - 1]);
                    }
                }
                assert(rs[m - 1] < rs[m]);
                assert(rrel(sh, iv, pos, rs, o, q));
                assert(rrel(sh, iv, pos, rs, m - 1, q));
                assert(rs[o + 1] <= rs[m - 1]) by {
                    if o + 1 < m - 1 {
                        assert(rs[o + 1] < rs[m - 1]);
                    }
                }
            }
        }
    }
    assert forall|o: int, t: int| 0 <= o < m + 1 && lo <= t < rs2[m + 1] implies #[trigger] rrel(sh, iv, pos2, rs2, o, t) by {
        if o < m {
            assert(pos2[o] == pos[o]);
            assert(rs2[o] == rs[o] && rs2[o + 1] == rs[o + 1]);
            if t < r {
                assert(rrel(sh, iv, pos, rs, o, t));
            } else {
                assert(gof(sh, iv, t) == d);
                assert(pos[o] as int <= pos[m - 1] as int);
                assert(rs[o + 1] <= rs[m]) by {
                    if o + 1 < m {
                        assert(rs[o + 1] < rs[m]);
                    }
                }
            }
        } else {
            assert(rs2[m] == r);
            if t < r {
                assert(m > 0);
                assert(rrel(sh, iv, pos, rs, m - 1, t));
                assert(gof(sh, iv, t) <= pos[m - 1] as int);
            } else {
                assert(gof(sh, iv, t) == d);
            }
        }
    }
}

// =========================================================================================== cell facts

proof fn lemma_gnone(sh: Shape, iv: Seq<Seq<u32>>, i: int, a: int, b: int)
    requires forall|t: int| a <= t < b ==> #[trigger] gidx(sh, rtup(iv, t)) != Some(i),
    ensures gcount(sh, iv, i, a, b) == 0,
    decreases b - a,
{
    if b > a {
        lemma_gnone(sh, iv, i, a, b - 1);
        assert(!ing(sh, iv, i, b - 1));
    }
}

proof fn lemma_gall(sh: Shape, iv: Seq<Seq<u32>>, j: int, i: int, a: int, b: int)
    requires
        a <= b,
        forall|t: int| a <= t < b ==> #[trigger] gidx(sh, rtup(iv, t)) == Some(i) && !anull(sh, j, rtup(iv, t)),
    ensures
        gcount(sh, iv, i, a, b) == b - a,
        gnn(sh, iv, j, i, a, b) == b - a,
    decreases b - a,
{
    if b > a {
        lemma_gall(sh, iv, j, i, a, b - 1);
        assert(ing(sh, iv, i, b - 1));
        assert(ingv(sh, iv, j, i, b - 1));
    }
}

pub proof fn lemma_gacc_noop(sh: Shape, iv: Seq<Seq<u32>>, j: int, i: int, a: int, b: int)
    requires sh.ops@[j] != 1 && sh.ops@[j] != 2 && sh.ops@[j] != 3,
    ensures gacc(sh, iv, j, i, a, b) == 0,
    decreases b - a,
{
    if b > a {
        lemma_gacc_noop(sh, iv, j, i, a, b - 1);
    }
}

proof fn lemma_run_cells(sh: Shape, iv: Seq<Seq<u32>>, lo: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    o: int, j: int)
    requires
        runs_ok(sh, iv, lo, pos, cnt, rs, m),
        0 <= o < m,
        0 <= j < sh.na,
    ensures
        gcount(sh, iv, pos[o] as int, lo, rs[m]) == cnt[o] as int,
        gnn(sh, iv, j, pos[o] as int, lo, rs[m]) == cnt[o] as int,
        gacc(sh, iv, j, pos[o] as int, lo, rs[m]) == gacc(sh, iv, j, pos[o] as int, rs[o], rs[o + 1]),
{
    let i = pos[o] as int;
    let a = rs[o];
    let b = rs[o + 1];
    let hi = rs[m];
    assert(lo <= a) by {
        if o > 0 {
            assert(rs[0] < rs[o]);
        }
    }
    assert(a < b);
    assert(b <= hi) by {
        if o + 1 < m {
            assert(rs[o + 1] < rs[m]);
        }
    }
    assert forall|t: int| lo <= t < a implies #[trigger] gidx(sh, rtup(iv, t)) != Some(i) by {
        assert(rrel(sh, iv, pos, rs, o, t));
        assert(rgood(sh, iv, t));
    }
    assert forall|t: int| b <= t < hi implies #[trigger] gidx(sh, rtup(iv, t)) != Some(i) by {
        assert(rrel(sh, iv, pos, rs, o, t));
        assert(rgood(sh, iv, t));
    }
    assert forall|t: int| a <= t < b implies #[trigger] gidx(sh, rtup(iv, t)) == Some(i) && !anull(sh, j, rtup(iv, t)) by {
        assert(rrel(sh, iv, pos, rs, o, t));
        assert(rgood(sh, iv, t));
    }
    lemma_gnone(sh, iv, i, lo, a);
    lemma_gnone(sh, iv, i, b, hi);
    lemma_gzero(sh, iv, j, i, lo, a);
    lemma_gzero(sh, iv, j, i, b, hi);
    lemma_gall(sh, iv, j, i, a, b);
    lemma_merge(sh, iv, j, i, lo, a, hi);
    lemma_merge(sh, iv, j, i, a, b, hi);
    if sh.ops@[j] != 1 && sh.ops@[j] != 2 && sh.ops@[j] != 3 {
        lemma_gacc_noop(sh, iv, j, i, lo, hi);
        lemma_gacc_noop(sh, iv, j, i, a, b);
    }
}

proof fn lemma_find_run(rs: Seq<int>, m: int, q: int) -> (o: int)
    requires
        rs.len() == m + 1,
        0 <= m,
        rs[0] <= q < rs[m],
        forall|o1: int, o2: int| 0 <= o1 < o2 <= m ==> #[trigger] rs[o1] < #[trigger] rs[o2],
    ensures 0 <= o < m, rs[o] <= q < rs[o + 1],
    decreases m,
{
    if q >= rs[m - 1] {
        m - 1
    } else {
        lemma_find_run(rs.drop_last(), m - 1, q)
    }
}

pub proof fn lemma_runs_cmp(sh: Shape, iv: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, acc: Seq<i128>,
    nn: Seq<i64>, rs: Seq<int>, m: int)
    requires
        shape_wf(sh),
        runs_ok(sh, iv, lo, pos, cnt, rs, m),
        rs[m] == hi,
        cnt.len() == pos.len(),
        acc.len() == pos.len() * sh.na,
        nn.len() == nnlen(sh, pos.len() as int),
        forall|o: int, j: int| 0 <= o < m && 0 <= j < sh.na ==>
            #[trigger] acc[cix(o, j, sh.na as int)] as int == gacc(sh, iv, j, pos[o] as int, rs[o], rs[o + 1]),
        sh.vc ==> forall|o: int, j: int| 0 <= o < m && 0 <= j < sh.na ==> #[trigger] nn[cix(o, j, sh.na as int)] == cnt[o],
    ensures
        cmp_ok(sh, iv, lo, hi, pos, cnt, acc, nn, m),
{
    let na = sh.na as int;
    assert(m * na <= acc.len()) by (nonlinear_arith) requires m <= pos.len(), acc.len() == pos.len() * na, na >= 0;
    if sh.vc {
        assert(m * na <= nn.len()) by (nonlinear_arith) requires m <= pos.len(), nn.len() == pos.len() * na, na >= 0;
    }
    assert forall|o: int| 0 <= o < m implies (#[trigger] pos[o] as int) < sh.ng && cnt[o] > 0 by {
        assert(rs[o] < rs[o + 1]);
    }
    assert forall|o1: int, o2: int| 0 <= o1 < o2 < m implies pos[o1] < pos[o2] by {
        let q = rs[o2];
        assert(rs[0] <= q) by {
            if o2 > 0 {
                assert(rs[0] < rs[o2]);
            }
        }
        assert(rs[o2] < rs[m]);
        assert(rs[o1 + 1] <= rs[o2]) by {
            if o1 + 1 < o2 {
                assert(rs[o1 + 1] < rs[o2]);
            }
        }
        assert(rrel(sh, iv, pos, rs, o1, q));
        assert(rrel(sh, iv, pos, rs, o2, q));
    }
    assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(sh, iv, lo, hi, cnt, acc, nn, o, pos[o] as int) by {
        if na > 0 {
            lemma_run_cells(sh, iv, lo, pos, cnt, rs, m, o, 0);
        } else {
            // no aggregate: only the count
            let i = pos[o] as int;
            let a = rs[o];
            let b = rs[o + 1];
            assert(lo <= a) by {
                if o > 0 {
                    assert(rs[0] < rs[o]);
                }
            }
            assert(b <= hi) by {
                if o + 1 < m {
                    assert(rs[o + 1] < rs[m]);
                }
            }
            assert forall|t: int| lo <= t < a implies #[trigger] gidx(sh, rtup(iv, t)) != Some(i) by {
                assert(rrel(sh, iv, pos, rs, o, t));
                assert(rgood(sh, iv, t));
            }
            assert forall|t: int| b <= t < hi implies #[trigger] gidx(sh, rtup(iv, t)) != Some(i) by {
                assert(rrel(sh, iv, pos, rs, o, t));
                assert(rgood(sh, iv, t));
            }
            assert forall|t: int| a <= t < b implies #[trigger] gidx(sh, rtup(iv, t)) == Some(i) by {
                assert(rrel(sh, iv, pos, rs, o, t));
                assert(rgood(sh, iv, t));
            }
            lemma_gnone(sh, iv, i, lo, a);
            lemma_gnone(sh, iv, i, b, hi);
            lemma_gcount_all(sh, iv, i, a, b);
            lemma_merge(sh, iv, 0, i, lo, a, hi);
            lemma_merge(sh, iv, 0, i, a, b, hi);
        }
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(o, j, na)] as int == gacc(sh, iv, j, pos[o] as int, lo, hi) by {
            lemma_run_cells(sh, iv, lo, pos, cnt, rs, m, o, j);
        }
        if sh.vc {
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(o, j, na)] as int == gnn(sh, iv, j, pos[o] as int, lo, hi) by {
                lemma_run_cells(sh, iv, lo, pos, cnt, rs, m, o, j);
            }
        }
    }
    assert forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, iv, i, lo, hi) > 0 implies listed(pos, m, i) by {
        let q = lemma_gcount_witness(sh, iv, i, lo, hi);
        let o = lemma_find_run(rs, m, q);
        assert(rrel(sh, iv, pos, rs, o, q));
        assert(rgood(sh, iv, q));
        assert(pos[o] as int == i);
    }
}

proof fn lemma_gcount_all(sh: Shape, iv: Seq<Seq<u32>>, i: int, a: int, b: int)
    requires
        a <= b,
        forall|t: int| a <= t < b ==> #[trigger] gidx(sh, rtup(iv, t)) == Some(i),
    ensures
        gcount(sh, iv, i, a, b) == b - a,
    decreases b - a,
{
    if b > a {
        lemma_gcount_all(sh, iv, i, a, b - 1);
        assert(ing(sh, iv, i, b - 1));
    }
}

// =========================================================================================== pass 1: the key

pub fn kget(kc: &KeyCol, t: usize) -> (x: i64)
    requires
        kc_wf(*kc),
        *kc is I32 || *kc is I64,
        t < klen(*kc),
    ensures x as int == kraw(*kc, t as int),
    no_unwind
{
    match kc {
        KeyCol::I32 { v, .. } => v[t] as i64,
        KeyCol::I64 { w, .. } => w[t],
        _ => 0,
    }
}

pub proof fn lemma_runs_extend(sh: Shape, iv: Seq<Seq<u32>>, lo: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    pos2: Seq<usize>, cnt2: Seq<i64>)
    requires
        runs_ok(sh, iv, lo, pos, cnt, rs, m),
        m > 0,
        pos2.len() == pos.len(),
        cnt2.len() == cnt.len(),
        forall|o: int| 0 <= o < m - 1 ==> pos2[o] == pos[o] && cnt2[o] == cnt[o],
        pos2[m - 1] == pos[m - 1],
        cnt2[m - 1] as int == cnt[m - 1] + 1,
        gidx(sh, rtup(iv, rs[m])) == Some(pos[m - 1] as int),
        rgood(sh, iv, rs[m]),
        forall|j: int| 0 <= j < sh.na ==> !#[trigger] anull(sh, j, rtup(iv, rs[m])),
    ensures
        runs_ok(sh, iv, lo, pos2, cnt2, rs.update(m, rs[m] + 1), m),
{
    let t = rs[m];
    let rs2 = rs.update(m, t + 1);
    assert forall|o1: int, o2: int| 0 <= o1 < o2 <= m implies #[trigger] rs2[o1] < #[trigger] rs2[o2] by {
        if o2 < m {
            assert(rs2[o1] == rs[o1] && rs2[o2] == rs[o2]);
        } else {
            assert(rs2[o1] == rs[o1]);
            assert(rs[o1] < rs[m]);
        }
    }
    assert forall|o: int| 0 <= o < m implies (#[trigger] pos2[o] as int) < sh.ng && cnt2[o] as int == rs2[o + 1] - rs2[o] by {
        assert(rs2[o] == rs[o]);
        if o < m - 1 {
            assert(rs2[o + 1] == rs[o + 1]);
        }
    }
    assert forall|t2: int| lo <= t2 < rs2[m] implies #[trigger] rgood(sh, iv, t2) by {
        if t2 < t {
        }
    }
    assert forall|t2: int, j: int| lo <= t2 < rs2[m] && 0 <= j < sh.na implies !#[trigger] anull(sh, j, rtup(iv, t2)) by {
        if t2 < t {
        }
    }
    // the last entry's group is the largest
    assert forall|o: int| 0 <= o < m - 1 implies (#[trigger] pos[o] as int) < pos[m - 1] as int by {
        let q = rs[m - 1];
        assert(rs[0] <= rs[m - 1]) by {
            if m - 1 > 0 {
                assert(rs[0] < rs[m - 1]);
            }
        }
        assert(rs[m - 1] < rs[m]);
        assert(rrel(sh, iv, pos, rs, o, q));
        assert(rrel(sh, iv, pos, rs, m - 1, q));
        assert(rs[o + 1] <= rs[m - 1]) by {
            if o + 1 < m - 1 {
                assert(rs[o + 1] < rs[m - 1]);
            }
        }
    }
    assert forall|o: int, t2: int| 0 <= o < m && lo <= t2 < rs2[m] implies #[trigger] rrel(sh, iv, pos2, rs2, o, t2) by {
        assert(pos2[o] == pos[o]);
        assert(rs2[o] == rs[o]);
        if t2 < t {
            assert(rrel(sh, iv, pos, rs, o, t2));
            if o < m - 1 {
                assert(rs2[o + 1] == rs[o + 1]);
            }
        } else {
            assert(gof(sh, iv, t2) == pos[m - 1] as int);
            if o < m - 1 {
                assert(rs2[o + 1] == rs[o + 1]);
                assert(rs[o + 1] <= rs[m - 1]) by {
                    if o + 1 < m - 1 {
                        assert(rs[o + 1] < rs[m - 1]);
                    }
                }
                assert(rs[m - 1] < rs[m]);
            } else {
                assert(rs[m - 1] <= t2);
            }
        }
    }
}

/// The runs of rows `lo .. hi` into `pos` / `cnt`, one row at a time without a branch on run ends (each row writes
/// its run's entry): `(m, true)` with ghost boundaries `rs` (`false`: a key outside the radix, or a key below the
/// previous row's). Entries from `m` on keep their cells.
fn runs_key(sh: &Shape, n: usize, lo: usize, hi: usize, pos: &mut Vec<usize>, cnt: &mut Vec<i64>)
    -> (r: (usize, bool, Ghost<Seq<int>>))
    requires
        shape_wf(*sh),
        dshape(*sh, hi as int),
        lo <= hi <= n,
        n < NULL_ID,
        hi - lo <= old(pos)@.len(),
        old(cnt)@.len() == old(pos)@.len(),
    ensures
        final(pos)@.len() == old(pos)@.len(),
        final(cnt)@.len() == old(cnt)@.len(),
        r.1 ==> runs_ok(*sh, ident_iv(n as int), lo as int, final(pos)@, final(cnt)@, r.2@, r.0 as int),
        r.1 ==> r.2@[r.0 as int] == hi as int,
        r.1 ==> forall|x: int| r.0 <= x < final(cnt)@.len() ==> #[trigger] final(cnt)@[x] == old(cnt)@[x],
    no_unwind
{
    let ghost s = *sh;
    let ghost iv = ident_iv(n as int);
    // the key column as a local copy: its slice stays in registers across the stores of the loop
    let kcl: KeyCol = sh.keys[0];
    let kc = &kcl;
    let ghost kcs = *kc;
    let rad = sh.radix[0];
    let klo = match kc {
        KeyCol::I32 { lo, .. } => *lo,
        KeyCol::I64 { lo, .. } => *lo,
        _ => 0,
    };
    proof {
        assert(kc_wf(kcs));
        assert(klo as int == kbase(kcs));
        assert(rads(s)[0] == rad as int);
        reveal_with_fuel(prodr, 2);
        assert(s.ng as int == prodr(rads(s), 1));
        assert(prodr(rads(s), 0) == 1);
        assert(s.ng as int == rad as int);
    }
    let ghost c0 = cnt@;
    let ghost mut rs: Seq<int> = seq![lo as int];
    let mut m: usize = 0;
    let mut c: i64 = 0;
    let mut prev: i64 = 0;
    let mut t: usize = lo;
    proof {
        lemma_runs_empty(s, iv, lo as int, pos@, cnt@);
    }
    while t < hi
        invariant
            s == *sh,
            shape_wf(s),
            dshape(s, hi as int),
            kcs == s.keys@[0],
            *kc == kcs,
            kc_wf(kcs),
            klo as int == kbase(kcs),
            rad as int == s.radix@[0],
            s.ng as int == rad as int,
            iv == ident_iv(n as int),
            lo <= t <= hi,
            hi <= n,
            n < NULL_ID,
            hi - lo <= pos@.len(),
            cnt@.len() == pos@.len(),
            pos@.len() == old(pos)@.len(),
            cnt@.len() == old(cnt)@.len(),
            c0 == old(cnt)@,
            m <= t - lo,
            (m == 0) == (t == lo),
            runs_ok(s, iv, lo as int, pos@, cnt@, rs, m as int),
            rs[m as int] == t as int,
            m > 0 ==> prev as int == kraw(kcs, t - 1) && pos@[m - 1] as int == prev - klo && c == cnt@[m - 1],
            forall|x: int| m <= x < cnt@.len() ==> #[trigger] cnt@[x] == c0[x],
        decreases hi - t,
    {
        let x = kget(kc, t);
        let d128 = x as i128 - klo as i128;
        if d128 < 0 || d128 >= rad as i128 {
            return (m, false, Ghost(rs));
        }
        if m > 0 && x < prev {
            return (m, false, Ghost(rs));
        }
        let d = d128 as usize;
        let nw = m == 0 || x != prev;
        proof {
            if m > 0 {
                assert(cnt@[m - 1] as int == rs[m as int] - rs[m - 1]);
                assert((pos@[m - 1] as int) < s.ng);
            }
        }
        let m2: usize = if nw { m + 1 } else { m };
        let c2: i64 = if nw { 1 } else { c + 1 };
        let ghost p0 = pos@;
        let ghost cz = cnt@;
        pos[m2 - 1] = d;
        cnt[m2 - 1] = c2;
        proof {
            lemma_drow(s, n as int, hi as int, t as int);
            lemma_dargs(s, n as int, hi as int, t as int);
            if nw {
                assert forall|t2: int| t <= t2 < t + 1 implies #[trigger] gidx(s, rtup(iv, t2)) == Some(d as int) && rgood(s, iv, t2) by {
                    assert(t2 == t);
                }
                assert forall|t2: int, j: int| t <= t2 < t + 1 && 0 <= j < s.na implies !#[trigger] anull(s, j, rtup(iv, t2)) by {
                    assert(t2 == t);
                }
                lemma_runs_push(s, iv, lo as int, p0, cz, rs, m as int, pos@, cnt@, t + 1, d as int);
                rs = rs.push(t + 1);
            } else {
                lemma_runs_extend(s, iv, lo as int, p0, cz, rs, m as int, pos@, cnt@);
                rs = rs.update(m as int, t + 1);
            }
        }
        m = m2;
        c = c2;
        prev = x;
        t = t + 1;
    }
    (m, true, Ghost(rs))
}

// =========================================================================================== pass 2: the aggregates

pub fn cget(col: &NCol, t: usize) -> (x: i128)
    requires t < ncol_len(*col),
    ensures x as int == ncol_val(*col, t as int),
    no_unwind
{
    match col {
        NCol::I32(v) => v[t] as i128,
        NCol::I64(v) => v[t] as i128,
        NCol::N(v) => v[t],
    }
}

pub open spec fn col_pre(sh: Shape, iv: Seq<Seq<u32>>, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>,
    m: int) -> bool {
    &&& runs_ok(sh, iv, lo, pos, cnt, rs, m)
    &&& rs[m] == hi
}

proof fn lemma_gof_key(sh: Shape, n: int, hi: int, t: int)
    requires
        shape_wf(sh),
        dkey(sh, hi),
        0 <= t < hi,
        hi <= n < NULL_ID,
        rgood(sh, ident_iv(n), t),
    ensures
        gof(sh, ident_iv(n), t) == kraw(sh.keys@[0], t) - kbase(sh.keys@[0]),
{
    lemma_itup(n, t);
    let tup = rtup(ident_iv(n), t);
    let kc = sh.keys@[0];
    assert(kd(sh, 0, tup) is Some);
    assert(vrad(sh, 0) == rads(sh)[0]);
    assert(rads(sh)[0] == sh.radix@[0] as int);
    assert(tup[0] as int == t);
    assert(0 <= kraw(kc, t) - kbase(kc) < sh.radix@[0]);
    lemma_dgidx(sh, n, hi, t);
}

proof fn lemma_member(sh: Shape, n: int, lo: int, hi: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int, o: int,
    j: int, t: int)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        0 <= lo,
        hi <= n < NULL_ID,
        col_pre(sh, ident_iv(n), lo, hi, pos, cnt, rs, m),
        0 <= o < m,
        0 <= j < sh.na,
        rs[o] <= t < rs[o + 1],
    ensures
        ingv(sh, ident_iv(n), j, pos[o] as int, t),
        sh.exprs@[j] is Col ==> rval(sh, ident_iv(n), j, t) == ncol_val(sh.exprs@[j]->col, t),
        0 <= t < hi,
        kraw(sh.keys@[0], t) - kbase(sh.keys@[0]) == pos[o] as int,
{
    let iv = ident_iv(n);
    assert(lo <= rs[o]) by {
        if o > 0 {
            assert(rs[0] < rs[o]);
        }
    }
    assert(rs[o + 1] <= hi) by {
        if o + 1 < m {
            assert(rs[o + 1] < rs[m]);
        }
    }
    assert(rrel(sh, iv, pos, rs, o, t));
    assert(rgood(sh, iv, t));
    assert(!anull(sh, j, rtup(iv, t)));
    lemma_dargs(sh, n, hi, t);
    lemma_gof_key(sh, n, hi, t);
}

/// The state of pass 2 over aggregate `j` before row `t`: `o` runs started (`t - 1` in run `o - 1`), the open run's
/// accumulator `s` in its cell, the earlier runs' cells final, every other cell unchanged from `a0`.
pub open spec fn pj_ok(sh: Shape, iv: Seq<Seq<u32>>, lo: int, j: int, pos: Seq<usize>, rs: Seq<int>, m: int, t: int,
    o: int, s: int, acc: Seq<i128>, a0: Seq<i128>) -> bool {
    let na = sh.na as int;
    &&& 0 <= o <= m
    &&& (o == 0) == (t == lo)
    &&& o > 0 ==> rs[o - 1] < t <= rs[o]
    &&& o > 0 ==> s == gacc(sh, iv, j, pos[o - 1] as int, rs[o - 1], t)
    &&& o > 0 ==> gnn(sh, iv, j, pos[o - 1] as int, rs[o - 1], t) == t - rs[o - 1]
    &&& o > 0 ==> acc[cix(o - 1, j, na)] as int == s
    &&& acc.len() == a0.len()
    &&& forall|o2: int| 0 <= o2 < o - 1 ==>
            #[trigger] acc[cix(o2, j, na)] as int == gacc(sh, iv, j, pos[o2] as int, rs[o2], rs[o2 + 1])
    &&& forall|x: int| m * na <= x < acc.len() ==> #[trigger] acc[x] == a0[x]
    &&& forall|o2: int, j2: int| 0 <= o2 < m && 0 <= j2 < na && j2 != j ==>
            #[trigger] acc[cix(o2, j2, na)] == a0[cix(o2, j2, na)]
}

proof fn lemma_pj_row(sh: Shape, n: int, lo: int, hi: int, j: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    t: int, o: int, s: int, acc: Seq<i128>, a0: Seq<i128>)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        0 <= lo,
        hi <= n < NULL_ID,
        0 <= j < sh.na,
        col_pre(sh, ident_iv(n), lo, hi, pos, cnt, rs, m),
        pj_ok(sh, ident_iv(n), lo, j, pos, rs, m, t, o, s, acc, a0),
        t < hi,
    ensures
        (o == 0 || t == rs[o]) ==> o < m && rs[o] == t,
        o > 0 ==> ((t == rs[o]) <==> kraw(sh.keys@[0], t) != kraw(sh.keys@[0], t - 1)),
        ({
            let o1 = if o == 0 || t == rs[o] { o } else { o - 1 };
            &&& 0 <= o1 < m
            &&& rs[o1] <= t < rs[o1 + 1]
            &&& ingv(sh, ident_iv(n), j, pos[o1] as int, t)
            &&& (sh.exprs@[j] is Col ==> rval(sh, ident_iv(n), j, t) == ncol_val(sh.exprs@[j]->col, t))
        }),
{
    let iv = ident_iv(n);
    if o == 0 {
        assert(t == lo && rs[0] == lo);
        assert(0 < m) by {
            if m == 0 {
                assert(rs[0] == hi);
            }
        }
        assert(rs[0] < rs[1]);
        lemma_member(sh, n, lo, hi, pos, cnt, rs, m, 0, j, t);
    } else if t == rs[o] {
        assert(o < m) by {
            if o == m {
                assert(rs[m] == hi);
            }
        }
        assert(rs[o] < rs[o + 1]);
        lemma_member(sh, n, lo, hi, pos, cnt, rs, m, o, j, t);
        lemma_member(sh, n, lo, hi, pos, cnt, rs, m, o - 1, j, t - 1);
        assert(rrel(sh, iv, pos, rs, o - 1, t)) by {
            assert(lo <= t);
        }
        assert(rgood(sh, iv, t));
        assert(gof(sh, iv, t) > pos[o - 1] as int);
    } else {
        lemma_member(sh, n, lo, hi, pos, cnt, rs, m, o - 1, j, t);
        lemma_member(sh, n, lo, hi, pos, cnt, rs, m, o - 1, j, t - 1);
    }
}

proof fn lemma_pj_next(sh: Shape, n: int, lo: int, hi: int, j: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    t: int, o: int, s: int, acc: Seq<i128>, a0: Seq<i128>, o2: int, s2: int, acc2: Seq<i128>)
    requires
        shape_wf(sh),
        dshape(sh, hi),
        0 <= lo,
        hi <= n < NULL_ID,
        0 <= j < sh.na,
        1 <= sh.ops@[j] <= 3,
        col_pre(sh, ident_iv(n), lo, hi, pos, cnt, rs, m),
        pj_ok(sh, ident_iv(n), lo, j, pos, rs, m, t, o, s, acc, a0),
        t < hi,
        acc.len() == pos.len() * sh.na,
        o2 == if o == 0 || t == rs[o] { o + 1 } else { o },
        s2 == if o == 0 || t == rs[o] { rval(sh, ident_iv(n), j, t) } else {
            astep(sh.ops@[j], false, s, rval(sh, ident_iv(n), j, t)) },
        i128_ok(s2),
        acc2 == acc.update(cix(o2 - 1, j, sh.na as int), s2 as i128),
    ensures
        pj_ok(sh, ident_iv(n), lo, j, pos, rs, m, t + 1, o2, s2, acc2, a0),
{
    let iv = ident_iv(n);
    let na = sh.na as int;
    let cap = pos.len() as int;
    lemma_pj_row(sh, n, lo, hi, j, pos, cnt, rs, m, t, o, s, acc, a0);
    lemma_cix(cap, na);
    assert(m <= cap);
    lemma_row_base(o2 - 1, m, na);
    assert(0 <= cix(o2 - 1, j, na) < m * na);
    assert(m * na <= cap * na) by (nonlinear_arith) requires m <= cap, na >= 0;
    let k = cix(o2 - 1, j, na);
    if o == 0 || t == rs[o] {
        // a new run: its first row
        assert(rs[o] == t);
        assert(gacc(sh, iv, j, pos[o] as int, t, t) == 0);
        assert(gnn(sh, iv, j, pos[o] as int, t, t) == 0);
        assert(gacc(sh, iv, j, pos[o] as int, t, t + 1) == s2);
        assert(gnn(sh, iv, j, pos[o] as int, t, t + 1) == 1);
        assert forall|o3: int| 0 <= o3 < o2 - 1 implies
            #[trigger] acc2[cix(o3, j, na)] as int == gacc(sh, iv, j, pos[o3] as int, rs[o3], rs[o3 + 1]) by {
            assert(cix(o3, j, na) != k);
            if o3 < o - 1 {
            } else {
                assert(o3 == o - 1);
                assert(acc[cix(o3, j, na)] as int == s);
            }
        }
    } else {
        assert(gnn(sh, iv, j, pos[o - 1] as int, rs[o - 1], t) != 0);
        assert(gacc(sh, iv, j, pos[o - 1] as int, rs[o - 1], t + 1) == s2);
        assert forall|o3: int| 0 <= o3 < o2 - 1 implies
            #[trigger] acc2[cix(o3, j, na)] as int == gacc(sh, iv, j, pos[o3] as int, rs[o3], rs[o3 + 1]) by {
            assert(cix(o3, j, na) != k);
        }
    }
    assert forall|x: int| m * na <= x < acc2.len() implies #[trigger] acc2[x] == a0[x] by {
        assert(x != k);
    }
    assert forall|o3: int, j2: int| 0 <= o3 < m && 0 <= j2 < na && j2 != j implies
        #[trigger] acc2[cix(o3, j2, na)] == a0[cix(o3, j2, na)] by {
        assert(cix(o3, j2, na) != k);
    }
}

proof fn lemma_pj_end(sh: Shape, n: int, lo: int, hi: int, j: int, pos: Seq<usize>, cnt: Seq<i64>, rs: Seq<int>, m: int,
    o: int, s: int, acc: Seq<i128>, a0: Seq<i128>)
    requires
        col_pre(sh, ident_iv(n), lo, hi, pos, cnt, rs, m),
        pj_ok(sh, ident_iv(n), lo, j, pos, rs, m, hi, o, s, acc, a0),
    ensures
        forall|o2: int| 0 <= o2 < m ==>
            #[trigger] acc[cix(o2, j, sh.na as int)] as int == gacc(sh, ident_iv(n), j, pos[o2] as int, rs[o2], rs[o2 + 1]),
{
    if o > 0 {
        assert(o == m) by {
            if o < m {
                assert(rs[o] < rs[m]);
            }
        }
    } else {
        assert(m == 0) by {
            if m > 0 {
                assert(rs[0] < rs[m]);
            }
        }
    }
}

/// Pass 2 over aggregate `j` (sum, min or max of a column): each row adds its value to its run's accumulator, one
/// row at a time without a branch on run ends (each row writes its run's cell); a 32-bit column's sum runs in
/// `i64` (`false`: an `i128` overflow of a sum over wider values).
#[verifier::spinoff_prover]
fn run_col(sh: &Shape, j: usize, n: usize, lo: usize, hi: usize, m: usize, cnt: &Vec<i64>, acc: &mut Vec<i128>,
    Ghost(pos): Ghost<Seq<usize>>, Ghost(rs): Ghost<Seq<int>>) -> (ok: bool)
    requires
        shape_wf(*sh),
        dshape(*sh, hi as int),
        j < sh.na,
        lo <= hi <= n,
        n < NULL_ID,
        col_pre(*sh, ident_iv(n as int), lo as int, hi as int, pos, cnt@, rs, m as int),
        cnt@.len() == pos.len(),
        old(acc)@.len() == pos.len() * sh.na,
    ensures
        final(acc)@.len() == old(acc)@.len(),
        forall|x: int| m * sh.na <= x < final(acc)@.len() ==> #[trigger] final(acc)@[x] == old(acc)@[x],
        forall|o: int, j2: int| 0 <= o < m && 0 <= j2 < sh.na && j2 != j ==>
            #[trigger] final(acc)@[cix(o, j2, sh.na as int)] == old(acc)@[cix(o, j2, sh.na as int)],
        ok ==> forall|o: int| 0 <= o < m ==>
            #[trigger] final(acc)@[cix(o, j as int, sh.na as int)] as int == gacc(*sh, ident_iv(n as int), j as int, pos[o] as int, rs[o], rs[o + 1]),
    no_unwind
{
    let ghost s0 = *sh;
    let ghost iv = ident_iv(n as int);
    let na = sh.na;
    let ghost nai = na as int;
    let ghost cap = pos.len() as int;
    let _al = acc.len();
    let op = sh.ops[j];
    // the key column as a local copy: its slice stays in registers across the stores of the loop
    let kcl: KeyCol = sh.keys[0];
    let kc = &kcl;
    let ghost kcs = *kc;
    let ghost a0 = acc@;
    proof {
        lemma_cix(cap, nai);
        assert(m <= cap);
        assert(m * nai <= cap * nai) by (nonlinear_arith) requires m <= cap, nai >= 0;
        assert(darg(s0.exprs@[j as int], s0.ops@[j as int], hi as int));
        assert(kc_wf(kcs));
    }
    if !(op == 1 || op == 2 || op == 3) {
        // COUNT(*) / COUNT: no accumulator, zero cells
        let mut o: usize = 0;
        while o < m
            invariant
                s0 == *sh,
                j < s0.na,
                na == s0.na,
                nai == na as int,
                op == s0.ops@[j as int],
                !(op == 1 || op == 2 || op == 3),
                m <= cap,
                acc@.len() == cap * nai,
                cap * nai <= usize::MAX,
                m * nai <= cap * nai,
                a0 == old(acc)@,
                o <= m,
                forall|x: int| m * nai <= x < acc@.len() ==> #[trigger] acc@[x] == a0[x],
                forall|o2: int, j2: int| 0 <= o2 < m && 0 <= j2 < nai && j2 != j ==>
                    #[trigger] acc@[cix(o2, j2, nai)] == a0[cix(o2, j2, nai)],
                forall|o2: int| 0 <= o2 < o ==> #[trigger] acc@[cix(o2, j as int, nai)] as int
                    == gacc(s0, iv, j as int, pos[o2] as int, rs[o2], rs[o2 + 1]),
            decreases m - o,
        {
            proof {
                lemma_cix(cap, nai);
                lemma_row_base(o as int, m as int, nai);
                assert(cix(o as int, j as int, nai) == o * nai + j);
                lemma_gacc_noop(s0, iv, j as int, pos[o as int] as int, rs[o as int], rs[o + 1]);
            }
            let ghost az = acc@;
            acc[o * na + j] = 0;
            proof {
                assert forall|x2: int| m * nai <= x2 < acc@.len() implies #[trigger] acc@[x2] == a0[x2] by {
                    assert(acc@[x2] == az[x2]);
                }
                assert forall|o2: int, j2: int| 0 <= o2 < m && 0 <= j2 < nai && j2 != j implies
                    #[trigger] acc@[cix(o2, j2, nai)] == a0[cix(o2, j2, nai)] by {
                    assert(cix(o2, j2, nai) != cix(o as int, j as int, nai));
                    assert(acc@[cix(o2, j2, nai)] == az[cix(o2, j2, nai)]);
                }
                assert forall|o2: int| 0 <= o2 < o + 1 implies #[trigger] acc@[cix(o2, j as int, nai)] as int
                    == gacc(s0, iv, j as int, pos[o2] as int, rs[o2], rs[o2 + 1]) by {
                    if o2 < o {
                        assert(cix(o2, j as int, nai) != cix(o as int, j as int, nai));
                        assert(acc@[cix(o2, j as int, nai)] == az[cix(o2, j as int, nai)]);
                    }
                }
            }
            o = o + 1;
        }
        return true;
    }
    let c0: &NCol = match &sh.exprs[j] {
        NExpr::Col { col, .. } => col,
        _ => {
            return false;
        },
    };
    let cl: NCol = match c0 {
        NCol::I32(v) => NCol::I32(v),
        NCol::I64(v) => NCol::I64(v),
        NCol::N(v) => NCol::N(v),
    };
    let c = &cl;
    proof {
        assert(hi <= ncol_len(*c));
    }
    let mut o: usize = 0;
    let mut prev: i64 = 0;
    let mut t: usize = lo;
    let fast = op == 1 && (match c { NCol::I32(_) => true, _ => false });
    if fast {
        // a sum of 32-bit values: in i64 (fewer than 2^32 rows)
        let v: &'static [i32] = match c {
            NCol::I32(vr) => *vr,
            _ => {
                return false;
            },
        };
        let mut sv: i64 = 0;
        while t < hi
            invariant
                s0 == *sh,
                shape_wf(s0),
                dshape(s0, hi as int),
                j < s0.na,
                na == s0.na,
                nai == na as int,
                op == s0.ops@[j as int],
                op == 1,
                lo <= t <= hi,
                hi <= n,
                n < NULL_ID,
                iv == ident_iv(n as int),
                col_pre(s0, iv, lo as int, hi as int, pos, cnt@, rs, m as int),
                cap == pos.len() as int,
                m <= cap,
                acc@.len() == cap * nai,
                cap * nai <= usize::MAX,
                m * nai <= cap * nai,
                kcs == s0.keys@[0],
                *kc == kcs,
                kc_wf(kcs),
                *c == NCol::I32(v),
                s0.exprs@[j as int] is Col && *c == s0.exprs@[j as int]->col,
                hi <= v@.len(),
                pj_ok(s0, iv, lo as int, j as int, pos, rs, m as int, t as int, o as int, sv as int, acc@, a0),
                a0 == old(acc)@,
                o > 0 ==> prev as int == kraw(kcs, t - 1),
                o > 0 ==> -(t - rs[o - 1]) * 0x8000_0000 <= sv <= (t - rs[o - 1]) * 0x8000_0000,
            decreases hi - t,
        {
            let x = kget(kc, t);
            let nw = o == 0 || x != prev;
            let w = v[t] as i64;
            proof {
                lemma_pj_row(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, t as int, o as int,
                    sv as int, acc@, a0);
                assert(nw == (o == 0 || t as int == rs[o as int]));
                if !nw {
                    assert(t - rs[o - 1] < 0x1_0000_0000);
                }
            }
            let o2: usize = if nw { o + 1 } else { o };
            let s2: i64 = if nw { w } else { sv + w };
            proof {
                lemma_cix(cap, nai);
                lemma_row_base(o2 - 1, m as int, nai);
                assert(cix(o2 - 1, j as int, nai) == (o2 - 1) * nai + j);
            }
            let ghost az = acc@;
            acc[(o2 - 1) * na + j] = s2 as i128;
            proof {
                lemma_pj_next(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, t as int, o as int,
                    sv as int, az, a0, o2 as int, s2 as int, acc@);
            }
            o = o2;
            sv = s2;
            prev = x;
            t = t + 1;
        }
        proof {
            lemma_pj_end(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, o as int, sv as int, acc@, a0);
        }
        return true;
    }
    let mut sv: i128 = 0;
    while t < hi
        invariant
            s0 == *sh,
            shape_wf(s0),
            dshape(s0, hi as int),
            j < s0.na,
            na == s0.na,
            nai == na as int,
            op == s0.ops@[j as int],
            1 <= op <= 3,
            lo <= t <= hi,
            hi <= n,
            n < NULL_ID,
            iv == ident_iv(n as int),
            col_pre(s0, iv, lo as int, hi as int, pos, cnt@, rs, m as int),
            cap == pos.len() as int,
            m <= cap,
            acc@.len() == cap * nai,
            cap * nai <= usize::MAX,
            m * nai <= cap * nai,
            kcs == s0.keys@[0],
            *kc == kcs,
            kc_wf(kcs),
            s0.exprs@[j as int] is Col && *c == s0.exprs@[j as int]->col,
            hi <= ncol_len(*c),
            pj_ok(s0, iv, lo as int, j as int, pos, rs, m as int, t as int, o as int, sv as int, acc@, a0),
            a0 == old(acc)@,
            o > 0 ==> prev as int == kraw(kcs, t - 1),
        decreases hi - t,
    {
        let x = kget(kc, t);
        let nw = o == 0 || x != prev;
        let w = cget(c, t);
        proof {
            lemma_pj_row(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, t as int, o as int,
                sv as int, acc@, a0);
            assert(nw == (o == 0 || t as int == rs[o as int]));
        }
        let s2: i128 = if nw {
            w
        } else if op == 1 {
            match add_ck(sv, w) {
                Some(z) => z,
                None => {
                    return false;
                },
            }
        } else if (op == 2 && w < sv) || (op == 3 && w > sv) {
            w
        } else {
            sv
        };
        let o2: usize = if nw { o + 1 } else { o };
        proof {
            lemma_cix(cap, nai);
            lemma_row_base(o2 - 1, m as int, nai);
            assert(cix(o2 - 1, j as int, nai) == (o2 - 1) * nai + j);
        }
        let ghost az = acc@;
        acc[(o2 - 1) * na + j] = s2;
        proof {
            lemma_pj_next(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, t as int, o as int,
                sv as int, az, a0, o2 as int, s2 as int, acc@);
        }
        o = o2;
        sv = s2;
        prev = x;
        t = t + 1;
    }
    proof {
        lemma_pj_end(s0, n as int, lo as int, hi as int, j as int, pos, cnt@, rs, m as int, o as int, sv as int, acc@, a0);
    }
    true
}

/// The non-NULL counts of every aggregate of the first `m` entries: their row counts (no argument is NULL).
fn fill_nn(cnt: &Vec<i64>, nn: &mut Vec<i64>, m: usize, na: usize)
    requires
        m <= cnt@.len(),
        old(nn)@.len() == cnt@.len() * na,
    ensures
        final(nn)@.len() == old(nn)@.len(),
        forall|x: int| m * na <= x < final(nn)@.len() ==> #[trigger] final(nn)@[x] == old(nn)@[x],
        forall|o: int, j: int| 0 <= o < m && 0 <= j < na ==> #[trigger] final(nn)@[cix(o, j, na as int)] == cnt@[o],
    no_unwind
{
    let ghost cap = cnt@.len() as int;
    let ghost n0 = nn@;
    let _nl = nn.len();
    proof {
        lemma_cix(cap, na as int);
        assert(m * na <= cap * na) by (nonlinear_arith) requires m <= cap, na >= 0;
    }
    let mut o: usize = 0;
    while o < m
        invariant
            m <= cap,
            cap == cnt@.len(),
            nn@.len() == cap * na,
            cap * na <= usize::MAX,
            n0.len() == cap * na,
            m * na <= cap * na,
            o <= m,
            forall|x: int| m * na <= x < nn@.len() ==> #[trigger] nn@[x] == n0[x],
            forall|o2: int, j: int| 0 <= o2 < o && 0 <= j < na ==> #[trigger] nn@[cix(o2, j, na as int)] == cnt@[o2],
        decreases m - o,
    {
        let c = cnt[o];
        proof {
            lemma_row_base(o as int, m as int, na as int);
        }
        let mut j: usize = 0;
        while j < na
            invariant
                m <= cap,
                cap == cnt@.len(),
                nn@.len() == cap * na,
                cap * na <= usize::MAX,
                n0.len() == cap * na,
                m * na <= cap * na,
                o < m,
                o * na + na <= m * na,
                j <= na,
                c == cnt@[o as int],
                forall|x: int| m * na <= x < nn@.len() ==> #[trigger] nn@[x] == n0[x],
                forall|o2: int, j2: int| 0 <= o2 < o && 0 <= j2 < na ==> #[trigger] nn@[cix(o2, j2, na as int)] == cnt@[o2],
                forall|j2: int| 0 <= j2 < j ==> #[trigger] nn@[cix(o as int, j2, na as int)] == c,
            decreases na - j,
        {
            let ghost nz = nn@;
            proof {
                assert(cix(o as int, j as int, na as int) == o * na + j);
            }
            nn[o * na + j] = c;
            proof {
                lemma_cix(cap, na as int);
                assert forall|x: int| m * na <= x < nn@.len() implies #[trigger] nn@[x] == n0[x] by {
                    assert(nn@[x] == nz[x]);
                }
                assert forall|o2: int, j2: int| 0 <= o2 < o && 0 <= j2 < na implies #[trigger] nn@[cix(o2, j2, na as int)] == cnt@[o2] by {
                    assert(cix(o2, j2, na as int) != cix(o as int, j as int, na as int));
                    assert(nn@[cix(o2, j2, na as int)] == nz[cix(o2, j2, na as int)]);
                }
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] nn@[cix(o as int, j2, na as int)] == c by {
                    if j2 < j {
                        assert(cix(o as int, j2, na as int) != cix(o as int, j as int, na as int));
                        assert(nn@[cix(o as int, j2, na as int)] == nz[cix(o as int, j2, na as int)]);
                    }
                }
            }
            j = j + 1;
        }
        o = o + 1;
    }
}

/// Zero the slots `a .. b` of an array whose slots from `b` on are zero: then every slot from `a` on is zero.
fn zero_tail_i64(v: &mut Vec<i64>, a: usize, b: usize)
    requires a <= b <= old(v)@.len(), forall|x: int| b <= x < old(v)@.len() ==> #[trigger] old(v)@[x] == 0,
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|x: int| 0 <= x < a ==> #[trigger] final(v)@[x] == old(v)@[x],
        forall|x: int| a <= x < final(v)@.len() ==> #[trigger] final(v)@[x] == 0,
    no_unwind
{
    let ghost v0 = v@;
    let mut x: usize = a;
    while x < b
        invariant
            a <= x <= b,
            b <= v@.len(),
            v@.len() == v0.len(),
            forall|y: int| 0 <= y < a ==> #[trigger] v@[y] == v0[y],
            forall|y: int| a <= y < x ==> #[trigger] v@[y] == 0,
            forall|y: int| b <= y < v@.len() ==> #[trigger] v@[y] == v0[y],
            forall|y: int| b <= y < v0.len() ==> #[trigger] v0[y] == 0,
        decreases b - x,
    {
        v[x] = 0;
        x = x + 1;
    }
}

/// `zero_tail_i64` over `i128` slots.
fn zero_tail_i128(v: &mut Vec<i128>, a: usize, b: usize)
    requires a <= b <= old(v)@.len(), forall|x: int| b <= x < old(v)@.len() ==> #[trigger] old(v)@[x] == 0,
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|x: int| 0 <= x < a ==> #[trigger] final(v)@[x] == old(v)@[x],
        forall|x: int| a <= x < final(v)@.len() ==> #[trigger] final(v)@[x] == 0,
    no_unwind
{
    let ghost v0 = v@;
    let mut x: usize = a;
    while x < b
        invariant
            a <= x <= b,
            b <= v@.len(),
            v@.len() == v0.len(),
            forall|y: int| 0 <= y < a ==> #[trigger] v@[y] == v0[y],
            forall|y: int| a <= y < x ==> #[trigger] v@[y] == 0,
            forall|y: int| b <= y < v@.len() ==> #[trigger] v@[y] == v0[y],
            forall|y: int| b <= y < v0.len() ==> #[trigger] v0[y] == 0,
        decreases b - x,
    {
        v[x] = 0;
        x = x + 1;
    }
}

// =========================================================================================== the kernel

/// Rows `lo .. hi` of the identity list of `n` rows as a run list into arrays of `pos.len()` entries whose cells
/// from entry `mz` on are zero, straight from the columns of a direct shape: every cell of the `m` entries written,
/// the cells of entries `m .. mz` cleared (`(m, true)`; `false`: not a direct shape, a key outside the radix, a key
/// below the previous row's, or an overflow). As `columnar_accumulation::acc_rows_run` over the identity list.
#[verifier::spinoff_prover]
pub fn run_ident(sh: &Shape, n: usize, lo: usize, hi: usize, pos: &mut Vec<usize>, cnt: &mut Vec<i64>,
    acc: &mut Vec<i128>, nn: &mut Vec<i64>, mz: usize) -> (r: (usize, bool))
    requires
        shape_wf(*sh),
        lo <= hi <= n,
        n < NULL_ID,
        hi - lo <= old(pos)@.len(),
        mz <= old(pos)@.len(),
        old(cnt)@.len() == old(pos)@.len(),
        old(acc)@.len() == old(pos)@.len() * sh.na,
        old(nn)@.len() == nnlen(*sh, old(pos)@.len() as int),
        tail_zero(*sh, old(cnt)@, old(acc)@, old(nn)@, mz as int),
    ensures
        final(pos)@.len() == old(pos)@.len(),
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        r.1 ==> cmp_ok(*sh, ident_iv(n as int), lo as int, hi as int, final(pos)@, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
        r.1 ==> tail_zero(*sh, final(cnt)@, final(acc)@, final(nn)@, r.0 as int),
    no_unwind
{
    if !dshape_ok(sh, hi) {
        return (0, false);
    }
    let ghost s = *sh;
    let ghost iv = ident_iv(n as int);
    let ghost cap = pos@.len() as int;
    let na = sh.na;
    let ghost nai = na as int;
    let _al = acc.len();
    let _nl = nn.len();
    let ghost c00 = cnt@;
    let ghost a00 = acc@;
    let ghost n00 = nn@;
    let (m, ok, rsg) = runs_key(sh, n, lo, hi, pos, cnt);
    if !ok {
        return (m, false);
    }
    let ghost rs = rsg@;
    let ghost p = pos@;
    proof {
        assert(m <= cap);
        assert(m * nai <= cap * nai) by (nonlinear_arith) requires m <= cap, nai >= 0;
        assert(mz * nai <= cap * nai) by (nonlinear_arith) requires mz <= cap, nai >= 0;
    }
    let mut j: usize = 0;
    while j < na
        invariant
            s == *sh,
            shape_wf(s),
            dshape(s, hi as int),
            na == s.na,
            nai == na as int,
            lo <= hi <= n,
            n < NULL_ID,
            iv == ident_iv(n as int),
            p == pos@,
            cap == pos@.len() as int,
            pos@.len() == old(pos)@.len(),
            cnt@.len() == old(cnt)@.len(),
            acc@.len() == old(acc)@.len(),
            m <= cap,
            cnt@.len() == cap,
            col_pre(s, iv, lo as int, hi as int, p, cnt@, rs, m as int),
            acc@.len() == cap * nai,
            a00 == old(acc)@,
            j <= na,
            forall|x: int| m * nai <= x < acc@.len() ==> #[trigger] acc@[x] == a00[x],
            forall|o: int, j2: int| 0 <= o < m && 0 <= j2 < j ==>
                #[trigger] acc@[cix(o, j2, nai)] as int == gacc(s, iv, j2, p[o] as int, rs[o], rs[o + 1]),
        decreases na - j,
    {
        let ghost az = acc@;
        if !run_col(sh, j, n, lo, hi, m, cnt, acc, Ghost(p), Ghost(rs)) {
            return (m, false);
        }
        proof {
            assert forall|x: int| m * nai <= x < acc@.len() implies #[trigger] acc@[x] == a00[x] by {
                assert(acc@[x] == az[x]);
            }
            assert forall|o: int, j2: int| 0 <= o < m && 0 <= j2 < j + 1 implies
                #[trigger] acc@[cix(o, j2, nai)] as int == gacc(s, iv, j2, p[o] as int, rs[o], rs[o + 1]) by {
                if j2 < j {
                    assert(acc@[cix(o, j2, nai)] == az[cix(o, j2, nai)]);
                }
            }
        }
        j = j + 1;
    }
    let ghost n0 = nn@;
    if sh.vc {
        fill_nn(cnt, nn, m, na);
    }
    // the cells of the entries `m .. mz` of an earlier run list
    let ghost (c1, a1, n1) = (cnt@, acc@, nn@);
    let zm = if mz > m { mz } else { m };
    proof {
        assert(zm <= cap);
        assert(zm * nai <= cap * nai) by (nonlinear_arith) requires zm <= cap, nai >= 0;
        assert(m * nai <= zm * nai) by (nonlinear_arith) requires m <= zm, nai >= 0;
        assert(mz * nai <= zm * nai) by (nonlinear_arith) requires mz <= zm, nai >= 0;
        assert forall|x: int| zm <= x < cnt@.len() implies #[trigger] cnt@[x] == 0 by {
            assert(cnt@[x] == c00[x]);
        }
        assert forall|x: int| zm * nai <= x < acc@.len() implies #[trigger] acc@[x] == 0 by {
            assert(acc@[x] == a00[x]);
        }
        if s.vc {
            assert(nnlen(s, zm as int) == zm * nai);
            assert forall|x: int| zm * nai <= x < nn@.len() implies #[trigger] nn@[x] == 0 by {
                assert(nn@[x] == n00[x]);
            }
        }
    }
    zero_tail_i64(cnt, m, zm);
    zero_tail_i128(acc, m * na, zm * na);
    if sh.vc {
        zero_tail_i64(nn, m * na, zm * na);
    }
    proof {
        assert forall|o: int, j2: int| 0 <= o < m && 0 <= j2 < s.na implies
            #[trigger] acc@[cix(o, j2, nai)] as int == gacc(s, iv, j2, p[o] as int, rs[o], rs[o + 1]) by {
            lemma_row_base(o, m as int, nai);
            assert(acc@[cix(o, j2, nai)] == a1[cix(o, j2, nai)]);
        }
        if s.vc {
            assert forall|o: int, j2: int| 0 <= o < m && 0 <= j2 < s.na implies
                #[trigger] nn@[cix(o, j2, nai)] == cnt@[o] by {
                lemma_row_base(o, m as int, nai);
                assert(nn@[cix(o, j2, nai)] == n1[cix(o, j2, nai)]);
                assert(cnt@[o] == c1[o]);
            }
        }
        assert(cnt@.subrange(0, m as int) =~= c1.subrange(0, m as int));
        assert forall|o: int| 0 <= o < m implies #[trigger] cnt@[o] == c1[o] by {}
        assert(runs_ok(s, iv, lo as int, pos@, cnt@, rs, m as int)) by {
            assert forall|o: int| 0 <= o < m as int implies (#[trigger] pos@[o] as int) < s.ng && cnt@[o] as int == rs[o + 1] - rs[o] by {
                assert(cnt@[o] == c1[o]);
                assert((p[o] as int) < s.ng);
            }
        }
        lemma_runs_cmp(s, iv, lo as int, hi as int, pos@, cnt@, acc@, nn@, rs, m as int);
        assert(tail_zero(s, cnt@, acc@, nn@, m as int));
    }
    (m, true)
}

} // verus!
