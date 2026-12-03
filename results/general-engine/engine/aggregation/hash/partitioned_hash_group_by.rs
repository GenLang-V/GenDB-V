//! Hash-partitioned parallel GROUP BY with at most one distinct argument `x` (`COUNT(DISTINCT x)`, or none:
//! `HPlan::hasx`) beside ordinary aggregates, over the tuple list of a FROM block (joins) or of one table: the plan
//! and pass 1 (`hg_prefer`: the cost rule that sends a GROUP BY without DISTINCT here before the dense grouping). The keys are stored columns of the block's base inputs
//! of any type (text included, `stored_key_hashing`); `x` is a stored exact column (integers, dates, numerics of one scale), so
//! two of its values are "not distinct" exactly when their stored integers are equal; the other aggregates are those
//! `dense_group_by` compiles (COUNT(*), COUNT, SUM, AVG, MIN, MAX of `compiled_expressions` numeric expressions).
//!
//! Pass 1 (contiguous chunks of the list on workers): every tuple's key-row hash (`general_group_by::tuple_hash` of its key
//! values), its distinct integer and its evaluated aggregate arguments (column-wise, `dense_group_by::blk_eval`), then the
//! chunk's tuples placed partition by partition (partition = the hash's top bits) with those values (`chunk_ok`).
//! Pass 2 (`sorted_partition_pass`, one worker per partition) groups each partition; `hash_group_by_driver` drives both passes and links the
//! groups to SQLSpec's GROUP BY.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::storage_access::base_tables::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::compiled_expressions::{NExpr, NTy, nx_wf, nx_spec, tcol_copy};
use crate::agent::aggregation::dense::dense_group_by::{
    SPAN_CAP, blk_eval, span_of, idv, ids_ok, rtup, slots_ok, key_src, src_ok, compile_agg, agg_bound, agg_shape
};
use crate::agent::aggregation::hash::stored_key_hashing::{
    HKey, hkey_wf, hkeys_wf, hkeys_in, hhash, xcol_ok, xint, tcol_bok_exec, key_hash, cell_int
};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};
use crate::agent::expressions::bounded_block_evaluation::{BLK, nx_span};

verus! {

/// Smallest tuple list for this path.
pub const HMIN: usize = 0x1_0000;

/// Tuples per pass-1 chunk, at least.
pub const HCH: usize = 0x4000;

/// Entries per partition aimed at.
pub const HPART: usize = 0x2_0000;

/// The compiled grouping: the keys, the distinct argument (column `xcol`, `xlen` rows, of input `xk`), and per
/// aggregate its compiled argument, type and accumulation (`ops`: 0 COUNT(*), 1 sum, 2 min, 3 max, 4 COUNT, as
/// `dense_group_by`; 5 COUNT(DISTINCT x)); `ev[e]` the aggregate of evaluated argument `e` (ops 1 to 4) and `eix[j]` the
/// evaluated argument of aggregate `j`; `lens[k]` the rows of input `k`; `av` the aggregates.
pub struct HPlan {
    pub keys: Vec<HKey>,
    pub hasx: bool,
    pub xk: usize,
    pub xcol: TCol,
    pub xlen: usize,
    pub exprs: Vec<NExpr>,
    pub tys: Vec<NTy>,
    pub ops: Vec<u8>,
    pub ev: Vec<usize>,
    pub eix: Vec<usize>,
    pub na: usize,
    pub nin: usize,
    pub lens: Vec<usize>,
    pub span: usize,
    pub av: Ghost<Seq<Agg>>,
}

pub open spec fn hplan_wf(pl: HPlan) -> bool {
    &&& hkeys_wf(pl.keys@)
    &&& pl.keys@.len() < 0x100
    &&& forall|p: int| 0 <= p < pl.keys@.len() ==> (#[trigger] pl.keys@[p]).k < pl.nin
    &&& xcol_ok(pl.xcol)
    &&& tcol_wf(pl.xcol, pl.xlen as int)
    &&& pl.xk < pl.nin
    &&& pl.lens@.len() == pl.nin
    &&& forall|k: int| 0 <= k < pl.nin ==> (#[trigger] pl.lens@[k]) < NULL_ID
    &&& pl.na < 0x100
    &&& pl.exprs@.len() == pl.na
    &&& pl.tys@.len() == pl.na
    &&& pl.ops@.len() == pl.na
    &&& pl.eix@.len() == pl.na
    &&& pl.av@.len() == pl.na
    &&& pl.ev@.len() <= pl.na
    &&& forall|j: int| 0 <= j < pl.na ==> nx_wf(#[trigger] pl.exprs@[j]) && pl.ops@[j] <= 5
    &&& forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==> agg_shape(pl.av@[j], pl.tys@[j], pl.ops@[j])
    &&& forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] == 0 ==> pl.exprs@[j] == NExpr::Const(0)
    &&& forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] == 5 ==> dis_shape(pl.av@[j]) && pl.hasx
    &&& forall|j: int| 0 <= j < pl.na && 1 <= #[trigger] pl.ops@[j] <= 4 ==>
            pl.eix@[j] < pl.ev@.len() && pl.ev@[pl.eix@[j] as int] == j
    &&& forall|e: int| 0 <= e < pl.ev@.len() ==> (#[trigger] pl.ev@[e]) < pl.na && 1 <= pl.ops@[pl.ev@[e] as int] <= 4
            && nx_span(pl.exprs@[pl.ev@[e] as int]) <= pl.span
    &&& BLK <= pl.span <= SPAN_CAP
}

/// A tuple the grouping reads: every id a row of its input, every key and the distinct argument a row of its
/// column, every evaluated argument with a value.
#[verifier::opaque]
pub open spec fn tgood(pl: HPlan, t: Seq<u32>) -> bool {
    &&& t.len() == pl.nin
    &&& forall|k: int| 0 <= k < pl.nin ==> (t[k] as int) < #[trigger] pl.lens@[k]
    &&& hkeys_in(pl.keys@, t)
    &&& pl.hasx ==> (t[pl.xk as int] as int) < pl.xlen
    &&& forall|e: int| 0 <= e < pl.ev@.len() ==> #[trigger] nx_spec(pl.exprs@[pl.ev@[e] as int], t) is Some
}

pub open spec fn targ(pl: HPlan, e: int, t: Seq<u32>) -> int {
    nx_spec(pl.exprs@[pl.ev@[e] as int], t)->Some_0
}

pub open spec fn txi(pl: HPlan, t: Seq<u32>) -> int {
    if pl.hasx { xint(pl.xcol, t[pl.xk as int] as int) } else { 0 }
}

pub open spec fn hpart(h: u64, sh: u32) -> int {
    (h >> sh) as int
}

pub proof fn lemma_tup(iv: Seq<Vec<u32>>, q: int)
    ensures ids_tuple(iv, q) == rtup(idv(iv), q),
{
    assert(ids_tuple(iv, q) =~= rtup(idv(iv), q));
}

// =========================================================================================== pass 1

/// Entry `e` of partition `p` of the chunk `lo .. hi`: a good tuple of the chunk with its hash (of partition `p`),
/// distinct integer and evaluated arguments (argument `a` at `a * (hi - lo) + e`).
#[verifier::opaque]
pub open spec fn pent(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, p: int, pq: Seq<u32>, ph: Seq<u64>,
    px: Seq<i64>, pa: Seq<i64>, e: int) -> bool {
    let t = ids_tuple(iv, pq[e] as int);
    &&& lo <= pq[e] < hi
    &&& tgood(pl, t)
    &&& ph[e] == hhash(pl.keys@, t)
    &&& hpart(ph[e], sh) == p
    &&& px[e] as int == txi(pl, t)
    &&& forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] pa[a * (hi - lo) + e] as int == targ(pl, a, t)
}

/// The pass-1 output of one chunk `lo .. hi`: its tuples partition by partition (`off[p] .. off[p + 1]`,
/// increasing), with their hashes, distinct integers and evaluated arguments.
pub struct HChunk {
    pub lo: usize,
    pub hi: usize,
    pub pq: Vec<u32>,
    pub ph: Vec<u64>,
    pub px: Vec<i64>,
    pub pa: Vec<i64>,
    pub off: Vec<usize>,
    pub ok: bool,
}

pub open spec fn chunk_ok(pl: HPlan, iv: Seq<Vec<u32>>, np: int, sh: u32, c: HChunk) -> bool {
    let len = c.hi - c.lo;
    &&& c.lo <= c.hi
    &&& c.pq@.len() == len
    &&& c.ph@.len() == len
    &&& c.px@.len() == len
    &&& c.pa@.len() == pl.ev@.len() * len
    &&& c.off@.len() == np + 1
    &&& c.off@[0] == 0
    &&& c.off@[np] == len
    &&& offs_mono(c.off@, np)
    &&& forall|p: int, e: int| 0 <= p < np && c.off@[p] <= e < c.off@[p + 1] ==>
            #[trigger] pent(pl, iv, c.lo as int, c.hi as int, sh, p, c.pq@, c.ph@, c.px@, c.pa@, e)
    &&& forall|p: int, e1: int, e2: int| #![trigger c.off@[p], c.pq@[e1], c.pq@[e2]]
            0 <= p < np && c.off@[p] <= e1 < e2 < c.off@[p + 1] ==> c.pq@[e1] < c.pq@[e2]
}

proof fn lemma_cell(a: int, l: int, len: int, ne: int)
    requires 0 <= a < ne, 0 <= l < len,
    ensures 0 <= a * len + l < ne * len, (a * len + l) % len == l, a * len + len <= ne * len,
{
    crate::agent::aggregation::general_group_by::lemma_grid(a, l, len, ne);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(a * len + l, len, a, l);
}

/// The evaluated arguments of the chunk's tuples, block by block (`false`: a tuple without a value in `i64`).
#[verifier::spinoff_prover]
pub fn chunk_args(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, stk: &mut Vec<i64>, av: &mut Vec<i64>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        lo <= hi <= n,
        old(stk)@.len() == pl.span,
        old(av)@.len() == pl.ev@.len() * (hi - lo),
    ensures
        final(stk)@.len() == pl.span,
        final(av)@.len() == pl.ev@.len() * (hi - lo),
        ok ==> forall|a: int, l: int| 0 <= a < pl.ev@.len() && 0 <= l < hi - lo ==>
            #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(ids@, lo + l)) == Some(final(av)@[a * (hi - lo) + l] as int),
    no_unwind
{
    let ghost iv = ids@;
    let len = hi - lo;
    let ne = pl.ev.len();
    let _al = av.len();
    proof {
        assert forall|k: int| 0 <= k < idv(ids@).len() implies (#[trigger] idv(ids@)[k]).len() == n by {
            assert(ids@[k]@.len() == n);
        }
    }
    let mut e: usize = 0;
    while e < ne
        invariant
            hplan_wf(*pl),
            ids_ok(idv(ids@), n as int),
            iv == ids@,
            lo <= hi <= n,
            len == hi - lo,
            ne == pl.ev@.len(),
            e <= ne,
            stk@.len() == pl.span,
            av@.len() == ne * len,
                ne * len <= usize::MAX,
            forall|a: int, l: int| 0 <= a < e && 0 <= l < len ==>
                #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av@[a * len + l] as int),
        decreases ne - e,
    {
        let j = pl.ev[e];
        let ex = &pl.exprs[j];
        proof {
            assert(pl.ev@[e as int] < pl.na);
            assert(nx_wf(pl.exprs@[j as int]));
            assert(nx_span(pl.exprs@[j as int]) <= pl.span);
            if len > 0 {
                lemma_cell(e as int, 0, len as int, ne as int);
            } else {
                assert(e * len + len <= ne * len) by (nonlinear_arith) requires len == 0;
            }
        }
        let mut b = lo;
        while b < hi
            invariant
                hplan_wf(*pl),
                ids_ok(idv(ids@), n as int),
                iv == ids@,
                lo <= b <= hi,
                hi <= n,
                len == hi - lo,
                ne == pl.ev@.len(),
                e < ne,
                j == pl.ev@[e as int],
                *ex == pl.exprs@[j as int],
                nx_wf(*ex),
                nx_span(*ex) <= pl.span,
                stk@.len() == pl.span,
                av@.len() == ne * len,
                ne * len <= usize::MAX,
                e * len + len <= ne * len,
                forall|a: int, l: int| 0 <= a < e && 0 <= l < len ==>
                    #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av@[a * len + l] as int),
                forall|l: int| 0 <= l < b - lo ==>
                    #[trigger] nx_spec(pl.exprs@[pl.ev@[e as int] as int], ids_tuple(iv, lo + l)) == Some(av@[e * len + l] as int),
            decreases hi - b,
        {
            let bl = if hi - b < BLK { hi - b } else { BLK };
            if !blk_eval(ex, ids, b, bl, stk, 0, Ghost(n as int)) {
                return false;
            }
            let base = e * len + (b - lo);
            let mut t: usize = 0;
            while t < bl
                invariant
                    hplan_wf(*pl),
                    iv == ids@,
                    lo <= b,
                    b + bl <= hi,
                    hi <= n,
                    len == hi - lo,
                    ne == pl.ev@.len(),
                    e < ne,
                    j == pl.ev@[e as int],
                    *ex == pl.exprs@[j as int],
                    bl <= BLK,
                    stk@.len() == pl.span,
                    pl.span >= BLK,
                    av@.len() == ne * len,
                ne * len <= usize::MAX,
                    e * len + len <= ne * len,
                    base == e * len + (b - lo),
                    slots_ok(*ex, idv(ids@), b as int, bl as int, stk@, 0),
                    t <= bl,
                    forall|a: int, l: int| 0 <= a < e && 0 <= l < len ==>
                        #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av@[a * len + l] as int),
                    forall|l: int| 0 <= l < b - lo + t ==>
                        #[trigger] nx_spec(pl.exprs@[pl.ev@[e as int] as int], ids_tuple(iv, lo + l)) == Some(av@[e * len + l] as int),
                decreases bl - t,
            {
                let ghost a0 = av@;
                av[base + t] = stk[t];
                proof {
                    let l0 = b - lo + t;
                    lemma_tup(iv, lo + l0);
                    assert(nx_spec(*ex, rtup(idv(ids@), b + t)) == Some(stk@[0 + t] as int));
                    assert forall|a: int, l: int| 0 <= a < e && 0 <= l < len implies
                        #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av@[a * len + l] as int) by {
                        lemma_cell(a, l, len as int, e as int);
                        assert(av@[a * len + l] == a0[a * len + l]);
                    }
                    assert forall|l: int| 0 <= l < b - lo + t + 1 implies
                        #[trigger] nx_spec(pl.exprs@[pl.ev@[e as int] as int], ids_tuple(iv, lo + l)) == Some(av@[e * len + l] as int) by {
                        if l < l0 {
                            assert(av@[e * len + l] == a0[e * len + l]);
                        }
                    }
                }
                t = t + 1;
            }
            b = b + bl;
        }
        e = e + 1;
    }
    true
}

proof fn lemma_seg_apart(off: Seq<usize>, np: int, r: int, pp: int, e: int, f: int)
    requires
        off.len() == np + 1,
        offs_mono(off, np),
        0 <= r < np,
        0 <= pp < np,
        r != pp,
        off[r] <= e < off[r + 1],
        off[pp] <= f < off[pp + 1],
    ensures e != f,
{
    if r < pp {
        lemma_off_le(off, np, r + 1, pp);
    } else {
        lemma_off_le(off, np, pp + 1, r);
    }
}

/// The hash and distinct integer of tuple `q`, every id checked to be a row of its input (`None`: an id outside).
pub fn tuple_read(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, q: usize) -> (r: Option<(u64, i64)>)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        q < n,
    ensures
        r matches Some((h, x)) ==> {
            let t = ids_tuple(ids@, q as int);
            &&& t.len() == pl.nin
            &&& forall|k: int| 0 <= k < pl.nin ==> (t[k] as int) < #[trigger] pl.lens@[k]
            &&& hkeys_in(pl.keys@, t)
            &&& pl.hasx ==> (t[pl.xk as int] as int) < pl.xlen
            &&& h == hhash(pl.keys@, t)
            &&& x as int == txi(*pl, t)
        },
    no_unwind
{
    let ghost iv = ids@;
    let ghost t = ids_tuple(iv, q as int);
    let nin = ids.len();
    let mut k: usize = 0;
    while k < nin
        invariant
            hplan_wf(*pl),
            ids_len_ok(ids@, n as int),
            iv == ids@,
            nin == pl.nin,
            nin == ids@.len(),
            q < n,
            t == ids_tuple(iv, q as int),
            k <= nin,
            forall|k2: int| 0 <= k2 < k ==> (t[k2] as int) < #[trigger] pl.lens@[k2],
        decreases nin - k,
    {
        proof {
            assert(ids@[k as int]@.len() == n);
        }
        if ids[k][q] as usize >= pl.lens[k] {
            return None;
        }
        k = k + 1;
    }
    let h = match key_hash(&pl.keys, ids, q, Ghost(n as int)) {
        Some(h) => h,
        None => { return None; },
    };
    if !pl.hasx {
        return Some((h, 0));
    }
    let xl = &ids[pl.xk];
    proof {
        assert(xl@.len() == n);
        assert(t[pl.xk as int] == xl@[q as int]);
    }
    let xid = xl[q] as usize;
    if xid >= pl.xlen {
        return None;
    }
    let x = match cell_int(&pl.xcol, xid, pl.xlen) {
        Some(x) => x,
        None => { return None; },
    };
    Some((h, x))
}

pub open spec fn read_ok(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, m: int, hs: Seq<u64>, xs: Seq<i64>) -> bool {
    &&& forall|l: int| 0 <= l < m ==> tgood(pl, #[trigger] ids_tuple(iv, lo + l))
    &&& forall|l: int| 0 <= l < m ==> #[trigger] hs[l] == hhash(pl.keys@, ids_tuple(iv, lo + l))
    &&& forall|l: int| 0 <= l < m ==> #[trigger] xs[l] as int == txi(pl, ids_tuple(iv, lo + l))
}

/// The evaluated arguments of the chunk's tuples (argument `a` of tuple `lo + l` at `a * len + l`).
pub open spec fn args_ok(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, len: int, av: Seq<i64>) -> bool {
    forall|a: int, l: int| 0 <= a < pl.ev@.len() && 0 <= l < len ==>
        #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av[a * len + l] as int)
}

/// `read_tuples` without a distinct argument: the hashes of the whole chunk key by key (`few_groups_aggregation::few_hashes`, a
/// dictionary key's codes read in one typed loop), then the partitions counted from them.
#[verifier::spinoff_prover]
fn read_hashed(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, np: usize, sh: u32, hs: &mut Vec<u64>,
    xs: &mut Vec<i64>, av: &Vec<i64>, fill: &mut Vec<usize>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        !pl.hasx,
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        lo <= hi <= n,
        sh < 64,
        old(hs)@.len() == hi - lo,
        old(xs)@.len() == hi - lo,
        av@.len() == pl.ev@.len() * (hi - lo),
        old(fill)@.len() == np,
        args_ok(*pl, ids@, lo as int, (hi - lo) as int, av@),
    ensures
        final(hs)@.len() == hi - lo,
        final(xs)@.len() == hi - lo,
        final(fill)@.len() == np,
        ok ==> read_ok(*pl, ids@, lo as int, (hi - lo) as int, final(hs)@, final(xs)@),
    no_unwind
{
    let ghost iv = ids@;
    let len = hi - lo;
    if !crate::agent::aggregation::hash::few_groups_aggregation::few_hashes(pl, ids, n, lo, hi, hs) {
        return false;
    }
    let mut l: usize = 0;
    while l < len
        invariant
            !pl.hasx,
            iv == ids@,
            sh < 64,
            len == hi - lo,
            l <= len,
            hs@.len() == len,
            xs@.len() == len,
            fill@.len() == np,
            forall|l2: int| 0 <= l2 < l ==> #[trigger] xs@[l2] == 0,
        decreases len - l,
    {
        xs[l] = 0;
        let xp = hs[l] >> sh;
        if xp < np as u64 {
            let pp = xp as usize;
            if fill[pp] < usize::MAX {
                fill[pp] = fill[pp] + 1;
            }
        }
        l = l + 1;
    }
    proof {
        assert forall|l2: int| 0 <= l2 < len implies tgood(*pl, #[trigger] ids_tuple(iv, lo + l2)) by {
            assert(crate::agent::aggregation::hash::few_groups_aggregation::hrow_ok(*pl, iv, lo + l2, hs@[l2]));
            assert forall|a: int| 0 <= a < pl.ev@.len() implies #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l2)) is Some by {
                assert(nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l2)) == Some(av@[a * len + l2] as int));
            }
            reveal(tgood);
        }
        assert forall|l2: int| 0 <= l2 < len implies #[trigger] hs@[l2] == hhash(pl.keys@, ids_tuple(iv, lo + l2)) by {
            assert(crate::agent::aggregation::hash::few_groups_aggregation::hrow_ok(*pl, iv, lo + l2, hs@[l2]));
        }
        assert forall|l2: int| 0 <= l2 < len implies #[trigger] xs@[l2] as int == txi(*pl, ids_tuple(iv, lo + l2)) by {
            assert(xs@[l2] == 0);
        }
    }
    true
}

/// Every tuple of the chunk read (hash, distinct integer, every id a row), the partitions counted into `fill`
/// (a size hint only).
#[verifier::spinoff_prover]
fn read_tuples(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, np: usize, sh: u32, hs: &mut Vec<u64>,
    xs: &mut Vec<i64>, av: &Vec<i64>, fill: &mut Vec<usize>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        lo <= hi <= n,
        sh < 64,
        old(hs)@.len() == hi - lo,
        old(xs)@.len() == hi - lo,
        av@.len() == pl.ev@.len() * (hi - lo),
        old(fill)@.len() == np,
        args_ok(*pl, ids@, lo as int, (hi - lo) as int, av@),
    ensures
        final(hs)@.len() == hi - lo,
        final(xs)@.len() == hi - lo,
        final(fill)@.len() == np,
        ok ==> read_ok(*pl, ids@, lo as int, (hi - lo) as int, final(hs)@, final(xs)@),
    no_unwind
{
    let ghost iv = ids@;
    let len = hi - lo;
    if !pl.hasx {
        return read_hashed(pl, ids, n, lo, hi, np, sh, hs, xs, av, fill);
    }
    let mut q = lo;
    while q < hi
        invariant
            hplan_wf(*pl),
            ids_len_ok(ids@, n as int),
            ids@.len() == pl.nin,
            iv == ids@,
            lo <= q <= hi,
            hi <= n,
            len == hi - lo,
            sh < 64,
            hs@.len() == len,
            xs@.len() == len,
            fill@.len() == np,
            args_ok(*pl, iv, lo as int, len as int, av@),
            read_ok(*pl, iv, lo as int, q - lo, hs@, xs@),
        decreases hi - q,
    {
        let ghost t = ids_tuple(iv, q as int);
        let (h, x) = match tuple_read(pl, ids, n, q) {
            Some(r) => r,
            None => { return false; },
        };
        let l = q - lo;
        let ghost (h0, x0) = (hs@, xs@);
        hs[l] = h;
        xs[l] = x;
        proof {
            assert(t == ids_tuple(iv, lo + l));
            assert forall|a: int| 0 <= a < pl.ev@.len() implies #[trigger] nx_spec(pl.exprs@[pl.ev@[a] as int], t) is Some by {
                assert(nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, lo + l)) == Some(av@[a * len + l] as int));
            }
            reveal(tgood);
            assert(tgood(*pl, t));
            assert forall|l2: int| 0 <= l2 < q - lo + 1 implies #[trigger] hs@[l2] == hhash(pl.keys@, ids_tuple(iv, lo + l2)) by {
                if l2 < l {
                    assert(hs@[l2] == h0[l2]);
                }
            }
            assert forall|l2: int| 0 <= l2 < q - lo + 1 implies #[trigger] xs@[l2] as int == txi(*pl, ids_tuple(iv, lo + l2)) by {
                if l2 < l {
                    assert(xs@[l2] == x0[l2]);
                }
            }
            assert forall|l2: int| 0 <= l2 < q - lo + 1 implies tgood(*pl, #[trigger] ids_tuple(iv, lo + l2)) by {}
        }
        let xp = h >> sh;
        if xp < np as u64 {
            let pp = xp as usize;
            if fill[pp] < usize::MAX {
                fill[pp] = fill[pp] + 1;
            }
        }
        q = q + 1;
    }
    true
}

proof fn lemma_pent_frame(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, r: int, q0: Seq<u32>, h0: Seq<u64>,
    x0: Seq<i64>, a0: Seq<i64>, q1: Seq<u32>, h1: Seq<u64>, x1: Seq<i64>, a1: Seq<i64>, e: int)
    requires
        pent(pl, iv, lo, hi, sh, r, q0, h0, x0, a0, e),
        q1[e] == q0[e],
        h1[e] == h0[e],
        x1[e] == x0[e],
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] a1[a * (hi - lo) + e] == a0[a * (hi - lo) + e],
    ensures
        pent(pl, iv, lo, hi, sh, r, q1, h1, x1, a1, e),
{
    reveal(pent);
}

/// The segments `off[r] .. fill[r]` partly placed: entries of their partition, increasing, below `q2`.
pub open spec fn placed(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    fill: Seq<usize>, pq: Seq<u32>, ph: Seq<u64>, px: Seq<i64>, pa: Seq<i64>) -> bool {
    &&& pl_bounds(np, off, fill)
    &&& pl_pent(pl, iv, lo, hi, sh, np, off, fill, pq, ph, px, pa)
    &&& pl_below(np, q2, off, fill, pq)
    &&& pl_inc(np, off, fill, pq)
}

#[verifier::opaque]
pub open spec fn pl_bounds(np: int, off: Seq<usize>, fill: Seq<usize>) -> bool {
    forall|r: int| 0 <= r < np ==> off[r] <= #[trigger] fill[r] <= off[r + 1]
}

#[verifier::opaque]
pub open spec fn pl_pent(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, off: Seq<usize>,
    fill: Seq<usize>, pq: Seq<u32>, ph: Seq<u64>, px: Seq<i64>, pa: Seq<i64>) -> bool {
    forall|r: int, e: int| 0 <= r < np && off[r] <= e < fill[r] ==> #[trigger] pent(pl, iv, lo, hi, sh, r, pq, ph, px, pa, e)
}

#[verifier::opaque]
pub open spec fn pl_below(np: int, q2: int, off: Seq<usize>, fill: Seq<usize>, pq: Seq<u32>) -> bool {
    forall|r: int, e: int| #![trigger fill[r], pq[e]] 0 <= r < np && off[r] <= e < fill[r] ==> pq[e] < q2
}

#[verifier::opaque]
pub open spec fn pl_inc(np: int, off: Seq<usize>, fill: Seq<usize>, pq: Seq<u32>) -> bool {
    forall|r: int, e1: int, e2: int| #![trigger fill[r], pq[e1], pq[e2]]
        0 <= r < np && off[r] <= e1 < e2 < fill[r] ==> pq[e1] < pq[e2]
}

pub open spec fn offs_ok(off: Seq<usize>, np: int, len: int) -> bool {
    &&& off.len() == np + 1
    &&& off[0] == 0
    &&& off[np] == len
    &&& offs_mono(off, np)
}

#[verifier::opaque]
pub open spec fn offs_mono(off: Seq<usize>, np: int) -> bool {
    forall|r: int| 0 <= r < np ==> #[trigger] off[r] <= off[r + 1]
}

pub proof fn lemma_off_le(off: Seq<usize>, np: int, a: int, b: int)
    requires off.len() == np + 1, offs_mono(off, np), 0 <= a <= b <= np,
    ensures off[a] <= off[b],
{
    reveal(offs_mono);
    crate::agent::aggregation::dense::radix_sort_pass::lemma_mono_pub(off, np, a, b);
}

/// The evaluated arguments of tuple `lo + l` copied to entry `f` (argument `a` at `a * len + f`), every other entry kept.
fn place_args(pl: &HPlan, Ghost(iv): Ghost<Seq<Vec<u32>>>, lo: usize, len: usize, l: usize, f: usize, av: &Vec<i64>,
    pa: &mut Vec<i64>)
    requires
        hplan_wf(*pl),
        l < len,
        f < len,
        av@.len() == pl.ev@.len() * len,
        old(pa)@.len() == pl.ev@.len() * len,
        pl.ev@.len() * len <= usize::MAX,
        args_ok(*pl, iv, lo as int, len as int, av@),
    ensures
        final(pa)@.len() == old(pa)@.len(),
        forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] final(pa)@[a * len + f] as int == targ(*pl, a, ids_tuple(iv, lo + l)),
        forall|a: int, e: int| 0 <= a < pl.ev@.len() && 0 <= e < len && e != f ==>
            #[trigger] final(pa)@[a * len + e] == old(pa)@[a * len + e],
    no_unwind
{
    let ghost a0 = pa@;
    let ghost t = ids_tuple(iv, lo + l);
    let ne = pl.ev.len();
    let mut e2: usize = 0;
    while e2 < ne
        invariant
            hplan_wf(*pl),
            ne == pl.ev@.len(),
            l < len,
            f < len,
            t == ids_tuple(iv, lo + l),
            av@.len() == ne * len,
            pa@.len() == ne * len,
            a0.len() == ne * len,
            ne * len <= usize::MAX,
            e2 <= ne,
            args_ok(*pl, iv, lo as int, len as int, av@),
            forall|a: int| 0 <= a < e2 ==> #[trigger] pa@[a * len + f] as int == targ(*pl, a, t),
            forall|a: int, e: int| 0 <= a < ne && 0 <= e < len && e != f ==> #[trigger] pa@[a * len + e] == a0[a * len + e],
        decreases ne - e2,
    {
        proof {
            lemma_cell(e2 as int, l as int, len as int, ne as int);
            lemma_cell(e2 as int, f as int, len as int, ne as int);
            assert(nx_spec(pl.exprs@[pl.ev@[e2 as int] as int], ids_tuple(iv, lo + l)) == Some(av@[e2 * len + l] as int));
        }
        let ghost pa1 = pa@;
        pa[e2 * len + f] = av[e2 * len + l];
        proof {
            let xi = e2 * len + f;
            assert forall|a: int| 0 <= a < e2 + 1 implies #[trigger] pa@[a * len + f] as int == targ(*pl, a, t) by {
                if a < e2 {
                    assert(a * len + f != e2 * len + f) by (nonlinear_arith) requires a < e2, len > 0;
                    assert(pa@[a * len + f] == pa1[a * len + f]);
                }
            }
            assert forall|a: int, e: int| 0 <= a < ne && 0 <= e < len && e != f implies #[trigger] pa@[a * len + e] == a0[a * len + e] by {
                lemma_cell(a, e, len as int, ne as int);
                if a * len + e == xi {
                    crate::agent::aggregation::general_group_by::lemma_grid_inj(a, e, e2 as int, f as int, len as int);
                }
                assert(pa@[a * len + e] == pa1[a * len + e]);
            }
        }
        e2 = e2 + 1;
    }
}

/// The update of one placement step: tuple `q2` written at entry `f` of partition `pp`'s segment.
pub open spec fn pstep(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, h1: Seq<u64>,
    x1: Seq<i64>, a1: Seq<i64>, pp: int, f: int, hs: Seq<u64>, xs: Seq<i64>) -> bool {
    &&& hplan_wf(pl)
    &&& 0 <= lo <= q2 < hi
    &&& hi < 0x1_0000_0000
    &&& offs_ok(off, np, hi - lo)
    &&& placed(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0)
    &&& read_ok(pl, iv, lo, hi - lo, hs, xs)
    &&& f0.len() == np
    &&& 0 <= pp < np
    &&& f == f0[pp]
    &&& f < off[pp + 1]
    &&& f1 == f0.update(pp, (f + 1) as usize)
    &&& q0.len() == hi - lo && h0.len() == hi - lo && x0.len() == hi - lo
    &&& q1 == q0.update(f, q2 as u32)
    &&& h1 == h0.update(f, hs[q2 - lo])
    &&& x1 == x0.update(f, xs[q2 - lo])
    &&& hpart(hs[q2 - lo], sh) == pp
    &&& a0.len() == pl.ev@.len() * (hi - lo)
    &&& a1.len() == a0.len()
    &&& forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] a1[a * (hi - lo) + f] as int == targ(pl, a, ids_tuple(iv, lo + (q2 - lo)))
    &&& forall|a: int, e: int| 0 <= a < pl.ev@.len() && 0 <= e < hi - lo && e != f ==>
            #[trigger] a1[a * (hi - lo) + e] == a0[a * (hi - lo) + e]
}

proof fn lemma_ps_new(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, h1: Seq<u64>,
    x1: Seq<i64>, a1: Seq<i64>, pp: int, f: int, hs: Seq<u64>, xs: Seq<i64>)
    requires pstep(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, h1, x1, a1, pp, f, hs, xs),
    ensures pent(pl, iv, lo, hi, sh, pp, q1, h1, x1, a1, f), 0 <= f < hi - lo,
{
    reveal(pl_bounds);
    let l = q2 - lo;
    assert(lo + l == q2);
    assert(off[pp] <= f0[pp]);
    lemma_off_le(off, np, pp + 1, np);
    assert(tgood(pl, ids_tuple(iv, lo + l)));
    assert(hs[l] == hhash(pl.keys@, ids_tuple(iv, lo + l)));
    assert(xs[l] as int == txi(pl, ids_tuple(iv, lo + l)));
    assert(q1[f] as int == q2);
    reveal(pent);
}

proof fn lemma_ps_old1(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, h1: Seq<u64>,
    x1: Seq<i64>, a1: Seq<i64>, pp: int, f: int, r: int, e: int)
    requires
        offs_ok(off, np, hi - lo),
        placed(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0),
        f0.len() == np,
        0 <= pp < np,
        f == f0[pp],
        f < off[pp + 1],
        f1 == f0.update(pp, (f + 1) as usize),
        q0.len() == hi - lo && h0.len() == hi - lo && x0.len() == hi - lo,
        0 <= f < hi - lo,
        q1 == q0.update(f, q1[f]),
        h1 == h0.update(f, h1[f]),
        x1 == x0.update(f, x1[f]),
        a0.len() == pl.ev@.len() * (hi - lo),
        a1.len() == a0.len(),
        forall|a: int, e2: int| 0 <= a < pl.ev@.len() && 0 <= e2 < hi - lo && e2 != f ==>
            #[trigger] a1[a * (hi - lo) + e2] == a0[a * (hi - lo) + e2],
        0 <= r < np,
        off[r] <= e < f1[r],
        !(r == pp && e == f),
    ensures pent(pl, iv, lo, hi, sh, r, q1, h1, x1, a1, e),
{
    reveal(pl_bounds); reveal(pl_pent);
    let len = hi - lo;
    let ne = pl.ev@.len() as int;
    if r == pp {
        assert(e < f);
    } else {
        assert(f1[r] == f0[r]);
        assert(off[r] <= f0[r] <= off[r + 1]);
        assert(off[pp] <= f0[pp] <= off[pp + 1]);
        lemma_seg_apart(off, np, r, pp, e, f);
    }
    assert(pent(pl, iv, lo, hi, sh, r, q0, h0, x0, a0, e));
    assert(e != f);
    lemma_off_le(off, np, r + 1, np);
    assert(0 <= e < hi - lo);
    assert(q1[e] == q0[e] && h1[e] == h0[e] && x1[e] == x0[e]);
    lemma_pent_frame(pl, iv, lo, hi, sh, r, q0, h0, x0, a0, q1, h1, x1, a1, e);
}

proof fn lemma_ps_old(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, h1: Seq<u64>,
    x1: Seq<i64>, a1: Seq<i64>, pp: int, f: int)
    requires
        offs_ok(off, np, hi - lo),
        placed(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0),
        f0.len() == np,
        0 <= pp < np,
        f == f0[pp],
        f < off[pp + 1],
        f1 == f0.update(pp, (f + 1) as usize),
        q0.len() == hi - lo && h0.len() == hi - lo && x0.len() == hi - lo,
        0 <= f < hi - lo,
        q1 == q0.update(f, q1[f]),
        h1 == h0.update(f, h1[f]),
        x1 == x0.update(f, x1[f]),
        a0.len() == pl.ev@.len() * (hi - lo),
        a1.len() == a0.len(),
        forall|a: int, e2: int| 0 <= a < pl.ev@.len() && 0 <= e2 < hi - lo && e2 != f ==>
            #[trigger] a1[a * (hi - lo) + e2] == a0[a * (hi - lo) + e2],
    ensures
        forall|r: int, e: int| 0 <= r < np && off[r] <= e < f1[r] && !(r == pp && e == f) ==>
            #[trigger] pent(pl, iv, lo, hi, sh, r, q1, h1, x1, a1, e),
{
    assert forall|r: int, e: int| 0 <= r < np && off[r] <= e < f1[r] && !(r == pp && e == f) implies
        #[trigger] pent(pl, iv, lo, hi, sh, r, q1, h1, x1, a1, e) by {
        lemma_ps_old1(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, h1, x1, a1, pp, f, r, e);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ps_order(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, pp: int, f: int)
    requires
        0 <= lo <= q2 < hi,
        hi < 0x1_0000_0000,
        offs_ok(off, np, hi - lo),
        placed(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0),
        f0.len() == np,
        0 <= pp < np,
        f == f0[pp],
        f < off[pp + 1],
        f1 == f0.update(pp, (f + 1) as usize),
        q0.len() == hi - lo,
        q1 == q0.update(f, q2 as u32),
    ensures
        forall|r: int| 0 <= r < np ==> off[r] <= #[trigger] f1[r] <= off[r + 1],
        forall|r: int, e: int| #![trigger f1[r], q1[e]] 0 <= r < np && off[r] <= e < f1[r] ==> q1[e] < q2 + 1,
        forall|r: int, e1: int, e3: int| #![trigger f1[r], q1[e1], q1[e3]]
            0 <= r < np && off[r] <= e1 < e3 < f1[r] ==> q1[e1] < q1[e3],
{
    reveal(pl_bounds); reveal(pl_below); reveal(pl_inc);
    assert(off[pp] <= f0[pp]);
    lemma_off_le(off, np, pp + 1, np);
    assert(q1[f] as int == q2);
    assert forall|r: int, e: int| #![trigger f1[r], q1[e]] 0 <= r < np && off[r] <= e < f1[r] implies q1[e] < q2 + 1 by {
        if !(r == pp && e == f) {
            if r == pp {
                assert(e < f);
            } else {
                assert(f1[r] == f0[r]);
                assert(off[r] <= f0[r] <= off[r + 1]);
                lemma_seg_apart(off, np, r, pp, e, f);
            }
            assert(q1[e] == q0[e]);
            assert(f0[r] == f0[r]);
        }
    }
    assert forall|r: int, e1: int, e3: int| #![trigger f1[r], q1[e1], q1[e3]]
        0 <= r < np && off[r] <= e1 < e3 < f1[r] implies q1[e1] < q1[e3] by {
        if r == pp && e3 == f {
            assert(q1[e1] == q0[e1]);
            assert(f0[r] == f0[r]);
        } else {
            if r == pp {
                assert(e3 < f);
            } else {
                assert(f1[r] == f0[r]);
                assert(off[r] <= f0[r] <= off[r + 1]);
                lemma_seg_apart(off, np, r, pp, e1, f);
                lemma_seg_apart(off, np, r, pp, e3, f);
            }
            assert(q1[e1] == q0[e1] && q1[e3] == q0[e3]);
            assert(f0[r] == f0[r]);
        }
    }
    assert forall|r: int| 0 <= r < np implies off[r] <= #[trigger] f1[r] <= off[r + 1] by {
        assert(off[r] <= f0[r] <= off[r + 1]);
    }
}

proof fn lemma_place_step(pl: HPlan, iv: Seq<Vec<u32>>, lo: int, hi: int, sh: u32, np: int, q2: int, off: Seq<usize>,
    f0: Seq<usize>, q0: Seq<u32>, h0: Seq<u64>, x0: Seq<i64>, a0: Seq<i64>, f1: Seq<usize>, q1: Seq<u32>, h1: Seq<u64>,
    x1: Seq<i64>, a1: Seq<i64>, pp: int, f: int, hs: Seq<u64>, xs: Seq<i64>)
    requires pstep(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, h1, x1, a1, pp, f, hs, xs),
    ensures placed(pl, iv, lo, hi, sh, np, q2 + 1, off, f1, q1, h1, x1, a1),
{
    lemma_ps_new(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, h1, x1, a1, pp, f, hs, xs);
    assert(q1 == q0.update(f, q1[f]));
    assert(h1 == h0.update(f, h1[f]));
    assert(x1 == x0.update(f, x1[f]));
    lemma_ps_old(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, h1, x1, a1, pp, f);
    lemma_ps_order(pl, iv, lo, hi, sh, np, q2, off, f0, q0, h0, x0, a0, f1, q1, pp, f);
    reveal(pl_bounds); reveal(pl_pent); reveal(pl_below); reveal(pl_inc);
    assert forall|r: int, e: int| 0 <= r < np && off[r] <= e < f1[r] implies
        #[trigger] pent(pl, iv, lo, hi, sh, r, q1, h1, x1, a1, e) by {
        if r == pp && e == f {
        }
    }
}

/// The chunk's tuples placed in their partitions' segments (`false`: a segment overflows, which cannot happen).
#[verifier::spinoff_prover]
fn place_tuples(pl: &HPlan, Ghost(iv): Ghost<Seq<Vec<u32>>>, lo: usize, hi: usize, np: usize, sh: u32, hs: &Vec<u64>,
    xs: &Vec<i64>, av: &Vec<i64>, pq: &mut Vec<u32>, ph: &mut Vec<u64>, px: &mut Vec<i64>, pa: &mut Vec<i64>,
    off: &Vec<usize>, fill: &mut Vec<usize>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        lo <= hi,
        hi < 0x1_0000_0000,
        sh < 64,
        hs@.len() == hi - lo,
        xs@.len() == hi - lo,
        av@.len() == pl.ev@.len() * (hi - lo),
        pl.ev@.len() * (hi - lo) <= usize::MAX,
        old(pq)@.len() == hi - lo,
        old(ph)@.len() == hi - lo,
        old(px)@.len() == hi - lo,
        old(pa)@.len() == pl.ev@.len() * (hi - lo),
        offs_ok(off@, np as int, (hi - lo) as int),
        old(fill)@.len() == np,
        forall|r: int| 0 <= r < np ==> #[trigger] old(fill)@[r] == off@[r],
        read_ok(*pl, iv, lo as int, (hi - lo) as int, hs@, xs@),
        args_ok(*pl, iv, lo as int, (hi - lo) as int, av@),
    ensures
        final(pq)@.len() == hi - lo,
        final(ph)@.len() == hi - lo,
        final(px)@.len() == hi - lo,
        final(pa)@.len() == pl.ev@.len() * (hi - lo),
        final(fill)@.len() == np,
        ok ==> placed(*pl, iv, lo as int, hi as int, sh, np as int, hi as int, off@, final(fill)@, final(pq)@, final(ph)@,
            final(px)@, final(pa)@),
    no_unwind
{
    let len = hi - lo;
    let ne = pl.ev.len();
    proof {
        reveal(pl_bounds); reveal(pl_pent); reveal(pl_below); reveal(pl_inc); reveal(offs_mono);
        assert forall|r: int| 0 <= r < np implies off@[r] <= #[trigger] fill@[r] <= off@[r + 1] by {}
    }
    let mut q2 = lo;
    while q2 < hi
        invariant
            hplan_wf(*pl),
            lo <= q2 <= hi,
            hi < 0x1_0000_0000,
            len == hi - lo,
            ne == pl.ev@.len(),
            sh < 64,
            hs@.len() == len,
            xs@.len() == len,
            av@.len() == ne * len,
            ne * len <= usize::MAX,
            pq@.len() == len,
            ph@.len() == len,
            px@.len() == len,
            pa@.len() == ne * len,
            offs_ok(off@, np as int, len as int),
            fill@.len() == np,
            read_ok(*pl, iv, lo as int, len as int, hs@, xs@),
            args_ok(*pl, iv, lo as int, len as int, av@),
            placed(*pl, iv, lo as int, hi as int, sh, np as int, q2 as int, off@, fill@, pq@, ph@, px@, pa@),
        decreases hi - q2,
    {
        let l = q2 - lo;
        let h = hs[l];
        let xp = h >> sh;
        if xp >= np as u64 {
            return false;
        }
        let pp = xp as usize;
        let f = fill[pp];
        if f >= off[pp + 1] {
            return false;
        }
        let ghost (q0, h0, x0, a0, f0) = (pq@, ph@, px@, pa@, fill@);
        let ghost t = ids_tuple(iv, q2 as int);
        proof {
            assert(t == ids_tuple(iv, lo + l));
            reveal(pl_bounds);
            assert(off@[pp as int] <= fill@[pp as int]);
            lemma_off_le(off@, np as int, pp as int + 1, np as int);
        }
        pq[f] = q2 as u32;
        ph[f] = h;
        px[f] = xs[l];
        place_args(pl, Ghost(iv), lo, len, l, f, av, pa);
        fill[pp] = f + 1;
        proof {
            assert(hpart(h, sh) == pp as int);
            lemma_place_step(*pl, iv, lo as int, hi as int, sh, np as int, q2 as int, off@, f0, q0, h0, x0, a0,
                fill@, pq@, ph@, px@, pa@, pp as int, f as int, hs@, xs@);
        }
        q2 = q2 + 1;
    }
    true
}

proof fn lemma_chunk_done(pl: HPlan, iv: Seq<Vec<u32>>, lo: usize, hi: usize, sh: u32, np: int, off: Vec<usize>,
    fill: Vec<usize>, pq: Vec<u32>, ph: Vec<u64>, px: Vec<i64>, pa: Vec<i64>)
    requires
        lo <= hi,
        offs_ok(off@, np, (hi - lo) as int),
        fill@.len() == np,
        forall|r: int| 0 <= r < np ==> #[trigger] fill@[r] == off@[r + 1],
        placed(pl, iv, lo as int, hi as int, sh, np, hi as int, off@, fill@, pq@, ph@, px@, pa@),
        pq@.len() == hi - lo,
        ph@.len() == hi - lo,
        px@.len() == hi - lo,
        pa@.len() == pl.ev@.len() * (hi - lo),
    ensures
        chunk_ok(pl, iv, np, sh, HChunk { lo, hi, pq, ph, px, pa, off, ok: true }),
{
    reveal(pl_pent); reveal(pl_inc);
    let c = HChunk { lo, hi, pq, ph, px, pa, off, ok: true };
    assert forall|r: int, e: int| 0 <= r < np && c.off@[r] <= e < c.off@[r + 1] implies
        #[trigger] pent(pl, iv, c.lo as int, c.hi as int, sh, r, c.pq@, c.ph@, c.px@, c.pa@, e) by {
        assert(fill@[r] == off@[r + 1]);
    }
    assert forall|r: int, e1: int, e3: int| #![trigger c.off@[r], c.pq@[e1], c.pq@[e3]]
        0 <= r < np && c.off@[r] <= e1 < e3 < c.off@[r + 1] implies c.pq@[e1] < c.pq@[e3] by {
        assert(fill@[r] == off@[r + 1]);
        assert(fill@[r] == fill@[r]);
    }
}

/// Pass 1 over the chunk `lo .. hi`: per tuple its hash, distinct integer and evaluated arguments, then the tuples
/// placed partition by partition (`false`: a tuple the grouping cannot read, or a count that does not tile).
#[verifier::spinoff_prover]
fn chunk_run(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, np: usize, sh: u32, stk: &mut Vec<i64>,
    hs: &mut Vec<u64>, xs: &mut Vec<i64>, av: &mut Vec<i64>, pq: &mut Vec<u32>, ph: &mut Vec<u64>, px: &mut Vec<i64>,
    pa: &mut Vec<i64>, off: &mut Vec<usize>, fill: &mut Vec<usize>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        lo <= hi <= n,
        n < 0x1_0000_0000,
        1 <= np,
        sh < 64,
        old(stk)@.len() == pl.span,
        old(hs)@.len() == hi - lo,
        old(xs)@.len() == hi - lo,
        old(av)@.len() == pl.ev@.len() * (hi - lo),
        old(pq)@.len() == hi - lo,
        old(ph)@.len() == hi - lo,
        old(px)@.len() == hi - lo,
        old(pa)@.len() == pl.ev@.len() * (hi - lo),
        old(off)@.len() == np + 1,
        old(fill)@.len() == np,
    ensures
        ok ==> chunk_ok(*pl, ids@, np as int, sh, HChunk { lo, hi, pq: *final(pq), ph: *final(ph), px: *final(px),
            pa: *final(pa), off: *final(off), ok: true }),
    no_unwind
{
    let ghost iv = ids@;
    let len = hi - lo;
    if !chunk_args(pl, ids, n, lo, hi, stk, av) {
        return false;
    }
    let _al = av.len();
    let mut p: usize = 0;
    while p < np
        invariant p <= np, fill@.len() == np,
        decreases np - p,
    {
        fill[p] = 0;
        p = p + 1;
    }
    if !read_tuples(pl, ids, n, lo, hi, np, sh, hs, xs, av, fill) {
        return false;
    }
    off[0] = 0;
    let mut p2: usize = 0;
    while p2 < np
        invariant
            p2 <= np,
            off@.len() == np + 1,
            fill@.len() == np,
            off@[0] == 0,
            off@[p2 as int] <= len,
            forall|r: int| 0 <= r < p2 ==> #[trigger] off@[r] <= off@[r + 1],
            forall|r: int| 0 <= r < p2 ==> #[trigger] fill@[r] == off@[r],
        decreases np - p2,
    {
        let a = off[p2];
        let c = fill[p2];
        let z = if c <= len - a { a + c } else { len };
        let ghost (o0, f0) = (off@, fill@);
        off[p2 + 1] = z;
        fill[p2] = a;
        proof {
            assert forall|r: int| 0 <= r < p2 + 1 implies #[trigger] off@[r] <= off@[r + 1] by {
                if r < p2 {
                    assert(off@[r] == o0[r] && off@[r + 1] == o0[r + 1]);
                }
            }
            assert forall|r: int| 0 <= r < p2 + 1 implies #[trigger] fill@[r] == off@[r] by {
                if r < p2 {
                    assert(fill@[r] == f0[r] && off@[r] == o0[r]);
                }
            }
        }
        p2 = p2 + 1;
    }
    if off[np] != len {
        return false;
    }
    proof {
        reveal(offs_mono);
    }
    if !place_tuples(pl, Ghost(iv), lo, hi, np, sh, hs, xs, av, pq, ph, px, pa, off, fill) {
        return false;
    }
    // every segment filled
    let mut p3: usize = 0;
    while p3 < np
        invariant
            p3 <= np,
            off@.len() == np + 1,
            fill@.len() == np,
            forall|r: int| 0 <= r < p3 ==> #[trigger] fill@[r] == off@[r + 1],
        decreases np - p3,
    {
        if fill[p3] != off[p3 + 1] {
            return false;
        }
        p3 = p3 + 1;
    }
    proof {
        lemma_chunk_done(*pl, iv, lo, hi, sh, np as int, *off, *fill, *pq, *ph, *px, *pa);
    }
    true
}

/// One pass-1 task over the chunk `lo .. hi`.
pub struct HTask1 {
    pub plan: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
    pub sh: u32,
    pub stk: Vec<i64>,
    pub hs: Vec<u64>,
    pub xs: Vec<i64>,
    pub av: Vec<i64>,
    pub pq: Vec<u32>,
    pub ph: Vec<u64>,
    pub px: Vec<i64>,
    pub pa: Vec<i64>,
    pub off: Vec<usize>,
    pub fill: Vec<usize>,
}

impl WorkerTask for HTask1 {
    type Output = HChunk;

    open spec fn pre(&self) -> bool {
        &&& hplan_wf(*self.plan)
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& (*self.ids)@.len() == self.plan.nin
        &&& self.lo <= self.hi <= self.n
        &&& self.n < 0x1_0000_0000
        &&& 1 <= self.np
        &&& self.sh < 64
        &&& self.stk@.len() == self.plan.span
        &&& self.hs@.len() == self.hi - self.lo
        &&& self.xs@.len() == self.hi - self.lo
        &&& self.av@.len() == self.plan.ev@.len() * (self.hi - self.lo)
        &&& self.pq@.len() == self.hi - self.lo
        &&& self.ph@.len() == self.hi - self.lo
        &&& self.px@.len() == self.hi - self.lo
        &&& self.pa@.len() == self.plan.ev@.len() * (self.hi - self.lo)
        &&& self.off@.len() == self.np + 1
        &&& self.fill@.len() == self.np
    }

    open spec fn post(&self, out: HChunk) -> bool {
        &&& out.lo == self.lo
        &&& out.hi == self.hi
        &&& out.ok ==> chunk_ok(*self.plan, (*self.ids)@, self.np as int, self.sh, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: HChunk) {
        let HTask1 { plan, ids, n, lo, hi, np, sh, stk, hs, xs, av, pq, ph, px, pa, off, fill } = self;
        let mut stk = stk;
        let mut hs = hs;
        let mut xs = xs;
        let mut av = av;
        let mut pq = pq;
        let mut ph = ph;
        let mut px = px;
        let mut pa = pa;
        let mut off = off;
        let mut fill = fill;
        let pr: &HPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let ok = chunk_run(pr, ir, n, lo, hi, np, sh, &mut stk, &mut hs, &mut xs, &mut av, &mut pq, &mut ph, &mut px, &mut pa,
            &mut off, &mut fill);
        HChunk { lo, hi, pq, ph, px, pa, off, ok }
    }
}

// =========================================================================================== the plan

/// Key `e` reads column `hk.col` of input `hk.k`: some environment position of a base input over a non-empty table.
pub open spec fn key_env<'a, 'b>(db: Database, env: &Env<'a, 'b>, e: Expr, hk: HKey) -> bool {
    exists|s: (usize, usize, usize, usize)| #[trigger] src_ok(db, env, e, s) && s.1 == hk.k
        && hk.col == env.tabs.cols@[s.3 as int][s.2 as int] && hk.len == env.tabs.rows@[s.3 as int]
}

pub open spec fn dis_shape(a: Agg) -> bool {
    match a {
        Agg::DistinctAgg(inner) => *inner is Count,
        _ => false,
    }
}

pub open spec fn dis_env<'a, 'b>(db: Database, env: &Env<'a, 'b>, a: Agg, pl: HPlan) -> bool {
    match a {
        Agg::DistinctAgg(inner) => match *inner {
            Agg::Count(e) => key_env(db, env, e, HKey { k: pl.xk, col: pl.xcol, len: pl.xlen }),
            _ => false,
        },
        _ => false,
    }
}

/// The facts of a compiled plan over the environment: key `p` is a column of a base input, the distinct argument
/// likewise, every other aggregate bound to its compiled argument (`dense_group_by::agg_bound`).
pub open spec fn plan_env<'a, 'b>(db: Database, env: &Env<'a, 'b>, pl: HPlan, kv: Seq<Expr>, av: Seq<Agg>) -> bool {
    &&& pl.av@ == av
    &&& pl.keys@.len() == kv.len()
    &&& pl.nin == env.inputs@.len()
    &&& forall|k: int| 0 <= k < pl.nin ==> #[trigger] pl.lens@[k] == input_len(db, &env.inputs@[k])
    &&& forall|p: int| 0 <= p < kv.len() ==> #[trigger] key_env(db, env, kv[p], pl.keys@[p])
    &&& forall|j: int| 0 <= j < av.len() && #[trigger] pl.ops@[j] != 5 ==>
            agg_bound(db, env, av[j], pl.exprs@[j], pl.tys@[j], pl.ops@[j], false)
    &&& forall|j: int| 0 <= j < av.len() && #[trigger] pl.ops@[j] == 5 ==> dis_env(db, env, av[j], pl)
}

/// `COUNT(DISTINCT e)` with `e` at the source `s` (its input, column and table).
pub open spec fn dis_src<'a, 'b>(db: Database, env: &Env<'a, 'b>, a: Agg, s: (usize, usize, usize)) -> bool {
    match a {
        Agg::DistinctAgg(inner) => match *inner {
            Agg::Count(e) => exists|s4: (usize, usize, usize, usize)| #[trigger] src_ok(db, env, e, s4)
                && s4.1 == s.0 && s4.2 == s.1 && s4.3 == s.2,
            _ => false,
        },
        _ => false,
    }
}

proof fn lemma_dis_env<'a, 'b>(db: Database, env: &Env<'a, 'b>, a: Agg, s: (usize, usize, usize), pl: HPlan)
    requires
        dis_src(db, env, a, s),
        pl.xk == s.0,
        pl.xcol == env.tabs.cols@[s.2 as int][s.1 as int],
        pl.xlen == env.tabs.rows@[s.2 as int],
    ensures dis_env(db, env, a, pl),
{
    match a {
        Agg::DistinctAgg(inner) => match *inner {
            Agg::Count(e) => {
                let s4 = choose|s4: (usize, usize, usize, usize)| #[trigger] src_ok(db, env, e, s4)
                    && s4.1 == s.0 && s4.2 == s.1 && s4.3 == s.2;
                assert(src_ok(db, env, e, s4));
            },
            _ => {},
        },
        _ => {},
    }
}

/// Dictionary entries (product over the keys that are dictionary columns) from which a GROUP BY prefers this path
/// to the dense grouping (whose dictionary keys are merged by value on the calling thread).
pub const HDICT: u64 = 0x10_0000;

/// The keys are stored columns of which the dictionary columns span at least `HDICT` entry combinations: many
/// groups likely, so the hash-partitioned grouping is tried first (a cost rule only).
pub fn hg_prefer<'a, 'b>(env: &Env<'a, 'b>, keys: &Vec<EExpr>, Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    let nk = keys.len();
    let mut prod: u64 = 1;
    let mut p: usize = 0;
    while p < nk
        invariant env_ok(env, db), nk == keys@.len(), p <= nk, prod <= HDICT * HDICT,
        decreases nk - p,
    {
        let s = match key_src(&keys[p], env, Ghost(db)) {
            Some(s) => s,
            None => { return false; },
        };
        let (_i, _kk, c, t) = s;
        proof {
            assert(table_ok(env.tabs, db, t as int));
        }
        let d: u64 = match &env.tabs.cols[t][c] {
            TCol::Dk { codes, offs, bytes } => offs.len() as u64,
            TCol::Dict { codes, offs, bytes } => offs.len() as u64,
            _ => 1,
        };
        if d > 0 && prod <= HDICT {
            if d > HDICT {
                prod = HDICT + 1;
            } else {
                proof {
                    assert(prod * d <= HDICT * HDICT) by (nonlinear_arith) requires prod <= HDICT, d <= HDICT;
                }
                prod = prod * d;
            }
        }
        p = p + 1;
    }
    prod >= HDICT
}

/// The plan of `GROUP BY keys` with `aggs` over the environment's inputs (`None`: a key that is not a stored column
/// of a base input, no COUNT(DISTINCT x) or two different distinct arguments, a distinct argument that is not an
/// exact stored column, another DISTINCT aggregate, or an argument `dense_group_by` does not compile).
pub fn hg_plan<'a, 'b>(env: &Env<'a, 'b>, keys: &Vec<EExpr>, aggs: &'a Vec<EAgg>, Ghost(db): Ghost<Database>)
    -> (r: Option<HPlan>)
    requires env_ok(env, db),
    ensures
        r matches Some(pl) ==> hplan_wf(pl) && plan_env(db, env, pl, view_exprs(keys@), view_aggs(aggs@)),
{
    let ghost kv = view_exprs(keys@);
    let ghost av = view_aggs(aggs@);
    proof {
        crate::exec::ast::lemma_view_exprs_index(keys@);
        crate::exec::ast::lemma_view_aggs_index(aggs@);
    }
    let nin = env.inputs.len();
    let mut lens: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < nin
        invariant
            env_ok(env, db),
            nin == env.inputs@.len(),
            k <= nin,
            lens@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] lens@[k2] == input_len(db, &env.inputs@[k2]) && lens@[k2] < NULL_ID,
        decreases nin - k,
    {
        proof {
            assert(input_wf(db, &env.inputs@[k as int]));
        }
        let l = match &env.inputs[k] {
            Input::Base(t) => {
                proof {
                    assert(table_ok(env.tabs, db, *t as int));
                }
                env.tabs.rows[*t]
            },
            Input::Mat(m) => m.len,
        };
        lens.push(l);
        k = k + 1;
    }
    let nk = keys.len();
    if nk == 0 || nk >= 0x100 {
        return None;
    }
    let mut hk: Vec<HKey> = Vec::new();
    let mut p: usize = 0;
    while p < nk
        invariant
            env_ok(env, db),
            nk == keys@.len(),
            kv == view_exprs(keys@),
            kv.len() == nk,
            nin == env.inputs@.len(),
            p <= nk,
            hk@.len() == p,
            forall|p2: int| 0 <= p2 < p ==> hkey_wf(#[trigger] hk@[p2]) && hk@[p2].k < nin && key_env(db, env, kv[p2], hk@[p2]),
        decreases nk - p,
    {
        let s = match key_src(&keys[p], env, Ghost(db)) {
            Some(s) => s,
            None => { return None; },
        };
        let (_i, kk, c, t) = s;
        proof {
            assert(table_ok(env.tabs, db, t as int));
            assert(view_expr(keys@[p as int]) == kv[p as int]);
        }
        let col = tcol_copy(&env.tabs.cols[t][c]);
        if !tcol_bok_exec(&col) {
            return None;
        }
        let h = HKey { k: kk, col, len: env.tabs.rows[t] };
        proof {
            assert(src_ok(db, env, kv[p as int], s));
            assert(key_env(db, env, kv[p as int], h));
        }
        hk.push(h);
        p = p + 1;
    }
    let na = aggs.len();
    if na == 0 || na >= 0x100 {
        return None;
    }
    let hasnull: Vec<bool> = vec![false; nin];
    let mut exprs: Vec<NExpr> = Vec::new();
    let mut tys: Vec<NTy> = Vec::new();
    let mut ops: Vec<u8> = Vec::new();
    let mut ev: Vec<usize> = Vec::new();
    let mut eix: Vec<usize> = Vec::new();
    let mut xsrc: Option<(usize, usize, usize)> = None;
    let mut span: usize = BLK;
    let mut j: usize = 0;
    while j < na
        invariant
            env_ok(env, db),
            na == aggs@.len(),
            av == view_aggs(aggs@),
            av.len() == na,
            j <= na,
            exprs@.len() == j,
            tys@.len() == j,
            ops@.len() == j,
            eix@.len() == j,
            ev@.len() <= j,
            BLK <= span <= SPAN_CAP,
            forall|j2: int| 0 <= j2 < j ==> nx_wf(#[trigger] exprs@[j2]) && ops@[j2] <= 5,
            forall|j2: int| 0 <= j2 < j && #[trigger] ops@[j2] != 5 ==> agg_bound(db, env, av[j2], exprs@[j2], tys@[j2], ops@[j2], false),
            forall|j2: int| 0 <= j2 < j && #[trigger] ops@[j2] == 0 ==> exprs@[j2] == NExpr::Const(0),
            forall|j2: int| 0 <= j2 < j && 1 <= #[trigger] ops@[j2] <= 4 ==> eix@[j2] < ev@.len() && ev@[eix@[j2] as int] == j2,
            forall|e: int| 0 <= e < ev@.len() ==> (#[trigger] ev@[e]) < j && 1 <= ops@[ev@[e] as int] <= 4
                && nx_span(exprs@[ev@[e] as int]) <= span,
            forall|j2: int| 0 <= j2 < j && #[trigger] ops@[j2] == 5 ==> xsrc is Some && dis_src(db, env, av[j2], xsrc->Some_0),
            xsrc matches Some(s) ==> s.0 < env.inputs@.len() && s.2 < crate::flat_tables::TABLE_COUNT
                && 0 < env.tabs.rows@[s.2 as int] && s.1 < table_width(s.2 as int),
        decreases na - j,
    {
        proof {
            assert(view_agg(aggs@[j as int]) == av[j as int]);
        }
        match &aggs[j] {
            EAgg::DistinctAgg(inner) => {
                let e = match &**inner {
                    EAgg::Count(e) => e,
                    _ => { return None; },
                };
                let s = match key_src(e, env, Ghost(db)) {
                    Some(s) => s,
                    None => { return None; },
                };
                let s3 = (s.1, s.2, s.3);
                match xsrc {
                    Some(s0) => {
                        if s0.0 != s3.0 || s0.1 != s3.1 || s0.2 != s3.2 {
                            return None;
                        }
                    },
                    None => {},
                }
                proof {
                    assert(src_ok(db, env, view_expr(*e), s));
                    assert(av[j as int] == Agg::DistinctAgg(Box::new(Agg::Count(view_expr(*e)))));
                    assert(dis_src(db, env, av[j as int], s3));
                    assert(input_wf(db, &env.inputs@[s.1 as int]));
                }
                xsrc = Some(s3);
                exprs.push(NExpr::Const(0));
                tys.push(NTy::Int);
                ops.push(5u8);
                eix.push(0);
            },
            a => {
                let (ne, ty, op, an) = match compile_agg(a, env, &hasnull, Ghost(db)) {
                    Some(x) => x,
                    None => { return None; },
                };
                if an {
                    return None;
                }
                if op == 0 {
                    match &ne {
                        NExpr::Const(c) => {
                            if *c != 0 {
                                return None;
                            }
                        },
                        _ => { return None; },
                    }
                }
                if 1 <= op && op <= 4 {
                    let sp = span_of(&ne);
                    if sp >= SPAN_CAP {
                        return None;
                    }
                    if sp > span {
                        span = sp;
                    }
                    eix.push(ev.len());
                    ev.push(j);
                } else {
                    eix.push(0);
                }
                proof {
                    assert(agg_bound(db, env, av[j as int], ne, ty, op, false));
                }
                exprs.push(ne);
                tys.push(ty);
                ops.push(op);
            },
        }
        j = j + 1;
    }
    if nin == 0 {
        return None;
    }
    let (hasx, xk, xcol, xlen) = match xsrc {
        Some(s) => {
            let (xk, xc, xt) = s;
            proof {
                assert(table_ok(env.tabs, db, xt as int));
            }
            let xcol = tcol_copy(&env.tabs.cols[xt][xc]);
            match &xcol {
                TCol::I32(_) | TCol::I64(_) | TCol::N32(_, _) | TCol::N64(_, _) | TCol::Date(_) => {},
                _ => { return None; },
            }
            (true, xk, xcol, env.tabs.rows[xt])
        },
        None => {
            // no COUNT(DISTINCT): no distinct column (an empty one, never read)
            let e: &'static [i32] = &[];
            (false, 0, TCol::I32(e), 0)
        },
    };
    let pl = HPlan { keys: hk, hasx, xk, xcol, xlen, exprs, tys, ops, ev, eix, na, nin, lens, span, av: Ghost(av) };
    proof {
        reveal(hkeys_wf);
        assert forall|j2: int| 0 <= j2 < na && #[trigger] pl.ops@[j2] != 5 implies agg_shape(pl.av@[j2], pl.tys@[j2], pl.ops@[j2]) by {
            assert(agg_bound(db, env, av[j2], pl.exprs@[j2], pl.tys@[j2], pl.ops@[j2], false));
        }
        assert forall|j2: int| 0 <= j2 < na && #[trigger] pl.ops@[j2] == 5 implies dis_env(db, env, av[j2], pl) by {
            let s = xsrc->Some_0;
            assert(dis_src(db, env, av[j2], s));
            lemma_dis_env(db, env, av[j2], s, pl);
        }
        assert forall|j2: int| 0 <= j2 < na && #[trigger] pl.ops@[j2] == 5 implies dis_shape(pl.av@[j2]) && pl.hasx by {
            assert(dis_src(db, env, av[j2], xsrc->Some_0));
        }
        assert(tcol_wf(pl.xcol, pl.xlen as int));
        assert forall|k2: int| 0 <= k2 < pl.nin implies (#[trigger] pl.lens@[k2]) < NULL_ID by {
            assert(pl.lens@[k2] == input_len(db, &env.inputs@[k2]) && pl.lens@[k2] < NULL_ID);
        }
    }
    Some(pl)
}

} // verus!
