//! Partition-local grouping for `dense_group_by` groupings over lists that are not in key order.
//!
//! The rows are scattered into partitions of group ranges as in `range_partitioning` (`scatter_all`). Then one task per
//! partition (rounds of up to `workers` tasks) gathers its partition's rows, orders them by group (`sort_rows`),
//! copies their id lists into the task's own columns and accumulates them there as a run list
//! (`columnar_accumulation::acc_rows_run_n`): the task returns its partition's compact list. There is no permuted copy of the whole
//! tuple list, no second round of run tasks, and every task buffer is allocated once per worker and reused by the
//! later rounds (the run arrays are zeroed by the task itself). The calling thread appends the partitions' lists in
//! partition order.
//!
//! Proof: partition `p`'s task gathers source rows `src_p` (distinct rows of partition `p`), and its run list is exact
//! over the rows `piv(iv, src_p)` (row `x` is source row `src_p[x]`). The concatenation `pi` of the `src_p`
//! (`range_partitioning::cat_src`) is injective over `0 .. n` (`range_partitioning::lemma_cat_src`), and a compact list over a range of
//! rows only depends on the tuples of that range (`lemma_cmp_shift`), so the appended list is exact over the permuted
//! list `piv(iv, pi)`, which stands for the same bag of rows as the input.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::aggregation::dense::dense_group_by::{
    rtup, Shape, rgood, rfull, gcount, ing, gnn, gacc, ingv, rval, cmp_ok, cells_at, cix, listed, nnlen, shape_wf,
    ids_ok, idv, MAX_RUN_ROWS, run_bufs, stack_len, CList, cl_ok, lemma_cells_prefix, cmp_exact, chain_add, cells_per,
    empty_list
};
use crate::agent::aggregation::dense::columnar_accumulation::acc_rows_run_n;
use crate::agent::aggregation::dense::chunked_accumulation::*;
use crate::agent::aggregation::dense::range_partitioning::{
    cat_src, in_part, ScatOut, scats_ok, gather_src, srow_ok, sort_rows, psum, MAX_PARTS, PART_WIDE, scatter_all,
    part_sizes, srcs_ok, lemma_cat_src
};
use crate::agent::aggregation::dense::radix_sort_pass::{inj_below};
use vstd::slice::slice_subrange;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::support::radix_digits::RADIX;
use crate::agent::support::zeroed_buffers::{zero_i128, zero_i64, zero_u32, zero_usize, zeros_i128, zeros_i64};
use crate::agent::expressions::bounded_block_evaluation::BLK;

verus! {

// =========================================================================================== permuted rows

pub open spec fn piv(iv: Seq<Seq<u32>>, pi: Seq<int>) -> Seq<Seq<u32>> {
    Seq::new(iv.len(), |k: int| Seq::new(pi.len(), |x: int| iv[k][pi[x]]))
}

pub proof fn lemma_piv_row(iv: Seq<Seq<u32>>, pi: Seq<int>, x: int)
    requires 0 <= x < pi.len(),
    ensures rtup(piv(iv, pi), x) == rtup(iv, pi[x]),
{
    assert(rtup(piv(iv, pi), x) =~= rtup(iv, pi[x]));
}

pub open spec fn srow(A: Seq<Seq<u32>>, a: int, B: Seq<Seq<u32>>, b: int, r: int) -> bool {
    rtup(A, a + r) == rtup(B, b + r)
}

pub open spec fn same_rows(A: Seq<Seq<u32>>, a: int, B: Seq<Seq<u32>>, b: int, len: int) -> bool {
    forall|r: int| 0 <= r < len ==> #[trigger] srow(A, a, B, b, r)
}

pub proof fn lemma_rgood_eq(sh: Shape, A: Seq<Seq<u32>>, x: int, B: Seq<Seq<u32>>, y: int)
    requires rtup(A, x) == rtup(B, y),
    ensures rgood(sh, A, x) == rgood(sh, B, y),
{
    assert(A.len() == rtup(A, x).len());
    assert(B.len() == rtup(B, y).len());
    assert forall|k: int| 0 <= k < A.len() implies #[trigger] A[k][x] == B[k][y] by {
        assert(rtup(A, x)[k] == A[k][x]);
        assert(rtup(B, y)[k] == B[k][y]);
    }
    assert(A.len() == B.len());
    assert(rfull(A, x) ==> rfull(B, y)) by {
        if rfull(A, x) {
            assert forall|k: int| 0 <= k < B.len() implies #[trigger] B[k][y] != NULL_ID by {
                assert(A[k][x] != NULL_ID);
            }
        }
    }
    assert(rfull(B, y) ==> rfull(A, x)) by {
        if rfull(B, y) {
            assert forall|k: int| 0 <= k < A.len() implies #[trigger] A[k][x] != NULL_ID by {
                assert(B[k][y] != NULL_ID);
            }
        }
    }
}

proof fn lemma_shift_count(sh: Shape, A: Seq<Seq<u32>>, a: int, B: Seq<Seq<u32>>, b: int, len: int, i: int)
    requires 0 <= len, same_rows(A, a, B, b, len),
    ensures gcount(sh, A, i, a, a + len) == gcount(sh, B, i, b, b + len),
    decreases len,
{
    if len > 0 {
        assert(same_rows(A, a, B, b, len - 1)) by {
            assert forall|r: int| 0 <= r < len - 1 implies #[trigger] srow(A, a, B, b, r) by {
                assert(srow(A, a, B, b, r));
            }
        }
        lemma_shift_count(sh, A, a, B, b, len - 1, i);
        assert(srow(A, a, B, b, len - 1));
        assert(a + len - 1 == a + (len - 1));
        assert(gcount(sh, A, i, a, a + len) == gcount(sh, A, i, a, a + len - 1)
            + if ing(sh, A, i, a + len - 1) { 1int } else { 0int });
        assert(gcount(sh, B, i, b, b + len) == gcount(sh, B, i, b, b + len - 1)
            + if ing(sh, B, i, b + len - 1) { 1int } else { 0int });
    }
}

proof fn lemma_shift_acc(sh: Shape, A: Seq<Seq<u32>>, a: int, B: Seq<Seq<u32>>, b: int, len: int, j: int, i: int)
    requires 0 <= len, same_rows(A, a, B, b, len),
    ensures
        gnn(sh, A, j, i, a, a + len) == gnn(sh, B, j, i, b, b + len),
        gacc(sh, A, j, i, a, a + len) == gacc(sh, B, j, i, b, b + len),
    decreases len,
{
    if len > 0 {
        assert(same_rows(A, a, B, b, len - 1)) by {
            assert forall|r: int| 0 <= r < len - 1 implies #[trigger] srow(A, a, B, b, r) by {
                assert(srow(A, a, B, b, r));
            }
        }
        lemma_shift_acc(sh, A, a, B, b, len - 1, j, i);
        assert(srow(A, a, B, b, len - 1));
        assert(rtup(A, a + len - 1) == rtup(B, b + len - 1)) by {
            assert(a + (len - 1) == a + len - 1);
            assert(b + (len - 1) == b + len - 1);
        }
        assert(ingv(sh, A, j, i, a + len - 1) == ingv(sh, B, j, i, b + len - 1));
        assert(rval(sh, A, j, a + len - 1) == rval(sh, B, j, b + len - 1));
    }
}

pub proof fn lemma_cmp_shift(sh: Shape, A: Seq<Seq<u32>>, a: int, B: Seq<Seq<u32>>, b: int, len: int, pos: Seq<usize>,
    cnt: Seq<i64>, acc: Seq<i128>, nn: Seq<i64>, m: int)
    requires
        0 <= len,
        same_rows(A, a, B, b, len),
        cmp_ok(sh, A, a, a + len, pos, cnt, acc, nn, m),
    ensures
        cmp_ok(sh, B, b, b + len, pos, cnt, acc, nn, m),
{
    assert forall|r: int| b <= r < b + len implies #[trigger] rgood(sh, B, r) by {
        let q = r - b;
        assert(srow(A, a, B, b, q));
        assert(rgood(sh, A, a + q));
        lemma_rgood_eq(sh, A, a + q, B, r);
    }
    assert forall|o: int| 0 <= o < m implies #[trigger] cells_at(sh, B, b, b + len, cnt, acc, nn, o, pos[o] as int) by {
        let i = pos[o] as int;
        assert(cells_at(sh, A, a, a + len, cnt, acc, nn, o, i));
        lemma_shift_count(sh, A, a, B, b, len, i);
        assert forall|j: int| 0 <= j < sh.na implies #[trigger] acc[cix(o, j, sh.na as int)] as int == gacc(sh, B, j, i, b, b + len) by {
            lemma_shift_acc(sh, A, a, B, b, len, j, i);
        }
        if sh.vc {
            assert forall|j: int| 0 <= j < sh.na implies #[trigger] nn[cix(o, j, sh.na as int)] as int == gnn(sh, B, j, i, b, b + len) by {
                lemma_shift_acc(sh, A, a, B, b, len, j, i);
            }
        }
    }
    assert forall|i: int| 0 <= i < sh.ng && #[trigger] gcount(sh, B, i, b, b + len) > 0 implies listed(pos, m, i) by {
        lemma_shift_count(sh, A, a, B, b, len, i);
    }
}

proof fn lemma_piv_cat(iv: Seq<Seq<u32>>, pre: Seq<int>, s2: Seq<int>)
    ensures
        same_rows(piv(iv, pre), 0, piv(iv, pre + s2), 0, pre.len() as int),
        same_rows(piv(iv, s2), 0, piv(iv, pre + s2), pre.len() as int, s2.len() as int),
{
    let c = pre + s2;
    assert forall|r: int| 0 <= r < pre.len() implies #[trigger] srow(piv(iv, pre), 0, piv(iv, c), 0, r) by {
        lemma_piv_row(iv, pre, r);
        lemma_piv_row(iv, c, r);
        assert(c[r] == pre[r]);
    }
    assert forall|r: int| 0 <= r < s2.len() implies #[trigger] srow(piv(iv, s2), 0, piv(iv, c), pre.len() as int, r) by {
        lemma_piv_row(iv, s2, r);
        lemma_piv_row(iv, c, pre.len() + r);
        assert(c[pre.len() + r] == s2[r]);
    }
}

proof fn lemma_cat_prefix(a: Seq<Seq<int>>, b: Seq<Seq<int>>, p: int)
    requires 0 <= p <= a.len(), p <= b.len(), forall|q: int| 0 <= q < p ==> #[trigger] a[q] == b[q],
    ensures cat_src(a, p) == cat_src(b, p),
    decreases p,
{
    if p > 0 {
        lemma_cat_prefix(a, b, p - 1);
        assert(a[p - 1] == b[p - 1]);
    }
}

// =========================================================================================== tasks

/// The scratch and result buffers of one gather-and-group task, reused by the tasks of later rounds: `rmax` rows of
/// sort keys, positions and id lists, run arrays of `cap` entries.
pub struct GBufs {
    pub srcv: Vec<usize>,
    pub ka: Vec<u32>,
    pub va: Vec<u32>,
    pub kb: Vec<u32>,
    pub vb: Vec<u32>,
    pub rc: Vec<usize>,
    pub cur: Vec<usize>,
    pub cols: Vec<Vec<u32>>,
    pub tup: Vec<u32>,
    pub gix: Vec<usize>,
    pub st: Vec<usize>,
    pub stk: Vec<i64>,
    pub vals: Vec<i128>,
    pub pos: Vec<usize>,
    pub cnt: Vec<i64>,
    pub acc: Vec<i128>,
    pub nn: Vec<i64>,
}

/// The buffers' lengths: `rmax` rows of `nin` id lists, run arrays of `cap` entries.
pub open spec fn bufs_ok(sh: Shape, b: GBufs, nin: int, rmax: int, cap: int) -> bool {
    &&& b.srcv@.len() == rmax
    &&& b.ka@.len() == rmax
    &&& b.va@.len() == rmax
    &&& b.kb@.len() == rmax
    &&& b.vb@.len() == rmax
    &&& b.rc@.len() == RADIX + 1
    &&& b.cur@.len() == RADIX
    &&& b.cols@.len() == nin
    &&& forall|k: int| 0 <= k < nin ==> (#[trigger] b.cols@[k])@.len() == rmax
    &&& b.tup@.len() == nin
    &&& b.gix@.len() == 1024
    &&& b.st@.len() == 1024
    &&& b.vals@.len() == 1024
    &&& b.pos@.len() == cap
    &&& b.cnt@.len() == cap
    &&& b.acc@.len() == cap * sh.na
    &&& b.nn@.len() == nnlen(sh, cap)
}

/// A task's result for partition `p`: its `rows` source rows `src` (distinct rows of partition `p`) and the exact
/// run list of the rows `piv(iv, src)` in the first `m` entries of the run arrays.
pub open spec fn gagg_ok(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, p: int, rows: int, b: GBufs, m: int,
    src: Seq<int>) -> bool {
    &&& src.len() == rows
    &&& forall|i: int| 0 <= i < rows ==> 0 <= #[trigger] src[i] < n && in_part(sh, iv, src[i], g0, pw, p)
    &&& forall|i: int, j: int| 0 <= i < rows && 0 <= j < rows && i != j ==> #[trigger] src[i] != #[trigger] src[j]
    &&& cmp_ok(sh, piv(iv, src), 0, rows, b.pos@, b.cnt@, b.acc@, b.nn@, m)
}

/// One gather-and-group task: the rows of partition `p`, ordered by group (base `gb`, `nbits` bits), their id lists
/// into the buffers' columns, accumulated into the buffers' run arrays.
pub struct GaggTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub scat: Arc<Vec<ScatOut>>,
    pub bs: Arc<Vec<usize>>,
    pub g0: usize,
    pub pw: usize,
    pub np: usize,
    pub p: usize,
    pub rows: usize,
    pub nin: usize,
    pub gb: usize,
    pub nbits: u32,
    pub rmax: usize,
    pub cap: usize,
    pub b: GBufs,
}

/// A task's result: its buffers back, the number of run entries, success, the source rows.
pub type GaggOut = (GBufs, usize, bool, Ghost<Seq<int>>);

impl WorkerTask for GaggTask {
    type Output = GaggOut;

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& bounds_ok((*self.bs)@, self.sh.n as int)
        &&& scats_ok(*self.sh, idv((*self.ids)@), (*self.bs)@, self.g0 as int, self.pw as int, self.np as int, (*self.scat)@)
        &&& self.p < self.np
        &&& self.nin == (*self.ids)@.len()
        &&& self.rows <= self.rmax
        &&& self.rmax < u32::MAX
        &&& self.nbits <= 32
        &&& bufs_ok(*self.sh, self.b, self.nin as int, self.rmax as int, self.cap as int)
    }

    open spec fn post(&self, out: GaggOut) -> bool {
        &&& bufs_ok(*self.sh, out.0, self.nin as int, self.rmax as int, self.cap as int)
        &&& out.2 ==> gagg_ok(*self.sh, idv((*self.ids)@), self.sh.n as int, self.g0 as int, self.pw as int, self.p as int,
            self.rows as int, out.0, out.1 as int, out.3@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.rows as u64)
    }

    fn run(self) -> (out: GaggOut) {
        let GaggTask { sh, ids, scat, bs, g0, pw, np, p, rows, nin, gb, nbits, rmax, cap, b } = self;
        let GBufs { srcv, ka, va, kb, vb, rc, cur, cols, tup, gix, st, stk, vals, pos, cnt, acc, nn } = b;
        let mut srcv = srcv;
        let mut ka = ka;
        let mut va = va;
        let mut kb = kb;
        let mut vb = vb;
        let mut rc = rc;
        let mut cur = cur;
        let mut cols = cols;
        let mut tup = tup;
        let mut gix = gix;
        let mut st = st;
        let mut stk = stk;
        let mut vals = vals;
        let mut pos = pos;
        let mut cnt = cnt;
        let mut acc = acc;
        let mut nn = nn;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        let scr: &Vec<ScatOut> = &*scat;
        let bsr: &Vec<usize> = &*bs;
        let ghost iv = idv(idr@);
        let ghost n = shr.n as int;
        zero_run(&mut cnt, &mut acc, &mut nn);
        let ok = gather_src(shr, idr, scr, bsr, g0, pw, np, p, rows, &mut srcv);
        if !ok {
            return (GBufs { srcv, ka, va, kb, vb, rc, cur, cols, tup, gix, st, stk, vals, pos, cnt, acc, nn }, 0, false,
                Ghost(Seq::empty()));
        }
        proof {
            assert forall|i: int| 0 <= i < rows implies #[trigger] srcv@[i] < shr.n by {
                assert(srow_ok(*shr, iv, n, g0 as int, pw as int, p as int, srcv@, i));
            }
        }
        let ok2 = sort_rows(shr, idr, &srcv, rows, gb, nbits, &mut ka, &mut va, &mut kb, &mut vb, &mut rc, &mut cur);
        if !ok2 {
            return (GBufs { srcv, ka, va, kb, vb, rc, cur, cols, tup, gix, st, stk, vals, pos, cnt, acc, nn }, 0, false,
                Ghost(Seq::empty()));
        }
        let ghost src2 = Seq::new(rows as nat, |i: int| srcv@[va@[i] as int] as int);
        copy_cols(idr, &srcv, &va, rows, &mut cols, Ghost(n), Ghost(rmax as int));
        let ghost cv = idv(cols@);
        proof {
            assert forall|k: int| 0 <= k < cv.len() implies (#[trigger] cv[k]).len() == rmax by {
                assert(cv[k] == cols@[k]@);
            }
        }
        let (m, ok3) = acc_rows_run_n(shr, &cols, 0, rows, &mut tup, &mut gix, &mut st, &mut stk, &mut vals, &mut pos,
            &mut cnt, &mut acc, &mut nn, Ghost(rmax as int));
        let bo = GBufs { srcv, ka, va, kb, vb, rc, cur, cols, tup, gix, st, stk, vals, pos, cnt, acc, nn };
        proof {
            if ok3 {
                // the task's columns hold the rows `piv(iv, src2)`
                assert(same_rows(cv, 0, piv(iv, src2), 0, rows as int)) by {
                    assert forall|r: int| 0 <= r < rows implies #[trigger] srow(cv, 0, piv(iv, src2), 0, r) by {
                        lemma_piv_row(iv, src2, r);
                        assert(rtup(cv, r) =~= rtup(iv, src2[r])) by {
                            assert forall|k: int| 0 <= k < cv.len() implies #[trigger] rtup(cv, r)[k] == rtup(iv, src2[r])[k] by {
                                assert(cv[k] == bo.cols@[k]@);
                            }
                        }
                        assert(0 + r == r);
                    }
                }
                assert(0 + rows == rows);
                lemma_cmp_shift(*shr, cv, 0, piv(iv, src2), 0, rows as int, bo.pos@, bo.cnt@, bo.acc@, bo.nn@, m as int);
                assert forall|i: int| 0 <= i < rows implies 0 <= #[trigger] src2[i] < n
                    && in_part(*shr, iv, src2[i], g0 as int, pw as int, p as int) by {
                    assert(srow_ok(*shr, iv, n, g0 as int, pw as int, p as int, bo.srcv@, bo.va@[i] as int));
                }
                assert forall|i: int, j: int| 0 <= i < rows && 0 <= j < rows && i != j implies #[trigger] src2[i] != #[trigger] src2[j] by {
                    assert(bo.va@[i] != bo.va@[j]);
                    assert(bo.srcv@[bo.va@[i] as int] != bo.srcv@[bo.va@[j] as int]);
                }
            }
        }
        (bo, m, ok3, Ghost(src2))
    }
}

fn zero_run(cnt: &mut Vec<i64>, acc: &mut Vec<i128>, nn: &mut Vec<i64>)
    ensures
        final(cnt)@.len() == old(cnt)@.len(),
        final(acc)@.len() == old(acc)@.len(),
        final(nn)@.len() == old(nn)@.len(),
        zeros_i64(final(cnt)@),
        zeros_i128(final(acc)@),
        zeros_i64(final(nn)@),
    no_unwind
{
    let ghost l0 = cnt@.len();
    let mut x: usize = 0;
    while x < cnt.len()
        invariant x <= cnt@.len(), cnt@.len() == l0, l0 == old(cnt)@.len(), forall|y: int| 0 <= y < x ==> #[trigger] cnt@[y] == 0,
        decreases cnt@.len() - x,
    {
        cnt[x] = 0;
        x = x + 1;
    }
    let ghost l1 = acc@.len();
    let mut x: usize = 0;
    while x < acc.len()
        invariant x <= acc@.len(), acc@.len() == l1, l1 == old(acc)@.len(), forall|y: int| 0 <= y < x ==> #[trigger] acc@[y] == 0,
        decreases acc@.len() - x,
    {
        acc[x] = 0;
        x = x + 1;
    }
    let ghost l2 = nn@.len();
    let mut x: usize = 0;
    while x < nn.len()
        invariant x <= nn@.len(), nn@.len() == l2, l2 == old(nn)@.len(), forall|y: int| 0 <= y < x ==> #[trigger] nn@[y] == 0,
        decreases nn@.len() - x,
    {
        nn[x] = 0;
        x = x + 1;
    }
}

/// The id lists of the rows `srcv[va[i]]` (`i < rows`), in that order, into the columns `cols`.
fn copy_cols(ids: &Vec<Vec<u32>>, srcv: &Vec<usize>, va: &Vec<u32>, rows: usize, cols: &mut Vec<Vec<u32>>,
    Ghost(n): Ghost<int>, Ghost(rmax): Ghost<int>)
    requires
        ids_ok(idv(ids@), n),
        old(cols)@.len() == ids@.len(),
        forall|k: int| 0 <= k < old(cols)@.len() ==> (#[trigger] old(cols)@[k])@.len() == rmax,
        rows <= rmax,
        rows <= srcv@.len(),
        forall|i: int| 0 <= i < rows ==> #[trigger] srcv@[i] < n,
        inj_below(va@, rows as int),
    ensures
        final(cols)@.len() == old(cols)@.len(),
        forall|k: int| 0 <= k < final(cols)@.len() ==> (#[trigger] final(cols)@[k])@.len() == rmax,
        forall|k: int, i: int| 0 <= k < final(cols)@.len() && 0 <= i < rows ==>
            #[trigger] final(cols)@[k]@[i] == idv(ids@)[k][srcv@[va@[i] as int] as int],
    no_unwind
{
    let ghost iv = idv(ids@);
    let nin = ids.len();
    let mut k: usize = 0;
    while k < nin
        invariant
            iv == idv(ids@),
            ids_ok(iv, n),
            nin == ids@.len(),
            cols@.len() == nin,
            k <= nin,
            rows <= rmax,
            rows <= srcv@.len(),
            forall|i: int| 0 <= i < rows ==> #[trigger] srcv@[i] < n,
            inj_below(va@, rows as int),
            forall|k2: int| 0 <= k2 < nin ==> (#[trigger] cols@[k2])@.len() == rmax,
            forall|k2: int, i: int| 0 <= k2 < k && 0 <= i < rows ==>
                #[trigger] cols@[k2]@[i] == iv[k2][srcv@[va@[i] as int] as int],
        decreases nin - k,
    {
        let src = &ids[k];
        proof {
            assert(iv[k as int] == src@);
            assert(src@.len() == n);
        }
        let mut i: usize = 0;
        while i < rows
            invariant
                iv == idv(ids@),
                ids_ok(iv, n),
                nin == ids@.len(),
                k < nin,
                src@ == iv[k as int],
                src@.len() == n,
                cols@.len() == nin,
                i <= rows,
                rows <= rmax,
                rows <= srcv@.len(),
                forall|i2: int| 0 <= i2 < rows ==> #[trigger] srcv@[i2] < n,
                inj_below(va@, rows as int),
                forall|k2: int| 0 <= k2 < nin ==> (#[trigger] cols@[k2])@.len() == rmax,
                forall|k2: int, i2: int| 0 <= k2 < k && 0 <= i2 < rows ==>
                    #[trigger] cols@[k2]@[i2] == iv[k2][srcv@[va@[i2] as int] as int],
                forall|i2: int| 0 <= i2 < i ==> #[trigger] cols@[k as int]@[i2] == iv[k as int][srcv@[va@[i2] as int] as int],
            decreases rows - i,
        {
            let x = va[i] as usize;
            let r = srcv[x];
            let v = src[r];
            let ghost c0 = cols@;
            cols[k][i] = v;
            proof {
                assert forall|k2: int| 0 <= k2 < nin implies (#[trigger] cols@[k2])@.len() == rmax by {
                    if k2 != k {
                        assert(cols@[k2] == c0[k2]);
                    }
                }
                assert forall|k2: int, i2: int| 0 <= k2 < k && 0 <= i2 < rows implies
                    #[trigger] cols@[k2]@[i2] == iv[k2][srcv@[va@[i2] as int] as int] by {
                    assert(cols@[k2] == c0[k2]);
                }
                assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] cols@[k as int]@[i2] == iv[k as int][srcv@[va@[i2] as int] as int] by {
                    if i2 < i {
                        assert(cols@[k as int]@[i2] == c0[k as int]@[i2]);
                    }
                }
            }
            i = i + 1;
        }
        k = k + 1;
    }
}

// =========================================================================================== the calling thread

fn zero_cols(nin: usize, rq: usize) -> (r: Vec<Vec<u32>>)
    ensures r@.len() == nin, forall|k: int| 0 <= k < nin ==> (#[trigger] r@[k])@.len() == rq,
{
    let mut r: Vec<Vec<u32>> = Vec::with_capacity(nin);
    let mut k: usize = 0;
    while k < nin
        invariant k <= nin, r@.len() == k, forall|k2: int| 0 <= k2 < k ==> (#[trigger] r@[k2])@.len() == rq,
        decreases nin - k,
    {
        r.push(zero_u32(rq));
        k = k + 1;
    }
    r
}

fn make_bufs(sh: &Shape, nin: usize, rmax: usize, cap: usize) -> (r: GBufs)
    requires shape_wf(*sh), cap <= MAX_RUN_ROWS,
    ensures bufs_ok(*sh, r, nin as int, rmax as int, cap as int),
{
    let (pos, cnt, acc, nn) = run_bufs(sh, cap);
    let sl = stack_len(sh);
    GBufs { srcv: zero_usize(rmax), ka: zero_u32(rmax), va: zero_u32(rmax), kb: zero_u32(rmax), vb: zero_u32(rmax),
        rc: zero_usize(RADIX + 1), cur: zero_usize(RADIX), cols: zero_cols(nin, rmax), tup: zero_u32(nin),
        gix: zero_usize(BLK), st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), pos, cnt, acc, nn }
}

/// The partition's base group and the bits of its offsets (`None`: an overflow).
fn part_base(g0: usize, pw: usize, p: usize) -> (r: Option<(usize, u32)>)
    ensures r matches Some((gb, nbits)) ==> nbits <= 32,
{
    let gb = match p.checked_mul(pw) {
        Some(x) => match x.checked_add(g0) {
            Some(y) => y,
            None => {
                return None;
            },
        },
        None => {
            return None;
        },
    };
    let mut nbits: u32 = 0;
    let mut span: usize = 1;
    while span < pw && nbits < 32
        invariant nbits <= 32,
        decreases 32 - nbits,
    {
        span = if span <= usize::MAX / 2 { span * 2 } else { usize::MAX };
        nbits = nbits + 1;
    }
    Some((gb, nbits))
}

fn head_usize(v: &Vec<usize>, m: usize) -> (r: Vec<usize>)
    requires m <= v@.len(),
    ensures r@ == v@.subrange(0, m as int),
{
    let mut r: Vec<usize> = Vec::new();
    let chunk = slice_subrange(v.as_slice(), 0, m);
    r.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] r@[j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<usize>(chunk@[j], r@[j]));
        }
        assert(r@ =~= v@.subrange(0, m as int));
    }
    r
}

fn head_i64(v: &Vec<i64>, m: usize) -> (r: Vec<i64>)
    requires m <= v@.len(),
    ensures r@ == v@.subrange(0, m as int),
{
    let mut r: Vec<i64> = Vec::new();
    let chunk = slice_subrange(v.as_slice(), 0, m);
    r.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] r@[j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<i64>(chunk@[j], r@[j]));
        }
        assert(r@ =~= v@.subrange(0, m as int));
    }
    r
}

fn head_i128(v: &Vec<i128>, m: usize) -> (r: Vec<i128>)
    requires m <= v@.len(),
    ensures r@ == v@.subrange(0, m as int),
{
    let mut r: Vec<i128> = Vec::new();
    let chunk = slice_subrange(v.as_slice(), 0, m);
    r.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] r@[j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<i128>(chunk@[j], r@[j]));
        }
        assert(r@ =~= v@.subrange(0, m as int));
    }
    r
}

fn take_list(sh: &Shape, b: &GBufs, m: usize, Ghost(ids): Ghost<Seq<Seq<u32>>>, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>,
    Ghost(cap): Ghost<int>) -> (l: CList)
    requires
        shape_wf(*sh),
        b.pos@.len() == cap,
        b.cnt@.len() == cap,
        b.acc@.len() == cap * sh.na,
        b.nn@.len() == nnlen(*sh, cap),
        cmp_ok(*sh, ids, lo, hi, b.pos@, b.cnt@, b.acc@, b.nn@, m as int),
    ensures
        cl_ok(*sh, ids, lo, hi, l),
{
    let ghost s = *sh;
    let na = sh.na;
    let al = b.acc.len();
    proof {
        assert(m * na <= cap * na) by (nonlinear_arith) requires m <= cap, na >= 0;
        assert(m * na <= al);
    }
    let mn = m * na;
    let nl: usize = if sh.vc { mn } else { 0 };
    let pos = head_usize(&b.pos, m);
    let cnt = head_i64(&b.cnt, m);
    let acc = head_i128(&b.acc, mn);
    let nn = head_i64(&b.nn, nl);
    let l = CList { pos, cnt, acc, nn };
    proof {
        let mi = m as int;
        assert(nnlen(s, mi) == nl);
        assert forall|o: int| 0 <= o < mi implies #[trigger] cells_at(s, ids, lo, hi, l.cnt@, l.acc@, l.nn@, o, l.pos@[o] as int) by {
            assert(l.pos@[o] == b.pos@[o]);
            assert(cells_at(s, ids, lo, hi, b.cnt@, b.acc@, b.nn@, o, b.pos@[o] as int));
            lemma_cells_prefix(s, ids, lo, hi, b.cnt@, b.acc@, b.nn@, l.cnt@, l.acc@, l.nn@, mi, o, b.pos@[o] as int);
        }
        assert forall|o: int| 0 <= o < mi implies (#[trigger] l.pos@[o] as int) < s.ng && l.cnt@[o] > 0 by {
            assert(l.pos@[o] == b.pos@[o] && l.cnt@[o] == b.cnt@[o]);
        }
        assert forall|o1: int, o2: int| 0 <= o1 < o2 < mi implies l.pos@[o1] < l.pos@[o2] by {
            assert(l.pos@[o1] == b.pos@[o1] && l.pos@[o2] == b.pos@[o2]);
        }
        assert forall|i: int| 0 <= i < s.ng && #[trigger] gcount(s, ids, i, lo, hi) > 0 implies listed(l.pos@, mi, i) by {
            assert(listed(b.pos@, mi, i));
            let o = choose|o: int| 0 <= o < mi && #[trigger] b.pos@[o] as int == i;
            assert(l.pos@[o] == b.pos@[o]);
        }
    }
    l
}

/// The source rows of partitions `0 .. p` gathered so far: each list `q` has `rws[q]` distinct rows of partition `q`.
pub open spec fn srcs_pre(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, rws: Seq<usize>, srcs: Seq<Seq<int>>,
    p: int) -> bool {
    &&& srcs.len() == p
    &&& forall|q: int| 0 <= q < p ==> (#[trigger] srcs[q]).len() == rws[q]
    &&& forall|q: int, i: int| 0 <= q < p && 0 <= i < srcs[q].len() ==> 0 <= #[trigger] srcs[q][i] < n
        && in_part(sh, iv, srcs[q][i], g0, pw, q)
    &&& forall|q: int, i: int, j: int| 0 <= q < p && 0 <= i < srcs[q].len() && 0 <= j < srcs[q].len() && i != j ==>
            #[trigger] srcs[q][i] != #[trigger] srcs[q][j]
}

proof fn lemma_srcs_push(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, rws: Seq<usize>, srcs: Seq<Seq<int>>,
    p: int, s2: Seq<int>)
    requires
        srcs_pre(sh, iv, n, g0, pw, rws, srcs, p),
        0 <= p < rws.len(),
        s2.len() == rws[p],
        forall|i: int| 0 <= i < s2.len() ==> 0 <= #[trigger] s2[i] < n && in_part(sh, iv, s2[i], g0, pw, p),
        forall|i: int, j: int| 0 <= i < s2.len() && 0 <= j < s2.len() && i != j ==> #[trigger] s2[i] != #[trigger] s2[j],
    ensures
        srcs_pre(sh, iv, n, g0, pw, rws, srcs.push(s2), p + 1),
        cat_src(srcs.push(s2), p + 1) == cat_src(srcs, p) + s2,
{
    let t = srcs.push(s2);
    assert forall|q: int| 0 <= q < p implies #[trigger] t[q] == srcs[q] by {}
    lemma_cat_prefix(srcs, t, p);
    assert(t[p] == s2);
}

/// The tasks of one round: the partitions with rows from `p` on, one task each while buffers are free (`p1`: the
/// partitions covered; `None`: an overflow, or no buffer free).
fn build_round(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, scata: &Arc<Vec<ScatOut>>, bsa: &Arc<Vec<usize>>, g0: usize,
    pw: usize, np: usize, p: usize, rws: &Vec<usize>, rmax: usize, cap: usize, pool: &mut Vec<GBufs>, Ghost(nb): Ghost<int>)
    -> (r: Option<(Vec<GaggTask>, Vec<usize>, usize)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok((**bsa)@, sha.n as int),
        scats_ok(**sha, idv((**shared)@), (**bsa)@, g0 as int, pw as int, np as int, (**scata)@),
        p < np,
        rws@.len() == np,
        rmax < u32::MAX,
        forall|q: int| 0 <= q < np ==> (#[trigger] rws@[q]) <= rmax,
        old(pool)@.len() == nb,
        nb <= MAX_WORKERS,
        forall|y: int| 0 <= y < old(pool)@.len() ==> bufs_ok(**sha, #[trigger] old(pool)@[y], (**shared)@.len() as int,
            rmax as int, cap as int),
    ensures
        r matches Some((tasks, which, p1)) ==> {
            &&& p < p1 <= np
            &&& tasks@.len() + final(pool)@.len() == nb
            &&& forall|y: int| 0 <= y < final(pool)@.len() ==> bufs_ok(**sha, #[trigger] final(pool)@[y],
                (**shared)@.len() as int, rmax as int, cap as int)
            &&& tasks@.len() == which@.len()
            &&& forall|y: int| 0 <= y < which@.len() ==> p <= #[trigger] which@[y] < p1 && rws@[which@[y] as int] > 0
            &&& forall|y: int, z: int| 0 <= y < z < which@.len() ==> #[trigger] which@[y] < #[trigger] which@[z]
            &&& forall|q: int| p <= q < p1 && rws@[q] > 0 ==> exists|y: int| 0 <= y < which@.len() && #[trigger] which@[y] == q
            &&& forall|y: int| 0 <= y < tasks@.len() ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == **sha
                &&& idv((*tasks@[y].ids)@) == idv((**shared)@)
                &&& tasks@[y].nin == (**shared)@.len()
                &&& tasks@[y].g0 == g0
                &&& tasks@[y].pw == pw
                &&& tasks@[y].p == which@[y]
                &&& tasks@[y].rows == rws@[which@[y] as int]
                &&& tasks@[y].rmax == rmax
                &&& tasks@[y].cap == cap
            }
        },
{
    let shr: &Shape = &**sha;
    let ghost s = *shr;
    let ghost iv = idv((**shared)@);
    let ghost ni = sha.n as int;
    let nin = shared.len();
    let mut tasks: Vec<GaggTask> = Vec::new();
    let mut which: Vec<usize> = Vec::new();
    let mut p1 = p;
    while p1 < np && (pool.len() > 0 || rws[p1] == 0)
        invariant
            p <= p1 <= np,
            rws@.len() == np,
            **sha == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            ni == s.n as int,
            nin == (**shared)@.len(),
            bounds_ok((**bsa)@, ni),
            scats_ok(s, iv, (**bsa)@, g0 as int, pw as int, np as int, (**scata)@),
            rmax < u32::MAX,
            forall|q: int| 0 <= q < np ==> (#[trigger] rws@[q]) <= rmax,
            tasks@.len() + pool@.len() == nb,
            forall|y: int| 0 <= y < pool@.len() ==> bufs_ok(s, #[trigger] pool@[y], nin as int, rmax as int, cap as int),
            tasks@.len() == which@.len(),
            forall|y: int| 0 <= y < which@.len() ==> p <= #[trigger] which@[y] < p1 && rws@[which@[y] as int] > 0,
            forall|y: int, z: int| 0 <= y < z < which@.len() ==> #[trigger] which@[y] < #[trigger] which@[z],
            forall|q: int| p <= q < p1 && rws@[q] > 0 ==> exists|y: int| 0 <= y < which@.len() && #[trigger] which@[y] == q,
            forall|y: int| 0 <= y < tasks@.len() ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& idv((*tasks@[y].ids)@) == iv
                &&& tasks@[y].nin == nin
                &&& tasks@[y].g0 == g0
                &&& tasks@[y].pw == pw
                &&& tasks@[y].p == which@[y]
                &&& tasks@[y].rows == rws@[which@[y] as int]
                &&& tasks@[y].rmax == rmax
                &&& tasks@[y].cap == cap
            },
        decreases np - p1,
    {
        let rq = rws[p1];
        if rq > 0 {
            let (gb, nbits) = match part_base(g0, pw, p1) {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            let ghost pl0 = pool@;
            let b = match pool.pop() {
                Some(b) => b,
                None => {
                    return None;
                },
            };
            proof {
                assert(b == pl0[pl0.len() - 1]);
                assert forall|y: int| 0 <= y < pool@.len() implies bufs_ok(s, #[trigger] pool@[y], nin as int, rmax as int, cap as int) by {
                    assert(pool@[y] == pl0[y]);
                }
            }
            let task = GaggTask { sh: sha.clone(), ids: shared.clone(), scat: scata.clone(), bs: bsa.clone(), g0, pw, np,
                p: p1, rows: rq, nin, gb, nbits, rmax, cap, b };
            proof {
                assert(task.pre());
            }
            let ghost (t0, w0) = (tasks@, which@);
            tasks.push(task);
            which.push(p1);
            proof {
                assert forall|y: int| 0 <= y < tasks@.len() implies {
                    &&& (#[trigger] tasks@[y]).pre()
                    &&& *tasks@[y].sh == s
                    &&& idv((*tasks@[y].ids)@) == iv
                    &&& tasks@[y].nin == nin
                    &&& tasks@[y].g0 == g0
                    &&& tasks@[y].pw == pw
                    &&& tasks@[y].p == which@[y]
                    &&& tasks@[y].rows == rws@[which@[y] as int]
                    &&& tasks@[y].rmax == rmax
                    &&& tasks@[y].cap == cap
                } by {
                    if y < t0.len() {
                        assert(tasks@[y] == t0[y] && which@[y] == w0[y]);
                    }
                }
                assert forall|q: int| p <= q < p1 + 1 && rws@[q] > 0 implies exists|y: int| 0 <= y < which@.len() && #[trigger] which@[y] == q by {
                    if q < p1 {
                        let y = choose|y: int| 0 <= y < w0.len() && #[trigger] w0[y] == q;
                        assert(which@[y] == q);
                    } else {
                        assert(which@[w0.len() as int] == q);
                    }
                }
            }
        }
        p1 = p1 + 1;
    }
    if p1 == p {
        // no free buffer (cannot happen: every round returns its buffers)
        return None;
    }
    Some((tasks, which, p1))
}

/// The results of one round's tasks (partitions `p .. p1` with rows, in order) appended to the merged list, their
/// buffers back into the pool, their source rows after `srcs` (`None`: a task that failed, or groups out of order).
#[verifier::spinoff_prover]
fn take_round(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, outs: Vec<GaggOut>, which: &Vec<usize>, p: usize, p1: usize,
    np: usize, rws: &Vec<usize>, g0: usize, pw: usize, rmax: usize, cap: usize, pool: &mut Vec<GBufs>,
    mp: &mut Vec<usize>, mc: &mut Vec<i64>, ma: &mut Vec<i128>, mn: &mut Vec<i64>, Ghost(ts): Ghost<Seq<GaggTask>>,
    Ghost(nb): Ghost<int>, Ghost(srcs): Ghost<Seq<Seq<int>>>) -> (r: Option<Ghost<Seq<Seq<int>>>>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        p < p1 <= np,
        rws@.len() == np,
        1 <= pw,
        outs@.len() == which@.len(),
        ts.len() == which@.len(),
        forall|y: int| 0 <= y < ts.len() ==> (#[trigger] ts[y]).post(outs@[y]) && *ts[y].sh == **sha
            && idv((*ts[y].ids)@) == idv((**shared)@) && ts[y].nin == (**shared)@.len() && ts[y].g0 == g0 && ts[y].pw == pw
            && ts[y].p == which@[y] && ts[y].rows == rws@[which@[y] as int] && ts[y].rmax == rmax && ts[y].cap == cap,
        forall|y: int| 0 <= y < which@.len() ==> p <= #[trigger] which@[y] < p1 && rws@[which@[y] as int] > 0,
        forall|y: int, z: int| 0 <= y < z < which@.len() ==> #[trigger] which@[y] < #[trigger] which@[z],
        forall|q: int| p <= q < p1 && rws@[q] > 0 ==> exists|y: int| 0 <= y < which@.len() && #[trigger] which@[y] == q,
        old(pool)@.len() + which@.len() == nb,
        forall|y: int| 0 <= y < old(pool)@.len() ==> bufs_ok(**sha, #[trigger] old(pool)@[y], (**shared)@.len() as int,
            rmax as int, cap as int),
        srcs_pre(**sha, idv((**shared)@), sha.n as int, g0 as int, pw as int, rws@, srcs, p as int),
        cat_src(srcs, p as int).len() == psum(rws@, p as int),
        cmp_exact(**sha, piv(idv((**shared)@), cat_src(srcs, p as int)), 0, psum(rws@, p as int), old(mp)@, old(mc)@,
            old(ma)@, old(mn)@),
    ensures
        r matches Some(g) ==> {
            &&& final(pool)@.len() == nb
            &&& forall|y: int| 0 <= y < final(pool)@.len() ==> bufs_ok(**sha, #[trigger] final(pool)@[y],
                (**shared)@.len() as int, rmax as int, cap as int)
            &&& srcs_pre(**sha, idv((**shared)@), sha.n as int, g0 as int, pw as int, rws@, g@, p1 as int)
            &&& cat_src(g@, p1 as int).len() == psum(rws@, p1 as int)
            &&& cmp_exact(**sha, piv(idv((**shared)@), cat_src(g@, p1 as int)), 0, psum(rws@, p1 as int), final(mp)@,
                final(mc)@, final(ma)@, final(mn)@)
        },
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let ghost ni = sh.n as int;
    let nin = shared.len();
    let ghost o0 = outs@;
    let ntx = which.len();
    let ghost nt = ntx as int;
    let mut outs = outs;
    let ghost mut srcs = srcs;
    let mut p = p;
    let mut y: usize = 0;
    while p < p1
        invariant
            p <= p1 <= np,
            rws@.len() == np,
            *sh == s,
            **sha == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            ni == s.n as int,
            nin == (**shared)@.len(),
            1 <= pw,
            y <= nt,
            nt <= usize::MAX,
            nt == which@.len(),
            o0.len() == nt,
            ts.len() == nt,
            outs@ == o0.subrange(y as int, nt),
            forall|y2: int| 0 <= y2 < nt ==> (#[trigger] ts[y2]).post(o0[y2]) && *ts[y2].sh == s
                && idv((*ts[y2].ids)@) == iv && ts[y2].nin == nin && ts[y2].g0 == g0 && ts[y2].pw == pw
                && ts[y2].p == which@[y2] && ts[y2].rows == rws@[which@[y2] as int] && ts[y2].rmax == rmax
                && ts[y2].cap == cap,
            forall|y2: int| 0 <= y2 < which@.len() ==> #[trigger] which@[y2] < p1 && rws@[which@[y2] as int] > 0,
            forall|y2: int, z: int| 0 <= y2 < z < which@.len() ==> #[trigger] which@[y2] < #[trigger] which@[z],
            forall|y2: int| 0 <= y2 < y ==> #[trigger] which@[y2] < p,
            forall|y2: int| y <= y2 < nt ==> #[trigger] which@[y2] >= p,
            forall|q: int| p <= q < p1 && rws@[q] > 0 ==> exists|y2: int| 0 <= y2 < which@.len() && #[trigger] which@[y2] == q,
            pool@.len() + (nt - y) == nb,
            forall|y2: int| 0 <= y2 < pool@.len() ==> bufs_ok(s, #[trigger] pool@[y2], nin as int, rmax as int, cap as int),
            srcs_pre(s, iv, ni, g0 as int, pw as int, rws@, srcs, p as int),
            cat_src(srcs, p as int).len() == psum(rws@, p as int),
            cmp_exact(s, piv(iv, cat_src(srcs, p as int)), 0, psum(rws@, p as int), mp@, mc@, ma@, mn@),
        decreases p1 - p,
    {
        let ghost pre = cat_src(srcs, p as int);
        let ghost off = psum(rws@, p as int);
        if rws[p] > 0 {
            proof {
                let y2 = choose|y2: int| 0 <= y2 < which@.len() && #[trigger] which@[y2] == p;
                if y2 > y {
                    assert(which@[y as int] < which@[y2]);
                }
                assert(y2 == y);
                assert(y < nt);
            }
            let o = outs.remove(0);
            proof {
                assert(o == o0[y as int]);
                assert(ts[y as int].post(o0[y as int]));
            }
            let (b, m, ok, sg) = o;
            if !ok {
                return None;
            }
            let ghost s2 = sg@;
            let ghost npre = pre + s2;
            let rq = rws[p];
            proof {
                let tk = ts[y as int];
                assert(tk.p == p && tk.rows == rws@[p as int]);
                assert(gagg_ok(s, iv, ni, g0 as int, pw as int, p as int, rq as int, b, m as int, s2));
                lemma_srcs_push(s, iv, ni, g0 as int, pw as int, rws@, srcs, p as int, s2);
                lemma_piv_cat(iv, pre, s2);
                // the merged list over the longer permutation, the task's list after it
                assert(0 + off == off);
                assert(0 + rq == rq);
                lemma_cmp_shift(s, piv(iv, pre), 0, piv(iv, npre), 0, off, mp@, mc@, ma@, mn@, mp@.len() as int);
                lemma_cmp_shift(s, piv(iv, s2), 0, piv(iv, npre), off, rq as int, b.pos@, b.cnt@, b.acc@, b.nn@, m as int);
            }
            let l2 = take_list(sh, &b, m, Ghost(piv(iv, npre)), Ghost(off), Ghost(off + rq), Ghost(cap as int));
            if !chain_add(sh, mp, mc, ma, mn, l2, Ghost(piv(iv, npre)), Ghost(off), Ghost(off + rq)) {
                return None;
            }
            let ghost pl0 = pool@;
            pool.push(b);
            proof {
                assert forall|y2: int| 0 <= y2 < pool@.len() implies bufs_ok(s, #[trigger] pool@[y2], nin as int, rmax as int, cap as int) by {
                    if y2 < pl0.len() {
                        assert(pool@[y2] == pl0[y2]);
                    }
                }
                srcs = srcs.push(s2);
                assert(psum(rws@, p + 1) == off + rq);
            }
            y = y + 1;
        } else {
            proof {
                let s2 = Seq::<int>::empty();
                lemma_srcs_push(s, iv, ni, g0 as int, pw as int, rws@, srcs, p as int, s2);
                assert(pre + s2 =~= pre);
                srcs = srcs.push(s2);
                assert(psum(rws@, p + 1) == off);
            }
        }
        proof {
            assert forall|y2: int| y <= y2 < nt implies #[trigger] which@[y2] >= p + 1 by {
                if which@[y2] == p {
                    assert(rws@[p as int] > 0);
                    if y2 > 0 && y > 0 {
                        assert(which@[y - 1] < which@[y2]);
                    }
                }
            }
        }
        p = p + 1;
    }
    proof {
        if y < nt {
            assert(which@[y as int] >= p1);
        }
    }
    Some(Ghost(srcs))
}

/// The exact list of the rows of the list `shared` permuted into partitions of the group range `g0 ..= g1` (`None`:
/// too many partitions, a row outside the range, an overflow, a partition that is not a run list once ordered, or a
/// failed join), with the permutation `pi`: row `x` of the list `piv(iv, pi)` is row `pi[x]` of the list.
#[verifier::spinoff_prover]
pub fn part_groups(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, g0: usize, g1: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(CList, Ghost<Seq<int>>)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        1 <= workers <= MAX_WORKERS,
        g0 <= g1,
    ensures
        r matches Some((l, pi)) ==> {
            &&& pi@.len() == sha.n
            &&& forall|i: int| 0 <= i < sha.n ==> 0 <= #[trigger] pi@[i] < sha.n
            &&& forall|i: int, j: int| 0 <= i < sha.n && 0 <= j < sha.n && i != j ==> #[trigger] pi@[i] != #[trigger] pi@[j]
            &&& cl_ok(**sha, piv(idv((**shared)@), pi@), 0, sha.n as int, l)
        },
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let ghost ni = n as int;
    let nin = shared.len();
    let cp = cells_per(sh);
    // partitions as in `range_partitioning::part_rows`
    let pw0w = WIN_CELLS / cp;
    let pw0 = if (g1 - g0) / (if pw0w == 0 { 1 } else { pw0w }) < MAX_PARTS { pw0w } else { PART_WIDE };
    let pw1 = (g1 - g0) / (4 * workers);
    let pw1 = if pw1 < usize::MAX { pw1 + 1 } else { pw1 };
    let pw = if pw1 < pw0 { pw1 } else { pw0 };
    if pw == 0 {
        return None;
    }
    let np0 = (g1 - g0) / pw;
    if np0 >= MAX_PARTS {
        return None;
    }
    let np = np0 + 1;
    let rr = chunk_rows(n, workers);
    let bs = uniform_bounds(n, rr);
    let scat = scatter_all(sha, shared, &bs, g0, pw, np, workers, dispatch)?;
    let rws = part_sizes(&scat, np, Ghost(s), Ghost(iv), Ghost(bs@), Ghost(g0 as int), Ghost(pw as int))?;
    // every row in exactly one partition; the largest partition and the partitions with rows
    let mut tot: usize = 0;
    let mut rmax: usize = 0;
    let mut nz: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np,
            rws@.len() == np,
            tot as int == psum(rws@, p as int),
            nz <= p,
            forall|q: int| 0 <= q < p ==> (#[trigger] rws@[q]) <= rmax,
        decreases np - p,
    {
        let rq = rws[p];
        tot = match tot.checked_add(rq) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        if rq > rmax {
            rmax = rq;
        }
        if rq > 0 {
            nz = nz + 1;
        }
        p = p + 1;
    }
    if tot != n || rmax >= u32::MAX as usize {
        return None;
    }
    let cap = if rmax < pw { rmax } else { pw };
    if cap > MAX_RUN_ROWS {
        return None;
    }
    // one buffer set per task of a round
    let nb = if nz < workers { nz } else { workers };
    let mut pool: Vec<GBufs> = Vec::new();
    let mut x: usize = 0;
    while x < nb
        invariant
            x <= nb,
            shape_wf(s),
            *sh == s,
            cap <= MAX_RUN_ROWS,
            pool@.len() == x,
            forall|y: int| 0 <= y < pool@.len() ==> bufs_ok(s, #[trigger] pool@[y], nin as int, rmax as int, cap as int),
        decreases nb - x,
    {
        let ghost p0 = pool@;
        pool.push(make_bufs(sh, nin, rmax, cap));
        proof {
            assert forall|y: int| 0 <= y < pool@.len() implies bufs_ok(s, #[trigger] pool@[y], nin as int, rmax as int, cap as int) by {
                if y < x {
                    assert(pool@[y] == p0[y]);
                }
            }
        }
        x = x + 1;
    }
    let scata = Arc::new(scat);
    let bsa = Arc::new(bs);
    let e = empty_list(sh, Ghost(piv(iv, Seq::empty())), Ghost(0));
    let CList { pos: mut mp, cnt: mut mc, acc: mut ma, nn: mut mn } = e;
    let ghost mut srcs: Seq<Seq<int>> = Seq::empty();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np,
            rws@.len() == np,
            psum(rws@, np as int) == ni,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            ni == s.n as int,
            nin == (**shared)@.len(),
            1 <= pw,
            bounds_ok((*bsa)@, ni),
            scats_ok(s, iv, (*bsa)@, g0 as int, pw as int, np as int, (*scata)@),
            1 <= workers <= MAX_WORKERS,
            nb <= workers,
            rmax < u32::MAX,
            forall|q: int| 0 <= q < np ==> (#[trigger] rws@[q]) <= rmax,
            pool@.len() == nb,
            forall|y: int| 0 <= y < pool@.len() ==> bufs_ok(s, #[trigger] pool@[y], nin as int, rmax as int, cap as int),
            srcs_pre(s, iv, ni, g0 as int, pw as int, rws@, srcs, p as int),
            cat_src(srcs, p as int).len() == psum(rws@, p as int),
            cmp_exact(s, piv(iv, cat_src(srcs, p as int)), 0, psum(rws@, p as int), mp@, mc@, ma@, mn@),
        decreases np - p,
    {
        let (tasks, which, p1) = build_round(sha, shared, &scata, &bsa, g0, pw, np, p, &rws, rmax, cap, &mut pool, Ghost(nb as int))?;
        let nt = tasks.len();
        let ghost ts = tasks@;
        let outs = match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => {
                return None;
            },
        };
        let gs = take_round(sha, shared, outs, &which, p, p1, np, &rws, g0, pw, rmax, cap, &mut pool, &mut mp, &mut mc,
            &mut ma, &mut mn, Ghost(ts), Ghost(nb as int), Ghost(srcs))?;
        proof {
            srcs = gs@;
        }
        p = p1;
    }
    let ghost pi = cat_src(srcs, np as int);
    proof {
        assert(srcs_ok(s, iv, ni, g0 as int, pw as int, np as int, rws@, srcs));
        lemma_cat_src(s, iv, ni, g0 as int, pw as int, np as int, rws@, srcs, np as int);
    }
    Some((CList { pos: mp, cnt: mc, acc: ma, nn: mn }, Ghost(pi)))
}

} // verus!
