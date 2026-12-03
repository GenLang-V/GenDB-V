//! Range partitioning of a tuple list by dense group index, for `dense_group_by` groupings over lists that are not in key order.
//! The group range `g0 ..` is cut into `np` partitions of `pw` groups (partition `(g - g0) / pw`). Scatter
//! tasks (one per chunk of the list, in rounds) compute every row's partition and write the chunk's row offsets
//! partition by partition into their own buffer (`scat_ok`: each partition's segment holds increasing offsets of rows
//! of that partition). Gather tasks (one per partition, in rounds) then copy the id lists of their partition's rows,
//! chunk by chunk, into their own buffer (`gath_ok`, the source rows increasing). The calling thread concatenates the
//! partitions' lists into permuted id lists: row `i` of the new list is row `pi[i]` of the old one, `pi` injective
//! (rows of one partition increase, rows of distinct partitions differ by partition), so the new list stands for the
//! same bag of rows (`lemma_perm_rowset`, `engine_link::bag::lemma_perm_bag`), and its chunks of one partition each
//! span at most `pw` groups.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, gidx, rtup, shape_wf, ids_ok, idv, blk_groups, SpanTask, cells_per
};
use crate::agent::aggregation::dense::chunked_accumulation::*;
use crate::agent::aggregation::dense::radix_sort_pass::{inj_below, order_by_key, row_gidx};
use vstd::slice::slice_subrange;
use crate::agent::support::radix_digits::{RADIX, lemma_mono};
use crate::agent::support::zeroed_buffers::{zero_u32, zero_usize};
use crate::agent::expressions::bounded_block_evaluation::BLK;

verus! {

/// Largest number of partitions.
pub const MAX_PARTS: usize = 0x1000;

/// Groups of one partition over a sparse group range (offsets inside a partition are sorted as 32-bit keys).
pub const PART_WIDE: usize = u32::MAX as usize;

pub open spec fn in_part(sh: Shape, iv: Seq<Seq<u32>>, r: int, g0: int, pw: int, p: int) -> bool {
    &&& gidx(sh, rtup(iv, r)) is Some
    &&& g0 <= gidx(sh, rtup(iv, r))->Some_0
    &&& (gidx(sh, rtup(iv, r))->Some_0 - g0) / pw == p
}

/// The scatter of rows `lo .. hi`: partition `p`'s segment `st[p] .. en[p]` of `perm` holds increasing row offsets
/// of rows of partition `p`.
pub open spec fn scat_ok(sh: Shape, iv: Seq<Seq<u32>>, lo: int, hi: int, g0: int, pw: int, np: int, perm: Seq<u32>,
    st: Seq<usize>, en: Seq<usize>) -> bool {
    &&& st.len() == np + 1
    &&& en.len() == np
    &&& forall|p: int| 0 <= p < np ==> #[trigger] st[p] <= en[p] && en[p] <= perm.len()
    &&& forall|p: int, x: int| #![trigger perm[x], st[p]] 0 <= p < np && st[p] <= x < en[p] ==>
            lo + perm[x] < hi && in_part(sh, iv, lo + perm[x], g0, pw, p)
    &&& forall|p: int, x: int, y: int| #![trigger perm[x], perm[y], st[p]] 0 <= p < np && st[p] <= x < y < en[p] ==> perm[x] < perm[y]
}

/// One scatter task over rows `lo .. hi`.
pub struct ScatTask {
    pub sh: Arc<Shape>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub lo: usize,
    pub hi: usize,
    pub g0: usize,
    pub pw: usize,
    pub np: usize,
    pub gix: Vec<usize>,
    pub pt: Vec<u32>,
    pub st: Vec<usize>,
    pub cur: Vec<usize>,
    pub perm: Vec<u32>,
}

/// A scatter output: the offsets, the segments' starts and ends.
pub type ScatOut = (Vec<u32>, Vec<usize>, Vec<usize>, bool);

impl WorkerTask for ScatTask {
    type Output = ScatOut;

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& self.lo <= self.hi <= self.sh.n
        &&& self.hi - self.lo < u32::MAX
        &&& 1 <= self.pw
        &&& 1 <= self.np <= MAX_PARTS
        &&& self.gix@.len() == 1024
        &&& self.pt@.len() == self.hi - self.lo
        &&& self.perm@.len() == self.hi - self.lo
        &&& self.st@.len() == self.np + 1
        &&& self.cur@.len() == self.np
    }

    open spec fn post(&self, out: ScatOut) -> bool {
        out.3 ==> scat_ok(*self.sh, idv((*self.ids)@), self.lo as int, self.hi as int, self.g0 as int, self.pw as int,
            self.np as int, out.0@, out.1@, out.2@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: ScatOut) {
        let ScatTask { sh, ids, lo, hi, g0, pw, np, gix, pt, st, cur, perm } = self;
        let mut gix = gix;
        let mut pt = pt;
        let mut st = st;
        let mut cur = cur;
        let mut perm = perm;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        let ok = scatter(shr, idr, lo, hi, g0, pw, np, &mut gix, &mut pt, &mut st, &mut cur, &mut perm);
        (perm, st, cur, ok)
    }
}

/// The partition of every row of `lo .. hi` into `pt`, their counts into `cur` (`false`: a row without group index
/// or outside the partitions).
fn part_pass(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, g0: usize, pw: usize, np: usize, gix: &mut Vec<usize>,
    pt: &mut Vec<u32>, cur: &mut Vec<usize>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        1 <= pw,
        1 <= np <= MAX_PARTS,
        old(gix)@.len() == 1024,
        old(pt)@.len() == hi - lo,
        old(cur)@.len() == np,
    ensures
        final(gix)@.len() == 1024,
        final(pt)@.len() == hi - lo,
        final(cur)@.len() == np,
        ok ==> forall|x: int| 0 <= x < hi - lo ==> (#[trigger] final(pt)@[x] as int) < np
            && in_part(*sh, idv(ids@), lo + x, g0 as int, pw as int, final(pt)@[x] as int),
    no_unwind
{
    let ghost iv = idv(ids@);
    let mut p: usize = 0;
    while p < np
        invariant p <= np, cur@.len() == np,
        decreases np - p,
    {
        cur[p] = 0;
        p = p + 1;
    }
    let mut b: usize = lo;
    while b < hi
        invariant
            shape_wf(*sh),
            ids_ok(iv, sh.n as int),
            iv == idv(ids@),
            lo <= b <= hi,
            hi <= sh.n,
            1 <= pw,
            1 <= np <= MAX_PARTS,
            gix@.len() == 1024,
            pt@.len() == hi - lo,
            cur@.len() == np,
            forall|x: int| 0 <= x < b - lo ==> (#[trigger] pt@[x] as int) < np
                && in_part(*sh, iv, lo + x, g0 as int, pw as int, pt@[x] as int),
        decreases hi - b,
    {
        let len = if hi - b > BLK { BLK } else { hi - b };
        if !blk_groups(sh, ids, b, len, gix, Ghost(sh.n as int)) {
            return false;
        }
        let mut t: usize = 0;
        while t < len
            invariant
                shape_wf(*sh),
                iv == idv(ids@),
                lo <= b,
                b + len <= hi,
                len <= 1024,
                1 <= pw,
                1 <= np <= MAX_PARTS,
                gix@.len() == 1024,
                pt@.len() == hi - lo,
                cur@.len() == np,
                t <= len,
                forall|u: int| 0 <= u < len ==> #[trigger] gidx(*sh, rtup(iv, b + u)) == Some(gix@[u] as int),
                forall|x: int| 0 <= x < b - lo + t ==> (#[trigger] pt@[x] as int) < np
                    && in_part(*sh, iv, lo + x, g0 as int, pw as int, pt@[x] as int),
            decreases len - t,
        {
            let g = gix[t];
            if g < g0 {
                return false;
            }
            let q = (g - g0) / pw;
            if q >= np {
                return false;
            }
            let ghost p0 = pt@;
            let x = b - lo + t;
            pt[x] = q as u32;
            proof {
                assert(gidx(*sh, rtup(iv, b + t)) == Some(gix@[t as int] as int));
                assert(lo + x == b + t);
                assert forall|x2: int| 0 <= x2 < b - lo + t + 1 implies (#[trigger] pt@[x2] as int) < np
                    && in_part(*sh, iv, lo + x2, g0 as int, pw as int, pt@[x2] as int) by {
                    if x2 < x {
                        assert(pt@[x2] == p0[x2]);
                    }
                }
            }
            let c = cur[q as usize];
            if c < usize::MAX {
                cur[q as usize] = c + 1;
            }
            t = t + 1;
        }
        b = b + len;
    }
    true
}

/// The scatter of rows `lo .. hi` (`scat_ok`; `false`: a row without group index or outside the partitions).
fn scatter(sh: &Shape, ids: &Vec<Vec<u32>>, lo: usize, hi: usize, g0: usize, pw: usize, np: usize, gix: &mut Vec<usize>,
    pt: &mut Vec<u32>, st: &mut Vec<usize>, cur: &mut Vec<usize>, perm: &mut Vec<u32>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        lo <= hi <= sh.n,
        hi - lo < u32::MAX,
        1 <= pw,
        1 <= np <= MAX_PARTS,
        old(gix)@.len() == 1024,
        old(pt)@.len() == hi - lo,
        old(perm)@.len() == hi - lo,
        old(st)@.len() == np + 1,
        old(cur)@.len() == np,
    ensures
        final(st)@.len() == np + 1,
        final(cur)@.len() == np,
        ok ==> scat_ok(*sh, idv(ids@), lo as int, hi as int, g0 as int, pw as int, np as int, final(perm)@, final(st)@,
            final(cur)@),
    no_unwind
{
    let ghost iv = idv(ids@);
    if !part_pass(sh, ids, lo, hi, g0, pw, np, gix, pt, cur) {
        return false;
    }
    let c = hi - lo;
    // segment starts from the counts (any counts: a segment that fills up fails the scatter)
    let mut acc: usize = 0;
    let mut p: usize = 0;
    st[0] = 0;
    while p < np
        invariant
            p <= np,
            st@.len() == np + 1,
            cur@.len() == np,
            st@[0] == 0,
            acc <= c,
            st@[p as int] == acc,
            forall|q: int| 0 <= q < p ==> #[trigger] st@[q] <= st@[q + 1],
            forall|q: int| 0 <= q < p ==> #[trigger] st@[q] == cur@[q],
            forall|q: int| 0 <= q <= p ==> #[trigger] st@[q] <= c,
        decreases np - p,
    {
        let k = cur[p];
        let a2 = if k <= c - acc { acc + k } else { c };
        let ghost s0 = st@;
        let ghost c0 = cur@;
        st[p + 1] = a2;
        cur[p] = acc;
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] st@[q] <= st@[q + 1] by {
                if q < p {
                    assert(st@[q] == s0[q] && st@[q + 1] == s0[q + 1]);
                }
            }
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] st@[q] == cur@[q] by {
                if q < p {
                    assert(st@[q] == s0[q] && cur@[q] == c0[q]);
                }
            }
            assert forall|q: int| 0 <= q <= p + 1 implies #[trigger] st@[q] <= c by {
                if q <= p {
                    assert(st@[q] == s0[q]);
                }
            }
        }
        acc = a2;
        p = p + 1;
    }
    // the rows in order, each to the end of its partition's segment
    let mut x: usize = 0;
    while x < c
        invariant
            c == hi - lo,
            c < u32::MAX,
            x <= c,
            1 <= np <= MAX_PARTS,
            st@.len() == np + 1,
            cur@.len() == np,
            pt@.len() == c,
            perm@.len() == c,
            forall|x2: int| 0 <= x2 < c ==> (#[trigger] pt@[x2] as int) < np
                && in_part(*sh, iv, lo + x2, g0 as int, pw as int, pt@[x2] as int),
            forall|q: int| 0 <= q < np ==> #[trigger] st@[q] <= st@[q + 1],
            forall|q: int| 0 <= q <= np ==> #[trigger] st@[q] <= c,
            forall|q: int| 0 <= q < np ==> st@[q] <= #[trigger] cur@[q] <= st@[q + 1],
            forall|q: int, y: int| #![trigger perm@[y], st@[q]] 0 <= q < np && st@[q] <= y < cur@[q] ==>
                (perm@[y] as int) < x && in_part(*sh, iv, lo + perm@[y], g0 as int, pw as int, q),
            forall|q: int, y: int, z: int| #![trigger perm@[y], perm@[z], st@[q]] 0 <= q < np && st@[q] <= y < z < cur@[q] ==> perm@[y] < perm@[z],
        decreases c - x,
    {
        let q = pt[x] as usize;
        let y = cur[q];
        if y >= st[q + 1] {
            return false;
        }
        let ghost pm0 = perm@;
        let ghost cu0 = cur@;
        perm[y] = x as u32;
        cur[q] = y + 1;
        proof {
            let qi = q as int;
            assert(in_part(*sh, iv, lo + x, g0 as int, pw as int, qi));
            // a write inside segment q leaves the other segments' entries
            assert forall|q2: int, y2: int| #![trigger perm@[y2], st@[q2]] 0 <= q2 < np && st@[q2] <= y2 < cur@[q2] implies
                (perm@[y2] as int) < x + 1 && in_part(*sh, iv, lo + perm@[y2], g0 as int, pw as int, q2) by {
                if y2 == y {
                    if q2 != qi {
                        lemma_seg_disjoint(st@, np as int, q2, qi, y2);
                    }
                } else {
                    assert(perm@[y2] == pm0[y2]);
                    if q2 == qi {
                        assert(y2 < cu0[qi]);
                    } else {
                        assert(cur@[q2] == cu0[q2]);
                    }
                }
            }
            assert forall|q2: int, y2: int, z2: int| #![trigger perm@[y2], perm@[z2], st@[q2]] 0 <= q2 < np && st@[q2] <= y2 < z2 < cur@[q2] implies
                perm@[y2] < perm@[z2] by {
                if q2 == qi {
                    if z2 == y {
                        assert(perm@[y2] == pm0[y2]);
                        assert((pm0[y2] as int) < x);
                    } else {
                        assert(perm@[y2] == pm0[y2] && perm@[z2] == pm0[z2]);
                    }
                } else {
                    assert(cur@[q2] == cu0[q2]);
                    if y2 == y || z2 == y {
                        if y2 == y {
                            lemma_seg_disjoint(st@, np as int, q2, qi, y2);
                        } else {
                            lemma_seg_disjoint(st@, np as int, q2, qi, z2);
                        }
                    }
                    assert(perm@[y2] == pm0[y2] && perm@[z2] == pm0[z2]);
                }
            }
            assert forall|q2: int| 0 <= q2 < np implies st@[q2] <= #[trigger] cur@[q2] <= st@[q2 + 1] by {
                if q2 != qi {
                    assert(cur@[q2] == cu0[q2]);
                }
            }
        }
        x = x + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < np implies #[trigger] st@[q] <= cur@[q] && cur@[q] <= perm@.len() by {
            assert(cur@[q] <= st@[q + 1]);
            assert(st@[q + 1] <= c);
        }
        assert forall|q: int, y: int| #![trigger perm@[y], st@[q]] 0 <= q < np && st@[q] <= y < cur@[q] implies
            lo + perm@[y] < hi && in_part(*sh, iv, lo + perm@[y], g0 as int, pw as int, q) by {
        }
    }
    true
}

proof fn lemma_seg_disjoint(st: Seq<usize>, np: int, q2: int, q: int, y: int)
    requires
        st.len() == np + 1,
        forall|r: int| 0 <= r < np ==> #[trigger] st[r] <= st[r + 1],
        0 <= q2 < np,
        0 <= q < np,
        q2 != q,
        st[q2] <= y < st[q2 + 1],
    ensures
        !(st[q] <= y < st[q + 1]),
    decreases if q2 < q { q - q2 } else { q2 - q },
{
    if q2 < q {
        if q2 + 1 < q {
            lemma_mono(st, np, q2 + 1, q);
        }
    } else {
        if q + 1 < q2 {
            lemma_mono(st, np, q + 1, q2);
        }
    }
}

// =========================================================================================== gather

/// The gathered id lists of partition `p`: `rows` rows, column `k` at `k * rows`, row `i` the source row `src[i]`
/// (increasing, each of partition `p`).
pub open spec fn gath_ok(sh: Shape, iv: Seq<Seq<u32>>, n: int, nin: int, g0: int, pw: int, p: int, rows: int,
    out: Seq<u32>, src: Seq<int>) -> bool {
    &&& src.len() == rows
    &&& out.len() == nin * rows
    &&& forall|i: int| 0 <= i < rows ==> 0 <= #[trigger] src[i] < n && in_part(sh, iv, src[i], g0, pw, p)
    &&& forall|i: int, k: int| 0 <= i < rows && 0 <= k < nin ==> #[trigger] out[k * rows + i] == iv[k][src[i]]
    &&& forall|i: int, j: int| 0 <= i < rows && 0 <= j < rows && i != j ==> #[trigger] src[i] != #[trigger] src[j]
}

pub open spec fn scats_ok(sh: Shape, iv: Seq<Seq<u32>>, bs: Seq<usize>, g0: int, pw: int, np: int, sc: Seq<ScatOut>) -> bool {
    &&& sc.len() == bs.len() - 1
    &&& forall|t: int| 0 <= t < sc.len() ==> #[trigger] scat_ok(sh, iv, bs[t] as int, bs[t + 1] as int, g0, pw, np,
            sc[t].0@, sc[t].1@, sc[t].2@)
}

/// One gather task: the rows of partition `p` from every chunk's scatter, ordered by group index (base `gb`, `nbits`
/// bits of offset), their id lists into `out`.
pub struct GathTask {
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
    pub srcv: Vec<usize>,
    pub ka: Vec<u32>,
    pub va: Vec<u32>,
    pub kb: Vec<u32>,
    pub vb: Vec<u32>,
    pub cnt: Vec<usize>,
    pub cur: Vec<usize>,
    pub out: Vec<u32>,
}

impl WorkerTask for GathTask {
    type Output = (Vec<u32>, bool, Ghost<Seq<int>>);

    open spec fn pre(&self) -> bool {
        &&& shape_wf(*self.sh)
        &&& ids_ok(idv((*self.ids)@), self.sh.n as int)
        &&& bounds_ok((*self.bs)@, self.sh.n as int)
        &&& scats_ok(*self.sh, idv((*self.ids)@), (*self.bs)@, self.g0 as int, self.pw as int, self.np as int, (*self.scat)@)
        &&& self.p < self.np
        &&& self.nin == (*self.ids)@.len()
        &&& self.out@.len() == self.nin * self.rows
        &&& self.rows < u32::MAX
        &&& self.nbits <= 32
        &&& self.srcv@.len() == self.rows
        &&& self.ka@.len() == self.rows
        &&& self.va@.len() == self.rows
        &&& self.kb@.len() == self.rows
        &&& self.vb@.len() == self.rows
        &&& self.cnt@.len() == RADIX + 1
        &&& self.cur@.len() == RADIX
    }

    open spec fn post(&self, out: (Vec<u32>, bool, Ghost<Seq<int>>)) -> bool {
        out.1 ==> gath_ok(*self.sh, idv((*self.ids)@), self.sh.n as int, self.nin as int, self.g0 as int, self.pw as int,
            self.p as int, self.rows as int, out.0@, out.2@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.rows as u64)
    }

    fn run(self) -> (out: (Vec<u32>, bool, Ghost<Seq<int>>)) {
        let GathTask { sh, ids, scat, bs, g0, pw, np, p, rows, nin, gb, nbits, srcv, ka, va, kb, vb, cnt, cur, out } = self;
        let mut srcv = srcv;
        let mut ka = ka;
        let mut va = va;
        let mut kb = kb;
        let mut vb = vb;
        let mut cnt = cnt;
        let mut cur = cur;
        let mut out = out;
        let shr: &Shape = &*sh;
        let idr: &Vec<Vec<u32>> = &*ids;
        let scr: &Vec<ScatOut> = &*scat;
        let bsr: &Vec<usize> = &*bs;
        let ok = gather_src(shr, idr, scr, bsr, g0, pw, np, p, rows, &mut srcv);
        if !ok {
            return (out, false, Ghost(Seq::empty()));
        }
        proof {
            assert forall|i: int| 0 <= i < rows implies #[trigger] srcv@[i] < shr.n by {
                assert(srow_ok(*shr, idv(idr@), shr.n as int, g0 as int, pw as int, p as int, srcv@, i));
            }
        }
        let ok2 = sort_rows(shr, idr, &srcv, rows, gb, nbits, &mut ka, &mut va, &mut kb, &mut vb, &mut cnt, &mut cur);
        if !ok2 {
            return (out, false, Ghost(Seq::empty()));
        }
        let src2 = copy_rows(idr, &srcv, &va, rows, nin, &mut out, Ghost(shr.n as int), Ghost(*shr), Ghost(g0 as int),
            Ghost(pw as int), Ghost(p as int));
        (out, true, src2)
    }
}

pub open spec fn srow_ok(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, p: int, srcv: Seq<usize>, i: int) -> bool {
    &&& (srcv[i] as int) < n
    &&& in_part(sh, iv, srcv[i] as int, g0, pw, p)
}

/// The source rows of partition `p` (increasing), gathered from the chunks' scatters into `srcv` (`false`: their
/// number is not `rows`).
#[verifier::spinoff_prover]
pub fn gather_src(sh: &Shape, ids: &Vec<Vec<u32>>, scat: &Vec<ScatOut>, bs: &Vec<usize>, g0: usize, pw: usize, np: usize, p: usize,
    rows: usize, srcv: &mut Vec<usize>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        bounds_ok(bs@, sh.n as int),
        scats_ok(*sh, idv(ids@), bs@, g0 as int, pw as int, np as int, scat@),
        p < np,
        old(srcv)@.len() >= rows,
    ensures
        final(srcv)@.len() == old(srcv)@.len(),
        ok ==> forall|i: int| 0 <= i < rows ==> #[trigger] srow_ok(*sh, idv(ids@), sh.n as int, g0 as int, pw as int, p as int,
            final(srcv)@, i),
        ok ==> forall|i: int, j: int| 0 <= i < rows && 0 <= j < rows && i != j ==> #[trigger] final(srcv)@[i] != #[trigger] final(srcv)@[j],
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost n = sh.n as int;
    let ghost sl = srcv@.len();
    let ghost mut bound: int = 0;
    let nc = scat.len();
    let mut j: usize = 0;
    let mut t: usize = 0;
    while t < nc
        invariant
            nc == scat@.len(),
            nc == bs@.len() - 1,
            bounds_ok(bs@, n),
            scats_ok(*sh, iv, bs@, g0 as int, pw as int, np as int, scat@),
            iv == idv(ids@),
            n == sh.n,
            p < np,
            srcv@.len() == sl,
            sl == old(srcv)@.len(),
            rows <= sl,
            t <= nc,
            j <= rows,
            bound <= bs@[t as int],
            forall|i: int| 0 <= i < j ==> #[trigger] srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i)
                && (srcv@[i] as int) < bound,
            forall|i: int, i2: int| 0 <= i < i2 < j ==> #[trigger] srcv@[i] < #[trigger] srcv@[i2],
        decreases nc - t,
    {
        let so = &scat[t];
        let lo = bs[t];
        proof {
            assert(scat_ok(*sh, iv, bs@[t as int] as int, bs@[t + 1] as int, g0 as int, pw as int, np as int,
                scat@[t as int].0@, scat@[t as int].1@, scat@[t as int].2@));
            assert(bs@[t as int] <= bs@[t + 1]);
            lemma_bounds_le(bs@, n, t + 1);
        }
        let a = so.1[p];
        let e = so.2[p];
        proof {
            assert(a <= e && e <= so.0@.len());
        }
        let mut x: usize = a;
        while x < e
            invariant
                iv == idv(ids@),
                n == sh.n,
                p < np,
                nc == scat@.len(),
                nc == bs@.len() - 1,
                t < nc,
                bounds_ok(bs@, n),
                scats_ok(*sh, iv, bs@, g0 as int, pw as int, np as int, scat@),
                *so == scat@[t as int],
                scat_ok(*sh, iv, lo as int, bs@[t + 1] as int, g0 as int, pw as int, np as int, so.0@, so.1@, so.2@),
                a == so.1@[p as int],
                e == so.2@[p as int],
                e <= so.0@.len(),
                lo as int == bs@[t as int],
                bs@[t + 1] <= n,
                a <= x <= e,
                srcv@.len() == sl,
            sl == old(srcv)@.len(),
            rows <= sl,
                j <= rows,
                bound <= lo + (if x == a { 0 } else { so.0@[x - 1] + 1 }),
                x > a ==> bound == lo + so.0@[x - 1] + 1,
                bound <= bs@[t + 1],
                forall|i: int| 0 <= i < j ==> #[trigger] srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i)
                    && (srcv@[i] as int) < bound,
                forall|i: int, i2: int| 0 <= i < i2 < j ==> #[trigger] srcv@[i] < #[trigger] srcv@[i2],
            decreases e - x,
        {
            if j >= rows {
                return false;
            }
            let off = so.0[x];
            proof {
                assert(so.1@[p as int] <= x < so.2@[p as int]);
                assert(lo + so.0@[x as int] < bs@[t + 1] && in_part(*sh, iv, lo + so.0@[x as int], g0 as int, pw as int, p as int));
                if x > a {
                    assert(so.1@[p as int] <= x - 1 < x < so.2@[p as int]);
                    assert(so.0@[x - 1] < so.0@[x as int]);
                }
            }
            let r = lo + off as usize;
            let ghost s0 = srcv@;
            srcv[j] = r;
            proof {
                let ji = j as int;
                assert(srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, ji));
                assert forall|i: int| 0 <= i < ji + 1 implies #[trigger] srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i)
                    && (srcv@[i] as int) < r + 1 by {
                    if i < ji {
                        assert(srcv@[i] == s0[i]);
                        assert(srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, s0, i));
                    }
                }
                assert forall|i: int, i2: int| 0 <= i < i2 < ji + 1 implies #[trigger] srcv@[i] < #[trigger] srcv@[i2] by {
                    if i2 < ji {
                        assert(srcv@[i] == s0[i] && srcv@[i2] == s0[i2]);
                    } else {
                        assert(srcv@[i] == s0[i]);
                        assert(srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, s0, i));
                    }
                }
                bound = r as int + 1;
            }
            j = j + 1;
            x = x + 1;
            proof {
                assert forall|i: int| 0 <= i < j implies #[trigger] srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i)
                    && (srcv@[i] as int) < bound by {
                    assert(srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i));
                }
            }
        }
        proof {
            assert(bound <= bs@[t + 1]);
            assert forall|i: int| 0 <= i < j implies #[trigger] srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i)
                && (srcv@[i] as int) < bound by {
                assert(srow_ok(*sh, iv, n, g0 as int, pw as int, p as int, srcv@, i));
            }
        }
        t = t + 1;
    }
    if j != rows {
        return false;
    }
    proof {
        assert forall|i: int, i2: int| 0 <= i < rows && 0 <= i2 < rows && i != i2 implies #[trigger] srcv@[i] != #[trigger] srcv@[i2] by {
            if i < i2 {
                assert(srcv@[i] < srcv@[i2]);
            } else {
                assert(srcv@[i2] < srcv@[i]);
            }
        }
    }
    true
}

/// The rows' offsets from the partition base `gb` as keys, their positions as values, ordered by key (`false`: a row
/// without group index below the base, or a key over `u32`).
pub fn sort_rows(sh: &Shape, ids: &Vec<Vec<u32>>, srcv: &Vec<usize>, rows: usize, gb: usize, nbits: u32, ka: &mut Vec<u32>,
    va: &mut Vec<u32>, kb: &mut Vec<u32>, vb: &mut Vec<u32>, cnt: &mut Vec<usize>, cur: &mut Vec<usize>) -> (ok: bool)
    requires
        shape_wf(*sh),
        ids_ok(idv(ids@), sh.n as int),
        rows <= srcv@.len(),
        forall|i: int| 0 <= i < rows ==> #[trigger] srcv@[i] < sh.n,
        rows < u32::MAX,
        nbits <= 32,
        old(ka)@.len() >= rows,
        old(va)@.len() == old(ka)@.len(),
        old(kb)@.len() == old(ka)@.len(),
        old(vb)@.len() == old(ka)@.len(),
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
    ensures
        ok ==> inj_below(final(va)@, rows as int),
        final(ka)@.len() == old(ka)@.len(),
        final(va)@.len() == old(ka)@.len(),
        final(kb)@.len() == old(ka)@.len(),
        final(vb)@.len() == old(ka)@.len(),
        final(cnt)@.len() == RADIX + 1,
        final(cur)@.len() == RADIX,
    no_unwind
{
    let ghost bl = ka@.len();
    let mut i: usize = 0;
    while i < rows
        invariant
            shape_wf(*sh),
            ids_ok(idv(ids@), sh.n as int),
            rows <= srcv@.len(),
            forall|i2: int| 0 <= i2 < rows ==> #[trigger] srcv@[i2] < sh.n,
            rows < u32::MAX,
            i <= rows,
            rows <= bl,
            bl == old(ka)@.len(),
            ka@.len() == bl,
            va@.len() == bl,
            kb@.len() == bl,
            vb@.len() == bl,
            cnt@.len() == RADIX + 1,
            cur@.len() == RADIX,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] va@[i2] as int == i2,
        decreases rows - i,
    {
        let g = match row_gidx(sh, ids, srcv[i], Ghost(sh.n as int)) {
            Some(g) => g,
            None => {
                return false;
            },
        };
        if g < gb || g - gb > u32::MAX as usize {
            return false;
        }
        ka[i] = (g - gb) as u32;
        va[i] = i as u32;
        i = i + 1;
    }
    proof {
        assert forall|a: int, b: int| 0 <= a < rows && 0 <= b < rows && a != b implies #[trigger] va@[a] != #[trigger] va@[b] by {
            assert(va@[a] as int == a && va@[b] as int == b);
        }
        assert forall|a: int| 0 <= a < rows implies (#[trigger] va@[a] as int) < rows by {
            assert(va@[a] as int == a);
        }
    }
    order_by_key(ka, va, kb, vb, cnt, cur, rows, nbits)
}

/// The id lists of the rows `srcv[va[i]]`, in that order, into `out` (column `k` at `k * rows`).
fn copy_rows(ids: &Vec<Vec<u32>>, srcv: &Vec<usize>, va: &Vec<u32>, rows: usize, nin: usize, out: &mut Vec<u32>,
    Ghost(n): Ghost<int>, Ghost(sh): Ghost<Shape>, Ghost(g0): Ghost<int>, Ghost(pw): Ghost<int>, Ghost(p): Ghost<int>)
    -> (r: Ghost<Seq<int>>)
    requires
        ids_ok(idv(ids@), n),
        nin == ids@.len(),
        old(out)@.len() == nin * rows,
        srcv@.len() == rows,
        forall|i: int| 0 <= i < rows ==> #[trigger] srow_ok(sh, idv(ids@), n, g0, pw, p, srcv@, i),
        forall|i: int, j: int| 0 <= i < rows && 0 <= j < rows && i != j ==> #[trigger] srcv@[i] != #[trigger] srcv@[j],
        inj_below(va@, rows as int),
    ensures
        gath_ok(sh, idv(ids@), n, nin as int, g0, pw, p, rows as int, final(out)@, r@),
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost src2 = Seq::new(rows as nat, |i: int| srcv@[va@[i] as int] as int);
    let mut i: usize = 0;
    while i < rows
        invariant
            iv == idv(ids@),
            ids_ok(iv, n),
            nin == ids@.len(),
            out@.len() == nin * rows,
            srcv@.len() == rows,
            forall|i2: int| 0 <= i2 < rows ==> #[trigger] srow_ok(sh, iv, n, g0, pw, p, srcv@, i2),
            inj_below(va@, rows as int),
            src2 == Seq::new(rows as nat, |i2: int| srcv@[va@[i2] as int] as int),
            i <= rows,
            forall|i2: int, k: int| 0 <= i2 < i && 0 <= k < nin ==> #[trigger] out@[k * rows + i2] == iv[k][src2[i2]],
        decreases rows - i,
    {
        let x = va[i] as usize;
        let r = srcv[x];
        proof {
            assert(srow_ok(sh, iv, n, g0, pw, p, srcv@, x as int));
        }
        let ghost o0 = out@;
        copy_row(ids, r, i, rows, nin, out, Ghost(n));
        proof {
            assert forall|i2: int, k: int| 0 <= i2 < i + 1 && 0 <= k < nin implies #[trigger] out@[k * rows + i2] == iv[k][src2[i2]] by {
                if i2 < i {
                    assert(out@[k * rows + i2] == o0[k * rows + i2]);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|i2: int| 0 <= i2 < rows implies 0 <= #[trigger] src2[i2] < n && in_part(sh, iv, src2[i2], g0, pw, p) by {
            assert(srow_ok(sh, iv, n, g0, pw, p, srcv@, va@[i2] as int));
        }
        assert forall|a: int, b: int| 0 <= a < rows && 0 <= b < rows && a != b implies #[trigger] src2[a] != #[trigger] src2[b] by {
            assert(va@[a] != va@[b]);
            assert(srcv@[va@[a] as int] != srcv@[va@[b] as int]);
        }
    }
    Ghost(src2)
}

proof fn lemma_slot(k: int, i: int, rows: int, nin: int)
    requires 0 <= k < nin, 0 <= i < rows,
    ensures 0 <= k * rows + i < nin * rows,
        forall|k2: int, i2: int| 0 <= k2 < nin && 0 <= i2 < rows && (k2 != k || i2 != i) ==> #[trigger] (k2 * rows + i2) != k * rows + i,
{
    assert(0 <= k * rows + i < nin * rows) by (nonlinear_arith) requires 0 <= k < nin, 0 <= i < rows;
    assert forall|k2: int, i2: int| 0 <= k2 < nin && 0 <= i2 < rows && (k2 != k || i2 != i) implies #[trigger] (k2 * rows + i2) != k * rows + i by {
        if k2 * rows + i2 == k * rows + i {
            crate::agent::aggregation::general_group_by::lemma_grid_inj(k2, i2, k, i, rows);
        }
    }
}

fn copy_row(ids: &Vec<Vec<u32>>, r: usize, j: usize, rows: usize, nin: usize, out: &mut Vec<u32>, Ghost(n): Ghost<int>)
    requires
        ids_ok(idv(ids@), n),
        r < n,
        j < rows,
        nin == ids@.len(),
        old(out)@.len() == nin * rows,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|k: int| 0 <= k < nin ==> #[trigger] final(out)@[k * rows + j] == idv(ids@)[k][r as int],
        forall|i: int, k: int| 0 <= i < rows && i != j && 0 <= k < nin ==> #[trigger] final(out)@[k * rows + i] == old(out)@[k * rows + i],
    no_unwind
{
    let ghost iv = idv(ids@);
    let ghost o0 = out@;
    let mut k: usize = 0;
    while k < nin
        invariant
            iv == idv(ids@),
            ids_ok(iv, n),
            nin == ids@.len(),
            out@.len() == nin * rows,
            o0.len() == nin * rows,
            j < rows,
            r < n,
            k <= nin,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] out@[k2 * rows + j] == iv[k2][r as int],
            forall|i: int, k2: int| 0 <= i < rows && i != j && 0 <= k2 < nin ==> #[trigger] out@[k2 * rows + i] == o0[k2 * rows + i],
        decreases nin - k,
    {
        let col = &ids[k];
        proof {
            assert(iv[k as int] == ids@[k as int]@);
            lemma_slot(k as int, j as int, rows as int, nin as int);
        }
        let v = col[r];
        let ghost o1 = out@;
        let _ol = out.len();
        out[k * rows + j] = v;
        proof {
            assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] out@[k2 * rows + j] == iv[k2][r as int] by {
                if k2 < k {
                    assert(out@[k2 * rows + j] == o1[k2 * rows + j]);
                }
            }
            assert forall|i: int, k2: int| 0 <= i < rows && i != j && 0 <= k2 < nin implies #[trigger] out@[k2 * rows + i] == o0[k2 * rows + i] by {
                lemma_slot(k2, i, rows as int, nin as int);
                assert(out@[k2 * rows + i] == o1[k2 * rows + i]);
            }
        }
        k = k + 1;
    }
}

// =========================================================================================== the permuted lists

/// Row `i` of the id lists `iv2` is row `pi[i]` of `iv`, `pi` injective over `0 .. n`.
pub open spec fn perm_ids(iv: Seq<Seq<u32>>, iv2: Seq<Seq<u32>>, n: int, pi: Seq<int>) -> bool {
    &&& iv2.len() == iv.len()
    &&& forall|k: int| 0 <= k < iv2.len() ==> (#[trigger] iv2[k]).len() == n
    &&& pi.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] pi[i] < n
    &&& forall|i: int, j: int| 0 <= i < n && 0 <= j < n && i != j ==> #[trigger] pi[i] != #[trigger] pi[j]
    &&& forall|i: int, k: int| 0 <= i < n && 0 <= k < iv.len() ==> #[trigger] iv2[k][i] == iv[k][pi[i]]
}

/// The source rows of partitions `0 .. p`, in partition order.
pub open spec fn cat_src(srcs: Seq<Seq<int>>, p: int) -> Seq<int>
    decreases p,
{
    if p <= 0 { Seq::empty() } else { cat_src(srcs, p - 1) + srcs[p - 1] }
}

pub open spec fn psum(rws: Seq<usize>, p: int) -> int
    decreases p,
{
    if p <= 0 { 0 } else { psum(rws, p - 1) + rws[p - 1] }
}

pub open spec fn srcs_ok(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, np: int, rws: Seq<usize>, srcs: Seq<Seq<int>>) -> bool {
    &&& srcs.len() == np
    &&& rws.len() == np
    &&& forall|q: int| 0 <= q < np ==> (#[trigger] srcs[q]).len() == rws[q]
    &&& forall|q: int, i: int| 0 <= q < np && 0 <= i < srcs[q].len() ==> 0 <= #[trigger] srcs[q][i] < n
        && in_part(sh, iv, srcs[q][i], g0, pw, q)
    &&& forall|q: int, i: int, j: int| 0 <= q < np && 0 <= i < srcs[q].len() && 0 <= j < srcs[q].len() && i != j ==>
            #[trigger] srcs[q][i] != #[trigger] srcs[q][j]
}

pub proof fn lemma_cat_src(sh: Shape, iv: Seq<Seq<u32>>, n: int, g0: int, pw: int, np: int, rws: Seq<usize>,
    srcs: Seq<Seq<int>>, p: int)
    requires srcs_ok(sh, iv, n, g0, pw, np, rws, srcs), 0 <= p <= np, 1 <= pw,
    ensures
        cat_src(srcs, p).len() == psum(rws, p),
        forall|i: int| 0 <= i < cat_src(srcs, p).len() ==> 0 <= #[trigger] cat_src(srcs, p)[i] < n
            && gidx(sh, rtup(iv, cat_src(srcs, p)[i])) is Some && g0 <= gidx(sh, rtup(iv, cat_src(srcs, p)[i]))->Some_0
            && (gidx(sh, rtup(iv, cat_src(srcs, p)[i]))->Some_0 - g0) / pw < p,
        forall|i: int, j: int| 0 <= i < cat_src(srcs, p).len() && 0 <= j < cat_src(srcs, p).len() && i != j
            ==> #[trigger] cat_src(srcs, p)[i] != #[trigger] cat_src(srcs, p)[j],
    decreases p,
{
    if p > 0 {
        lemma_cat_src(sh, iv, n, g0, pw, np, rws, srcs, p - 1);
        let a = cat_src(srcs, p - 1);
        let b = srcs[p - 1];
        let c = cat_src(srcs, p);
        assert(c == a + b);
        assert forall|i: int| 0 <= i < c.len() implies 0 <= #[trigger] c[i] < n
            && gidx(sh, rtup(iv, c[i])) is Some && g0 <= gidx(sh, rtup(iv, c[i]))->Some_0
            && (gidx(sh, rtup(iv, c[i]))->Some_0 - g0) / pw < p by {
            if i < a.len() {
                assert(c[i] == a[i]);
            } else {
                assert(c[i] == b[i - a.len()]);
                assert(in_part(sh, iv, srcs[p - 1][i - a.len()], g0, pw, p - 1));
            }
        }
        assert forall|i: int, j: int| 0 <= i < c.len() && 0 <= j < c.len() && i != j implies #[trigger] c[i] != #[trigger] c[j] by {
            if i < a.len() && j < a.len() {
                assert(c[i] == a[i] && c[j] == a[j]);
            } else if i >= a.len() && j >= a.len() {
                assert(c[i] == b[i - a.len()] && c[j] == b[j - a.len()]);
                assert(srcs[p - 1][i - a.len()] != srcs[p - 1][j - a.len()]);
            } else {
                // one of each: their partitions differ
                let (x, y) = if i < a.len() { (i, j) } else { (j, i) };
                assert(c[x] == a[x]);
                assert(c[y] == b[y - a.len()]);
                assert(in_part(sh, iv, srcs[p - 1][y - a.len()], g0, pw, p - 1));
            }
        }
    }
}

pub open spec fn plen_ok(parts: Seq<Vec<u32>>, rws: Seq<usize>, srcs: Seq<Seq<int>>, nin: int, q: int) -> bool {
    parts[q]@.len() == nin * rws[q] && srcs[q].len() == rws[q]
}

/// The partitions' gathered lists concatenated, column by column: column `k`, row `i` is row `cat_src(srcs, np)[i]`.
fn assemble(parts: &Vec<Vec<u32>>, rws: &Vec<usize>, nin: usize, cap: usize, Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(srcs): Ghost<Seq<Seq<int>>>)
    -> (cols: Vec<Vec<u32>>)
    requires
        parts@.len() == rws@.len(),
        srcs.len() == rws@.len(),
        nin == iv.len(),
        forall|q: int| 0 <= q < rws@.len() ==> #[trigger] plen_ok(parts@, rws@, srcs, nin as int, q),
        forall|q: int, i: int, k: int| 0 <= q < rws@.len() && 0 <= i < rws@[q] && 0 <= k < nin ==>
            #[trigger] parts@[q]@[k * rws@[q] + i] == iv[k][srcs[q][i]],
    ensures
        cols@.len() == nin,
        forall|k: int| 0 <= k < nin ==> (#[trigger] cols@[k])@.len() == psum(rws@, rws@.len() as int),
        forall|k: int, i: int| 0 <= k < nin && 0 <= i < psum(rws@, rws@.len() as int) ==>
            #[trigger] cols@[k]@[i] == iv[k][cat_src(srcs, rws@.len() as int)[i]],
{
    let np = rws.len();
    let mut cols: Vec<Vec<u32>> = Vec::with_capacity(nin);
    let mut k: usize = 0;
    while k < nin
        invariant
            np == rws@.len(),
            parts@.len() == np,
            srcs.len() == np,
            nin == iv.len(),
            forall|q: int| 0 <= q < rws@.len() ==> #[trigger] plen_ok(parts@, rws@, srcs, nin as int, q),
            forall|q: int, i: int, k2: int| 0 <= q < rws@.len() && 0 <= i < rws@[q] && 0 <= k2 < nin ==>
                #[trigger] parts@[q]@[k2 * rws@[q] + i] == iv[k2][srcs[q][i]],
            k <= nin,
            cols@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] cols@[k2])@.len() == psum(rws@, np as int),
            forall|k2: int, i: int| 0 <= k2 < k && 0 <= i < psum(rws@, np as int) ==>
                #[trigger] cols@[k2]@[i] == iv[k2][cat_src(srcs, np as int)[i]],
        decreases nin - k,
    {
        let mut col: Vec<u32> = Vec::with_capacity(cap);
        let mut q: usize = 0;
        while q < np
            invariant
                np == rws@.len(),
                parts@.len() == np,
                srcs.len() == np,
                nin == iv.len(),
                k < nin,
                forall|q2: int| 0 <= q2 < rws@.len() ==> #[trigger] plen_ok(parts@, rws@, srcs, nin as int, q2),
                forall|q2: int, i: int, k2: int| 0 <= q2 < rws@.len() && 0 <= i < rws@[q2] && 0 <= k2 < nin ==>
                    #[trigger] parts@[q2]@[k2 * rws@[q2] + i] == iv[k2][srcs[q2][i]],
                q <= np,
                col@.len() == psum(rws@, q as int),
                cat_src(srcs, q as int).len() == psum(rws@, q as int),
                forall|i: int| 0 <= i < col@.len() ==> #[trigger] col@[i] == iv[k as int][cat_src(srcs, q as int)[i]],
            decreases np - q,
        {
            let rq = rws[q];
            let pr = &parts[q];
            let _pl = pr.len();
            proof {
                assert(plen_ok(parts@, rws@, srcs, nin as int, q as int));
                assert(pr@.len() == nin * rq);
                assert(0 <= k * rq && (k + 1) * rq <= nin * rq) by (nonlinear_arith) requires k < nin, rq >= 0;
                assert((k + 1) * rq == k * rq + rq) by (nonlinear_arith);
            }
            let sl = slice_subrange(pr.as_slice(), k * rq, (k + 1) * rq);
            let ghost c0 = col@;
            col.extend_from_slice(sl);
            proof {
                let a = cat_src(srcs, q as int);
                let c = cat_src(srcs, q + 1);
                assert(c == a + srcs[q as int]);
                assert forall|i: int| 0 <= i < col@.len() implies #[trigger] col@[i] == iv[k as int][c[i]] by {
                    if i < c0.len() {
                        assert(col@[i] == c0[i]);
                        assert(c[i] == a[i]);
                    } else {
                        let i2 = i - c0.len();
                        assert(vstd::pervasive::cloned::<u32>(sl@[i2], col@[i]));
                        assert(sl@[i2] == pr@[k * rq + i2]);
                        assert(c[i] == srcs[q as int][i2]);
                        assert(parts@[q as int]@[k * rws@[q as int] + i2] == iv[k as int][srcs[q as int][i2]]);
                    }
                }
            }
            q = q + 1;
        }
        let ghost cols0 = cols@;
        cols.push(col);
        proof {
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] cols@[k2])@.len() == psum(rws@, np as int) by {
                if k2 < k {
                    assert(cols@[k2] == cols0[k2]);
                }
            }
            assert forall|k2: int, i: int| 0 <= k2 < k + 1 && 0 <= i < psum(rws@, np as int) implies
                #[trigger] cols@[k2]@[i] == iv[k2][cat_src(srcs, np as int)[i]] by {
                if k2 < k {
                    assert(cols@[k2] == cols0[k2]);
                }
            }
        }
        k = k + 1;
    }
    cols
}

/// Chunk boundaries along the partitions (`rws[q]` rows each), every partition cut into pieces of at most `rr` rows.
fn part_bounds(rws: &Vec<usize>, n: usize, rr: usize) -> (r: Option<Vec<usize>>)
    requires 1 <= rr,
    ensures r matches Some(bs) ==> bounds_ok(bs@, n as int),
{
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut b: usize = 0;
    let mut q: usize = 0;
    while q < rws.len()
        invariant
            1 <= rr,
            bs@.len() >= 1,
            bs@[0] == 0,
            bs@[bs@.len() - 1] == b,
            forall|x: int| 0 <= x < bs@.len() - 1 ==> #[trigger] bs@[x] <= bs@[x + 1],
        decreases rws.len() - q,
    {
        let e = match b.checked_add(rws[q]) {
            Some(e) => e,
            None => {
                return None;
            },
        };
        while b < e
            invariant
                1 <= rr,
                b <= e,
                bs@.len() >= 1,
                bs@[0] == 0,
                bs@[bs@.len() - 1] == b,
                forall|x: int| 0 <= x < bs@.len() - 1 ==> #[trigger] bs@[x] <= bs@[x + 1],
            decreases e - b,
        {
            let b2 = if e - b > rr { b + rr } else { e };
            let ghost bs0 = bs@;
            bs.push(b2);
            proof {
                assert forall|x: int| 0 <= x < bs@.len() - 1 implies #[trigger] bs@[x] <= bs@[x + 1] by {
                    if x < bs0.len() - 1 {
                        assert(bs@[x] == bs0[x] && bs@[x + 1] == bs0[x + 1]);
                    }
                }
            }
            b = b2;
        }
        q = q + 1;
    }
    if b != n {
        return None;
    }
    if bs.len() < 2 {
        bs.push(n);
    }
    Some(bs)
}

/// The scatter of every chunk of `bs`, in rounds of up to `workers` tasks (`None`: a row without group index or
/// outside the partitions, a chunk of `u32::MAX` rows, or a failed join).
pub fn scatter_all(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, bs: &Vec<usize>, g0: usize, pw: usize, np: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<ScatOut>>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok(bs@, sha.n as int),
        1 <= pw,
        1 <= np <= MAX_PARTS,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(sc) ==> scats_ok(**sha, idv((**shared)@), bs@, g0 as int, pw as int, np as int, sc@),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let ghost ni = sh.n as int;
    let nc = bs.len() - 1;
    let mut res: Vec<ScatOut> = Vec::new();
    let mut q: usize = 0;
    while q < nc
        invariant
            q <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            ni == s.n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            1 <= pw,
            1 <= np <= MAX_PARTS,
            1 <= workers <= MAX_WORKERS,
            res@.len() == q,
            forall|t: int| 0 <= t < q ==> #[trigger] scat_ok(s, iv, bs@[t] as int, bs@[t + 1] as int, g0 as int, pw as int,
                np as int, res@[t].0@, res@[t].1@, res@[t].2@),
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let k = q1 - q;
        let mut tasks: Vec<ScatTask> = Vec::new();
        let mut x: usize = 0;
        while x < k
            invariant
                x <= k,
                k == q1 - q,
                q1 <= nc,
                k <= MAX_WORKERS,
                nc == bs@.len() - 1,
                bounds_ok(bs@, ni),
                ni == s.n as int,
                **sha == s,
                shape_wf(s),
                iv == idv((**shared)@),
                ids_ok(iv, ni),
                1 <= pw,
                1 <= np <= MAX_PARTS,
                tasks@.len() == x,
                forall|y: int| 0 <= y < x ==> {
                    &&& (#[trigger] tasks@[y]).pre()
                    &&& *tasks@[y].sh == s
                    &&& idv((*tasks@[y].ids)@) == iv
                    &&& tasks@[y].lo == bs@[q + y]
                    &&& tasks@[y].hi == bs@[q + y + 1]
                    &&& tasks@[y].g0 == g0
                    &&& tasks@[y].pw == pw
                    &&& tasks@[y].np == np
                },
            decreases k - x,
        {
            let lo = bs[q + x];
            let hi = bs[q + x + 1];
            proof {
                assert(bs@[q + x] <= bs@[q + x + 1]);
                lemma_bounds_le(bs@, ni, q + x + 1);
            }
            if hi - lo >= u32::MAX as usize {
                return None;
            }
            let task = ScatTask { sh: sha.clone(), ids: shared.clone(), lo, hi, g0, pw, np, gix: zero_usize(BLK),
                pt: zero_u32(hi - lo), st: zero_usize(np + 1), cur: zero_usize(np), perm: zero_u32(hi - lo) };
            proof {
                assert(task.pre());
            }
            let ghost t0 = tasks@;
            tasks.push(task);
            proof {
                assert forall|y: int| 0 <= y < x + 1 implies {
                    &&& (#[trigger] tasks@[y]).pre()
                    &&& *tasks@[y].sh == s
                    &&& idv((*tasks@[y].ids)@) == iv
                    &&& tasks@[y].lo == bs@[q + y]
                    &&& tasks@[y].hi == bs@[q + y + 1]
                    &&& tasks@[y].g0 == g0
                    &&& tasks@[y].pw == pw
                    &&& tasks@[y].np == np
                } by {
                    if y < x {
                        assert(tasks@[y] == t0[y]);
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
        let ghost o0 = outs@;
        let mut outs = outs;
        let mut x: usize = 0;
        while x < k
            invariant
                x <= k,
                k == q1 - q,
                q1 <= nc,
                o0.len() == k,
                ts.len() == k,
                forall|y: int| 0 <= y < k ==> (#[trigger] ts[y]).post(o0[y]) && *ts[y].sh == s && idv((*ts[y].ids)@) == iv
                    && ts[y].lo == bs@[q + y] && ts[y].hi == bs@[q + y + 1] && ts[y].g0 == g0 && ts[y].pw == pw && ts[y].np == np,
                outs@ == o0.subrange(x as int, k as int),
                res@.len() == q + x,
                forall|t: int| 0 <= t < q + x ==> #[trigger] scat_ok(s, iv, bs@[t] as int, bs@[t + 1] as int, g0 as int, pw as int,
                    np as int, res@[t].0@, res@[t].1@, res@[t].2@),
            decreases k - x,
        {
            let o = outs.remove(0);
            proof {
                assert(o == o0[x as int]);
                assert(ts[x as int].post(o0[x as int]));
            }
            if !o.3 {
                return None;
            }
            let ghost r0 = res@;
            res.push(o);
            proof {
                assert forall|t: int| 0 <= t < q + x + 1 implies #[trigger] scat_ok(s, iv, bs@[t] as int, bs@[t + 1] as int, g0 as int,
                    pw as int, np as int, res@[t].0@, res@[t].1@, res@[t].2@) by {
                    if t < q + x {
                        assert(res@[t] == r0[t]);
                    }
                }
            }
            x = x + 1;
        }
        q = q1;
    }
    Some(res)
}

pub fn part_sizes(scat: &Vec<ScatOut>, np: usize, Ghost(sh): Ghost<Shape>, Ghost(iv): Ghost<Seq<Seq<u32>>>, Ghost(bs): Ghost<Seq<usize>>,
    Ghost(g0): Ghost<int>, Ghost(pw): Ghost<int>) -> (r: Option<Vec<usize>>)
    requires scats_ok(sh, iv, bs, g0, pw, np as int, scat@),
    ensures r matches Some(rws) ==> rws@.len() == np,
{
    let nc = scat.len();
    let mut rws: Vec<usize> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np,
            rws@.len() == p,
            nc == scat@.len(),
            scats_ok(sh, iv, bs, g0, pw, np as int, scat@),
        decreases np - p,
    {
        let mut c: usize = 0;
        let mut t: usize = 0;
        while t < nc
            invariant
                p < np,
                t <= nc,
                nc == scat@.len(),
                scats_ok(sh, iv, bs, g0, pw, np as int, scat@),
            decreases nc - t,
        {
            let so = &scat[t];
            proof {
                assert(scat_ok(sh, iv, bs[t as int] as int, bs[t + 1] as int, g0, pw, np as int, scat@[t as int].0@,
                    scat@[t as int].1@, scat@[t as int].2@));
            }
            let a = so.1[p];
            let e = so.2[p];
            c = match c.checked_add(e - a) {
                Some(x) => x,
                None => {
                    return None;
                },
            };
            t = t + 1;
        }
        rws.push(c);
        p = p + 1;
    }
    Some(rws)
}

/// The gather task of partition `p` (`rq` rows) with its buffers (`None`: too many rows, or an overflow).
fn make_gath(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, scat: &Arc<Vec<ScatOut>>, bs: &Arc<Vec<usize>>, g0: usize, pw: usize,
    np: usize, p: usize, rq: usize, nin: usize) -> (r: Option<GathTask>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok((**bs)@, sha.n as int),
        scats_ok(**sha, idv((**shared)@), (**bs)@, g0 as int, pw as int, np as int, (**scat)@),
        p < np,
        nin == (**shared)@.len(),
    ensures
        r matches Some(t) ==> {
            &&& t.pre()
            &&& *t.sh == **sha
            &&& idv((*t.ids)@) == idv((**shared)@)
            &&& t.nin == nin
            &&& t.g0 == g0
            &&& t.pw == pw
            &&& t.p == p
            &&& t.rows == rq
        },
{
    if rq >= u32::MAX as usize {
        return None;
    }
    let sz = match nin.checked_mul(rq) {
        Some(x) => x,
        None => {
            return None;
        },
    };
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
    let task = GathTask { sh: sha.clone(), ids: shared.clone(), scat: scat.clone(), bs: bs.clone(), g0, pw, np, p,
        rows: rq, nin, gb, nbits, srcv: zero_usize(rq), ka: zero_u32(rq), va: zero_u32(rq), kb: zero_u32(rq),
        vb: zero_u32(rq), cnt: zero_usize(RADIX + 1), cur: zero_usize(RADIX), out: zero_u32(sz) };
    Some(task)
}

/// The gathered lists of every partition with rows, in rounds of up to `workers` tasks (empty for the others), and
/// their source rows (`None`: a partition whose rows are not `rws[p]`, or a failed join).
fn gather_all(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, scat: &Arc<Vec<ScatOut>>, bs: &Arc<Vec<usize>>, g0: usize, pw: usize,
    np: usize, rws: &Vec<usize>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<Vec<u32>>, Ghost<Seq<Seq<int>>>)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok((**bs)@, sha.n as int),
        scats_ok(**sha, idv((**shared)@), (**bs)@, g0 as int, pw as int, np as int, (**scat)@),
        rws@.len() == np,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((parts, srcs)) ==> parts@.len() == np && srcs@.len() == np && forall|p: int| 0 <= p < np ==>
            #[trigger] gath_ok(**sha, idv((**shared)@), sha.n as int, (**shared)@.len() as int, g0 as int, pw as int, p,
                rws@[p] as int, parts@[p]@, srcs@[p]),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let ghost ni = sh.n as int;
    let nin = shared.len();
    let ghost nini = nin as int;
    let mut parts: Vec<Vec<u32>> = Vec::new();
    let ghost mut srcs: Seq<Seq<int>> = Seq::empty();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np,
            rws@.len() == np,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            ni == s.n as int,
            nin == (**shared)@.len(),
            nini == nin as int,
            bounds_ok((**bs)@, ni),
            scats_ok(s, iv, (**bs)@, g0 as int, pw as int, np as int, (**scat)@),
            1 <= workers <= MAX_WORKERS,
            parts@.len() == p,
            srcs.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] gath_ok(s, iv, ni, nini, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, srcs[q]),
        decreases np - p,
    {
        // the next partitions with rows, one task each
        let mut tasks: Vec<GathTask> = Vec::new();
        let mut which: Vec<usize> = Vec::new();
        let mut p1 = p;
        while p1 < np && tasks.len() < workers
            invariant
                p <= p1 <= np,
                rws@.len() == np,
                **sha == s,
                shape_wf(s),
                iv == idv((**shared)@),
                ids_ok(iv, ni),
                ni == s.n as int,
                nin == (**shared)@.len(),
                bounds_ok((**bs)@, ni),
                scats_ok(s, iv, (**bs)@, g0 as int, pw as int, np as int, (**scat)@),
                1 <= workers <= MAX_WORKERS,
                tasks@.len() <= workers,
                tasks@.len() == which@.len(),
                forall|y: int| 0 <= y < which@.len() ==> p <= #[trigger] which@[y] < p1 && rws@[which@[y] as int] > 0,
                p1 == p ==> tasks@.len() == 0,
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
                },
            decreases np - p1,
        {
            let rq = rws[p1];
            if rq > 0 {
                let task = match make_gath(sha, shared, scat, bs, g0, pw, np, p1, rq, nin) {
                    Some(t) => t,
                    None => {
                        return None;
                    },
                };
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
        proof {
            assert(p1 > p);
        }
        let nt = tasks.len();
        let ghost ts = tasks@;
        let outs = match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => {
                return None;
            },
        };
        let ghost o0 = outs@;
        let mut outs = outs;
        // the partitions p .. p1 in order: a task's output, or an empty list
        let mut y: usize = 0;
        while p < p1
            invariant
                p <= p1 <= np,
                rws@.len() == np,
                ni == s.n as int,
                nini == nin as int,
                iv == idv((**shared)@),
                y <= nt,
                nt == which@.len(),
                o0.len() == nt,
                ts.len() == nt,
                outs@ == o0.subrange(y as int, nt as int),
                forall|y2: int| 0 <= y2 < nt ==> (#[trigger] ts[y2]).post(o0[y2]) && *ts[y2].sh == s
                    && idv((*ts[y2].ids)@) == iv && ts[y2].nin == nin && ts[y2].g0 == g0 && ts[y2].pw == pw
                    && ts[y2].p == which@[y2] && ts[y2].rows == rws@[which@[y2] as int],
                forall|y2: int| 0 <= y2 < which@.len() ==> #[trigger] which@[y2] < p1 && rws@[which@[y2] as int] > 0,
                forall|y2: int, z: int| 0 <= y2 < z < which@.len() ==> #[trigger] which@[y2] < #[trigger] which@[z],
                forall|y2: int| 0 <= y2 < y ==> #[trigger] which@[y2] < p,
                forall|y2: int| y <= y2 < nt ==> #[trigger] which@[y2] >= p,
                forall|q: int| p <= q < p1 && rws@[q] > 0 ==> exists|y2: int| 0 <= y2 < which@.len() && #[trigger] which@[y2] == q,
                parts@.len() == p,
                srcs.len() == p,
                forall|q: int| 0 <= q < p ==> #[trigger] gath_ok(s, iv, ni, nini, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, srcs[q]),
            decreases p1 - p,
        {
            let ghost (pa0, sr0) = (parts@, srcs);
            if rws[p] > 0 {
                proof {
                    let y2 = choose|y2: int| 0 <= y2 < which@.len() && #[trigger] which@[y2] == p;
                    if y2 > y {
                        assert(which@[y as int] < which@[y2]);
                    }
                    assert(y2 == y);
                }
                let o = outs.remove(0);
                proof {
                    assert(o == o0[y as int]);
                    assert(ts[y as int].post(o0[y as int]));
                }
                let (out, ok, sg) = o;
                if !ok {
                    return None;
                }
                proof {
                    let tk = ts[y as int];
                    assert(tk.p == p && tk.rows == rws@[p as int]);
                    assert(tk.post(o0[y as int]));
                    assert(o0[y as int].1);
                    assert(gath_ok(*tk.sh, idv((*tk.ids)@), tk.sh.n as int, tk.nin as int, tk.g0 as int, tk.pw as int,
                        tk.p as int, tk.rows as int, o0[y as int].0@, o0[y as int].2@));
                    assert(*tk.sh == s);
                    assert(tk.nin == nin);
                    assert(o0[y as int].0 == out);
                    assert(o0[y as int].2@ == sg@);
                    assert(idv((*tk.ids)@) == iv);
                    assert(tk.g0 == g0 && tk.pw == pw);
                    assert(gath_ok(s, iv, ni, nini, g0 as int, pw as int, p as int, rws@[p as int] as int, out@, sg@));
                }
                parts.push(out);
                proof {
                    srcs = srcs.push(sg@);
                }
                y = y + 1;
            } else {
                parts.push(Vec::new());
                proof {
                    srcs = srcs.push(Seq::empty());
                    assert(gath_ok(s, iv, ni, nini, g0 as int, pw as int, p as int, 0, parts@[p as int]@, srcs[p as int]));
                }
            }
            proof {
                assert forall|q: int| 0 <= q < p + 1 implies #[trigger] gath_ok(s, iv, ni, nini, g0 as int, pw as int, q, rws@[q] as int,
                    parts@[q]@, srcs[q]) by {
                    if q < p {
                        assert(parts@[q] == pa0[q] && srcs[q] == sr0[q]);
                    }
                }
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
    }
    Some((parts, Ghost(srcs)))
}

/// The smallest and largest group index of the list's rows, from span tasks over chunks in rounds (`None`: a row
/// without group index, an empty list, or a failed join).
pub fn span_all(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(usize, usize)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some((a, b)) ==> a <= b < sha.ng,
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let n = sh.n;
    let rr = chunk_rows(n, workers);
    let bs = uniform_bounds(n, rr);
    let nc = bs.len() - 1;
    let mut have = false;
    let mut a: usize = 0;
    let mut b: usize = 0;
    let mut q: usize = 0;
    while q < nc
        invariant
            q <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, n as int),
            n == s.n,
            **sha == s,
            *sh == s,
            shape_wf(s),
            ids_ok(idv((**shared)@), n as int),
            1 <= workers <= MAX_WORKERS,
            have ==> a <= b < s.ng,
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let k = q1 - q;
        let mut tasks: Vec<SpanTask> = Vec::new();
        let mut x: usize = 0;
        while x < k
            invariant
                x <= k,
                k == q1 - q,
                q1 <= nc,
                k <= MAX_WORKERS,
                nc == bs@.len() - 1,
                bounds_ok(bs@, n as int),
                n == s.n,
                **sha == s,
                shape_wf(s),
                ids_ok(idv((**shared)@), n as int),
                tasks@.len() == x,
                forall|y: int| 0 <= y < x ==> (#[trigger] tasks@[y]).pre() && *tasks@[y].sh == s,
            decreases k - x,
        {
            let lo = bs[q + x];
            let hi = bs[q + x + 1];
            proof {
                assert(bs@[q + x] <= bs@[q + x + 1]);
                lemma_bounds_le(bs@, n as int, q + x + 1);
            }
            let ghost t0 = tasks@;
            tasks.push(SpanTask { sh: sha.clone(), ids: shared.clone(), lo, hi, gix: zero_usize(BLK) });
            proof {
                assert forall|y: int| 0 <= y < x + 1 implies (#[trigger] tasks@[y]).pre() && *tasks@[y].sh == s by {
                    if y < x {
                        assert(tasks@[y] == t0[y]);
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
        let mut x: usize = 0;
        while x < k
            invariant
                x <= k,
                outs@.len() == k,
                ts.len() == k,
                forall|y: int| 0 <= y < k ==> (#[trigger] ts[y]).post(outs@[y]) && *ts[y].sh == s,
                have ==> a <= b < s.ng,
            decreases k - x,
        {
            let (a2, b2, ok) = outs[x];
            proof {
                assert(ts[x as int].post(outs@[x as int]));
            }
            if !ok {
                return None;
            }
            if !have {
                a = a2;
                b = b2;
                have = true;
            } else {
                if a2 < a {
                    a = a2;
                }
                if b2 > b {
                    b = b2;
                }
            }
            x = x + 1;
        }
        q = q1;
    }
    if !have {
        return None;
    }
    Some((a, b))
}

/// The partition width of `part_rows` over the group range `g0 ..= g1` (`cp` cells per group): at most a window's
/// groups, about `PARTS_PER` partitions per worker (or `PART_WIDE` for a sparse range).
pub fn part_width(cp: usize, g0: usize, g1: usize, workers: usize) -> (pw: usize)
    requires g0 <= g1, 1 <= cp, 1 <= workers <= MAX_WORKERS,
{
    let pw0w = WIN_CELLS / cp;
    let pw0 = if (g1 - g0) / (if pw0w == 0 { 1 } else { pw0w }) < MAX_PARTS { pw0w } else { PART_WIDE };
    let pw1 = (g1 - g0) / (PARTS_PER * workers);
    let pw1 = if pw1 < usize::MAX { pw1 + 1 } else { pw1 };
    if pw1 < pw0 { pw1 } else { pw0 }
}

/// Partitions per worker of `part_rows`.
pub const PARTS_PER: usize = 1;

/// The list's rows permuted into partitions of `pw` groups (`WIN_CELLS` cells) over the group range `g0 ..= g1`:
/// the new id lists, chunk boundaries along the partitions, and the permutation (`None`: too many partitions, a row
/// outside the range, an overflow, or a failed join).
pub fn part_rows(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, g0: usize, g1: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<(Vec<Vec<u32>>, Vec<usize>, Ghost<Seq<int>>)>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        1 <= workers <= MAX_WORKERS,
        g0 <= g1,
    ensures
        r matches Some((ids2, bs, pi)) ==> perm_ids(idv((**shared)@), idv(ids2@), sha.n as int, pi@) && bounds_ok(bs@, sha.n as int),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let nin = shared.len();
    let cp = cells_per(sh);
    // partitions of at most a window's groups, about `PARTS_PER` per worker; a group range too wide for `MAX_PARTS` such
    // partitions (sparse groups) takes partitions of up to 2^32 - 1 groups instead: every partition's rows are sorted by
    // group, so its chunk is a run list, which needs no window
    let pw = part_width(cp, g0, g1, workers);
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
    // every row in exactly one partition
    let mut tot: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant p <= np, rws@.len() == np, tot as int == psum(rws@, p as int),
        decreases np - p,
    {
        tot = match tot.checked_add(rws[p]) {
            Some(x) => x,
            None => {
                return None;
            },
        };
        p = p + 1;
    }
    if tot != n {
        return None;
    }
    let scata = Arc::new(scat);
    let bsa = Arc::new(bs);
    let (parts, srcs) = gather_all(sha, shared, &scata, &bsa, g0, pw, np, &rws, workers, dispatch)?;
    let ghost sv = srcs@;
    proof {
        assert forall|q: int| 0 <= q < np implies #[trigger] plen_ok(parts@, rws@, sv, nin as int, q) by {
            assert(gath_ok(s, iv, n as int, nin as int, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, sv[q]));
        }
        assert forall|q: int, i: int, k: int| 0 <= q < np && 0 <= i < rws@[q] && 0 <= k < nin implies
            #[trigger] parts@[q]@[k * rws@[q] + i] == iv[k][sv[q][i]] by {
            assert(gath_ok(s, iv, n as int, nin as int, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, sv[q]));
        }
        assert(srcs_ok(s, iv, n as int, g0 as int, pw as int, np as int, rws@, sv)) by {
            assert forall|q: int| 0 <= q < np implies (#[trigger] sv[q]).len() == rws@[q] by {
                assert(gath_ok(s, iv, n as int, nin as int, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, sv[q]));
            }
            assert forall|q: int, i: int| 0 <= q < np && 0 <= i < sv[q].len() implies 0 <= #[trigger] sv[q][i] < n
                && in_part(s, iv, sv[q][i], g0 as int, pw as int, q) by {
                assert(gath_ok(s, iv, n as int, nin as int, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, sv[q]));
            }
            assert forall|q: int, i: int, j: int| 0 <= q < np && 0 <= i < sv[q].len() && 0 <= j < sv[q].len() && i != j implies
                #[trigger] sv[q][i] != #[trigger] sv[q][j] by {
                assert(gath_ok(s, iv, n as int, nin as int, g0 as int, pw as int, q, rws@[q] as int, parts@[q]@, sv[q]));
            }
        }
        lemma_cat_src(s, iv, n as int, g0 as int, pw as int, np as int, rws@, sv, np as int);
    }
    let cols = assemble(&parts, &rws, nin, n, Ghost(iv), Ghost(sv));
    // one chunk per partition: the chunks' group ranges follow each other
    let bs2 = part_bounds(&rws, n, usize::MAX)?;
    let ghost pi = cat_src(sv, np as int);
    proof {
        assert forall|k: int| 0 <= k < idv(cols@).len() implies (#[trigger] idv(cols@)[k]).len() == n as int by {
            assert(idv(cols@)[k] == cols@[k]@);
        }
        assert forall|i: int, k: int| 0 <= i < n && 0 <= k < iv.len() implies #[trigger] idv(cols@)[k][i] == iv[k][pi[i]] by {
            assert(idv(cols@)[k] == cols@[k]@);
        }
    }
    Some((cols, bs2, Ghost(pi)))
}

/// A permuted tuple list stands for the same bag of rows.
pub proof fn lemma_perm_rowset<'a>(db: Database, inputs: Seq<Input<'a>>, rs: &RowSet, rs2: &RowSet, pi: Seq<int>, c: Row,
    input: Query)
    requires
        rowset_wf(db, inputs, rs),
        rs2.n == rs.n,
        perm_ids(idv(rs.ids@), idv(rs2.ids@), rs.n as int, pi),
        bag_ok(db, c, input, src_rows(db, inputs, rs)),
    ensures
        rowset_wf(db, inputs, rs2),
        bag_ok(db, c, input, src_rows(db, inputs, rs2)),
{
    let n = rs.n as int;
    let iv = idv(rs.ids@);
    let iv2 = idv(rs2.ids@);
    assert forall|i: int| 0 <= i < n implies #[trigger] src_tuple(rs2, i) == src_tuple(rs, pi[i]) by {
        assert forall|k: int| 0 <= k < rs.ids@.len() implies src_tuple(rs2, i)[k] == src_tuple(rs, pi[i])[k] by {
            assert(iv2[k] == rs2.ids@[k]@);
            assert(iv[k] == rs.ids@[k]@);
            assert(iv2[k][i] == iv[k][pi[i]]);
        }
        assert(src_tuple(rs2, i) =~= src_tuple(rs, pi[i]));
    }
    assert forall|k: int| 0 <= k < inputs.len() implies (#[trigger] rs2.ids@[k])@.len() == rs2.n by {
        assert(iv2[k] == rs2.ids@[k]@);
    }
    assert forall|r: int| 0 <= r < rs2.n implies tuple_ok(db, inputs, #[trigger] src_tuple(rs2, r)) by {
        assert(src_tuple(rs2, r) == src_tuple(rs, pi[r]));
    }
    let a = src_rows(db, inputs, rs);
    let b = src_rows(db, inputs, rs2);
    assert(crate::engine_link::bag::perm_of(pi, a, b)) by {
        assert forall|i: int| 0 <= i < b.len() implies 0 <= #[trigger] pi[i] < a.len() && b[i] == a[pi[i]] by {
            assert(src_tuple(rs2, i) == src_tuple(rs, pi[i]));
        }
    }
    crate::engine_link::bag::lemma_perm_bag(pi, a, b);
}

} // verus!
