//! Parallel merge of `fused_scan_aggregation`'s per-task accumulators: the tasks' dense arrays (counts, representatives, sums,
//! scales, extremes) are merged pairwise on worker tasks, round after round (a tree: `log2(tasks)` rounds of one
//! array merge each instead of one serial merge per task on the calling thread), and each scan task fills its own
//! fresh arrays (zeros and the extremes' sentinels) instead of the calling thread.
//!
//! Meaning: the list of accumulators covers consecutive row ranges `bnd[i] .. bnd[i + 1]` of the table
//! (`acc_of` of the selected rows `block_selection::fsel_rows` of each range); a pair of adjacent ranges merges into the
//! accumulators of their union (`fused_scan_aggregation::merge_h`, `min_max_accumulators::ext_merge`), so the list shrinks to one entry covering
//! `0 .. n`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::filters::scan_kernels::{Kern, rng};
use crate::agent::filters::block_selection::{fsel_rows, lemma_fsel_split, fpass};
use crate::agent::aggregation::dense::computed_key_group_by::{GPlan, plan_wf, good};
use crate::agent::aggregation::scan::fused_scan_aggregation::{hacc_ok, hgood, merge_h};
use crate::agent::aggregation::scan::min_max_accumulators::*;
use crate::agent::aggregation::general_group_by::lemma_grid;
use crate::agent::relations::tuple_lists::rt;

verus! {

/// The accumulators of the rows `s`: dense arrays, every row good, and the extremes.
pub open spec fn acc_of(p: GPlan, xj: Seq<usize>, xm: Seq<bool>, s: Seq<u32>,
    a: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)) -> bool {
    &&& hacc_ok(p, s, a.0@, a.1@, a.2@, a.3@)
    &&& hgood(p, s)
    &&& xok(p, xj, xm, s, a.4@)
}

/// A task's accumulator buffer of `n` entries (contents unspecified): small ones padded (their own cache lines, no
/// false sharing with another task's), large ones freshly mapped (no memset on the calling thread).
pub fn tbuf_i64(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n,
{
    if n < 0x1000 { crate::agent::expressions::block_evaluation::padded(n, 0i64) } else { crate::agent::support::zeroed_buffers::zv_i64(n) }
}

/// `tbuf_i64` of `u32` entries.
pub fn tbuf_u32(n: usize) -> (v: Vec<u32>)
    ensures v@.len() == n,
{
    if n < 0x1000 { crate::agent::expressions::block_evaluation::padded(n, 0u32) } else { crate::agent::support::zeroed_buffers::zv_u32(n) }
}

/// `tbuf_i64` of `i128` entries.
pub fn tbuf_i128(n: usize) -> (v: Vec<i128>)
    ensures v@.len() == n,
{
    if n < 0x1000 { crate::agent::expressions::block_evaluation::padded(n, 0i128) } else { crate::agent::support::zeroed_buffers::zv_i128(n) }
}

/// Fresh accumulator cells of no row, written on the task that owns them (the buffers come with unspecified
/// contents from the calling thread): zero counts, sums and scales, and every extreme's sentinel.
pub fn acc_clear(p: &GPlan, cnt: &mut Vec<i64>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, xm: &Vec<bool>,
    ext: &mut Vec<i128>, Ghost(xj): Ghost<Seq<usize>>)
    requires
        plan_wf(*p),
        old(cnt)@.len() == p.space,
        old(sum)@.len() == p.space * p.na,
        old(msc)@.len() == p.space * p.na,
        xj.len() == xm@.len(),
        p.space * (xj.len() + 1) <= 0x1000_0000,
        old(ext)@.len() == p.space * xj.len(),
    ensures
        final(cnt)@ == Seq::new(p.space as nat, |_i: int| 0i64),
        final(sum)@ == Seq::new((p.space * p.na) as nat, |_i: int| 0i128),
        final(msc)@ == Seq::new((p.space * p.na) as nat, |_i: int| 0u32),
        xok(*p, xj, xm@, Seq::<u32>::empty(), final(ext)@),
    no_unwind
{
    let space = p.space;
    let cl = cnt.len();
    let mut g: usize = 0;
    while g < cl
        invariant
            cl == cnt@.len(),
            g <= cl,
            forall|i: int| 0 <= i < g ==> #[trigger] cnt@[i] == 0i64,
        decreases cl - g,
    {
        cnt[g] = 0;
        g = g + 1;
    }
    proof {
        assert(cnt@ =~= Seq::new(p.space as nat, |_i: int| 0i64));
    }
    let sl = sum.len();
    let mut y: usize = 0;
    while y < sl
        invariant
            sl == sum@.len(),
            y <= sl,
            forall|i: int| 0 <= i < y ==> #[trigger] sum@[i] == 0i128,
        decreases sl - y,
    {
        sum[y] = 0;
        y = y + 1;
    }
    proof {
        assert(sum@ =~= Seq::new((p.space * p.na) as nat, |_i: int| 0i128));
    }
    let ml = msc.len();
    let mut z: usize = 0;
    while z < ml
        invariant
            ml == msc@.len(),
            z <= ml,
            forall|i: int| 0 <= i < z ==> #[trigger] msc@[i] == 0u32,
        decreases ml - z,
    {
        msc[z] = 0;
        z = z + 1;
    }
    proof {
        assert(msc@ =~= Seq::new((p.space * p.na) as nat, |_i: int| 0u32));
    }
    let nx = xm.len();
    proof {
        assert(space * nx <= 0x1000_0000) by (nonlinear_arith) requires space * (nx + 1) <= 0x1000_0000;
    }
    let total = ext.len();
    if nx == 0 {
        proof {
            assert(total == 0) by (nonlinear_arith) requires total == space * nx, nx == 0;
            assert forall|e: int| 0 <= e < xj.len() implies #[trigger] xcol_ok(*p, xj, xm@, e, Seq::<u32>::empty(), ext@) by {
            }
        }
        return;
    }
    let mut i: usize = 0;
    while i < total
        invariant
            total == space * nx,
            total == ext@.len(),
            nx == xm@.len(),
            i <= total,
            nx > 0,
            forall|g2: int, e: int| 0 <= g2 < space && 0 <= e < nx && g2 * nx + e < i ==>
                #[trigger] ext@[g2 * nx + e] as int == xinit(xm@[e]),
        decreases total - i,
    {
        // cell i is (g, e) with e = i % nx
        let e = i % nx;
        let v: i128 = if xm[e] { i128::MIN } else { i128::MAX };
        ext[i] = v;
        proof {
            assert forall|g2: int, e2: int| 0 <= g2 < space && 0 <= e2 < nx && g2 * nx + e2 < i + 1 implies
                #[trigger] ext@[g2 * nx + e2] as int == xinit(xm@[e2]) by {
                if g2 * nx + e2 == i {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(i as int, nx as int, g2, e2);
                }
            }
        }
        i = i + 1;
    }
    proof {
        assert forall|e: int| 0 <= e < xj.len() implies #[trigger] xcol_ok(*p, xj, xm@, e, Seq::<u32>::empty(), ext@) by {
            assert forall|g2: int| 0 <= g2 < p.space implies #[trigger] ext@[g2 * xj.len() + e] as int
                == ecell(xm@[e], hext(*p, xj[e] as int, xm@[e], Seq::<u32>::empty(), g2)) by {
                lemma_grid(g2, e, nx as int, space as int);
            }
        }
    }
}

/// One merge task: the accumulators `b` of the rows `sb` merged into those `a` of the rows `sa` just before them.
pub struct MTask {
    pub plan: Arc<GPlan>,
    pub xm: Arc<Vec<bool>>,
    pub xj: Ghost<Seq<usize>>,
    pub a: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>),
    pub b: (Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>),
    pub sa: Ghost<Seq<u32>>,
    pub sb: Ghost<Seq<u32>>,
}

impl WorkerTask for MTask {
    type Output = ((Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>), bool);

    open spec fn pre(&self) -> bool {
        &&& plan_wf(*self.plan)
        &&& xplan_ok(*self.plan, self.xj@, (*self.xm)@)
        &&& self.sa@.len() + self.sb@.len() < 0x1_0000_0000
        &&& acc_of(*self.plan, self.xj@, (*self.xm)@, self.sa@, self.a)
        &&& acc_of(*self.plan, self.xj@, (*self.xm)@, self.sb@, self.b)
    }

    open spec fn post(&self, out: ((Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>), bool)) -> bool {
        out.1 ==> acc_of(*self.plan, self.xj@, (*self.xm)@, self.sa@ + self.sb@, out.0)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: ((Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>), bool)) {
        let MTask { plan, xm, xj, a, b, sa, sb } = self;
        let (mut c, mut r, mut s, mut m, mut x) = a;
        let (c2, r2, s2, m2, x2) = b;
        let pr: &GPlan = &*plan;
        let ghost gp = *pr;
        let ok = merge_h(pr, &mut c, &mut r, &mut s, &mut m, &c2, &r2, &s2, &m2, Ghost(sa@), Ghost(sb@));
        if ok {
            ext_merge(&*xm, &mut x, &x2, Ghost(gp), Ghost(xj@), Ghost(sa@), Ghost(sb@));
            proof {
                let ab = sa@ + sb@;
                assert forall|i: int| 0 <= i < ab.len() implies #[trigger] good(gp, rt(ab[i])) by {
                    if i < sa@.len() {
                        assert(ab[i] == sa@[i]);
                    } else {
                        assert(ab[i] == sb@[i - sa@.len()]);
                    }
                }
            }
        }
        ((c, r, s, m, x), ok)
    }
}

pub open spec fn bnd_ok(bnd: Seq<int>, m: int, n: int) -> bool {
    &&& bnd.len() == m + 1
    &&& bnd[0] == 0
    &&& bnd[m] == n
    &&& forall|i: int| 0 <= i <= m ==> 0 <= #[trigger] bnd[i] <= n
    &&& forall|i: int| 0 <= i < m ==> #[trigger] bnd[i] <= bnd[i + 1]
}

/// Accumulator cells per task (all arrays) from which the tasks' accumulators merge on worker tasks; smaller ones
/// merge on the calling thread (a merge round costs a thread start per pair).
pub const TREE_CELLS: usize = 0x1_0000;

/// The accumulators of the selected rows of `0 .. n` from those of consecutive ranges, folded in order on the
/// calling thread (`None`: a sum outside `i128`).
fn serial_merge(p: &GPlan, xm: &Vec<bool>, cur: Vec<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)>,
    Ghost(xj): Ghost<Seq<usize>>, Ghost(kn): Ghost<Option<Kern>>, Ghost(bnd): Ghost<Seq<int>>, Ghost(n): Ghost<int>)
    -> (r: Option<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)>)
    requires
        plan_wf(*p),
        xplan_ok(*p, xj, xm@),
        0 <= n < 0x1_0000_0000,
        1 <= cur@.len() <= MAX_WORKERS,
        bnd_ok(bnd, cur@.len() as int, n),
        forall|i: int| 0 <= i < cur@.len() ==> acc_of(*p, xj, xm@, fsel_rows(kn, bnd[i], bnd[i + 1]), #[trigger] cur@[i]),
    ensures
        r matches Some(a) ==> acc_of(*p, xj, xm@, fsel_rows(kn, 0, n), a),
{
    let m = cur.len();
    let ghost orig = cur@;
    let mut cur = cur;
    let a0 = cur.remove(0);
    let (mut c, mut r, mut s, mut ms, mut x) = a0;
    proof {
        assert(a0 == orig[0]);
        assert(cur@ =~= orig.subrange(1, m as int));
    }
    let mut k: usize = 1;
    while k < m
        invariant
            plan_wf(*p),
            xplan_ok(*p, xj, xm@),
            0 <= n < 0x1_0000_0000,
            1 <= k <= m,
            orig.len() == m,
            bnd_ok(bnd, m as int, n),
            forall|i: int| 0 <= i < m ==> acc_of(*p, xj, xm@, fsel_rows(kn, bnd[i], bnd[i + 1]), #[trigger] orig[i]),
            cur@ == orig.subrange(k as int, m as int),
            acc_of(*p, xj, xm@, fsel_rows(kn, 0, bnd[k as int]), (c, r, s, ms, x)),
        decreases m - k,
    {
        let ghost c0 = cur@;
        let y = cur.remove(0);
        let ghost lo = bnd[k as int];
        let ghost hi = bnd[k as int + 1];
        proof {
            assert(y == orig[k as int]);
            assert(cur@ =~= orig.subrange(k as int + 1, m as int));
            assert(acc_of(*p, xj, xm@, fsel_rows(kn, bnd[k as int], bnd[k as int + 1]), orig[k as int]));
            assert(0 <= lo <= hi <= n);
            lemma_fsel_split(kn, 0, lo, hi);
            rng(0, hi).lemma_filter_len(fpass(kn));
        }
        let (c2, r2, s2, m2, x2) = y;
        let ghost sa = fsel_rows(kn, 0, lo);
        let ghost sb = fsel_rows(kn, lo, hi);
        if !merge_h(p, &mut c, &mut r, &mut s, &mut ms, &c2, &r2, &s2, &m2, Ghost(sa), Ghost(sb)) {
            return None;
        }
        ext_merge(xm, &mut x, &x2, Ghost(*p), Ghost(xj), Ghost(sa), Ghost(sb));
        proof {
            let ab = sa + sb;
            assert forall|i: int| 0 <= i < ab.len() implies #[trigger] good(*p, rt(ab[i])) by {
                if i < sa.len() {
                    assert(ab[i] == sa[i]);
                } else {
                    assert(ab[i] == sb[i - sa.len()]);
                }
            }
        }
        k = k + 1;
    }
    Some((c, r, s, ms, x))
}

/// The accumulators of the selected rows of `0 .. n` from those of consecutive ranges (`None`: a sum outside
/// `i128`): merged pairwise on worker tasks when each holds at least `TREE_CELLS` cells (`cells`), else in order on
/// the calling thread.
pub fn tree_merge(plan: &Arc<GPlan>, xm: &Arc<Vec<bool>>, cur: Vec<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)>,
    cells: usize, dispatch: &mut Dispatch, Ghost(xj): Ghost<Seq<usize>>, Ghost(kn): Ghost<Option<Kern>>,
    Ghost(bnd): Ghost<Seq<int>>, Ghost(n): Ghost<int>)
    -> (r: Option<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)>)
    requires
        plan_wf(**plan),
        xplan_ok(**plan, xj, (**xm)@),
        0 <= n < 0x1_0000_0000,
        1 <= cur@.len() <= MAX_WORKERS,
        bnd_ok(bnd, cur@.len() as int, n),
        forall|i: int| 0 <= i < cur@.len() ==> acc_of(**plan, xj, (**xm)@, fsel_rows(kn, bnd[i], bnd[i + 1]), #[trigger] cur@[i]),
    ensures
        r matches Some(a) ==> acc_of(**plan, xj, (**xm)@, fsel_rows(kn, 0, n), a),
{
    let pr0: &GPlan = &**plan;
    let ghost gp = *pr0;
    let ghost gxm = (**xm)@;
    if cells < TREE_CELLS {
        return serial_merge(pr0, &**xm, cur, Ghost(xj), Ghost(kn), Ghost(bnd), Ghost(n));
    }
    let mut cur = cur;
    let ghost mut b = bnd;
    while cur.len() > 1
        invariant
            **plan == gp,
            (**xm)@ == gxm,
            plan_wf(gp),
            xplan_ok(gp, xj, gxm),
            0 <= n < 0x1_0000_0000,
            1 <= cur@.len() <= MAX_WORKERS,
            bnd_ok(b, cur@.len() as int, n),
            forall|i: int| 0 <= i < cur@.len() ==> acc_of(gp, xj, gxm, fsel_rows(kn, b[i], b[i + 1]), #[trigger] cur@[i]),
        decreases cur@.len(),
    {
        let m = cur.len();
        let ghost orig = cur@;
        let mut ts: Vec<MTask> = Vec::new();
        let mut k: usize = 0;
        while cur.len() >= 2
            invariant
                **plan == gp,
                (**xm)@ == gxm,
                plan_wf(gp),
                xplan_ok(gp, xj, gxm),
                0 <= n < 0x1_0000_0000,
                2 <= m <= MAX_WORKERS,
                orig.len() == m,
                bnd_ok(b, m as int, n),
                forall|i: int| 0 <= i < m ==> acc_of(gp, xj, gxm, fsel_rows(kn, b[i], b[i + 1]), #[trigger] orig[i]),
                cur@.len() + 2 * k == m,
                cur@ == orig.subrange(2 * k as int, m as int),
                ts@.len() == k,
                forall|i: int| 0 <= i < k ==> (#[trigger] ts@[i]).pre() && *ts@[i].plan == gp && (*ts@[i].xm)@ == gxm
                    && ts@[i].xj@ == xj
                    && ts@[i].sa@ == fsel_rows(kn, b[2 * i], b[2 * i + 1])
                    && ts@[i].sb@ == fsel_rows(kn, b[2 * i + 1], b[2 * i + 2]),
            decreases cur@.len(),
        {
            let ghost c0 = cur@;
            let x0 = cur.remove(0);
            let x1 = cur.remove(0);
            let ghost lo = b[2 * k as int];
            let ghost mid = b[2 * k as int + 1];
            let ghost hi = b[2 * k as int + 2];
            proof {
                assert(x0 == orig[2 * k as int]);
                assert(x1 == orig[2 * k as int + 1]);
                assert(cur@ =~= orig.subrange(2 * k as int + 2, m as int));
                assert(acc_of(gp, xj, gxm, fsel_rows(kn, b[2 * k as int], b[2 * k as int + 1]), orig[2 * k as int]));
                assert(acc_of(gp, xj, gxm, fsel_rows(kn, b[2 * k as int + 1], b[2 * k as int + 2]), orig[2 * k as int + 1]));
                assert(lo <= mid);
                assert(mid <= hi);
                assert(0 <= lo && hi <= n);
                lemma_fsel_split(kn, lo, mid, hi);
                rng(lo, hi).lemma_filter_len(fpass(kn));
            }
            let t = MTask { plan: plan.clone(), xm: xm.clone(), xj: Ghost(xj), a: x0, b: x1,
                sa: Ghost(fsel_rows(kn, lo, mid)), sb: Ghost(fsel_rows(kn, mid, hi)) };
            let ghost t0 = ts@;
            ts.push(t);
            proof {
                assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] ts@[i]).pre() && *ts@[i].plan == gp
                    && (*ts@[i].xm)@ == gxm && ts@[i].xj@ == xj
                    && ts@[i].sa@ == fsel_rows(kn, b[2 * i], b[2 * i + 1])
                    && ts@[i].sb@ == fsel_rows(kn, b[2 * i + 1], b[2 * i + 2]) by {
                    if i < k {
                        assert(ts@[i] == t0[i]);
                    }
                }
            }
            k = k + 1;
        }
        let ghost kk = k as int;
        let rest = if cur.len() == 1 { Some(cur.remove(0)) } else { None };
        proof {
            if rest is Some {
                assert(m == 2 * k + 1);
                assert(rest->Some_0 == orig[m - 1]);
            } else {
                assert(m == 2 * k);
            }
        }
        let ghost tsg = ts@;
        let outs = match fork_join(dispatch, ts) {
            Ok(o) => o,
            Err(_) => { return None; },
        };
        let mut outs = outs;
        let mut nxt: Vec<(Vec<i64>, Vec<u32>, Vec<i128>, Vec<u32>, Vec<i128>)> = Vec::new();
        let mut i: usize = 0;
        while i < k
            invariant
                **plan == gp,
                (**xm)@ == gxm,
                plan_wf(gp),
                k == kk,
                i <= k,
                2 * k <= m,
                bnd_ok(b, m as int, n),
                tsg.len() == k,
                outs@.len() + i == k,
                forall|y: int| 0 <= y < outs@.len() ==> tsg[y + i].post(#[trigger] outs@[y]),
                forall|y: int| 0 <= y < k ==> *(#[trigger] tsg[y]).plan == gp && (*tsg[y].xm)@ == gxm
                    && tsg[y].xj@ == xj
                    && tsg[y].sa@ == fsel_rows(kn, b[2 * y], b[2 * y + 1])
                    && tsg[y].sb@ == fsel_rows(kn, b[2 * y + 1], b[2 * y + 2]),
                nxt@.len() == i,
                forall|y: int| 0 <= y < i ==> acc_of(gp, xj, gxm, fsel_rows(kn, b[2 * y], b[2 * y + 2]), #[trigger] nxt@[y]),
            decreases k - i,
        {
            let ghost o0 = outs@;
            let o = outs.remove(0);
            proof {
                assert(o == o0[0]);
                assert(tsg[i as int].post(o));
                assert forall|y: int| 0 <= y < outs@.len() implies tsg[y + (i + 1)].post(#[trigger] outs@[y]) by {
                    assert(outs@[y] == o0[y + 1]);
                    assert(tsg[(y + 1) + i].post(o0[y + 1]));
                }
            }
            let (acc, ok) = o;
            if !ok {
                return None;
            }
            proof {
                let lo = b[2 * i as int];
                let mid = b[2 * i as int + 1];
                let hi = b[2 * i as int + 2];
                assert(lo <= mid);
                assert(mid <= hi);
                lemma_fsel_split(kn, lo, mid, hi);
            }
            let ghost n0 = nxt@;
            nxt.push(acc);
            proof {
                assert forall|y: int| 0 <= y < i + 1 implies acc_of(gp, xj, gxm, fsel_rows(kn, b[2 * y], b[2 * y + 2]), #[trigger] nxt@[y]) by {
                    if y < i {
                        assert(nxt@[y] == n0[y]);
                    }
                }
            }
            i = i + 1;
        }
        let ghost nb = Seq::new((nxt@.len() + if rest is Some { 2int } else { 1int }) as nat,
            |y: int| if y <= kk { b[2 * y] } else { n });
        match rest {
            Some(x) => {
                let ghost n0 = nxt@;
                nxt.push(x);
                proof {
                    assert(m == 2 * k + 1);
                    assert forall|y: int| 0 <= y < nxt@.len() implies acc_of(gp, xj, gxm, fsel_rows(kn, nb[y], nb[y + 1]), #[trigger] nxt@[y]) by {
                        if y < k {
                            assert(nxt@[y] == n0[y]);
                            assert(nb[y] == b[2 * y]);
                            assert(nb[y + 1] == b[2 * (y + 1)]);
                        } else {
                            assert(y == k);
                            assert(nb[y] == b[2 * y]);
                            assert(nb[y + 1] == n);
                            assert(b[m as int] == n);
                        }
                    }
                }
            },
            None => {
                proof {
                    assert(m == 2 * k);
                    assert forall|y: int| 0 <= y < nxt@.len() implies acc_of(gp, xj, gxm, fsel_rows(kn, nb[y], nb[y + 1]), #[trigger] nxt@[y]) by {
                        assert(nb[y] == b[2 * y]);
                        assert(nb[y + 1] == b[2 * (y + 1)]);
                    }
                }
            },
        }
        proof {
            let mm = nxt@.len() as int;
            assert(nb.len() == mm + 1);
            assert(nb[0] == b[0]);
            assert(nb[mm] == n) by {
                if rest is None {
                    assert(mm == kk);
                    assert(b[2 * kk] == b[m as int]);
                }
            }
            assert forall|y: int| 0 <= y <= mm implies 0 <= #[trigger] nb[y] <= n by {
                if y <= kk {
                    assert(0 <= 2 * y <= m);
                }
            }
            assert forall|y: int| 0 <= y < mm implies #[trigger] nb[y] <= nb[y + 1] by {
                if y + 1 <= kk {
                    assert(b[2 * y] <= b[2 * y + 1]);
                    assert(b[2 * y + 1] <= b[2 * y + 2]);
                } else {
                    assert(0 <= 2 * y <= m);
                }
            }
            assert(bnd_ok(nb, mm, n));
            b = nb;
        }
        cur = nxt;
    }
    let ghost c0 = cur@;
    let a = cur.remove(0);
    proof {
        assert(a == c0[0]);
        assert(b[0] == 0 && b[1] == n);
    }
    Some(a)
}

} // verus!
