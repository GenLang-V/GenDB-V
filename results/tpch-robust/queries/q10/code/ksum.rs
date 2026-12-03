//! The hash path's sums per custkey and its customer scan (see `hpath`).
//!
//! `GTask` (one per custkey partition `p`) gathers partition `p`'s hits of every lineitem task in task order, so
//! their rows ascend; it puts their custkeys in a bucket table (`kidx::build_part_distinct`, one entry per distinct key) and adds each
//! hit's value at the first entry of its custkey (`kidx::kpart_first`). After all hits, the first entry of key `k`
//! holds `Σ` of `k`'s line values over the whole table (`lemma_filter_sum`), and every custkey of partition `p` with a
//! hit has an entry (`agg_ok`).
//!
//! `CTask` (a range of customer rows) looks each row's `c_custkey` up in its partition's table: its first entry
//! holds the row's total (`hpath::lemma_cust_key_sums`), no entry means no hit. The rows are offered in row order to
//! a top list (`offer_h`, `cagg::sel_inv`), and the lists of the ranges are merged (`plan::merge_tops`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::spec::numeric::abs;
use crate::link::expr::i128_max;
use crate::agent::cols::*;
use crate::agent::normal::*;
use crate::agent::xcols::*;
use crate::agent::answer::*;
use crate::agent::hpath::*;
use crate::agent::cagg::{TOPN, cval, grange, lemma_grange, nation_of, sel_inv, lemma_part_top, COut};
use crate::agent::plan::{fast_ok, part_ok, merge_tops, lemma_find_range};
use crate::agent::common::topn::*;
use crate::agent::common::filter_sum::*;
use crate::agent::common::kidx::*;

verus! {

// ------------------------------------------------------------------------------------------------ sums per custkey

/// A partition's sums: a bucket table of its hits' custkeys (`pt`, one entry per hit) with the sums at the first
/// entry of each key (`ok` false: a weight left `i128`).
pub struct AggPart {
    pub ok: bool,
    pub pt: KPart,
    pub sum: Vec<i128>,
    pub wt: Vec<i128>,
}

/// Entry `x` is the first entry of its key.
pub open spec fn afirst(ag: AggPart, x: int) -> bool { first_at(ag.pt, ag.pt.keys@[x], x) }

/// Partition `p`'s sums over the lines `[lo, hi)` (when `ok`): the first entry of each key holds the key's value and
/// weight sums over those lines, and every custkey of the partition with a hit there has an entry in its bucket.
pub open spec fn agg_ok(sv: StoresView, dlo: int, dhi: int, ag: AggPart, p: int, psh: u64, pmask: u64, lo: int, hi: int) -> bool {
    ag.ok ==> {
        &&& part_shape(ag.pt) && ag.sum@.len() == ag.pt.keys@.len() && ag.wt@.len() == ag.pt.keys@.len()
        &&& forall|x: int| 0 <= x < ag.pt.keys@.len() && #[trigger] afirst(ag, x) ==>
                ag.sum@[x] as int == rsum(fvk(sv, dlo, dhi, ag.pt.keys@[x]), lo, hi)
                && ag.wt@[x] as int == rsum(fwk(sv, dlo, dhi, ag.pt.keys@[x]), lo, hi)
                && abs(ag.sum@[x] as int) <= ag.wt@[x]
        &&& forall|k: i64, i: int| lo <= i < hi && kpart(k, psh, pmask) == p && #[trigger] hitk(sv, dlo, dhi, k, i) ==>
                exists|q: int| ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask)] <= q < ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask) + 1]
                    && #[trigger] ag.pt.keys@[q] == k
    }
}

/// The gathered hits of partition `p` over the lines `[start, end)`: each a hit of its custkey with its value, rows
/// ascending, and every hit there of a custkey of the partition gathered.
pub open spec fn ginv(sv: StoresView, dlo: int, dhi: int, fk: Seq<i64>, fv: Seq<i128>, fr: Seq<int>, start: int, end: int, p: int,
    psh: u64, pmask: u64) -> bool {
    &&& fk.len() == fr.len() && fv.len() == fr.len()
    &&& forall|x: int| #![trigger fr[x]] 0 <= x < fr.len() ==> start <= fr[x] < end && hitk(sv, dlo, dhi, fk[x], fr[x])
            && fv[x] as int == lval(sv, fr[x]) && vbound(fv[x] as int) && kpart(fk[x], psh, pmask) == p
    &&& forall|x: int, y: int| 0 <= x < y < fr.len() ==> #[trigger] fr[x] < #[trigger] fr[y]
    &&& forall|k: i64, i: int| start <= i < end && kpart(k, psh, pmask) == p && #[trigger] hitk(sv, dlo, dhi, k, i) ==> fr.contains(i)
}

/// Appending task `t`'s slice of partition `p` extends the gather from `lsr[t]` to `lsr[t + 1]`.
proof fn lemma_gather_slice(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, psh: u64, pmask: u64, t: int, p: int,
    fk0: Seq<i64>, fv0: Seq<i128>, fr0: Seq<int>, fk: Seq<i64>, fv: Seq<i128>, fr: Seq<int>, st: int)
    requires
        louts_ok(sv, dlo, dhi, os, lsr, psh, pmask), 0 <= t < os.len(), 0 <= p <= pmask, st <= lsr[t],
        ginv(sv, dlo, dhi, fk0, fv0, fr0, st, lsr[t], p, psh, pmask),
        fr.len() == fr0.len() + (os[t].off@[p + 1] - os[t].off@[p]), fk.len() == fr.len(), fv.len() == fr.len(),
        forall|x: int| 0 <= x < fr0.len() ==> #[trigger] fr[x] == fr0[x] && fk[x] == fk0[x] && fv[x] == fv0[x],
        forall|x: int| 0 <= x < os[t].off@[p + 1] - os[t].off@[p] ==> #[trigger] fr[fr0.len() + x] == os[t].hr@[os[t].off@[p] + x]
            && fk[fr0.len() + x] == os[t].ha@[os[t].off@[p] + x] && fv[fr0.len() + x] == os[t].hv@[os[t].off@[p] + x],
    ensures ginv(sv, dlo, dhi, fk, fv, fr, st, lsr[t + 1], p, psh, pmask),
{
    let o = os[t];
    let (lo, hi) = (lsr[t], lsr[t + 1]);
    assert(l_out(sv, dlo, dhi, o, lo, hi, psh, pmask));
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, psh, pmask, p);
    lemma_lout_rows(sv, dlo, dhi, o, lo, hi, psh, pmask, p);
    let a = o.off@[p];
    let n0 = fr0.len() as int;
    let rows = lrows(o, p);
    assert forall|x: int| #![trigger fr[x]] 0 <= x < fr.len() implies st <= fr[x] < hi && hitk(sv, dlo, dhi, fk[x], fr[x])
        && fv[x] as int == lval(sv, fr[x]) && vbound(fv[x] as int) && kpart(fk[x], psh, pmask) == p by {
        if x < n0 {
            assert(fr[x] == fr0[x] && fk[x] == fk0[x] && fv[x] == fv0[x]);
            assert(fr0[x] < lo);
        } else {
            let z = x - n0;
            assert(fr[n0 + z] == o.hr@[a + z]);
            lemma_lout_hit(sv, dlo, dhi, o, lo, hi, psh, pmask, p, a + z);
        }
    }
    assert forall|x: int, y: int| 0 <= x < y < fr.len() implies #[trigger] fr[x] < #[trigger] fr[y] by {
        if y < n0 {
            assert(fr[x] == fr0[x] && fr[y] == fr0[y]);
        } else if x < n0 {
            assert(fr[x] == fr0[x]);
            assert(fr0[x] < lo);
            let z = y - n0;
            assert(fr[n0 + z] == o.hr@[a + z]);
            lemma_lout_hit(sv, dlo, dhi, o, lo, hi, psh, pmask, p, a + z);
        } else {
            let (zx, zy) = (x - n0, y - n0);
            assert(fr[n0 + zx] == o.hr@[a + zx] && fr[n0 + zy] == o.hr@[a + zy]);
            assert(rows[zx] == o.hr@[a + zx] && rows[zy] == o.hr@[a + zy]);
        }
    }
    assert forall|k: i64, i: int| st <= i < hi && kpart(k, psh, pmask) == p && #[trigger] hitk(sv, dlo, dhi, k, i) implies fr.contains(i) by {
        if i < lo {
            assert(fr0.contains(i));
            let x = choose|x: int| 0 <= x < fr0.len() && fr0[x] == i;
            assert(fr[x] == i);
        } else {
            assert(rows.contains(i));
            let z = choose|z: int| 0 <= z < rows.len() && rows[z] == i;
            assert(rows[z] == o.hr@[a + z]);
            assert(fr[n0 + z] == i);
        }
    }
}

/// Task bounds ascend: `lsr[a] <= lsr[b]` for `a <= b`.
pub proof fn lemma_lsr_mono(lsr: Seq<int>, nt: int, a: int, b: int)
    requires lsr.len() == nt + 1, 0 <= a <= b <= nt, forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1],
    ensures lsr[a] <= lsr[b],
    decreases b - a,
{
    if b > a { lemma_lsr_mono(lsr, nt, a, b - 1); assert(lsr[b - 1] <= lsr[b]); }
}


/// The sums after the first `y` gathered hits: the first entry of each key holds that key's sums over them; other
/// entries hold zero; every value is within its weight.
#[verifier::opaque]
pub open spec fn sacc(sv: StoresView, dlo: int, dhi: int, pt: KPart, fr: Seq<int>, sum: Seq<i128>, wt: Seq<i128>, y: int) -> bool {
    let m = pt.keys@.len() as int;
    &&& sum.len() == m && wt.len() == m
    &&& forall|x: int| 0 <= x < m ==> abs(#[trigger] sum[x] as int) <= wt[x]
            && (first_at(pt, pt.keys@[x], x) ==> sum[x] as int == lsum_of(fvk(sv, dlo, dhi, pt.keys@[x]), fr, y)
                && wt[x] as int == lsum_of(fwk(sv, dlo, dhi, pt.keys@[x]), fr, y))
            && (!first_at(pt, pt.keys@[x], x) ==> sum[x] == 0 && wt[x] == 0)
}

proof fn lemma_sacc_start(sv: StoresView, dlo: int, dhi: int, pt: KPart, fr: Seq<int>, sum: Seq<i128>, wt: Seq<i128>)
    requires sum.len() == pt.keys@.len(), wt.len() == pt.keys@.len(),
        forall|x: int| 0 <= x < sum.len() ==> #[trigger] sum[x] == 0 && wt[x] == 0,
    ensures sacc(sv, dlo, dhi, pt, fr, sum, wt, 0),
{
    assert forall|x: int| 0 <= x < sum.len() implies abs(#[trigger] sum[x] as int) <= wt[x] && sum[x] == 0 && wt[x] == 0 by {
        assert(sum[x] == 0);
    }
    reveal(sacc);
}

/// The accumulator facts of entry `x`.
proof fn lemma_sacc_get(sv: StoresView, dlo: int, dhi: int, pt: KPart, fr: Seq<int>, sum: Seq<i128>, wt: Seq<i128>, y: int, x: int)
    requires sacc(sv, dlo, dhi, pt, fr, sum, wt, y), 0 <= x < pt.keys@.len(),
    ensures
        sum.len() == pt.keys@.len(), wt.len() == pt.keys@.len(), abs(sum[x] as int) <= wt[x],
        first_at(pt, pt.keys@[x], x) ==> sum[x] as int == lsum_of(fvk(sv, dlo, dhi, pt.keys@[x]), fr, y)
            && wt[x] as int == lsum_of(fwk(sv, dlo, dhi, pt.keys@[x]), fr, y),
        !first_at(pt, pt.keys@[x], x) ==> sum[x] == 0 && wt[x] == 0,
{
    reveal(sacc);
    assert(abs(sum[x] as int) <= wt[x]);
}

proof fn lemma_sacc_len(sv: StoresView, dlo: int, dhi: int, pt: KPart, fr: Seq<int>, sum: Seq<i128>, wt: Seq<i128>, y: int)
    requires sacc(sv, dlo, dhi, pt, fr, sum, wt, y),
    ensures sum.len() == pt.keys@.len(), wt.len() == pt.keys@.len(),
{
    reveal(sacc);
}

/// Adding hit `y` (custkey `fk[y]`, first entry `x0`) keeps the accumulator invariant.
proof fn lemma_sacc_step(sv: StoresView, dlo: int, dhi: int, pt: KPart, fk: Seq<i64>, fv: Seq<i128>, fr: Seq<int>,
    sum: Seq<i128>, wt: Seq<i128>, y: int, x0: int, p: int, psh: u64, pmask: u64, lo: int, hi: int)
    requires
        sacc(sv, dlo, dhi, pt, fr, sum, wt, y), ginv(sv, dlo, dhi, fk, fv, fr, lo, hi, p, psh, pmask), 0 <= y < fr.len(),
        first_at(pt, fk[y], x0), 0 <= x0 < pt.keys@.len(), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
        wt[x0] + abs(fv[y] as int) + 1 <= i128_max(),
    ensures ({
        let v = fv[y];
        sacc(sv, dlo, dhi, pt, fr, sum.update(x0, (sum[x0] + v) as i128), wt.update(x0, (wt[x0] + abs(v as int) + 1) as i128), y + 1)
    }),
{
    let v = fv[y];
    let k = fk[y];
    let i = fr[y];
    let m = pt.keys@.len() as int;
    let sum2 = sum.update(x0, (sum[x0] + v) as i128);
    let wt2 = wt.update(x0, (wt[x0] + abs(v as int) + 1) as i128);
    assert(hitk(sv, dlo, dhi, k, i) && v as int == lval(sv, i));
    lemma_sacc_get(sv, dlo, dhi, pt, fr, sum, wt, y, x0);
    reveal(sacc);
    assert forall|x: int| 0 <= x < m implies abs(#[trigger] sum2[x] as int) <= wt2[x]
        && (first_at(pt, pt.keys@[x], x) ==> sum2[x] as int == lsum_of(fvk(sv, dlo, dhi, pt.keys@[x]), fr, y + 1)
            && wt2[x] as int == lsum_of(fwk(sv, dlo, dhi, pt.keys@[x]), fr, y + 1))
        && (!first_at(pt, pt.keys@[x], x) ==> sum2[x] == 0 && wt2[x] == 0) by {
        lemma_sacc_get(sv, dlo, dhi, pt, fr, sum, wt, y, x);
        let kx = pt.keys@[x];
        if x == x0 {
            assert(kx == k);
        } else if first_at(pt, kx, x) {
            if kx == k { lemma_first_unique(pt, k, x, x0); }
            if hitk(sv, dlo, dhi, kx, i) { lemma_hitk_unique(sv, dlo, dhi, kx, k, i); }
            assert(fvk(sv, dlo, dhi, kx)(i) == 0 && fwk(sv, dlo, dhi, kx)(i) == 0);
        }
    }
}

/// At the end of the hits, a key's first entry holds its sums over the lines `[lo, hi)`.
proof fn lemma_sacc_final(sv: StoresView, dlo: int, dhi: int, pt: KPart, fk: Seq<i64>, fv: Seq<i128>, fr: Seq<int>,
    src: Seq<int>, sum: Seq<i128>, wt: Seq<i128>, p: int, psh: u64, pmask: u64, x: int, lo: int, hi: int)
    requires
        sacc(sv, dlo, dhi, pt, fr, sum, wt, fr.len() as int), ginv(sv, dlo, dhi, fk, fv, fr, lo, hi, p, psh, pmask),
        part_of(pt, fk, fk, src), 0 <= x < pt.keys@.len(), first_at(pt, pt.keys@[x], x), lo <= hi,
    ensures
        sum[x] as int == rsum(fvk(sv, dlo, dhi, pt.keys@[x]), lo, hi),
        wt[x] as int == rsum(fwk(sv, dlo, dhi, pt.keys@[x]), lo, hi),
        abs(sum[x] as int) <= wt[x],
{
    let k = pt.keys@[x];
    assert(0 <= src[x] < fk.len() && k == fk[src[x]]);
    assert(kpart(k, psh, pmask) == p) by { assert(lo <= fr[src[x]] < hi); }
    lemma_sacc_get(sv, dlo, dhi, pt, fr, sum, wt, fr.len() as int, x);
    let q = |i: int| hitk(sv, dlo, dhi, k, i);
    assert forall|j: int| lo <= j < hi && q(j) implies #[trigger] fr.contains(j) by {
        assert(hitk(sv, dlo, dhi, k, j));
    }
    assert forall|j: int| lo <= j < hi && !q(j) implies #[trigger] fvk(sv, dlo, dhi, k)(j) == 0 by {}
    assert forall|j: int| lo <= j < hi && !q(j) implies #[trigger] fwk(sv, dlo, dhi, k)(j) == 0 by {}
    assert forall|j: int| 0 <= j < fr.len() implies lo <= #[trigger] fr[j] < hi by {}
    lemma_filter_sum(fvk(sv, dlo, dhi, k), q, fr, lo, hi);
    lemma_filter_sum(fwk(sv, dlo, dhi, k), q, fr, lo, hi);
}

pub struct GTask {
    pub outs: Arc<Vec<LOut>>,
    pub lsr: Ghost<Seq<int>>,
    pub p: usize,
    pub t0: usize,
    pub t1: usize,
    pub psh: u64,
    pub pmask: u64,
    pub sv: Ghost<StoresView>,
    pub dlo: Ghost<int>,
    pub dhi: Ghost<int>,
}

impl WorkerTask for GTask {
    type Output = AggPart;

    open spec fn pre(&self) -> bool {
        &&& louts_ok(self.sv@, self.dlo@, self.dhi@, (*self.outs)@, self.lsr@, self.psh, self.pmask)
        &&& self.p <= self.pmask && self.psh < 64 && self.pmask < 0x1_0000
        &&& self.t0 <= self.t1 <= (*self.outs)@.len()
        &&& keys_unique(ok(self.sv@)) && ok(self.sv@).len() == n_o(self.sv@)
    }

    open spec fn post(&self, out: AggPart) -> bool {
        agg_ok(self.sv@, self.dlo@, self.dhi@, out, self.p as int, self.psh, self.pmask, self.lsr@[self.t0 as int],
            self.lsr@[self.t1 as int])
    }

    fn declared_rows(&self) -> (u64, u64) {
        if self.p < 0x1_0000 { (self.p as u64, self.p as u64 + 1) } else { (0, 0) }
    }

    fn run(self) -> (out: AggPart) {
        let GTask { outs, lsr, p, t0, t1, psh, pmask, sv, dlo, dhi } = self;
        let ghost (sv, lsr, dlo, dhi) = (sv@, lsr@, dlo@, dhi@);
        let ov: &Vec<LOut> = &*outs;
        let ghost os = ov@;
        let nt = ov.len();
        let ghost (lo, hi) = (lsr[t0 as int], lsr[t1 as int]);
        // 1. gather partition p's hits of the lineitem tasks [t0, t1), in task order (rows ascend)
        // the gather's size, so that its vectors are allocated once (growth by push re-maps memory, and re-maps
        // serialize the threads of the process)
        let mut gn: usize = 0;
        let mut t: usize = t0;
        while t < t1
            invariant nt == ov@.len(), t <= nt, t1 <= nt, gn <= 0x4000_0000,
            decreases t1 - t,
        {
            let o = &ov[t];
            if p < o.off.len() && p + 1 < o.off.len() && o.off[p] <= o.off[p + 1] && o.off[p + 1] - o.off[p] <= 0x4000_0000 - gn {
                gn = gn + (o.off[p + 1] - o.off[p]);
            }
            t = t + 1;
        }
        let mut fk: Vec<i64> = Vec::with_capacity(gn);
        let mut fv: Vec<i128> = Vec::with_capacity(gn);
        let ghost mut fr: Seq<int> = Seq::empty();
        t = t0;
        while t < t1
            invariant
                nt == os.len(), os == ov@, t0 <= t <= t1, t1 <= nt, louts_ok(sv, dlo, dhi, os, lsr, psh, pmask), p <= pmask,
                pmask < 0x1_0000, lo == lsr[t0 as int], hi == lsr[t1 as int], lo <= lsr[t as int],
                ginv(sv, dlo, dhi, fk@, fv@, fr, lo, lsr[t as int], p as int, psh, pmask),
            decreases t1 - t,
        {
            let o = &ov[t];
            proof {
                assert(l_out(sv, dlo, dhi, os[t as int], lsr[t as int], lsr[t + 1], psh, pmask));
                lemma_lout_wf(sv, dlo, dhi, os[t as int], lsr[t as int], lsr[t + 1], psh, pmask, p as int);
            }
            let a = o.off[p];
            let e = o.off[p + 1];
            let ghost (fk0, fv0, fr0) = (fk@, fv@, fr);
            let mut q = a;
            while q < e
                invariant
                    *o == os[t as int], a == o.off@[p as int], e == o.off@[p + 1], a <= q <= e, e <= o.ha@.len(),
                    o.hv@.len() == o.ha@.len(), o.hr@.len() == o.ha@.len(),
                    fr.len() == fr0.len() + (q - a), fk@.len() == fr.len(), fv@.len() == fr.len(),
                    forall|x: int| 0 <= x < fr0.len() ==> #[trigger] fr[x] == fr0[x] && fk@[x] == fk0[x] && fv@[x] == fv0[x],
                    forall|x: int| 0 <= x < q - a ==> #[trigger] fr[fr0.len() + x] == o.hr@[a + x]
                        && fk@[fr0.len() + x] == o.ha@[a + x] && fv@[fr0.len() + x] == o.hv@[a + x],
                decreases e - q,
            {
                let ghost (fr1, fk1, fv1) = (fr, fk@, fv@);
                fk.push(o.ha[q]);
                fv.push(o.hv[q]);
                proof {
                    fr = fr.push(o.hr@[q as int]);
                    assert forall|x: int| 0 <= x < fr0.len() implies #[trigger] fr[x] == fr0[x] && fk@[x] == fk0[x] && fv@[x] == fv0[x] by {
                        assert(fr[x] == fr1[x] && fk@[x] == fk1[x] && fv@[x] == fv1[x]);
                    }
                    assert forall|x: int| 0 <= x < q + 1 - a implies #[trigger] fr[fr0.len() + x] == o.hr@[a + x]
                        && fk@[fr0.len() + x] == o.ha@[a + x] && fv@[fr0.len() + x] == o.hv@[a + x] by {
                        if x < q - a {
                            assert(fr[fr0.len() + x] == fr1[fr0.len() + x]);
                            assert(fk@[fr0.len() + x] == fk1[fr0.len() + x] && fv@[fr0.len() + x] == fv1[fr0.len() + x]);
                        }
                    }
                }
                q = q + 1;
            }
            proof {
                lemma_gather_slice(sv, dlo, dhi, os, lsr, psh, pmask, t as int, p as int, fk0, fv0, fr0, fk@, fv@, fr, lo);
                assert(lsr[t as int] <= lsr[t + 1]);
            }
            t = t + 1;
        }
        // 2. the bucket table of the gathered custkeys
        let (pt, Ghost(src)) = build_part_distinct(&fk, &fk, psh);
        // 3. the sums at each key's first entry, hit by hit in row order
        let m = fk.len();
        let nk = pt.keys.len();
        let mut sum: Vec<i128> = vec![0i128; nk];
        let mut wt: Vec<i128> = vec![0i128; nk];
        proof { lemma_sacc_start(sv, dlo, dhi, pt, fr, sum@, wt@); }
        let mut y: usize = 0;
        while y < m
            invariant
                m == fk@.len(), m == fv@.len(), m == fr.len(), y <= m, p <= pmask, lo <= hi,
                part_of(pt, fk@, fk@, src), ginv(sv, dlo, dhi, fk@, fv@, fr, lo, hi, p as int, psh, pmask),
                keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
                sacc(sv, dlo, dhi, pt, fr, sum@, wt@, y as int),
            decreases m - y,
        {
            let k = fk[y];
            let v = fv[y];
            match kpart_first(&pt, k) {
                Some(x) => {
                    proof {
                        lemma_sacc_get(sv, dlo, dhi, pt, fr, sum@, wt@, y as int, x as int);
                        assert(vbound(v as int)) by { assert(lo <= fr[y as int] < hi); }
                    }
                    let av: i128 = if v < 0 { -v } else { v };
                    let w0 = wt[x];
                    if w0 > i128::MAX - av - 1 {
                        return AggPart { ok: false, pt, sum, wt };
                    }
                    let ghost (s0, w0g) = (sum@, wt@);
                    sum.set(x, sum[x] + v);
                    wt.set(x, w0 + av + 1);
                    proof { lemma_sacc_step(sv, dlo, dhi, pt, fk@, fv@, fr, s0, w0g, y as int, x as int, p as int, psh, pmask, lo, hi); }
                },
                None => {
                    proof {
                        assert(fk@[y as int] == k);
                        assert(in_bucket(pt, fk@[y as int]));
                        let q = choose|q: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1]
                            && #[trigger] pt.keys@[q] == k;
                        assert(false);
                    }
                },
            }
            y = y + 1;
        }
        let out = AggPart { ok: true, pt, sum, wt };
        proof { lemma_agg_out(sv, dlo, dhi, out, fk@, fv@, fr, src, p as int, psh, pmask, lo, hi); }
        out
    }
}

/// The finished sums are the partition's `agg_ok` over `[lo, hi)`.
proof fn lemma_agg_out(sv: StoresView, dlo: int, dhi: int, out: AggPart, fk: Seq<i64>, fv: Seq<i128>, fr: Seq<int>, src: Seq<int>,
    p: int, psh: u64, pmask: u64, lo: int, hi: int)
    requires
        out.ok, part_of(out.pt, fk, fk, src), ginv(sv, dlo, dhi, fk, fv, fr, lo, hi, p, psh, pmask), lo <= hi,
        sacc(sv, dlo, dhi, out.pt, fr, out.sum@, out.wt@, fr.len() as int), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures agg_ok(sv, dlo, dhi, out, p, psh, pmask, lo, hi),
{
    let pt = out.pt;
    lemma_sacc_len(sv, dlo, dhi, pt, fr, out.sum@, out.wt@, fr.len() as int);
    assert forall|x: int| 0 <= x < pt.keys@.len() && #[trigger] afirst(out, x) implies
        out.sum@[x] as int == rsum(fvk(sv, dlo, dhi, pt.keys@[x]), lo, hi)
        && out.wt@[x] as int == rsum(fwk(sv, dlo, dhi, pt.keys@[x]), lo, hi)
        && abs(out.sum@[x] as int) <= out.wt@[x] by {
        lemma_sacc_final(sv, dlo, dhi, pt, fk, fv, fr, src, out.sum@, out.wt@, p, psh, pmask, x, lo, hi);
    }
    assert forall|k: i64, i: int| lo <= i < hi && kpart(k, psh, pmask) == p && #[trigger] hitk(sv, dlo, dhi, k, i) implies
        exists|q: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[q] == k by {
        assert(fr.contains(i));
        let y = choose|y: int| 0 <= y < fr.len() && fr[y] == i;
        assert(hitk(sv, dlo, dhi, fk[y], fr[y]));
        lemma_hitk_unique(sv, dlo, dhi, k, fk[y], i);
        assert(fk[y] == k);
        assert(in_bucket(pt, fk[y]));
    }
}

/// Segment `i` of partition `p` (`sg[p]..sg[p + 1]` are its segments): the sums of its custkeys over the lines of
/// the lineitem tasks `[rbound(i), rbound(i + 1))`.
pub open spec fn seg_ok(sv: StoresView, dlo: int, dhi: int, aggs: Seq<AggPart>, sg: Seq<usize>, lsr: Seq<int>, nt: int,
    psh: u64, pmask: u64, p: int, i: int) -> bool {
    let ns = sg[p + 1] - sg[p];
    &&& aggs[sg[p] + i].ok
    &&& agg_ok(sv, dlo, dhi, aggs[sg[p] + i], p, psh, pmask, lsr[rbound(i, nt, ns)], lsr[rbound(i + 1, nt, ns)])
}

/// The sums of every partition, in at least one segment each, all `ok`.
pub open spec fn aggs_ok(sv: StoresView, dlo: int, dhi: int, aggs: Seq<AggPart>, sg: Seq<usize>, lsr: Seq<int>, nt: int,
    psh: u64, pmask: u64) -> bool {
    &&& psh < 64 && pmask < 0x1_0000 && sg.len() == pmask + 2 && sg[0] == 0 && sg[pmask + 1] == aggs.len()
    &&& nt >= 1 && lsr.len() == nt + 1 && lsr[0] == 0 && lsr[nt] == n_l(sv)
    &&& forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1]
    &&& forall|p: int| 0 <= p <= pmask ==> #[trigger] sg[p] < sg[p + 1]
    &&& forall|p: int| 0 <= p <= pmask + 1 ==> #[trigger] sg[p] <= aggs.len()
    &&& forall|p: int, i: int| 0 <= p <= pmask && 0 <= i < sg[p + 1] - sg[p]
            ==> #[trigger] seg_ok(sv, dlo, dhi, aggs, sg, lsr, nt, psh, pmask, p, i)
}

/// The partition sums: one `GTask` per segment. A partition with more hits than a worker's share (at least 8192) is
/// cut into up to 64 segments of consecutive lineitem tasks, so the hits of a hot custkey are summed by several
/// tasks; `sg[p]..sg[p + 1]` are partition `p`'s segments. `None` when a weight left `i128`.
pub fn run_sums(louts: Vec<LOut>, Ghost(lsr): Ghost<Seq<int>>, psh: u64, pmask: u64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(dlo): Ghost<int>, Ghost(dhi): Ghost<int>) -> (r: Option<(Vec<AggPart>, Vec<usize>)>)
    requires
        louts_ok(sv, dlo, dhi, louts@, lsr, psh, pmask), psh < 64, pmask < 0x1_0000, 1 <= workers <= MAX_WORKERS,
        keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures
        r matches Some(a) ==> aggs_ok(sv, dlo, dhi, a.0@, a.1@, lsr, louts@.len() as int, psh, pmask),
{
    let nt = louts.len();
    let np = (pmask + 1) as usize;
    // hits per partition and in all (saturating at 2^30)
    let mut cnt: Vec<usize> = vec![0usize; np];
    let mut tot: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant nt == louts@.len(), t <= nt, cnt@.len() == np, tot <= 0x4000_0000,
            forall|z: int| 0 <= z < np ==> #[trigger] cnt@[z] <= 0x4000_0000,
        decreases nt - t,
    {
        let o = &louts[t];
        let mut q: usize = 0;
        while q < np && q + 1 < o.off.len()
            invariant q <= np, cnt@.len() == np, forall|z: int| 0 <= z < np ==> #[trigger] cnt@[z] <= 0x4000_0000,
            decreases np - q,
        {
            let a = o.off[q];
            let e = o.off[q + 1];
            if e > a {
                let d = e - a;
                let c0 = cnt[q];
                cnt.set(q, if d <= 0x4000_0000 - c0 { c0 + d } else { 0x4000_0000 });
            }
            q = q + 1;
        }
        let h = o.ha.len();
        tot = if h <= 0x4000_0000 - tot { tot + h } else { 0x4000_0000 };
        t = t + 1;
    }
    let per = tot / workers;
    let cap = if per > 8192 { per } else { 8192 };
    let maxs: usize = if nt > 0x1_0000 { 1 } else if nt < 64 { nt } else { 64 };
    // the segment tasks
    let arc = Arc::new(louts);
    let mut tasks: Vec<GTask> = Vec::new();
    let mut sg: Vec<usize> = Vec::new();
    sg.push(0);
    let mut p: usize = 0;
    while p < np
        invariant
            np == pmask + 1, pmask < 0x1_0000, psh < 64, p <= np, nt == louts@.len(), (*arc)@ == louts@, cnt@.len() == np,
            cap >= 8192, forall|z: int| 0 <= z < np ==> #[trigger] cnt@[z] <= 0x4000_0000, 1 <= maxs <= 64, maxs <= nt, nt > 0x1_0000 ==> maxs == 1,
            louts_ok(sv, dlo, dhi, louts@, lsr, psh, pmask), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
            sg@.len() == p + 1, sg@[0] == 0, sg@[p as int] == tasks@.len(),
            forall|q: int| 0 <= q < p ==> #[trigger] sg@[q] < sg@[q + 1],
            forall|q: int| 0 <= q <= p ==> #[trigger] sg@[q] <= tasks@.len(),
            forall|j: int| 0 <= j < tasks@.len() ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].lsr@ == lsr
                && tasks@[j].dlo@ == dlo && tasks@[j].dhi@ == dhi && tasks@[j].psh == psh && tasks@[j].pmask == pmask,
            forall|q: int, j: int| #![trigger tasks@[j], sg@[q]] 0 <= q < p && sg@[q] <= j < sg@[q + 1] ==>
                tasks@[j].p == q && tasks@[j].t0 == rbound(j - sg@[q], nt as int, sg@[q + 1] - sg@[q])
                && tasks@[j].t1 == rbound(j - sg@[q] + 1, nt as int, sg@[q + 1] - sg@[q]),
        decreases np - p,
    {
        let c = cnt[p];
        let ns: usize = if c > cap {
            let s = c / cap + 1;
            if s < maxs { s } else { maxs }
        } else { 1 };
        let base = tasks.len();
        let ghost tasks0 = tasks@;
        let mut i: usize = 0;
        while i < ns
            invariant
                np == pmask + 1, pmask < 0x1_0000, psh < 64, p < np, nt == louts@.len(), (*arc)@ == louts@,
                1 <= ns <= maxs, maxs <= 64, maxs <= nt, nt > 0x1_0000 ==> maxs == 1, i <= ns,
                louts_ok(sv, dlo, dhi, louts@, lsr, psh, pmask), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
                base == tasks0.len(), tasks@.len() == base + i,
                forall|j: int| 0 <= j < base ==> #[trigger] tasks@[j] == tasks0[j],
                forall|j: int| 0 <= j < tasks@.len() ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].lsr@ == lsr
                    && tasks@[j].dlo@ == dlo && tasks@[j].dhi@ == dhi && tasks@[j].psh == psh && tasks@[j].pmask == pmask,
                forall|j: int| base <= j < tasks@.len() ==> (#[trigger] tasks@[j]).p == p
                    && tasks@[j].t0 == rbound(j - base, nt as int, ns as int) && tasks@[j].t1 == rbound(j - base + 1, nt as int, ns as int),
            decreases ns - i,
        {
            proof { crate::agent::hpath::lemma_rbound(i as int, nt as int, ns as int); }
            let (t0, t1) = if ns == 1 {
                proof { crate::agent::hpath::lemma_rbound(0, nt as int, 1); }
                (0usize, nt)
            } else {
                proof {
                    assert((i + 1) * nt <= 64 * 0x1_0000) by (nonlinear_arith) requires i + 1 <= 64, nt <= 0x1_0000;
                    assert(i * nt <= (i + 1) * nt) by (nonlinear_arith) requires nt >= 0;
                }
                ((i * nt) / ns, ((i + 1) * nt) / ns)
            };
            tasks.push(GTask { outs: arc.clone(), lsr: Ghost(lsr), p, t0, t1, psh, pmask, sv: Ghost(sv), dlo: Ghost(dlo), dhi: Ghost(dhi) });
            i = i + 1;
        }
        let ghost sg0 = sg@;
        sg.push(tasks.len());
        proof {
            assert forall|q: int, j: int| #![trigger tasks@[j], sg@[q]] 0 <= q < p + 1 && sg@[q] <= j < sg@[q + 1] implies
                tasks@[j].p == q && tasks@[j].t0 == rbound(j - sg@[q], nt as int, sg@[q + 1] - sg@[q])
                && tasks@[j].t1 == rbound(j - sg@[q] + 1, nt as int, sg@[q + 1] - sg@[q]) by {
                if q < p {
                    assert(sg@[q] == sg0[q] && sg@[q + 1] == sg0[q + 1]);
                    assert(sg0[q + 1] <= base);
                    assert(tasks@[j] == tasks0[j]);
                } else {
                    assert(sg@[q] == base && sg@[q + 1] == base + ns);
                }
            }
        }
        p = p + 1;
    }
    let ghost tv = tasks@;
    let aggs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let na = aggs.len();
    let mut q: usize = 0;
    while q < na
        invariant q <= na, na == aggs@.len(), forall|v: int| 0 <= v < q ==> (#[trigger] aggs@[v]).ok,
        decreases na - q,
    {
        if !aggs[q].ok {
            return None;
        }
        q = q + 1;
    }
    proof {
        assert(aggs@.len() == tv.len());
        assert forall|p: int, i: int| 0 <= p <= pmask && 0 <= i < sg@[p + 1] - sg@[p]
            implies #[trigger] seg_ok(sv, dlo, dhi, aggs@, sg@, lsr, nt as int, psh, pmask, p, i) by {
            let j = sg@[p] + i;
            assert(sg@[p + 1] <= tv.len());
            assert(tv[j].p == p);
            assert(tv[j].post(aggs@[j]));
            assert(aggs@[j].ok);
        }
    }
    Some((aggs, sg))
}

// ------------------------------------------------------------------------------------------------ customer scan

/// Custkey `k`'s lookup result in a segment over the lines `[lo, hi)`: its sums there, `0` when it has no entry.
proof fn lemma_seg_val(sv: StoresView, dlo: int, dhi: int, ag: AggPart, p: int, psh: u64, pmask: u64, lo: int, hi: int,
    k: i64, r: Option<usize>)
    requires
        ag.ok, agg_ok(sv, dlo, dhi, ag, p, psh, pmask, lo, hi), kpart(k, psh, pmask) == p,
        r matches Some(x) ==> first_at(ag.pt, k, x as int),
        r is None ==> forall|y: int| ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask)] <= y
            < ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask) + 1] ==> #[trigger] ag.pt.keys@[y] != k,
    ensures
        r matches Some(x) ==> x < ag.sum@.len() && x < ag.wt@.len()
            && ag.sum@[x as int] as int == rsum(fvk(sv, dlo, dhi, k), lo, hi)
            && ag.wt@[x as int] as int == rsum(fwk(sv, dlo, dhi, k), lo, hi)
            && abs(ag.sum@[x as int] as int) <= ag.wt@[x as int],
        r is None ==> rsum(fvk(sv, dlo, dhi, k), lo, hi) == 0 && rsum(fwk(sv, dlo, dhi, k), lo, hi) == 0,
{
    match r {
        Some(x) => {
            let x = x as int;
            lemma_first_in(ag.pt, k, x);
            assert(ag.pt.keys@[x] == k);
            assert(afirst(ag, x));
        },
        None => {
            assert forall|i: int| lo <= i < hi implies !#[trigger] hitk(sv, dlo, dhi, k, i) by {
                if hitk(sv, dlo, dhi, k, i) {
                    let q = choose|q: int| ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask)] <= q < ag.pt.off@[kbkt(k, ag.pt.sh, ag.pt.mask) + 1]
                        && #[trigger] ag.pt.keys@[q] == k;
                }
            }
            assert forall|i: int| lo <= i < hi implies #[trigger] fvk(sv, dlo, dhi, k)(i) == 0 by {}
            assert forall|i: int| lo <= i < hi implies #[trigger] fwk(sv, dlo, dhi, k)(i) == 0 by {}
            lemma_rsum_zero(fvk(sv, dlo, dhi, k), lo, hi);
            lemma_rsum_zero(fwk(sv, dlo, dhi, k), lo, hi);
        },
    }
}

/// An aggregation result for the customer rows `[lo, hi)` (when `ok`; not `ok`: a weight left `i128`): a top list of
/// their groups, every group's weight within `i128`.
pub open spec fn a_out(sv: StoresView, dlo: int, dhi: int, o: COut, lo: int, hi: int) -> bool {
    o.ok ==> {
        &&& part_ok(sv, dlo, dhi, o, lo, hi)
        &&& forall|a: int| lo <= a < hi && #[trigger] is_group(sv, dlo, dhi, a) ==> ctabs(sv, dlo, dhi, a) <= i128_max()
    }
}

pub struct CTask {
    pub c: Cols,
    pub aggs: Arc<Vec<AggPart>>,
    pub sg: Arc<Vec<usize>>,
    pub lsr: Ghost<Seq<int>>,
    pub nt: usize,
    pub psh: u64,
    pub pmask: u64,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for CTask {
    type Output = COut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && self.c.nc < 0x8000_0000 && self.lo <= self.hi <= self.c.nc
        &&& aggs_ok(self.sv@, self.c.dlo as int, self.c.dhi as int, (*self.aggs)@, (*self.sg)@, self.lsr@, self.nt as int,
                self.psh, self.pmask)
        &&& keys_unique(ok(self.sv@)) && ok(self.sv@).len() == n_o(self.sv@)
    }

    open spec fn post(&self, out: COut) -> bool {
        a_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: COut) {
        let CTask { c, aggs, sg, lsr, nt, psh, pmask, lo, hi, sv } = self;
        let ghost (sv, lsr) = (sv@, lsr@);
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        let ghost vf = cval(sv, dlo, dhi);
        let av: &Vec<AggPart> = &*aggs;
        let sgv: &Vec<usize> = &*sg;
        let mut top = top_new(TOPN, Ghost(vf));
        let ghost mut s: Seq<int> = Seq::empty();
        proof {
            lemma_grange(sv, dlo, dhi, lo as int, lo as int);
            assert(grange(sv, dlo, dhi, lo as int, lo as int) =~= Seq::<int>::empty());
        }
        let mut a = lo;
        while a < hi
            invariant
                cols_ok(c, sv), c.nc < 0x8000_0000, lo <= a <= hi, hi <= c.nc, dlo == c.dlo, dhi == c.dhi, vf == cval(sv, dlo, dhi),
                aggs_ok(sv, dlo, dhi, av@, sgv@, lsr, nt as int, psh, pmask), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
                sel_inv(top, s, sv, dlo, dhi, lo as int, a as int),
                forall|b: int| lo <= b < a && #[trigger] is_group(sv, dlo, dhi, b) ==> ctabs(sv, dlo, dhi, b) <= i128_max(),
            decreases hi - a,
        {
            let k = c.ck[a];
            let (pp, _) = key_slots(k, psh, pmask, 0, 0);
            let pu = pp as usize;
            proof { assert(sgv@[pu as int] < sgv@[pu + 1]); assert(sgv@[pu + 1] <= av@.len()); }
            let s0 = sgv[pu];
            let ns = sgv[pu + 1] - s0;
            // the sums of the row's custkey over the segments of its partition, in line order
            let mut ss: i128 = 0;
            let mut sw: i128 = 0;
            let mut i: usize = 0;
            proof {
                crate::agent::hpath::lemma_rbound(0, nt as int, ns as int);
                assert(rsum(fvk(sv, dlo, dhi, k), 0, 0) == 0);
                assert(rsum(fwk(sv, dlo, dhi, k), 0, 0) == 0);
            }
            while i < ns
                invariant
                    aggs_ok(sv, dlo, dhi, av@, sgv@, lsr, nt as int, psh, pmask), pp <= pmask, kpart(k, psh, pmask) == pp,
                    s0 == sgv@[pp as int], ns == sgv@[pp + 1] - sgv@[pp as int], 1 <= ns, s0 + ns <= av@.len(), i <= ns,
                    0 <= rbound(i as int, nt as int, ns as int) <= nt,
                    ss as int == rsum(fvk(sv, dlo, dhi, k), 0, lsr[rbound(i as int, nt as int, ns as int)]),
                    sw as int == rsum(fwk(sv, dlo, dhi, k), 0, lsr[rbound(i as int, nt as int, ns as int)]),
                    abs(ss as int) <= sw,
                decreases ns - i,
            {
                let ag = &av[s0 + i];
                let ghost (glo, ghi) = (lsr[rbound(i as int, nt as int, ns as int)], lsr[rbound(i + 1, nt as int, ns as int)]);
                proof {
                    assert(seg_ok(sv, dlo, dhi, av@, sgv@, lsr, nt as int, psh, pmask, pp as int, i as int));
                    crate::agent::hpath::lemma_rbound(i as int, nt as int, ns as int);
                    lemma_lsr_mono(lsr, nt as int, 0, rbound(i as int, nt as int, ns as int));
                    lemma_lsr_mono(lsr, nt as int, rbound(i as int, nt as int, ns as int), rbound(i + 1, nt as int, ns as int));
                }
                let r = kpart_first(&ag.pt, k);
                proof { lemma_seg_val(sv, dlo, dhi, *ag, pp as int, psh, pmask, glo, ghi, k, r); }
                let (sx, wx) = match r {
                    Some(x) => (ag.sum[x], ag.wt[x]),
                    None => (0i128, 0i128),
                };
                if sw > i128::MAX - wx {
                    return COut { ok: false, top, acc: Vec::new() };
                }
                proof {
                    lemma_rsum_split(fvk(sv, dlo, dhi, k), 0, glo, ghi);
                    lemma_rsum_split(fwk(sv, dlo, dhi, k), 0, glo, ghi);
                }
                ss = ss + sx;
                sw = sw + wx;
                i = i + 1;
            }
            proof {
                crate::agent::hpath::lemma_rbound((ns - 1) as int, nt as int, ns as int);
                lemma_cust_key_sums(sv, dlo, dhi, a as int);
                crate::agent::normal::lemma_c_bounds(sv, dlo, dhi, a as int, 0, n_o(sv));
            }
            let gs = offer_h(&c, a, ss, sw > 0, &mut top, Ghost(s), Ghost(sv), Ghost(lo as int));
            proof { s = gs@; }
            a = a + 1;
        }
        proof {
            lemma_part_top(top, s, sv, dlo, dhi, lo as int, hi as int);
        }
        COut { ok: true, top, acc: Vec::new() }
    }
}

/// One customer row of the selection: offered when it is a group (`has`: some hit) whose value `sa` can enter the
/// buffer and whose nation exists.
fn offer_h(c: &Cols, a: usize, sa: i128, has: bool, top: &mut Top, Ghost(s): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>,
    Ghost(lo): Ghost<int>) -> (r: Ghost<Seq<int>>)
    requires
        cols_ok(*c, sv), lo <= a < c.nc, sa as int == ctot(sv, c.dlo as int, c.dhi as int, a as int),
        has == (ctcnt(sv, c.dlo as int, c.dhi as int, a as int) > 0),
        sel_inv(*old(top), s, sv, c.dlo as int, c.dhi as int, lo, a as int),
    ensures sel_inv(*final(top), r@, sv, c.dlo as int, c.dhi as int, lo, a + 1),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let ghost vf = cval(sv, dlo, dhi);
    let ghost s0 = s;
    let ghost t0 = *top;
    let ghost mut s1 = s;
    proof {
        lemma_grange(sv, dlo, dhi, lo, a as int);
        lemma_grange(sv, dlo, dhi, lo, a + 1);
        if top.k == top.cap {
            let r = top.rows@[top.cap - 1] as int;
            assert(tsel(*top)[top.cap - 1] == r);
            assert(s.contains(r));
        }
    }
    if has && (top.k < top.cap || sa > top.vals[top.cap - 1]) {
        if nation_of(c, a, Ghost(sv)).is_some() {
            proof {
                assert(is_group(sv, dlo, dhi, a as int));
                assert(!s.contains(a as int)) by {
                    if s.contains(a as int) { assert(grange(sv, dlo, dhi, lo, a as int).contains(a as int)); }
                }
            }
            top_offer(top, a, sa, Ghost(s), Ghost(vf));
            proof { s1 = s.push(a as int); }
        }
    }
    proof {
        let g0 = grange(sv, dlo, dhi, lo, a as int);
        let g1 = grange(sv, dlo, dhi, lo, a + 1);
        assert forall|y: int| #[trigger] s1.contains(y) implies g1.contains(y) by {
            if s1 != s0 { vstd::seq_lib::lemma_seq_contains_after_push(s0, a as int, y); }
            if y != a as int { assert(s0.contains(y)); assert(g0.contains(y)); }
        }
        assert forall|y: int| #[trigger] g1.contains(y) && !s1.contains(y)
            implies top.k == top.cap && vf(y) <= top.vals@[top.cap - 1] by {
            if s1 != s0 { vstd::seq_lib::lemma_seq_contains_after_push(s0, a as int, y); }
            if y == a as int {
                assert(is_group(sv, dlo, dhi, y));
                assert(s1 == s0);
                assert(t0.k == t0.cap);
            } else {
                assert(g0.contains(y));
                assert(!s0.contains(y));
                assert(t0.k == t0.cap && vf(y) <= t0.vals@[t0.cap - 1]);
            }
        }
    }
    Ghost(s1)
}

/// The customer scan over at most `workers` row ranges of about 4096 rows or more, then the merge of their lists;
/// `None` when a weight left `i128`.
pub fn run_custs(c: &Cols, aggs: Vec<AggPart>, sg: Vec<usize>, Ghost(lsr): Ghost<Seq<int>>, nt: usize, psh: u64, pmask: u64,
    workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (g: Option<Top>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, 1 <= c.nc < 0x8000_0000,
        aggs_ok(sv, c.dlo as int, c.dhi as int, aggs@, sg@, lsr, nt as int, psh, pmask),
        keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures g matches Some(t) ==> fast_ok(t, sv, c.dlo as int, c.dhi as int),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let nc = c.nc;
    let arc = Arc::new(aggs);
    let sarc = Arc::new(sg);
    let nr = (nc + 4095) / 4096;
    let np = if workers < nr { workers } else { nr };
    proof { assert(1 <= np <= 128); }
    let mut tasks: Vec<CTask> = Vec::with_capacity(np);
    let ghost mut cr: Seq<int> = seq![0int];
    proof { crate::agent::hpath::lemma_rbound(0, nc as int, np as int); }
    let mut q: usize = 0;
    while q < np
        invariant
            cols_ok(*c, sv), nc == c.nc, 1 <= nc < 0x8000_0000, 1 <= np <= 128, q <= np, tasks@.len() == q,
            cr.len() == q + 1, cr[0] == 0, (*arc)@ == aggs@, (*sarc)@ == sg@, aggs_ok(sv, dlo, dhi, aggs@, sg@, lsr, nt as int, psh, pmask),
            keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
            dlo == c.dlo, dhi == c.dhi,
            forall|w: int| 0 <= w <= q ==> #[trigger] cr[w] == rbound(w, nc as int, np as int),
            forall|w: int| 0 <= w < q ==> (#[trigger] tasks@[w]).pre() && tasks@[w].sv@ == sv && tasks@[w].c == *c
                && tasks@[w].lo == cr[w] && tasks@[w].hi == cr[w + 1],
        decreases np - q,
    {
        proof {
            crate::agent::hpath::lemma_rbound(q as int, nc as int, np as int);
            assert((q + 1) * nc <= 128 * 0x8000_0000) by (nonlinear_arith) requires q + 1 <= np, np <= 128, nc < 0x8000_0000;
            assert(q * nc <= (q + 1) * nc) by (nonlinear_arith) requires nc >= 0;
        }
        let lo = ((q as u64) * (nc as u64) / (np as u64)) as usize;
        let hi = (((q + 1) as u64) * (nc as u64) / (np as u64)) as usize;
        tasks.push(CTask { c: *c, aggs: arc.clone(), sg: sarc.clone(), lsr: Ghost(lsr), nt, psh, pmask, lo, hi, sv: Ghost(sv) });
        proof { cr = cr.push(hi as int); }
        q = q + 1;
    }
    let ghost tv = tasks@;
    let couts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let mut w: usize = 0;
    while w < np
        invariant w <= np, couts@.len() == np, forall|v: int| 0 <= v < w ==> (#[trigger] couts@[v]).ok,
        decreases np - w,
    {
        if !couts[w].ok {
            return None;
        }
        w = w + 1;
    }
    let ghost co = couts@;
    proof {
        assert forall|w: int| 0 <= w < np implies #[trigger] cr[w] <= cr[w + 1] by {
            crate::agent::hpath::lemma_rbound(w, nc as int, np as int);
        }
        crate::agent::hpath::lemma_rbound((np - 1) as int, nc as int, np as int);
        assert forall|w: int| 0 <= w < np implies part_ok(sv, dlo, dhi, #[trigger] co[w], cr[w], cr[w + 1]) by {
            assert(tv[w].post(co[w]));
            assert(co[w].ok);
        }
    }
    let g = merge_tops(&couts, np, Ghost(cr), Ghost(sv), Ghost(dlo), Ghost(dhi));
    proof {
        assert forall|a: int| #[trigger] is_group(sv, dlo, dhi, a) implies ctabs(sv, dlo, dhi, a) <= i128_max() by {
            let v = lemma_find_range(cr, np as int, a);
            assert(tv[v].post(co[v]));
            assert(co[v].ok);
        }
        crate::agent::plan::lemma_grange_glist(sv, dlo, dhi, nc as int);
    }
    Some(g)
}

} // verus!
