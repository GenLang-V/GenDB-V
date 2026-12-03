//! Merging ascending runs of `u64` values in rounds of parallel tasks: run `k` holds the values of the range `rg[k]`
//! of a ghost sequence `full` (as a multiset); each round merges adjacent runs pairwise (`MergeU64Task`), until one
//! ascending run holds the multiset of `full`.
use vstd::prelude::*;
use crate::agent::common::sort_u64::{asc, merge_ranges, sort_u64};
use std::sync::Arc;
use vstd::multiset::Multiset;
use crate::agent::common::split::{covers, lemma_in_bounds};
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};

verus! {

/// Run `k` is ascending and holds the values of `full[rg[k].0 .. rg[k].1]`; the ranges cover `0..n`.
pub open spec fn runs_of(full: Seq<u64>, runs: Seq<Vec<u64>>, rg: Seq<(usize, usize)>, n: int) -> bool {
    &&& covers(rg, n) && runs.len() == rg.len() && full.len() == n
    &&& forall|k: int| 0 <= k < runs.len() ==> asc((#[trigger] runs[k])@) && runs[k]@.len() == rg[k].1 - rg[k].0
        && runs[k]@.to_multiset() == full.subrange(rg[k].0 as int, rg[k].1 as int).to_multiset()
}

/// Merges the runs of `full[lo .. mid]` and `full[mid .. hi]`.
pub struct MergeU64Task {
    pub lo: usize,
    pub mid: usize,
    pub hi: usize,
    pub x: Vec<u64>,
    pub y: Vec<u64>,
    pub full: Ghost<Seq<u64>>,
}

impl WorkerTask for MergeU64Task {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.mid <= self.hi <= self.full@.len()
        &&& asc(self.x@) && self.x@.len() == self.mid - self.lo
        &&& self.x@.to_multiset() == self.full@.subrange(self.lo as int, self.mid as int).to_multiset()
        &&& asc(self.y@) && self.y@.len() == self.hi - self.mid
        &&& self.y@.to_multiset() == self.full@.subrange(self.mid as int, self.hi as int).to_multiset()
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& asc(out@) && out@.len() == self.hi - self.lo
        &&& out@.to_multiset() == self.full@.subrange(self.lo as int, self.hi as int).to_multiset()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let MergeU64Task { lo, mid, hi, x, y, full } = self;
        let ghost f = full@;
        let nx = x.len();
        let ny = y.len();
        let mut o = vec![0u64; hi - lo];
        proof {
            assert(x@.subrange(0, nx as int) =~= x@);
            assert(y@.subrange(0, ny as int) =~= y@);
        }
        merge_ranges(&x, 0, nx, &y, 0, ny, &mut o, 0);
        proof {
            assert(o@.subrange(0, (hi - lo) as int) =~= o@);
            assert(f.subrange(lo as int, hi as int) =~= f.subrange(lo as int, mid as int) + f.subrange(mid as int, hi as int));
            vstd::seq_lib::lemma_multiset_commutative(f.subrange(lo as int, mid as int), f.subrange(mid as int, hi as int));
        }
        o
    }
}

/// One ascending run with the values of `full`, from runs of its ranges.
pub fn merge_runs(runs: Vec<Vec<u64>>, rg: Vec<(usize, usize)>, Ghost(full): Ghost<Seq<u64>>, Ghost(n): Ghost<int>,
    dispatch: &mut Dispatch) -> (r: Vec<u64>)
    requires runs_of(full, runs@, rg@, n),
    ensures asc(r@), r@.to_multiset() == full.to_multiset(),
{
    let mut runs = runs;
    let mut rg = rg;
    while runs.len() > 1
        invariant runs_of(full, runs@, rg@, n),
        decreases runs@.len(),
    {
        let nr = runs.len();
        let ghost rv = runs@;
        let ghost gv = rg@;
        let mut mt: Vec<MergeU64Task> = Vec::new();
        let mut nrg: Vec<(usize, usize)> = Vec::new();
        let mut u: usize = 0;
        while runs.len() >= 2
            invariant
                runs_of(full, rv, gv, n), nr == rv.len(), 2 * u <= nr, runs@ == rv.skip(2 * u as int), rg@ == gv,
                mt@.len() == u, nrg@.len() == u,
                forall|q: int| 0 <= q < u ==> (#[trigger] mt@[q]).pre() && mt@[q].full@ == full
                    && mt@[q].lo == nrg@[q].0 && mt@[q].hi == nrg@[q].1,
                forall|q: int| 0 <= q < u ==> (#[trigger] nrg@[q]).0 == gv[2 * q].0 && nrg@[q].1 == gv[2 * q + 1].1,
            decreases runs@.len(),
        {
            proof {
                assert(runs@[0] == rv[2 * u as int] && runs@[1] == rv[2 * u + 1]);
                lemma_in_bounds(gv, n, 2 * u as int);
                lemma_in_bounds(gv, n, 2 * u + 1);
                assert(gv[2 * u as int].1 == gv[2 * u + 1].0);
            }
            let x = runs.remove(0);
            let y = runs.remove(0);
            proof { assert(runs@ =~= rv.skip(2 * u + 2)); }
            let lo = rg[2 * u].0;
            let mid = rg[2 * u].1;
            let hi = rg[2 * u + 1].1;
            mt.push(MergeU64Task { lo, mid, hi, x, y, full: Ghost(full) });
            nrg.push((lo, hi));
            u = u + 1;
        }
        let ghost mv = mt@;
        let mut outs = match fork_join(dispatch, mt) {
            Ok(o) => o,
            Err(_) => { return Vec::new(); },
        };
        if runs.len() == 1 {
            proof { assert(2 * u + 1 == nr); assert(runs@[0] == rv[nr - 1]); }
            let last = runs.remove(0);
            outs.push(last);
            nrg.push(rg[nr - 1]);
        }
        proof {
            assert(nr == 2 * u || nr == 2 * u + 1);
            assert forall|q: int| 0 <= q < nrg@.len() - 1 implies (#[trigger] nrg@[q]).1 == nrg@[q + 1].0 by {
                assert(gv[2 * q + 1].1 == gv[2 * q + 2].0);
            }
            assert forall|q: int| 0 <= q < nrg@.len() implies (#[trigger] nrg@[q]).0 < nrg@[q].1 by {
                if q < u {
                    lemma_in_bounds(gv, n, 2 * q);
                    lemma_in_bounds(gv, n, 2 * q + 1);
                    assert(gv[2 * q].1 == gv[2 * q + 1].0);
                } else {
                    lemma_in_bounds(gv, n, nr - 1);
                }
            }
            assert(covers(nrg@, n));
            assert forall|k: int| 0 <= k < outs@.len() implies asc((#[trigger] outs@[k])@) && outs@[k]@.len() == nrg@[k].1 - nrg@[k].0
                && outs@[k]@.to_multiset() == full.subrange(nrg@[k].0 as int, nrg@[k].1 as int).to_multiset() by {
                if k < u { assert(mv[k].post(outs@[k])); }
            }
        }
        runs = outs;
        rg = nrg;
    }
    proof {
        assert(runs@.len() == 1);
        assert(rg@[0].0 == 0 && rg@[0].1 == n);
        assert(full.subrange(0, n) =~= full);
    }
    let r = runs.remove(0);
    r
}

// ------------------------------------------------------------------------------------------------ merge by splitters

/// Value `v` falls in piece `j` of the splitters `sp`: at least `sp[j - 1]` (from piece 1 on), below `sp[j]` (up to
/// the last piece).
pub open spec fn in_vpiece(sp: Seq<u64>, j: int, v: u64) -> bool {
    &&& (j == 0 || sp[j - 1] <= v)
    &&& (j == sp.len() || v < sp[j])
}

pub open spec fn vpiece_f(sp: Seq<u64>, j: int) -> spec_fn(u64) -> bool {
    |v: u64| in_vpiece(sp, j, v)
}

/// Values below `sp[j]` (all values from the last piece on).
pub open spec fn below_f(sp: Seq<u64>, j: int) -> spec_fn(u64) -> bool {
    |v: u64| j >= sp.len() || v < sp[j]
}

/// Splitters strictly increase.
pub open spec fn strict(sp: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < sp.len() ==> sp[i] < sp[j]
}

/// Lists of ranges `rg[k]` of `full`, ascending, holding the values of their range with `f`.
pub open spec fn vlists_in(full: Seq<u64>, lists: Seq<Vec<u64>>, rg: Seq<(usize, usize)>, n: int, f: spec_fn(u64) -> bool) -> bool {
    &&& covers(rg, n) && lists.len() == rg.len() && full.len() == n
    &&& forall|k: int| 0 <= k < lists.len() ==> asc((#[trigger] lists[k])@) && lists[k]@.len() <= rg[k].1 - rg[k].0
        && lists[k]@.to_multiset() == full.subrange(rg[k].0 as int, rg[k].1 as int).to_multiset().filter(f)
}

/// Filtering distributes over the sum of multisets.
proof fn lemma_filter_add(a: Multiset<u64>, b: Multiset<u64>, f: spec_fn(u64) -> bool)
    ensures a.add(b).filter(f) == a.filter(f).add(b.filter(f)),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(a.add(b).filter(f) =~= a.filter(f).add(b.filter(f)));
}

/// Merge of two ascending lists.
fn merge2(x: Vec<u64>, y: Vec<u64>, Ghost(bound): Ghost<int>) -> (o: Vec<u64>)
    requires asc(x@), asc(y@), x@.len() + y@.len() <= bound <= usize::MAX,
    ensures asc(o@), o@.len() == x@.len() + y@.len(), o@.to_multiset() == x@.to_multiset().add(y@.to_multiset()),
{
    let nx = x.len();
    let ny = y.len();
    let mut o = vec![0u64; nx + ny];
    proof {
        assert(x@.subrange(0, nx as int) =~= x@);
        assert(y@.subrange(0, ny as int) =~= y@);
    }
    merge_ranges(&x, 0, nx, &y, 0, ny, &mut o, 0);
    proof { assert(o@.subrange(0, (nx + ny) as int) =~= o@); }
    o
}

/// The first index of the ascending `run` whose value is at least `s`.
fn vcut(run: &Vec<u64>, s: u64) -> (c: usize)
    requires asc(run@),
    ensures
        c <= run@.len(),
        forall|p: int| 0 <= p < c ==> #[trigger] run@[p] < s,
        forall|p: int| c <= p < run@.len() ==> #[trigger] run@[p] >= s,
{
    let mut lo: usize = 0;
    let mut hi: usize = run.len();
    while lo < hi
        invariant
            asc(run@), lo <= hi <= run@.len(),
            forall|p: int| 0 <= p < lo ==> #[trigger] run@[p] < s,
            forall|p: int| hi <= p < run@.len() ==> #[trigger] run@[p] >= s,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if run[mid] < s {
            proof {
                assert forall|p: int| 0 <= p < mid + 1 implies #[trigger] run@[p] < s by {
                    if p < mid { assert(run@[p] <= run@[mid as int]); }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|p: int| mid <= p < run@.len() implies #[trigger] run@[p] >= s by {
                    if p > mid { assert(run@[mid as int] <= run@[p]); }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// A copy of `v[lo..hi]`.
fn copy_vpart(v: &Vec<u64>, lo: usize, hi: usize) -> (r: Vec<u64>)
    requires lo <= hi <= v@.len(),
    ensures r@ == v@.subrange(lo as int, hi as int),
{
    let (_, t) = v.as_slice().split_at(lo);
    let (s, _) = t.split_at(hi - lo);
    let mut r: Vec<u64> = Vec::new();
    r.extend_from_slice(s);
    proof {
        assert forall|p: int| 0 <= p < r@.len() implies #[trigger] r@[p] == v@.subrange(lo as int, hi as int)[p] by {
            assert(vstd::pervasive::cloned(s@[p], r@[p]));
            assert(s@[p] == t@[p] && t@[p] == v@[lo + p]);
        }
        assert(r@ =~= v@.subrange(lo as int, hi as int));
    }
    r
}

/// The slice `lo..hi` of an ascending run holds exactly its values with `f`, when `f` holds inside and fails outside.
proof fn lemma_slice_filter(r: Seq<u64>, lo: int, hi: int, f: spec_fn(u64) -> bool)
    requires
        0 <= lo <= hi <= r.len(),
        forall|p: int| lo <= p < hi ==> f(#[trigger] r[p]),
        forall|p: int| 0 <= p < lo ==> !f(#[trigger] r[p]),
        forall|p: int| hi <= p < r.len() ==> !f(#[trigger] r[p]),
    ensures r.subrange(lo, hi).to_multiset() == r.to_multiset().filter(f),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    let a = r.subrange(0, lo);
    let b = r.subrange(lo, hi);
    let c = r.subrange(hi, r.len() as int);
    assert(r =~= a + b + c);
    vstd::seq_lib::lemma_multiset_commutative(a + b, c);
    vstd::seq_lib::lemma_multiset_commutative(a, b);
    assert forall|v: u64| #[trigger] b.to_multiset().count(v) == r.to_multiset().filter(f).count(v) by {
        if f(v) {
            if a.contains(v) { let p = choose|p: int| 0 <= p < a.len() && a[p] == v; assert(a[p] == r[p]); }
            if c.contains(v) { let p = choose|p: int| 0 <= p < c.len() && c[p] == v; assert(c[p] == r[hi + p]); }
            assert(a.to_multiset().count(v) == 0);
            assert(c.to_multiset().count(v) == 0);
        } else {
            if b.contains(v) { let p = choose|p: int| 0 <= p < b.len() && b[p] == v; assert(b[p] == r[lo + p]); }
            assert(b.to_multiset().count(v) == 0);
        }
    }
    assert(b.to_multiset() =~= r.to_multiset().filter(f));
}

/// One round: adjacent lists merged pairwise (an odd last list kept).
fn vmerge_round(runs: Vec<Vec<u64>>, rg: &Vec<(usize, usize)>, Ghost(full): Ghost<Seq<u64>>, Ghost(n): Ghost<int>,
    Ghost(f): Ghost<spec_fn(u64) -> bool>) -> (r: (Vec<Vec<u64>>, Vec<(usize, usize)>))
    requires vlists_in(full, runs@, rg@, n, f), runs@.len() > 1, n <= usize::MAX,
    ensures vlists_in(full, r.0@, r.1@, n, f), r.0@.len() < runs@.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let nr = runs.len();
    let ghost rv = runs@;
    let ghost gv = rg@;
    let mut runs = runs;
    let mut outs: Vec<Vec<u64>> = Vec::new();
    let mut nrg: Vec<(usize, usize)> = Vec::new();
    let mut u: usize = 0;
    while runs.len() >= 2
        invariant
            vlists_in(full, rv, gv, n, f), n <= usize::MAX,
            nr == rv.len(), 2 * u <= nr, runs@ == rv.skip(2 * u as int), outs@.len() == u, nrg@.len() == u, rg@ == gv,
            forall|q: int| 0 <= q < u ==> asc((#[trigger] outs@[q])@) && outs@[q]@.len() <= nrg@[q].1 - nrg@[q].0
                && outs@[q]@.to_multiset() == full.subrange(nrg@[q].0 as int, nrg@[q].1 as int).to_multiset().filter(f),
            forall|q: int| 0 <= q < u ==> (#[trigger] nrg@[q]).0 == gv[2 * q].0 && nrg@[q].1 == gv[2 * q + 1].1,
        decreases runs@.len(),
    {
        let ghost r0 = runs@;
        proof {
            assert(r0[0] == rv[2 * u as int] && r0[1] == rv[2 * u + 1]);
            lemma_in_bounds(gv, n, 2 * u as int);
            lemma_in_bounds(gv, n, 2 * u + 1);
            assert(gv[2 * u as int].1 == gv[2 * u + 1].0);
        }
        let x = runs.remove(0);
        let y = runs.remove(0);
        proof { assert(runs@ =~= rv.skip(2 * u + 2)); }
        let lo = rg[2 * u].0;
        let mid = rg[2 * u].1;
        let hi = rg[2 * u + 1].1;
        let z = merge2(x, y, Ghost(n));
        proof {
            let (fa, fb) = (full.subrange(lo as int, mid as int), full.subrange(mid as int, hi as int));
            assert(full.subrange(lo as int, hi as int) =~= fa + fb);
            vstd::seq_lib::lemma_multiset_commutative(fa, fb);
            lemma_filter_add(fa.to_multiset(), fb.to_multiset(), f);
        }
        outs.push(z);
        nrg.push((lo, hi));
        u = u + 1;
    }
    if runs.len() == 1 {
        proof { assert(2 * u + 1 == nr); assert(runs@[0] == rv[nr - 1]); }
        let last = runs.remove(0);
        outs.push(last);
        nrg.push(rg[nr - 1]);
    }
    proof {
        assert(nr == 2 * u || nr == 2 * u + 1);
        assert forall|q: int| 0 <= q < nrg@.len() - 1 implies (#[trigger] nrg@[q]).1 == nrg@[q + 1].0 by {
            assert(gv[2 * q + 1].1 == gv[2 * q + 2].0);
        }
        assert forall|q: int| 0 <= q < nrg@.len() implies (#[trigger] nrg@[q]).0 < nrg@[q].1 by {
            if q < u {
                lemma_in_bounds(gv, n, 2 * q);
                lemma_in_bounds(gv, n, 2 * q + 1);
                assert(gv[2 * q].1 == gv[2 * q + 1].0);
            } else {
                lemma_in_bounds(gv, n, nr - 1);
            }
        }
        assert(covers(nrg@, n));
    }
    (outs, nrg)
}

/// Merges the slices of every run that fall in piece `j` of the splitters `sp`.
pub struct VPieceTask {
    pub j: usize,
    pub runs: Arc<Vec<Vec<u64>>>,
    pub rg: Arc<Vec<(usize, usize)>>,
    pub sp: Arc<Vec<u64>>,
    pub full: Ghost<Seq<u64>>,
    pub n: Ghost<int>,
}

impl WorkerTask for VPieceTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& runs_of(self.full@, self.runs@, self.rg@, self.n@) && self.n@ <= usize::MAX
        &&& self.j <= self.sp@.len()
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        &&& asc(out@) && out@.len() <= self.n@
        &&& out@.to_multiset() == self.full@.to_multiset().filter(vpiece_f(self.sp@, self.j as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 1)
    }

    fn run(self) -> (out: Vec<u64>) {
        let VPieceTask { j, runs, rg, sp, full, n } = self;
        let ghost (full, n) = (full@, n@);
        let ghost f = vpiece_f(sp@, j as int);
        let nr = runs.len();
        let mut lists: Vec<Vec<u64>> = Vec::new();
        let mut r: usize = 0;
        while r < nr
            invariant
                runs_of(full, runs@, rg@, n), n <= usize::MAX, nr == runs@.len(), r <= nr, lists@.len() == r,
                j <= sp@.len(), f == vpiece_f(sp@, j as int),
                forall|k: int| 0 <= k < r ==> asc((#[trigger] lists@[k])@) && lists@[k]@.len() <= rg@[k].1 - rg@[k].0
                    && lists@[k]@.to_multiset() == full.subrange(rg@[k].0 as int, rg@[k].1 as int).to_multiset().filter(f),
            decreases nr - r,
        {
            let run: &Vec<u64> = &runs[r];
            let len = run.len();
            proof { lemma_in_bounds(rg@, n, r as int); }
            let lo = if j == 0 { 0 } else { vcut(run, sp[j - 1]) };
            let hi0 = if j == sp.len() { len } else { vcut(run, sp[j]) };
            let hi = if hi0 < lo { lo } else { hi0 };
            let sl = copy_vpart(run, lo, hi);
            proof {
                let rs = run@;
                assert forall|p: int| lo <= p < hi implies f(#[trigger] rs[p]) by {
                    assert(in_vpiece(sp@, j as int, rs[p]));
                }
                assert forall|p: int| 0 <= p < lo implies !f(#[trigger] rs[p]) by {}
                assert forall|p: int| hi <= p < rs.len() implies !f(#[trigger] rs[p]) by {
                    if j < sp@.len() {
                        if p < hi0 { assert(rs[p] < sp@[j - 1]); }
                    }
                }
                lemma_slice_filter(rs, lo as int, hi as int, f);
                assert forall|p: int, q: int| 0 <= p < q < sl@.len() implies sl@[p] <= sl@[q] by {
                    assert(sl@[p] == rs[lo + p] && sl@[q] == rs[lo + q]);
                }
            }
            lists.push(sl);
            r = r + 1;
        }
        let mut lrg = copy_vranges(&rg);
        let mut lists = lists;
        proof { assert(vlists_in(full, lists@, lrg@, n, f)); }
        while lists.len() > 1
            invariant vlists_in(full, lists@, lrg@, n, f), n <= usize::MAX,
            decreases lists@.len(),
        {
            let (a, b) = vmerge_round(lists, &lrg, Ghost(full), Ghost(n), Ghost(f));
            lists = a;
            lrg = b;
        }
        proof {
            assert(lists@.len() == 1);
            assert(lrg@[0].0 == 0 && lrg@[0].1 == n);
            assert(full.subrange(0, n) =~= full);
        }
        lists.remove(0)
    }
}

/// A copy of a list of ranges.
fn copy_vranges(v: &Vec<(usize, usize)>) -> (r: Vec<(usize, usize)>)
    ensures r@ == v@,
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(r@ =~= v@.subrange(0, i + 1)); }
        i = i + 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

/// Strictly increasing splitters for `np` pieces: `k` samples of every run, sorted, then every `k`-th sample above the
/// previous splitter.
fn vsplitters(runs: &Vec<Vec<u64>>, k: usize, np: usize) -> (sp: Vec<u64>)
    requires k >= 1,
    ensures strict(sp@), sp@.len() < np || np < 2,
{
    let nr = runs.len();
    let mut s: Vec<u64> = Vec::new();
    let mut r: usize = 0;
    while r < nr
        invariant nr == runs@.len(), r <= nr, k >= 1,
        decreases nr - r,
    {
        let run = &runs[r];
        let len = run.len();
        let step = if len / k >= 1 { len / k } else { 1 };
        let mut p: usize = step / 2;
        while p < len
            invariant r < nr, nr == runs@.len(), run == runs@[r as int], len == run@.len(), step >= 1,
            decreases len - p,
        {
            s.push(run[p]);
            p = if step <= len - p { p + step } else { len };
        }
        r = r + 1;
    }
    let all = sort_u64(s);
    let mut sp: Vec<u64> = Vec::new();
    if np < 2 {
        return sp;
    }
    let na = all.len();
    let gap = if na / np >= 1 { na / np } else { 1 };
    let mut p: usize = gap;
    let mut c: usize = 1;
    while p < na && c < np
        invariant na == all@.len(), gap >= 1, strict(sp@), 1 <= c, sp@.len() < c, c <= np,
        decreases na - p,
    {
        let v = all[p];
        if sp.len() == 0 || sp[sp.len() - 1] < v {
            let ghost s0 = sp@;
            sp.push(v);
            proof {
                assert forall|i: int, j: int| 0 <= i < j < sp@.len() implies sp@[i] < sp@[j] by {
                    if j == s0.len() as int && i < j - 1 { assert(s0[i] < s0[j - 1]); }
                }
            }
        }
        c = c + 1;
        p = if gap <= na - p { p + gap } else { na };
    }
    sp
}

/// The pieces, one after the other: the values of `full`, ascending.
fn vconcat(pieces: Vec<Vec<u64>>, Ghost(full): Ghost<Seq<u64>>, Ghost(sp): Ghost<Seq<u64>>, Ghost(n): Ghost<int>) -> (r: Vec<u64>)
    requires
        strict(sp), pieces@.len() == sp.len() + 1, full.len() == n, n <= usize::MAX,
        forall|j: int| 0 <= j < pieces@.len() ==> asc((#[trigger] pieces@[j])@)
            && pieces@[j]@.to_multiset() == full.to_multiset().filter(vpiece_f(sp, j)),
    ensures asc(r@), r@.to_multiset() == full.to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::seq_lib::group_to_multiset_ensures;
    let ghost pv = pieces@;
    let ghost fm = full.to_multiset();
    let np = pieces.len();
    let mut pieces = pieces;
    let mut r: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    proof { assert(r@.to_multiset() =~= fm.filter(|v: u64| false)); }
    while j < np
        invariant
            np == pv.len(), np == sp.len() + 1, j <= np, pieces@ == pv.skip(j as int), strict(sp), fm == full.to_multiset(),
            forall|x: int| 0 <= x < pv.len() ==> asc((#[trigger] pv[x])@) && pv[x]@.to_multiset() == fm.filter(vpiece_f(sp, x)),
            asc(r@),
            j == 0 ==> r@.len() == 0,
            j > 0 ==> r@.to_multiset() == fm.filter(below_f(sp, j - 1)),
            j > 0 && j < np ==> forall|p: int| 0 <= p < r@.len() ==> #[trigger] r@[p] < sp[j - 1],
        decreases np - j,
    {
        let mut pc = pieces.remove(0);
        let ghost r0 = r@;
        let ghost c = pc@;
        proof {
            assert(pc == pv[j as int]);
            assert(pv.skip(j as int).remove(0) =~= pv.skip(j + 1));
        }
        r.append(&mut pc);
        proof {
            assert(r@ == r0 + c);
            vstd::seq_lib::lemma_multiset_commutative(r0, c);
            // Every value of the piece is in it.
            assert forall|p: int| 0 <= p < c.len() implies in_vpiece(sp, j as int, #[trigger] c[p]) by {
                assert(c.contains(c[p]));
                c.to_multiset_ensures();
                assert(c.to_multiset().count(c[p]) > 0);
                assert(fm.filter(vpiece_f(sp, j as int)).count(c[p]) > 0);
            }
            assert forall|p: int, q: int| 0 <= p < q < r@.len() implies r@[p] <= r@[q] by {
                if q < r0.len() {
                    assert(r@[p] == r0[p] && r@[q] == r0[q]);
                } else if p >= r0.len() {
                    assert(r@[p] == c[p - r0.len()] && r@[q] == c[q - r0.len()]);
                } else {
                    assert(r@[p] == r0[p] && r@[q] == c[q - r0.len()]);
                    assert(in_vpiece(sp, j as int, c[q - r0.len()]));
                }
            }
            if j == 0 {
                assert(r0 =~= Seq::<u64>::empty());
                assert(r@.to_multiset() =~= fm.filter(below_f(sp, 0)));
            } else {
                assert(r@.to_multiset() =~= fm.filter(below_f(sp, j as int))) by {
                    assert forall|v: u64| #[trigger] r@.to_multiset().count(v) == fm.filter(below_f(sp, j as int)).count(v) by {
                        if j < sp.len() && j >= 1 { assert(sp[j - 1] < sp[j as int]); }
                    }
                }
            }
            if j + 1 < np {
                assert forall|p: int| 0 <= p < r@.len() implies #[trigger] r@[p] < sp[j as int] by {
                    if p < r0.len() {
                        assert(r@[p] == r0[p]);
                        if j > 0 { assert(sp[j - 1] < sp[j as int]); }
                    } else {
                        assert(r@[p] == c[p - r0.len()]);
                        assert(in_vpiece(sp, j as int, c[p - r0.len()]));
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert(r@.to_multiset() =~= fm);
    }
    r
}

/// One ascending run with the values of `full`, from runs of its ranges: splitters from samples of the runs, then
/// one task per piece merges the slices of every run in it.
pub fn merge_runs_par(runs: Vec<Vec<u64>>, rg: Vec<(usize, usize)>, Ghost(full): Ghost<Seq<u64>>, Ghost(n): Ghost<int>,
    dispatch: &mut Dispatch) -> (r: Vec<u64>)
    requires runs_of(full, runs@, rg@, n), n <= usize::MAX,
    ensures asc(r@), r@.to_multiset() == full.to_multiset(),
{
    let np = runs.len();
    if np <= 2 {
        return merge_runs(runs, rg, Ghost(full), Ghost(n), dispatch);
    }
    // About four pieces per run, so that unequal pieces still spread over the workers.
    let npc = if np <= usize::MAX / 4 { 4 * np } else { np };
    let sp = vsplitters(&runs, 64, npc);
    let ghost spv = sp@;
    let runs = Arc::new(runs);
    let rga = Arc::new(rg);
    let sp = Arc::new(sp);
    let mut pt: Vec<VPieceTask> = Vec::new();
    let mut j: usize = 0;
    while j <= sp.len()
        invariant
            j <= sp@.len() + 1, sp@.len() < npc, pt@.len() == j, spv == sp@, runs_of(full, runs@, rga@, n), n <= usize::MAX,
            forall|x: int| 0 <= x < j ==> (#[trigger] pt@[x]).pre() && pt@[x].j == x && pt@[x].sp@ == spv
                && pt@[x].full@ == full && pt@[x].n@ == n,
        decreases sp@.len() + 1 - j,
    {
        pt.push(VPieceTask { j, runs: runs.clone(), rg: rga.clone(), sp: sp.clone(), full: Ghost(full), n: Ghost(n) });
        j = j + 1;
    }
    let ghost tv = pt@;
    let pieces = match fork_join(dispatch, pt) {
        Ok(o) => o,
        Err(_) => { return Vec::new(); },
    };
    proof {
        assert forall|x: int| 0 <= x < pieces@.len() implies asc((#[trigger] pieces@[x])@)
            && pieces@[x]@.to_multiset() == full.to_multiset().filter(vpiece_f(spv, x)) by {
            assert(tv[x].post(pieces@[x]));
        }
    }
    vconcat(pieces, Ghost(full), Ghost(spv), Ghost(n))
}

} // verus!
