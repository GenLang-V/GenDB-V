//! The merge marks of Q4 (`RunTask`): for `lineitem` believed in key order, the window keys split by key ranges.
//!
//! The planner takes splitter keys from `lineitem` at the starts of equal row chunks and from the quantiles of a
//! sample of the window keys (`PMap` with `hash == false`), so a partition has a bounded share of both. `RunTask` `p`
//! finds its stretch of `lineitem` (the lower bounds of its two splitters: on sorted keys the runs of its keys lie
//! there), gathers the window keys of partition `p` from every `PartTask`, orders them by key (`key_order`, a speed-up
//! only), walks them with the run search from the end of the previous run (`run_start`), and sets the found bit of
//! each entry; it also checks the adjacent pairs of its stretch while the walk has them cached. The planner checks
//! that the stretches chain from row 0 to the end. Every entry must have been
//! set (`ok`), so the order needs no proof. On sorted keys each run is complete (`lemma_run`): with every chunk checked,
//! the bits are the `has` bits of the keys (`rmark_ok`), the same claim as the hash path's `MarkTask`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::cols::*;
use crate::agent::task::*;
use crate::agent::keytab::*;

verus! {

/// Entry numbers `0..n` ordered by their keys (a bottom-up merge sort); only the bounds are claimed.
pub fn key_order(ks: &Vec<i64>) -> (ord: Vec<usize>)
    ensures
        ord@.len() == ks@.len(),
        forall|i: int| 0 <= i < ord@.len() ==> #[trigger] ord@[i] < ks@.len(),
{
    let n = ks.len();
    let mut src: Vec<usize> = Vec::new();
    let mut g: usize = 0;
    while g < n
        invariant
            n == ks@.len(),
            g <= n,
            src@.len() == g,
            forall|x: int| 0 <= x < g ==> #[trigger] src@[x] < n,
        decreases n - g,
    {
        src.push(g);
        g = g + 1;
    }
    let mut dst: Vec<usize> = vec![0usize; n];
    let mut wd: usize = 1;
    while wd < n
        invariant
            n == ks@.len(),
            src@.len() == n,
            dst@.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
            forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
            wd >= 1,
        decreases n - wd,
    {
        let mut lo: usize = 0;
        while lo < n
            invariant
                n == ks@.len(),
                src@.len() == n,
                dst@.len() == n,
                forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
                forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
                wd >= 1,
                lo <= n,
            decreases n - lo,
        {
            let mid = if n - lo > wd { lo + wd } else { n };
            let hi = if n - mid > wd { mid + wd } else { n };
            let mut i = lo;
            let mut j = mid;
            let mut k = lo;
            while k < hi
                invariant
                    n == ks@.len(),
                    src@.len() == n,
                    dst@.len() == n,
                    forall|x: int| 0 <= x < n ==> #[trigger] src@[x] < n,
                    forall|x: int| 0 <= x < n ==> #[trigger] dst@[x] < n,
                    lo <= i <= mid,
                    mid <= j <= hi,
                    hi <= n,
                    k - lo == (i - lo) + (j - mid),
                decreases hi - k,
            {
                let take_i = if i < mid {
                    if j < hi { ks[src[i]] <= ks[src[j]] } else { true }
                } else {
                    false
                };
                if take_i {
                    dst.set(k, src[i]);
                    i = i + 1;
                } else {
                    dst.set(k, src[j]);
                    j = j + 1;
                }
                k = k + 1;
            }
            lo = hi;
        }
        let t = src;
        src = dst;
        dst = t;
        wd = if wd > n / 2 { n } else { wd * 2 };
    }
    src
}

/// The merge marks of partition `p`: when `ok`, the found bit of entry `j` of `PartTask` `t`'s keys of `p` is whether
/// that key has a late row (on sorted keys).
pub open spec fn rmark_ok(l: LCols, parts: Seq<POut>, p: int, found: Seq<Vec<bool>>, ok: bool) -> bool {
    ok ==> {
        &&& found.len() == parts.len()
        &&& forall|t: int| 0 <= t < parts.len() ==> #[trigger] found_ok(l, found[t]@, parts[t].keys@[p]@)
    }
}

pub struct RMark {
    pub found: Vec<Vec<bool>>,
    pub ok: bool,
    pub chk: bool,
    pub clo: usize,
    pub chi: usize,
}

/// The merge marks of partition `p` (keys from splitter `p - 1` up to splitter `p`) and the check of the pairs of its
/// `lineitem` stretch `[clo, chunk_end(chi))`, from the lower bound of splitter `p - 1` (or row 0) to that of splitter
/// `p` (or the end): on sorted keys the runs of its keys lie there.
pub struct RunTask {
    pub l: LCols,
    pub parts: Arc<Vec<POut>>,
    pub spl: Arc<Vec<i64>>,
    pub p: usize,
}

/// Entry `g` of the gathered keys is entry `oj[g]` of `PartTask` `ot[g]`'s keys of `p`.
pub open spec fn gathered(parts: Seq<POut>, p: int, ks: Seq<i64>, ot: Seq<usize>, oj: Seq<usize>, nt: int) -> bool {
    &&& ks.len() == ot.len()
    &&& ks.len() == oj.len()
    &&& forall|g: int| 0 <= g < ks.len() ==> {
            &&& (#[trigger] ot[g]) < nt
            &&& oj[g] < parts[ot[g] as int].keys@[p]@.len()
            &&& ks[g] == parts[ot[g] as int].keys@[p]@[oj[g] as int]
        }
}

/// Every set bit is the `has` bit of its key (on sorted keys).
pub open spec fn bits_ok(l: LCols, parts: Seq<POut>, p: int, found: Seq<Vec<bool>>, set: Seq<Vec<bool>>) -> bool {
    &&& found.len() == parts.len()
    &&& set.len() == parts.len()
    &&& forall|t: int| 0 <= t < parts.len() ==> (#[trigger] found[t])@.len() == parts[t].keys@[p]@.len()
            && set[t]@.len() == parts[t].keys@[p]@.len()
    &&& forall|t: int, j: int| 0 <= t < parts.len() && 0 <= j < set[t]@.len() && #[trigger] set[t]@[j] ==>
            (sorted(l) ==> found[t]@[j] == has(l, parts[t].keys@[p]@[j] as int))
}

impl WorkerTask for RunTask {
    type Output = RMark;

    open spec fn pre(&self) -> bool {
        &&& lcols_wf(self.l)
        &&& self.p <= (*self.spl)@.len()
        &&& forall|t: int| 0 <= t < (*self.parts)@.len() ==> self.p < (#[trigger] (*self.parts)@[t]).keys@.len()
    }

    open spec fn post(&self, out: RMark) -> bool {
        &&& out.chk ==> out.clo <= out.chi <= self.l.nl && pairs_ok(self.l, out.clo as int, chunk_end(self.l, out.chi as int))
        &&& sorted(self.l) ==> rmark_ok(self.l, (*self.parts)@, self.p as int, out.found@, out.ok)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: RMark) {
        let l = self.l;
        let parts = &*self.parts;
        let spl = &*self.spl;
        let p = self.p;
        let nl = l.nl;
        let a = if p == 0 { 0 } else { lower_bound(&l, spl[p - 1], 0) };
        let b = if p == spl.len() { nl } else { lower_bound(&l, spl[p], 0) };
        if a > b {
            return RMark { found: Vec::new(), ok: false, chk: false, clo: a, chi: a };
        }
        let clo = a;
        let chi = b;
        let nt = parts.len();
        let ghost pv = parts@;
        // Gather the keys of partition `p` with their places.
        let mut ks: Vec<i64> = Vec::new();
        let mut ot: Vec<usize> = Vec::new();
        let mut oj: Vec<usize> = Vec::new();
        let mut found: Vec<Vec<bool>> = Vec::new();
        let mut set: Vec<Vec<bool>> = Vec::new();
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == pv.len(),
                pv == parts@,
                t <= nt,
                forall|x: int| 0 <= x < pv.len() ==> p < (#[trigger] pv[x]).keys@.len(),
                gathered(pv, p as int, ks@, ot@, oj@, t as int),
                found@.len() == t,
                set@.len() == t,
                forall|x: int| 0 <= x < t ==> (#[trigger] found@[x])@.len() == pv[x].keys@[p as int]@.len()
                    && set@[x]@.len() == pv[x].keys@[p as int]@.len()
                    && forall|j: int| 0 <= j < set@[x]@.len() ==> !set@[x]@[j],
            decreases nt - t,
        {
            let v = &parts[t].keys[p];
            let m = v.len();
            let mut j: usize = 0;
            while j < m
                invariant
                    nt == pv.len(),
                    pv == parts@,
                    t < nt,
                    *v == pv[t as int].keys@[p as int],
                    m == v@.len(),
                    j <= m,
                    gathered(pv, p as int, ks@, ot@, oj@, t + 1),
                decreases m - j,
            {
                let ghost (k0, t0, j0) = (ks@, ot@, oj@);
                ks.push(v[j]);
                ot.push(t);
                oj.push(j);
                proof {
                    assert forall|g: int| 0 <= g < ks@.len() implies {
                        &&& (#[trigger] ot@[g]) < t + 1
                        &&& oj@[g] < pv[ot@[g] as int].keys@[p as int]@.len()
                        &&& ks@[g] == pv[ot@[g] as int].keys@[p as int]@[oj@[g] as int]
                    } by {
                        if g < k0.len() {
                            assert(ks@[g] == k0[g] && ot@[g] == t0[g] && oj@[g] == j0[g]);
                        }
                    }
                }
                j = j + 1;
            }
            let ghost (f0, s0) = (found@, set@);
            found.push(vec![false; m]);
            set.push(vec![false; m]);
            proof {
                assert forall|x: int| 0 <= x < t + 1 implies (#[trigger] found@[x])@.len() == pv[x].keys@[p as int]@.len()
                    && set@[x]@.len() == pv[x].keys@[p as int]@.len()
                    && forall|j: int| 0 <= j < set@[x]@.len() ==> !set@[x]@[j] by {
                    if x < t {
                        assert(found@[x] == f0[x] && set@[x] == s0[x]);
                    }
                }
            }
            t = t + 1;
        }
        proof {
            assert(bits_ok(l, pv, p as int, found@, set@));
        }
        let ord = key_order(&ks);
        let n = ks.len();
        // The walk: the hint `h` is the end of the previous run; the pairs of `[clo, chk)` are checked.
        let mut h: usize = clo;
        let mut chk: usize = clo;
        let mut bad: u64 = 0;
        proof {
            assert forall|j: int| clo < j < clo implies #[trigger] pair_ok(l, j) by {}
        }
        let mut i: usize = 0;
        while i < n
            invariant
                lcols_wf(l),
                nl == l.nl,
                nt == pv.len(),
                pv == parts@,
                n == ks@.len(),
                ord@.len() == n,
                forall|x: int| 0 <= x < n ==> #[trigger] ord@[x] < n,
                gathered(pv, p as int, ks@, ot@, oj@, nt as int),
                bits_ok(l, pv, p as int, found@, set@),
                h <= nl,
                clo <= chk <= chi <= nl,
                bad == 0 ==> pairs_ok(l, clo as int, chk as int),
                i <= n,
            decreases n - i,
        {
            let g = ord[i];
            let k = ks[g];
            let tt = ot[g];
            let jj = oj[g];
            let s = run_start(&l, k, h, nl);
            let e = run_end(&l, k, s);
            proof {
                assert(run_ok(l, k as int, s as int, e as int));
            }
            let f = run_has_late(&l, Ghost(k as int), s, e);
            h = e;
            proof {
                assert(ot@[g as int] < nt && oj@[g as int] < pv[tt as int].keys@[p as int]@.len()
                    && ks@[g as int] == pv[tt as int].keys@[p as int]@[jj as int]);
                if sorted(l) {
                    lemma_run(l, k as int, s as int, e as int);
                }
            }
            let ghost (f0, s0) = (found@, set@);
            found[tt].set(jj, f);
            set[tt].set(jj, true);
            proof {
                assert(found@[tt as int]@ == f0[tt as int]@.update(jj as int, f));
                assert(set@[tt as int]@ == s0[tt as int]@.update(jj as int, true));
                assert forall|x: int| 0 <= x < pv.len() && x != tt implies found@[x] == f0[x] && set@[x] == s0[x] by {}
                assert forall|x: int, y: int| 0 <= x < pv.len() && 0 <= y < set@[x]@.len() && #[trigger] set@[x]@[y] implies
                    (sorted(l) ==> found@[x]@[y] == has(l, pv[x].keys@[p as int]@[y] as int)) by {
                    if x != tt || y != jj {
                        assert(s0[x]@[y]);
                    }
                }
                assert forall|x: int| 0 <= x < pv.len() implies (#[trigger] found@[x])@.len() == pv[x].keys@[p as int]@.len()
                    && set@[x]@.len() == pv[x].keys@[p as int]@.len() by {
                    assert(f0[x]@.len() == pv[x].keys@[p as int]@.len());
                }
            }
            // The pairs walked so far, checked in stretches of at least 4096 rows (a short check per key costs
            // more than its rows).
            let c1 = if h < chi { h } else { chi };
            if c1 > chk && c1 - chk >= 4096 {
                bad = check_pairs(&l, clo, chk, c1, bad);
                chk = c1;
            }
            i = i + 1;
        }
        let end = if chi < nl { chi + 1 } else { nl };
        if end > chk {
            bad = check_pairs(&l, clo, chk, end, bad);
        }
        proof {
            if bad == 0 && end <= chk {
                assert(chk == end);
            }
        }
        // Every entry set: then the bits are the `has` bits.
        let mut ok = true;
        let mut t: usize = 0;
        while t < nt
            invariant
                nt == pv.len(),
                nt == set@.len(),
                bits_ok(l, pv, p as int, found@, set@),
                t <= nt,
                ok ==> forall|x: int, y: int| 0 <= x < t && 0 <= y < set@[x]@.len() ==> #[trigger] set@[x]@[y],
            decreases nt - t,
        {
            let m = set[t].len();
            let mut j: usize = 0;
            while j < m
                invariant
                    nt == pv.len(),
                    nt == set@.len(),
                    t < nt,
                    m == set@[t as int]@.len(),
                    j <= m,
                    ok ==> forall|x: int, y: int| 0 <= x < t && 0 <= y < set@[x]@.len() ==> #[trigger] set@[x]@[y],
                    ok ==> forall|y: int| 0 <= y < j ==> #[trigger] set@[t as int]@[y],
                decreases m - j,
            {
                if !set[t][j] {
                    ok = false;
                }
                j = j + 1;
            }
            proof {
                if ok {
                    assert forall|x: int, y: int| 0 <= x < t + 1 && 0 <= y < set@[x]@.len() implies #[trigger] set@[x]@[y] by {
                        if x == t {
                            assert(set@[t as int]@[y]);
                        }
                    }
                }
            }
            t = t + 1;
        }
        proof {
            if sorted(l) && ok {
                assert forall|x: int| 0 <= x < pv.len() implies #[trigger] found_ok(l, found@[x]@, pv[x].keys@[p as int]@) by {
                    assert forall|y: int| 0 <= y < found@[x]@.len() implies (#[trigger] found@[x]@[y]) == has(l, pv[x].keys@[p as int]@[y] as int) by {
                        assert(set@[x]@[y]);
                    }
                }
            }
        }
        RMark { found, ok, chk: bad == 0, clo, chi }
    }
}

} // verus!
