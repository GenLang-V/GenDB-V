//! The tasks over `orders` row ranges.
//!
//! `JTask` (sorted path): walks its range in batches of `BATCH` rows: the window rows and their keys (`batch_window`);
//! for each, the run of its key in `l_orderkey` searched from the end of the previous run (`batch_runs_found`), and
//! whether the run has a late row; the found rows are counted per priority into a `GTab`. It also checks that the
//! adjacent pairs of its `lineitem` range `[clo, chunk_end(chi))` are in key order, batch by batch while the rows the
//! searches passed are cached. On sorted keys the runs are complete (`lemma_run`), so its table is the table of the
//! qualifying rows of its range; the planner uses the tables only when every range checked out.
//!
//! `HTask` (hash path): walks the window rows of `PartTask` `t` in order; the found bit of a row is entry `cur[p]` of
//! the `MarkTask` bits of its partition `p` for `t` (the `PartTask` listed the keys of each partition in row order).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;
use crate::agent::task::*;
use crate::agent::gtab::*;
use crate::agent::keytab::*;

verus! {

/// The length of `has_filter` is at most the length of its list.
pub proof fn lemma_has_filter_len(l: LCols, o: OCols, s: Seq<usize>)
    ensures has_filter(l, o, s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_has_filter_len(l, o, s.drop_last());
    }
}

/// The task facts of a `JTask`: on sorted keys its table is the table of the qualifying rows of its range; `ok` means
/// its `lineitem` pairs are in order.
pub open spec fn jtask_post(l: LCols, o: OCols, w: Win, olo: usize, ohi: usize, clo: usize, chi: usize, out: JOut) -> bool {
    &&& out.ok ==> pairs_ok(l, clo as int, chunk_end(l, chi as int))
    &&& sorted(l) ==> gt_ok(o, out.tab, q_list(l, o, w, olo as int, ohi as int))
}

pub struct JTask {
    pub l: LCols,
    pub o: OCols,
    pub w: Win,
    pub olo: usize,
    pub ohi: usize,
    pub clo: usize,
    pub chi: usize,
}

pub struct JOut {
    pub ok: bool,
    pub tab: GTab,
}

impl WorkerTask for JTask {
    type Output = JOut;

    open spec fn pre(&self) -> bool {
        &&& lcols_wf(self.l)
        &&& ocols_wf(self.o)
        &&& self.olo <= self.ohi <= self.o.no
        &&& self.clo <= self.chi <= self.l.nl
    }

    open spec fn post(&self, out: JOut) -> bool {
        jtask_post(self.l, self.o, self.w, self.olo, self.ohi, self.clo, self.chi, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: JOut) {
        let l = self.l;
        let o = self.o;
        let w = self.w;
        let olo = self.olo;
        let ohi = self.ohi;
        let clo = self.clo;
        let chi = self.chi;
        let nl = l.nl;
        let mut tab = gt_new(Ghost(o));
        let mut bi: Vec<usize> = vec![0usize; BATCH];
        let mut bk: Vec<i64> = vec![0i64; BATCH];
        let mut bf: Vec<usize> = vec![0usize; BATCH];
        let ghost mut gp: Seq<usize> = Seq::empty();
        // `p`: the run hint; `chk`: the pairs of `[clo, chk)` are checked (in order unless `bad > 0`).
        let mut p: usize = clo;
        let mut chk: usize = clo;
        let mut bad: u64 = 0;
        proof {
            assert(q_list(l, o, w, olo as int, olo as int) == Seq::<usize>::empty());
            assert forall|j: int| clo < j < clo implies #[trigger] pair_ok(l, j) by {}
        }
        let mut i0 = olo;
        while i0 < ohi
            invariant
                lcols_wf(l),
                ocols_wf(o),
                nl == l.nl,
                olo <= i0 <= ohi <= o.no,
                clo <= chi <= nl,
                bk@.len() == BATCH,
                bi@.len() == BATCH,
                bf@.len() == BATCH,
                p <= nl,
                clo <= chk <= chi,
                bad == 0 ==> pairs_ok(l, clo as int, chk as int),
                gt_ok(o, tab, gp),
                gp.len() <= i0 - olo,
                sorted(l) ==> gp == q_list(l, o, w, olo as int, i0 as int),
            decreases ohi - i0,
        {
            let i1 = if ohi - i0 > BATCH { i0 + BATCH } else { ohi };
            let nq = batch_window(&o, w, i0, i1, &mut bi, &mut bk);
            proof {
                lemma_win_list(o, w, i0 as int, i1 as int);
                let rows = bi@.subrange(0, nq as int);
                assert forall|q: int| 0 <= q < nq implies #[trigger] bk@[q] == o.okey@[bi@[q] as int] && bi@[q] < o.no by {
                    assert(bi@[q] == rows[q]);
                    assert(i0 <= win_list(o, w, i0 as int, i1 as int)[q] < i1);
                }
                assert(rows_ok(o, bi@, bk@, nq as int));
            }
            let nf = batch_runs_found(&l, &o, nl, nq, &bi, &bk, &mut bf, &mut p);
            // The pairs the runs of this batch passed inside the check range, while their rows are cached.
            let c1 = if p < chi { p } else { chi };
            if c1 > chk {
                bad = check_pairs(&l, clo, chk, c1, bad);
                chk = c1;
            }
            let ghost found = bf@.subrange(0, nf as int);
            proof {
                if sorted(l) {
                    lemma_q_list_filter(l, o, w, i0 as int, i1 as int);
                    lemma_q_list_split(l, o, w, olo as int, i0 as int, i1 as int);
                }
            }
            // The priority extents of the found rows first: independent loads, so their cache misses overlap.
            let mut ea: Vec<usize> = Vec::with_capacity(nf);
            let mut eb: Vec<usize> = Vec::with_capacity(nf);
            let mut f: usize = 0;
            while f < nf
                invariant
                    ocols_wf(o),
                    nf <= bf@.len(),
                    forall|x: int| 0 <= x < nf ==> #[trigger] bf@[x] < o.no,
                    f <= nf,
                    ea@.len() == f,
                    eb@.len() == f,
                    forall|x: int| 0 <= x < f ==> #[trigger] ea@[x] <= eb@[x] && eb@[x] <= o.pbytes@.len()
                        && o.pbytes@.subrange(ea@[x] as int, eb@[x] as int) == prio(o, bf@[x] as int),
                decreases nf - f,
            {
                let (a, b) = prio_extent(&o, bf[f]);
                ea.push(a);
                eb.push(b);
                f = f + 1;
            }
            let mut f: usize = 0;
            while f < nf
                invariant
                    ocols_wf(o),
                    ea@.len() == nf,
                    eb@.len() == nf,
                    forall|x: int| 0 <= x < nf ==> #[trigger] ea@[x] <= eb@[x] && eb@[x] <= o.pbytes@.len()
                        && o.pbytes@.subrange(ea@[x] as int, eb@[x] as int) == prio(o, bf@[x] as int),
                    nf <= bf@.len(),
                    nf <= i1 - i0,
                    forall|x: int| 0 <= x < nf ==> #[trigger] bf@[x] < o.no,
                    found == bf@.subrange(0, nf as int),
                    gp.len() <= i0 - olo,
                    i1 <= ohi,
                    f <= nf,
                    gt_ok(o, tab, gp + found.subrange(0, f as int)),
                decreases nf - f,
            {
                let r = bf[f];
                let a = ea[f];
                let b = eb[f];
                proof {
                    assert(ea@[f as int] <= eb@[f as int]);
                    assert(found.subrange(0, f + 1) =~= found.subrange(0, f as int).push(r));
                    assert(gp + found.subrange(0, f + 1) =~= (gp + found.subrange(0, f as int)).push(r));
                }
                gt_add_row(&o, &mut tab, r, a, b, Ghost(gp + found.subrange(0, f as int)));
                f = f + 1;
            }
            proof {
                assert(found.subrange(0, nf as int) =~= found);
                gp = gp + found;
            }
            i0 = i1;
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
        JOut { ok: bad == 0, tab }
    }
}

/// `kpart` is a partition number.
pub proof fn lemma_kpart_bound(h: u64, pbits: u64)
    requires pbits <= 16,
    ensures 0 <= kpart(h, pbits) < pn(pbits), pn(pbits) <= 65536,
{
    assert((1u64 << pbits) <= 65536) by (bit_vector) requires pbits <= 16;
    if pbits == 0 {
        assert(1u64 << 0u64 == 1) by (bit_vector);
    } else {
        let sh: u64 = (64 - pbits) as u64;
        let x = h >> sh;
        assert(x < (1u64 << pbits)) by (bit_vector)
            requires x == h >> sh, sh == 64 - pbits, 1 <= pbits <= 16;
    }
}

/// The marks are right for every partition.
pub open spec fn marks_ok(l: LCols, parts: Seq<POut>, marks: Seq<KMark>, np: int) -> bool {
    &&& marks.len() == np
    &&& forall|p: int| 0 <= p < marks.len() ==> (#[trigger] marks[p]).ok && mark_ok(l, parts, p, marks[p])
}

/// `PartTask` result `t` is the one of `orders` rows `[cuts[t], cuts[t + 1])`.
pub open spec fn parts_ok(o: OCols, w: Win, pm: PMap, parts: Seq<POut>, cuts: Seq<usize>) -> bool {
    &&& cuts.len() == parts.len() + 1
    &&& forall|t: int| 0 <= t < parts.len() ==> #[trigger] cuts[t] <= cuts[t + 1] && cuts[t + 1] <= o.no
            && pout_ok(o, w, cuts[t] as int, cuts[t + 1] as int, pm, parts[t])
}

/// Grouping: the window rows of `PartTask`s `[t0, t1)` (`orders` rows `[olo, ohi)`) in order, each with its found bit
/// (entry `cur[p]` of the marks of its partition `p` for its `PartTask`).
pub struct HTask {
    pub l: LCols,
    pub o: OCols,
    pub w: Win,
    pub pm: PMap,
    pub parts: Arc<Vec<POut>>,
    pub marks: Arc<Vec<KMark>>,
    pub cuts: Arc<Vec<usize>>,
    pub t0: usize,
    pub t1: usize,
    pub olo: usize,
    pub ohi: usize,
}

impl WorkerTask for HTask {
    type Output = GTab;

    open spec fn pre(&self) -> bool {
        &&& ocols_wf(self.o)
        &&& pm_wf(self.pm)
        &&& self.t0 <= self.t1 <= (*self.parts)@.len()
        &&& parts_ok(self.o, self.w, self.pm, (*self.parts)@, (*self.cuts)@)
        &&& self.olo == (*self.cuts)@[self.t0 as int]
        &&& self.ohi == (*self.cuts)@[self.t1 as int]
        &&& self.olo <= self.ohi <= self.o.no
        &&& marks_ok(self.l, (*self.parts)@, (*self.marks)@, pcount(self.pm))
    }

    open spec fn post(&self, out: GTab) -> bool {
        gt_ok(self.o, out, q_list(self.l, self.o, self.w, self.olo as int, self.ohi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.olo as u64, self.ohi as u64)
    }

    fn run(self) -> (out: GTab) {
        let l = self.l;
        let o = self.o;
        let w = self.w;
        let pm = self.pm;
        let parts = &*self.parts;
        let marks = &*self.marks;
        let cuts = &*self.cuts;
        let t0 = self.t0;
        let t1 = self.t1;
        let olo = self.olo;
        let ghost (pv, mv, cv) = (parts@, marks@, cuts@);
        let mut tab = gt_new(Ghost(o));
        let np = marks.len();
        proof {
            lemma_kp_bound(pm, 0);
            assert(q_list(l, o, w, olo as int, olo as int) == Seq::<usize>::empty());
        }
        let mut t = t0;
        while t < t1
            invariant
                ocols_wf(o),
                pm_wf(pm),
                t0 <= t <= t1 <= pv.len(),
                pv == parts@,
                mv == marks@,
                cv == cuts@,
                parts_ok(o, w, pm, pv, cv),
                marks_ok(l, pv, mv, pcount(pm)),
                np == mv.len(),
                olo == cv[t0 as int],
                olo <= cv[t as int],
                cv[t as int] <= o.no,
                gt_ok(o, tab, q_list(l, o, w, olo as int, cv[t as int] as int)),
            decreases t1 - t,
        {
            let pt = &parts[t];
            let ghost rows = pt.rows@;
            let ghost (a, b) = (cv[t as int] as int, cv[t + 1] as int);
            let ghost base = q_list(l, o, w, olo as int, a);
            proof {
                assert(cv[t as int] <= cv[t + 1] && cv[t + 1] <= o.no && pout_ok(o, w, a, b, pm, pv[t as int]));
                lemma_win_list(o, w, a, b);
                lemma_q_list(l, o, w, olo as int, a);
                assert(rows.subrange(0, 0) =~= Seq::<usize>::empty());
                assert(base + has_filter(l, o, rows.subrange(0, 0)) =~= base);
            }
            let mut cur: Vec<usize> = vec![0usize; np];
            let n = pt.rows.len();
            // The priority extents of all rows first: independent loads, so their cache misses overlap.
            let mut ea: Vec<usize> = Vec::with_capacity(n);
            let mut eb: Vec<usize> = Vec::with_capacity(n);
            let mut m: usize = 0;
            while m < n
                invariant
                    ocols_wf(o),
                    n == rows.len(),
                    rows == pt.rows@,
                    within(rows, a, b),
                    b <= o.no,
                    m <= n,
                    ea@.len() == m,
                    eb@.len() == m,
                    forall|x: int| 0 <= x < m ==> #[trigger] ea@[x] <= eb@[x] && eb@[x] <= o.pbytes@.len()
                        && o.pbytes@.subrange(ea@[x] as int, eb@[x] as int) == prio(o, rows[x] as int),
                decreases n - m,
            {
                let (x, y) = prio_extent(&o, pt.rows[m]);
                ea.push(x);
                eb.push(y);
                m = m + 1;
            }
            let mut m: usize = 0;
            proof {
                assert forall|p: int| 0 <= p < np implies #[trigger] cur@[p] as int == psub(o, rows.subrange(0, 0), pm, p).len() by {}
            }
            while m < n
                invariant
                    ea@.len() == n,
                    eb@.len() == n,
                    forall|x: int| 0 <= x < n ==> #[trigger] ea@[x] <= eb@[x] && eb@[x] <= o.pbytes@.len()
                        && o.pbytes@.subrange(ea@[x] as int, eb@[x] as int) == prio(o, rows[x] as int),
                    ocols_wf(o),
                    pm_wf(pm),
                    t < t1 <= pv.len(),
                    *pt == pv[t as int],
                    n == rows.len(),
                    rows == pt.rows@,
                    pout_ok(o, w, a, b, pm, *pt),
                    marks_ok(l, pv, mv, pcount(pm)),
                    mv == marks@,
                    np == mv.len(),
                    olo <= a <= b <= o.no,
                    base == q_list(l, o, w, olo as int, a),
                    base.len() <= a - olo,
                    within(rows, a, b),
                    m <= n,
                    n <= b - a,
                    cur@.len() == np,
                    forall|p: int| 0 <= p < np ==> #[trigger] cur@[p] as int == psub(o, rows.subrange(0, m as int), pm, p).len(),
                    gt_ok(o, tab, base + has_filter(l, o, rows.subrange(0, m as int))),
                decreases n - m,
            {
                let r = pt.rows[m];
                let p = pt.parts[m] as usize;
                let ghost k = o.okey@[r as int];
                proof {
                    lemma_kp_bound(pm, k);
                    assert(p as int == kp(pm, k));
                    let pre = rows.subrange(0, m as int);
                    assert(rows.subrange(0, m + 1) =~= pre.push(r));
                    lemma_psub_push(o, pre, r, pm, p as int);
                    lemma_psub_prefix(o, rows, pm, p as int, m + 1);
                    assert(pt.keys@[p as int]@ == psub(o, rows, pm, p as int));
                    assert(mark_ok(l, pv, p as int, mv[p as int]));
                    assert(found_ok(l, mv[p as int].found@[t as int]@, pv[t as int].keys@[p as int]@));
                }
                let c = cur[p];
                let hit = marks[p].found[t][c];
                let ghost hf = has_filter(l, o, rows.subrange(0, m as int));
                proof {
                    let pre = rows.subrange(0, m as int);
                    assert(psub(o, rows.subrange(0, m + 1), pm, p as int)[c as int] == k);
                    assert(pt.keys@[p as int]@[c as int] == k);
                    assert(hit == has(l, k as int));
                    assert(r < o.no);
                    lemma_has_filter_push(l, o, pre, r);
                    lemma_has_filter_len(l, o, pre);
                    lemma_psub_len(o, pre, pm, p as int);
                    assert(pre.len() == m);
                    assert(rows.subrange(0, m + 1) =~= pre.push(r));
                }
                if hit {
                    let x = ea[m];
                    let y = eb[m];
                    proof {
                        assert(ea@[m as int] <= eb@[m as int]);
                    }
                    gt_add_row(&o, &mut tab, r, x, y, Ghost(base + hf));
                    proof {
                        assert((base + hf).push(r) =~= base + has_filter(l, o, rows.subrange(0, m + 1)));
                    }
                } else {
                    proof {
                        assert(has_filter(l, o, rows.subrange(0, m + 1)) == hf);
                    }
                }
                let ghost c0 = cur@;
                cur.set(p, c + 1);
                proof {
                    assert forall|x: int| 0 <= x < np implies #[trigger] cur@[x] as int == psub(o, rows.subrange(0, m + 1), pm, x).len() by {
                        lemma_psub_push(o, rows.subrange(0, m as int), r, pm, x);
                        if x != p {
                            assert(cur@[x] == c0[x]);
                        }
                    }
                }
                m = m + 1;
            }
            proof {
                assert(rows.subrange(0, n as int) =~= rows);
                lemma_q_list_filter(l, o, w, a, b);
                lemma_q_list_split(l, o, w, olo as int, a, b);
            }
            t = t + 1;
        }
        tab
    }
}

} // verus!
