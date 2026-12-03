//! The scan pass: each of `nt` parallel tasks (`fast::scan_tasks`) scans a range of partsupp (`pspass::ps_collect`) and a range of
//! lineitem (`linepass::line_collect`), both against the key set of the matching parts, and splits both outputs into
//! `nb` hashed part-key buckets of exact size (`common::buckets::partition`, `bucket`). Task `t` of `nt` takes the `t`-th even split of each table (`split`), so
//! bucket `u` of all tasks, in task order, holds the matching partsupp rows and the recorded lineitem rows of bucket
//! `u` of the whole tables (`scan_all`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::cols::*;
use crate::agent::keys::*;
use crate::agent::normal::{fkeys_decide, fsup, in_part};
use crate::agent::common::selection::{range_filter, lemma_range_filter_members, lemma_range_filter_ext};
use crate::agent::pspass::*;
use crate::agent::linepass::*;
use crate::agent::bucket::*;
use crate::agent::common::split::*;
use crate::agent::common::buckets::*;

verus! {

/// The output of one scan task: the matching partsupp triples and the lineitem records in `nb` part-key buckets,
/// region `u` at offset `poff[u]` (`roff[u]`) with `pcnt[u]` (`rcnt[u]`) triples. `fit` is false when a partition
/// failed (a size that does not fit `usize`; then nothing is claimed about the buckets).
pub struct ScanOut {
    pub bps: Vec<i64>,
    pub poff: Vec<usize>,
    pub pcnt: Vec<usize>,
    pub brec: Vec<i64>,
    pub roff: Vec<usize>,
    pub rcnt: Vec<usize>,
    pub fit: bool,
}

/// Partsupp range `t` of `nt`.
pub open spec fn ps_lo(sv: StoresView, nt: int, t: int) -> int { split(n_ps(sv) as int, nt, t) }
/// Lineitem range `t` of `nt`.
pub open spec fn li_lo(sv: StoresView, nt: int, t: int) -> int { split(n_l(sv) as int, nt, t) }

/// The buckets of task `t` of `nt`: its partsupp rows and its lineitem records of each bucket.
pub open spec fn scan_ok(o: ScanOut, nt: int, t: int, sv: StoresView, ps: Seq<Literal>, keys: Seq<int>, dlo: int, dhi: int,
    nb: int, bm: u64) -> bool {
    o.fit ==> {
        &&& bps_ok(o.bps@, o.poff@, o.pcnt@, nb, sv, ps, bm, ps_lo(sv, nt, t), ps_lo(sv, nt, t + 1))
        &&& brec_ok(o.brec@, o.roff@, o.rcnt@, nb, sv, ps, dlo, dhi, keys, bm, li_lo(sv, nt, t), li_lo(sv, nt, t + 1))
    }
}

/// The outputs of all `nt` tasks.
pub open spec fn scan_all(outs: Seq<ScanOut>, nt: int, sv: StoresView, ps: Seq<Literal>, keys: Seq<int>, dlo: int, dhi: int,
    nb: int, bm: u64) -> bool {
    &&& outs.len() == nt && 1 <= nt
    &&& forall|t: int| 0 <= t < nt ==> #[trigger] scan_ok(outs[t], nt, t, sv, ps, keys, dlo, dhi, nb, bm)
}

/// One task of the scan pass.
pub struct ScanTask {
    pub pspk: &'static [i64],
    pub pssk: &'static [i64],
    pub psaq: &'static [i64],
    pub nps: usize,
    pub plo: usize,
    pub phi: usize,
    pub lpk: &'static [i64],
    pub lsk: &'static [i64],
    pub lsd: &'static [i32],
    pub lqt: &'static [i128],
    pub nl: usize,
    pub llo: usize,
    pub lhi: usize,
    pub nb: usize,
    pub bm: u64,
    pub kb: Arc<KeyBits>,
    pub kall: bool,
    pub flead: bool,
    pub fkb: Arc<KeyBits>,
    pub fks: Ghost<Seq<int>>,
    pub dlo: i32,
    pub dhi: i32,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub keys: Ghost<Seq<int>>,
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        &&& ps_cols_ok(self.pspk, self.pssk, self.psaq, self.nps, self.sv@)
        &&& line_cols_ok(self.lpk, self.lsk, self.lsd, self.lqt, self.nl, self.sv@)
        &&& kset_ok(*self.kb, self.keys@, self.kall, self.sv@) && keys_decide(self.keys@, self.sv@, self.ps@) && (self.kall ==> self.flead)
        &&& kb_ok(*self.fkb, self.fks@) && fkeys_decide(self.fks@, self.sv@, self.ps@)
        &&& self.plo <= self.phi <= self.nps
        &&& self.llo <= self.lhi <= self.nl
        &&& 1 <= self.nb <= 64 && bnb(self.bm) == self.nb as u64
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        out.fit ==> {
            &&& bps_ok(out.bps@, out.poff@, out.pcnt@, self.nb as int, self.sv@, self.ps@, self.bm, self.plo as int, self.phi as int)
            &&& brec_ok(out.brec@, out.roff@, out.rcnt@, self.nb as int, self.sv@, self.ps@, self.dlo as int, self.dhi as int, self.keys@,
                    self.bm, self.llo as int, self.lhi as int)
        }
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.llo as u64, self.lhi as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ScanTask { pspk, pssk, psaq, nps, plo, phi, lpk, lsk, lsd, lqt, nl, llo, lhi, nb, bm, kb, kall, flead, fkb, fks, dlo, dhi, sv, ps, keys } = self;
        let kbr: &KeyBits = &*kb;
        let fkbr: &KeyBits = &*fkb;
        // the candidate buffer: one chunk, or the task's whole range when smaller
        let mut cand: Vec<u32> = vec![0u32; if lhi - llo < CH { lhi - llo } else { CH }];
        let ghost (pa, pb, pc) = (crate::agent::tables::pspk(sv@), crate::agent::tables::pssk(sv@), ps_c(sv@));
        let ghost (la, lb, lc) = (crate::agent::tables::lpk(sv@), crate::agent::tables::lsk(sv@), lq_c(sv@));
        let (pflat, pn) = ps_collect(pspk, pssk, psaq, nps, kbr, kall, fkbr, plo, phi, Ghost(sv@), Ghost(ps@), Ghost(keys@), Ghost(fks@));
        let ghost qs = qrows(sv@, ps@, plo as int, phi as int);
        let pp = partition(&pflat, pn, nb, bm, Ghost(pa), Ghost(pb), Ghost(pc), Ghost(qs));
        let (lflat, ln) = line_collect(lpk, lsk, lsd, lqt, nl, kbr, kall, flead, fkbr, dlo, dhi, llo, lhi, &mut cand, Ghost(sv@), Ghost(ps@), Ghost(keys@), Ghost(fks@));
        let ghost rs = lrecs(sv@, ps@, dlo as int, dhi as int, keys@, llo as int, lhi as int);
        let lp = partition(&lflat, ln, nb, bm, Ghost(la), Ghost(lb), Ghost(lc), Ghost(rs));
        match (pp, lp) {
            (Some((bps, poff, pcnt)), Some((brec, roff, rcnt))) => {
                proof {
                    assert forall|u: int| 0 <= u < nb implies trip_at(bps@, 3 * poff@[u], #[trigger] pcnt@[u] as int, pa, pb, pc,
                        bqrows(sv@, ps@, bm, u, plo as int, phi as int)) by {
                        lemma_ps_parts(sv@, ps@, bm, plo as int, phi as int, u);
                        assert(part_seqs(qs, pa, bm)(u) == bqrows(sv@, ps@, bm, u, plo as int, phi as int));
                    }
                    assert forall|u: int| 0 <= u < nb implies trip_at(brec@, 3 * roff@[u], #[trigger] rcnt@[u] as int, la, lb, lc,
                        lrecs(sv@, ps@, dlo as int, dhi as int, bkeys(keys@, bm, u), llo as int, lhi as int)) by {
                        lemma_li_parts(sv@, ps@, dlo as int, dhi as int, keys@, bm, llo as int, lhi as int, u);
                    }
                }
                ScanOut { bps, poff, pcnt, brec, roff, rcnt, fit: true }
            },
            _ => ScanOut { bps: Vec::new(), poff: Vec::new(), pcnt: Vec::new(), brec: Vec::new(), roff: Vec::new(), rcnt: Vec::new(), fit: false },
        }
    }
}

/// The scan pass over both tables by `nt` parallel tasks, with `nb` part-key buckets (multiplier `bm`).
pub fn scan_pass(c: &Cols, kb: Arc<KeyBits>, kall: bool, flead: bool, fkb: Arc<KeyBits>, dlo: i32, dhi: i32, nt: usize, nb: usize, bm: u64, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>)
    -> (r: Result<Vec<ScanOut>, WorkerFailure>)
    requires
        cols_ok(*c, sv), domains_ok(sv), 1 <= nt, kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kall ==> flead,
        kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps),
        c.nl <= usize::MAX / 4, c.nps <= usize::MAX / 4, 1 <= nb <= 64, bnb(bm) == nb as u64,
    ensures
        r matches Ok(outs) ==> scan_all(outs@, nt as int, sv, ps, keys, dlo as int, dhi as int, nb as int, bm),
{
    let nps = c.nps;
    let nl = c.nl;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), domains_ok(sv), nps == c.nps, nl == c.nl, 1 <= nt, t <= nt, tasks@.len() == t,
            nl <= usize::MAX / 4, nps <= usize::MAX / 4,
            kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), 1 <= nb <= 64, bnb(bm) == nb as u64, kall ==> flead,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].plo as int == ps_lo(sv, nt as int, i) && tasks@[i].phi as int == ps_lo(sv, nt as int, i + 1)
                && tasks@[i].llo as int == li_lo(sv, nt as int, i) && tasks@[i].lhi as int == li_lo(sv, nt as int, i + 1)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps && tasks@[i].keys@ == keys && tasks@[i].fks@ == fks
                && tasks@[i].dlo == dlo && tasks@[i].dhi == dhi && tasks@[i].nb == nb && tasks@[i].bm == bm && tasks@[i].kall == kall && tasks@[i].flead == flead,
        decreases nt - t,
    {
        let plo = split_exec(nps, nt, t);
        let phi = split_exec(nps, nt, t + 1);
        let llo = split_exec(nl, nt, t);
        let lhi = split_exec(nl, nt, t + 1);
        proof {
            lemma_split(nps as int, nt as int, t as int, t as int + 1);
            lemma_split(nl as int, nt as int, t as int, t as int + 1);
        }
        let task = ScanTask {
            pspk: c.pspk, pssk: c.pssk, psaq: c.psaq, nps, plo, phi,
            lpk: c.lpk, lsk: c.lsk, lsd: c.lsd, lqt: c.lqt, nl, llo, lhi,
            nb, bm, kb: kb.clone(), kall, flead, fkb: fkb.clone(), fks: Ghost(fks), dlo, dhi, sv: Ghost(sv), ps: Ghost(ps), keys: Ghost(keys),
        };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tasks_v = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < nt implies #[trigger] scan_ok(outs@[j], nt as int, j, sv, ps, keys, dlo as int, dhi as int,
            nb as int, bm) by {
            assert(tasks_v[j].post(outs@[j]));
        }
    }
    Ok(outs)
}


// ------------------------------------------------------------------------------------------ the two-phase scan

/// The partsupp half of a scan task: its buckets, and (`kept`) the part keys of its matching rows in row order.
pub struct PsOut {
    pub bps: Vec<i64>,
    pub poff: Vec<usize>,
    pub pcnt: Vec<usize>,
    pub kl: Vec<i64>,
    pub kept: bool,
    pub fit: bool,
}

/// The lineitem half of a scan task.
pub struct LiOut {
    pub brec: Vec<i64>,
    pub roff: Vec<usize>,
    pub rcnt: Vec<usize>,
    pub fit: bool,
}

/// `kl` lists the part keys of the matching partsupp rows of `[lo, hi)`, in row order.
pub open spec fn kl_ok(kl: Seq<i64>, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& kl.len() == qrows(sv, ps, lo, hi).len()
    &&& forall|t: int| 0 <= t < kl.len() ==> kl[t] == crate::agent::tables::pspk(sv)[#[trigger] qrows(sv, ps, lo, hi)[t]]
}

pub open spec fn pso_ok(o: PsOut, sv: StoresView, ps: Seq<Literal>, nb: int, bm: u64, lo: int, hi: int) -> bool {
    &&& o.fit ==> bps_ok(o.bps@, o.poff@, o.pcnt@, nb, sv, ps, bm, lo, hi)
    &&& o.kept ==> kl_ok(o.kl@, sv, ps, lo, hi)
}

pub open spec fn li_out_ok(o: LiOut, sv: StoresView, ps: Seq<Literal>, dlo: int, dhi: int, keys: Seq<int>, nb: int, bm: u64, lo: int, hi: int) -> bool {
    o.fit ==> brec_ok(o.brec@, o.roff@, o.rcnt@, nb, sv, ps, dlo, dhi, keys, bm, lo, hi)
}

/// The partsupp half of a scan task over rows `[plo, phi)`; the part keys of its matching rows are kept when they are
/// at most a sixteenth of its rows (a narrower key set for the lineitem half, `narrow_keys`).
pub struct PsTask {
    pub pspk: &'static [i64],
    pub pssk: &'static [i64],
    pub psaq: &'static [i64],
    pub nps: usize,
    pub plo: usize,
    pub phi: usize,
    pub nb: usize,
    pub bm: u64,
    pub kb: Arc<KeyBits>,
    pub kall: bool,
    pub fkb: Arc<KeyBits>,
    pub fks: Ghost<Seq<int>>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub keys: Ghost<Seq<int>>,
}

impl WorkerTask for PsTask {
    type Output = PsOut;

    open spec fn pre(&self) -> bool {
        &&& ps_cols_ok(self.pspk, self.pssk, self.psaq, self.nps, self.sv@)
        &&& kset_ok(*self.kb, self.keys@, self.kall, self.sv@) && keys_decide(self.keys@, self.sv@, self.ps@)
        &&& kb_ok(*self.fkb, self.fks@) && fkeys_decide(self.fks@, self.sv@, self.ps@)
        &&& self.plo <= self.phi <= self.nps
        &&& 1 <= self.nb <= 64 && bnb(self.bm) == self.nb as u64
    }

    open spec fn post(&self, out: PsOut) -> bool {
        pso_ok(out, self.sv@, self.ps@, self.nb as int, self.bm, self.plo as int, self.phi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.plo as u64, self.phi as u64)
    }

    fn run(self) -> (out: PsOut) {
        let PsTask { pspk, pssk, psaq, nps, plo, phi, nb, bm, kb, kall, fkb, fks, sv, ps, keys } = self;
        let kbr: &KeyBits = &*kb;
        let fkbr: &KeyBits = &*fkb;
        let ghost (pa, pb, pc) = (crate::agent::tables::pspk(sv@), crate::agent::tables::pssk(sv@), ps_c(sv@));
        let (pflat, pn) = ps_collect(pspk, pssk, psaq, nps, kbr, kall, fkbr, plo, phi, Ghost(sv@), Ghost(ps@), Ghost(keys@), Ghost(fks@));
        let ghost qs = qrows(sv@, ps@, plo as int, phi as int);
        let kept = pn <= (phi - plo) / 16;
        let mut kl: Vec<i64> = Vec::new();
        if kept {
            let mut t: usize = 0;
            while t < pn
                invariant
                    trip_at(pflat@, 0, pn as int, pa, pb, pc, qs), pflat@.len() == 3 * pn, t <= pn, kl@.len() == t,
                    pa == crate::agent::tables::pspk(sv@), qs == qrows(sv@, ps@, plo as int, phi as int),
                    qs.len() == pn,
                    forall|t2: int| 0 <= t2 < t ==> kl@[t2] == pa[#[trigger] qs[t2]],
                decreases pn - t,
            {
                proof { assert(pflat@[0 + 3 * t] == pa[qs[t as int]]); }
                kl.push(pflat[3 * t]);
                t = t + 1;
            }
        }
        let pp = partition(&pflat, pn, nb, bm, Ghost(pa), Ghost(pb), Ghost(pc), Ghost(qs));
        match pp {
            Some((bps, poff, pcnt)) => {
                proof {
                    assert forall|u: int| 0 <= u < nb implies trip_at(bps@, 3 * poff@[u], #[trigger] pcnt@[u] as int, pa, pb, pc,
                        bqrows(sv@, ps@, bm, u, plo as int, phi as int)) by {
                        lemma_ps_parts(sv@, ps@, bm, plo as int, phi as int, u);
                        assert(part_seqs(qs, pa, bm)(u) == bqrows(sv@, ps@, bm, u, plo as int, phi as int));
                    }
                }
                PsOut { bps, poff, pcnt, kl, kept, fit: true }
            },
            None => PsOut { bps: Vec::new(), poff: Vec::new(), pcnt: Vec::new(), kl, kept, fit: false },
        }
    }
}

/// The lineitem half of a scan task over rows `[llo, lhi)`, against the key set `keys` (`kb`).
pub struct LineTask {
    pub lpk: &'static [i64],
    pub lsk: &'static [i64],
    pub lsd: &'static [i32],
    pub lqt: &'static [i128],
    pub nl: usize,
    pub llo: usize,
    pub lhi: usize,
    pub nb: usize,
    pub bm: u64,
    pub kb: Arc<KeyBits>,
    pub kall: bool,
    pub flead: bool,
    pub fkb: Arc<KeyBits>,
    pub fks: Ghost<Seq<int>>,
    pub dlo: i32,
    pub dhi: i32,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub keys: Ghost<Seq<int>>,
}

impl WorkerTask for LineTask {
    type Output = LiOut;

    open spec fn pre(&self) -> bool {
        &&& line_cols_ok(self.lpk, self.lsk, self.lsd, self.lqt, self.nl, self.sv@)
        &&& kset_ok(*self.kb, self.keys@, self.kall, self.sv@) && (self.kall ==> self.flead)
        &&& kb_ok(*self.fkb, self.fks@) && fkeys_decide(self.fks@, self.sv@, self.ps@)
        &&& self.llo <= self.lhi <= self.nl
        &&& 1 <= self.nb <= 64 && bnb(self.bm) == self.nb as u64
    }

    open spec fn post(&self, out: LiOut) -> bool {
        li_out_ok(out, self.sv@, self.ps@, self.dlo as int, self.dhi as int, self.keys@, self.nb as int, self.bm, self.llo as int, self.lhi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.llo as u64, self.lhi as u64)
    }

    fn run(self) -> (out: LiOut) {
        let LineTask { lpk, lsk, lsd, lqt, nl, llo, lhi, nb, bm, kb, kall, flead, fkb, fks, dlo, dhi, sv, ps, keys } = self;
        let kbr: &KeyBits = &*kb;
        let fkbr: &KeyBits = &*fkb;
        let mut cand: Vec<u32> = vec![0u32; if lhi - llo < CH { lhi - llo } else { CH }];
        let ghost (la, lb, lc) = (crate::agent::tables::lpk(sv@), crate::agent::tables::lsk(sv@), lq_c(sv@));
        let (lflat, ln) = line_collect(lpk, lsk, lsd, lqt, nl, kbr, kall, flead, fkbr, dlo, dhi, llo, lhi, &mut cand, Ghost(sv@), Ghost(ps@), Ghost(keys@), Ghost(fks@));
        let ghost rs = lrecs(sv@, ps@, dlo as int, dhi as int, keys@, llo as int, lhi as int);
        let lp = partition(&lflat, ln, nb, bm, Ghost(la), Ghost(lb), Ghost(lc), Ghost(rs));
        match lp {
            Some((brec, roff, rcnt)) => {
                proof {
                    assert forall|u: int| 0 <= u < nb implies trip_at(brec@, 3 * roff@[u], #[trigger] rcnt@[u] as int, la, lb, lc,
                        lrecs(sv@, ps@, dlo as int, dhi as int, bkeys(keys@, bm, u), llo as int, lhi as int)) by {
                        lemma_li_parts(sv@, ps@, dlo as int, dhi as int, keys@, bm, llo as int, lhi as int, u);
                    }
                }
                LiOut { brec, roff, rcnt, fit: true }
            },
            None => LiOut { brec: Vec::new(), roff: Vec::new(), rcnt: Vec::new(), fit: false },
        }
    }
}

/// The partsupp halves of `nt` scan tasks (range `t` of `nt` each).
pub fn ps_phase(c: &Cols, kb: Arc<KeyBits>, kall: bool, fkb: Arc<KeyBits>, nt: usize, nb: usize, bm: u64, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>)
    -> (r: Result<Vec<PsOut>, WorkerFailure>)
    requires
        cols_ok(*c, sv), 1 <= nt, kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps),
        kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), 1 <= nb <= 64, bnb(bm) == nb as u64,
    ensures
        r matches Ok(outs) ==> outs@.len() == nt && forall|t: int| 0 <= t < nt ==>
            #[trigger] pso_ok(outs@[t], sv, ps, nb as int, bm, ps_lo(sv, nt as int, t), ps_lo(sv, nt as int, t + 1)),
{
    let nps = c.nps;
    let mut tasks: Vec<PsTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), nps == c.nps, 1 <= nt, t <= nt, tasks@.len() == t,
            kset_ok(*kb, keys, kall, sv), keys_decide(keys, sv, ps), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), 1 <= nb <= 64, bnb(bm) == nb as u64,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].plo as int == ps_lo(sv, nt as int, i) && tasks@[i].phi as int == ps_lo(sv, nt as int, i + 1)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps && tasks@[i].nb == nb && tasks@[i].bm == bm,
        decreases nt - t,
    {
        let plo = split_exec(nps, nt, t);
        let phi = split_exec(nps, nt, t + 1);
        proof { lemma_split(nps as int, nt as int, t as int, t as int + 1); }
        tasks.push(PsTask {
            pspk: c.pspk, pssk: c.pssk, psaq: c.psaq, nps, plo, phi, nb, bm, kb: kb.clone(), kall, fkb: fkb.clone(),
            fks: Ghost(fks), sv: Ghost(sv), ps: Ghost(ps), keys: Ghost(keys),
        });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < nt implies #[trigger] pso_ok(outs@[j], sv, ps, nb as int, bm, ps_lo(sv, nt as int, j), ps_lo(sv, nt as int, j + 1)) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    Ok(outs)
}

/// The lineitem halves of `nt` scan tasks against the key set `keys` (`kb`).
pub fn line_phase(c: &Cols, kb: Arc<KeyBits>, kall: bool, flead: bool, fkb: Arc<KeyBits>, dlo: i32, dhi: i32, nt: usize, nb: usize, bm: u64,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>)
    -> (r: Result<Vec<LiOut>, WorkerFailure>)
    requires
        cols_ok(*c, sv), domains_ok(sv), 1 <= nt, kset_ok(*kb, keys, kall, sv), kall ==> flead,
        kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), 1 <= nb <= 64, bnb(bm) == nb as u64,
    ensures
        r matches Ok(outs) ==> outs@.len() == nt && forall|t: int| 0 <= t < nt ==> #[trigger] li_out_ok(outs@[t], sv, ps, dlo as int,
            dhi as int, keys, nb as int, bm, li_lo(sv, nt as int, t), li_lo(sv, nt as int, t + 1)),
{
    let nl = c.nl;
    let mut tasks: Vec<LineTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), domains_ok(sv), nl == c.nl, 1 <= nt, t <= nt, tasks@.len() == t,
            kset_ok(*kb, keys, kall, sv), kall ==> flead, kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), 1 <= nb <= 64, bnb(bm) == nb as u64,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre()
                && tasks@[i].llo as int == li_lo(sv, nt as int, i) && tasks@[i].lhi as int == li_lo(sv, nt as int, i + 1)
                && tasks@[i].sv@ == sv && tasks@[i].ps@ == ps && tasks@[i].keys@ == keys
                && tasks@[i].dlo == dlo && tasks@[i].dhi == dhi && tasks@[i].nb == nb && tasks@[i].bm == bm,
        decreases nt - t,
    {
        let llo = split_exec(nl, nt, t);
        let lhi = split_exec(nl, nt, t + 1);
        proof { lemma_split(nl as int, nt as int, t as int, t as int + 1); }
        tasks.push(LineTask {
            lpk: c.lpk, lsk: c.lsk, lsd: c.lsd, lqt: c.lqt, nl, llo, lhi, nb, bm, kb: kb.clone(), kall, flead, fkb: fkb.clone(),
            fks: Ghost(fks), dlo, dhi, sv: Ghost(sv), ps: Ghost(ps), keys: Ghost(keys),
        });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|j: int| 0 <= j < nt implies #[trigger] li_out_ok(outs@[j], sv, ps, dlo as int, dhi as int, keys, nb as int, bm,
            li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1)) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    Ok(outs)
}

/// `k2` lies in `keys`, and holds the part key of every matching partsupp row whose supplier can reach the output.
pub open spec fn narrow_ok(k2: Seq<int>, keys: Seq<int>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& forall|v: int| #[trigger] k2.contains(v) ==> keys.contains(v)
    &&& forall|q: int| 0 <= q < n_ps(sv) && inp(sv, ps)(q) ==> k2.contains(#[trigger] crate::agent::tables::pspk(sv)[q] as int)
}

/// For every lineitem row whose supplier can reach the output, `k2` and `keys` agree on its part key.
pub open spec fn narrow_eq(k2: Seq<int>, keys: Seq<int>, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|l: int| 0 <= l < n_l(sv) && fsup(sv, ps, crate::agent::tables::lsk(sv)[l] as int) ==>
        (k2.contains(#[trigger] crate::agent::tables::lpk(sv)[l] as int) == keys.contains(crate::agent::tables::lpk(sv)[l] as int))
}

/// A row of `[lo, hi)` satisfying `p` is in its filter.
pub proof fn lemma_range_filter_has(lo: int, hi: int, p: spec_fn(int) -> bool, q: int)
    requires lo <= q < hi, p(q),
    ensures exists|i: int| 0 <= i < range_filter(lo, hi, p).len() && #[trigger] range_filter(lo, hi, p)[i] == q,
    decreases hi - lo,
{
    let s = range_filter(lo, hi - 1, p);
    let s2 = range_filter(lo, hi, p);
    if q == hi - 1 {
        assert(s2 == s.push(hi - 1));
        assert(s2[s.len() as int] == q);
    } else {
        lemma_range_filter_has(lo, hi - 1, p, q);
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] == q;
        assert(s2[i] == q);
    }
}

/// Lineitem -> partsupp: a recorded lineitem row's (part, supplier) pair is a matching partsupp row's, so the narrow
/// set decides its part key as the matching keys do.
pub proof fn lemma_narrow_eq(k2: Seq<int>, keys: Seq<int>, sv: StoresView, ps: Seq<Literal>)
    requires narrow_ok(k2, keys, sv, ps), keys_decide(keys, sv, ps), crate::agent::tables::fk_li_ps(sv),
    ensures narrow_eq(k2, keys, sv, ps),
{
    assert forall|l: int| 0 <= l < n_l(sv) && fsup(sv, ps, crate::agent::tables::lsk(sv)[l] as int) implies
        (k2.contains(#[trigger] crate::agent::tables::lpk(sv)[l] as int) == keys.contains(crate::agent::tables::lpk(sv)[l] as int)) by {
        let a = crate::agent::tables::lpk(sv)[l];
        let b = crate::agent::tables::lsk(sv)[l];
        if keys.contains(a as int) {
            assert(crate::agent::tables::is_ps_pair(sv, a, b));
            let q = choose|q: int| 0 <= q < n_ps(sv) && #[trigger] crate::agent::tables::pspk(sv)[q] == a && crate::agent::tables::pssk(sv)[q] == b;
            assert(in_part(sv, ps, a as int));
            assert(inp(sv, ps)(q));
            assert(k2.contains(crate::agent::tables::pspk(sv)[q] as int));
        }
    }
}

/// The records for bucket `u` are the same under `k2` and `keys` when they agree on every row that can be recorded.
pub proof fn lemma_narrow_lrecs(k2: Seq<int>, keys: Seq<int>, sv: StoresView, ps: Seq<Literal>, dlo: int, dhi: int, bm: u64, u: int,
    lo: int, hi: int)
    requires narrow_eq(k2, keys, sv, ps), 0 <= lo <= hi <= n_l(sv),
    ensures lrecs(sv, ps, dlo, dhi, bkeys(k2, bm, u), lo, hi) == lrecs(sv, ps, dlo, dhi, bkeys(keys, bm, u), lo, hi),
{
    lemma_bkeys(k2, bm, u);
    lemma_bkeys(keys, bm, u);
    assert forall|l: int| lo <= l < hi implies #[trigger] lrec(sv, ps, dlo, dhi, bkeys(k2, bm, u))(l)
        == lrec(sv, ps, dlo, dhi, bkeys(keys, bm, u))(l) by {
        if fsup(sv, ps, crate::agent::tables::lsk(sv)[l] as int) {
            assert(k2.contains(crate::agent::tables::lpk(sv)[l] as int) == keys.contains(crate::agent::tables::lpk(sv)[l] as int));
        }
    }
    lemma_range_filter_ext(lo, hi, lrec(sv, ps, dlo, dhi, bkeys(k2, bm, u)), lrec(sv, ps, dlo, dhi, bkeys(keys, bm, u)));
}

/// The kept key lists of the partsupp halves.
pub open spec fn kls_ok(outs: Seq<PsOut>, nt: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|t: int| 0 <= t < nt && (#[trigger] outs[t]).kept ==> kl_ok(outs[t].kl@, sv, ps, ps_lo(sv, nt, t), ps_lo(sv, nt, t + 1))
}

/// The part keys of the matching partsupp rows (with repeats), joined from the tasks' lists; `None` when a task did
/// not keep its list.
pub fn narrow_keys(outs: &Vec<PsOut>, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>)
    -> (r: Option<Vec<i64>>)
    requires outs@.len() == nt, 1 <= nt, keys_decide(keys, sv, ps), kls_ok(outs@, nt as int, sv, ps),
    ensures r matches Some(l) ==> narrow_ok(ints(l@), keys, sv, ps),
{
    let ghost pa = crate::agent::tables::pspk(sv);
    let ghost f = inp(sv, ps);
    let ghost nps = n_ps(sv) as int;
    let mut l: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    proof { lemma_split(nps, nt as int, 0, 0); }
    while t < nt
        invariant
            t <= nt, outs@.len() == nt, 1 <= nt, keys_decide(keys, sv, ps), kls_ok(outs@, nt as int, sv, ps),
            pa == crate::agent::tables::pspk(sv), f == inp(sv, ps), nps == n_ps(sv),
            forall|v: int| #[trigger] ints(l@).contains(v) ==> keys.contains(v),
            forall|q: int| 0 <= q < ps_lo(sv, nt as int, t as int) && f(q) ==> ints(l@).contains(#[trigger] pa[q] as int),
        decreases nt - t,
    {
        let o = &outs[t];
        if !o.kept {
            return None;
        }
        let ghost lo = ps_lo(sv, nt as int, t as int);
        let ghost hi = ps_lo(sv, nt as int, t as int + 1);
        let ghost qs = qrows(sv, ps, lo, hi);
        proof {
            lemma_split(nps, nt as int, t as int, t as int + 1);
            assert(kl_ok(o.kl@, sv, ps, lo, hi));
            lemma_range_filter_members(lo, hi, f);
        }
        let mut i: usize = 0;
        while i < o.kl.len()
            invariant
                i <= o.kl@.len(), o.kl@.len() == qs.len(), kl_ok(o.kl@, sv, ps, lo, hi), qs == qrows(sv, ps, lo, hi),
                keys_decide(keys, sv, ps), pa == crate::agent::tables::pspk(sv), f == inp(sv, ps),
                forall|k: int| 0 <= k < qs.len() ==> f(#[trigger] qs[k]),
                forall|v: int| #[trigger] ints(l@).contains(v) ==> keys.contains(v),
                forall|q: int| 0 <= q < lo && f(q) ==> ints(l@).contains(#[trigger] pa[q] as int),
                forall|k: int| 0 <= k < i ==> ints(l@).contains(#[trigger] o.kl@[k] as int),
            decreases o.kl@.len() - i,
        {
            let x = o.kl[i];
            let ghost l0 = l@;
            proof {
                assert(x == pa[qs[i as int]]);
                assert(f(qs[i as int]));
                assert(in_part(sv, ps, x as int));
            }
            l.push(x);
            proof {
                assert forall|v: int| #[trigger] ints(l@).contains(v) implies keys.contains(v) by { lemma_ints_push(l0, x, v); }
                assert forall|q: int| 0 <= q < lo && f(q) implies ints(l@).contains(#[trigger] pa[q] as int) by {
                    lemma_ints_push(l0, x, pa[q] as int);
                }
                assert forall|k: int| 0 <= k < i + 1 implies ints(l@).contains(#[trigger] o.kl@[k] as int) by {
                    lemma_ints_push(l0, x, o.kl@[k] as int);
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|q: int| 0 <= q < hi && f(q) implies ints(l@).contains(#[trigger] pa[q] as int) by {
                if q >= lo {
                    lemma_range_filter_has(lo, hi, f, q);
                    let k = choose|k: int| 0 <= k < qs.len() && #[trigger] qs[k] == q;
                    assert(o.kl@[k] == pa[q]);
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(nps, nt as int, nt as int, nt as int); }
    Some(l)
}

/// The scan outputs from the two halves, in task order: the lineitem halves scanned against `k2`, which decides the
/// recorded rows as `keys` does.
pub fn zip_outs(pso: Vec<PsOut>, lio: Vec<LiOut>, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(keys): Ghost<Seq<int>>, Ghost(k2): Ghost<Seq<int>>, Ghost(dlo): Ghost<int>, Ghost(dhi): Ghost<int>, Ghost(nb): Ghost<int>,
    Ghost(bm): Ghost<u64>) -> (r: Vec<ScanOut>)
    requires
        pso@.len() == nt, lio@.len() == nt, 1 <= nt, narrow_eq(k2, keys, sv, ps),
        forall|t: int| 0 <= t < nt ==> #[trigger] pso_ok(pso@[t], sv, ps, nb, bm, ps_lo(sv, nt as int, t), ps_lo(sv, nt as int, t + 1)),
        forall|t: int| 0 <= t < nt ==> #[trigger] li_out_ok(lio@[t], sv, ps, dlo, dhi, k2, nb, bm, li_lo(sv, nt as int, t), li_lo(sv, nt as int, t + 1)),
    ensures scan_all(r@, nt as int, sv, ps, keys, dlo, dhi, nb, bm),
{
    let ghost p0 = pso@;
    let ghost l0 = lio@;
    let mut a = pso;
    let mut b = lio;
    let mut rev: Vec<ScanOut> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, a@ == p0.take(nt - t), b@ == l0.take(nt - t), rev@.len() == t, p0.len() == nt, l0.len() == nt,
            narrow_eq(k2, keys, sv, ps),
            forall|t2: int| 0 <= t2 < nt ==> #[trigger] pso_ok(p0[t2], sv, ps, nb, bm, ps_lo(sv, nt as int, t2), ps_lo(sv, nt as int, t2 + 1)),
            forall|t2: int| 0 <= t2 < nt ==> #[trigger] li_out_ok(l0[t2], sv, ps, dlo, dhi, k2, nb, bm, li_lo(sv, nt as int, t2), li_lo(sv, nt as int, t2 + 1)),
            forall|i: int| 0 <= i < t ==> scan_ok(#[trigger] rev@[i], nt as int, nt - 1 - i, sv, ps, keys, dlo, dhi, nb, bm),
        decreases nt - t,
    {
        proof {
            assert(a@.len() > 0);
            assert(b@.len() > 0);
        }
        let p = a.pop().unwrap();
        let q = b.pop().unwrap();
        let ghost j = nt - 1 - t;
        proof {
            assert(p == p0[j]);
            assert(q == l0[j]);
            assert(a@ =~= p0.take(nt - (t + 1)));
            assert(b@ =~= l0.take(nt - (t + 1)));
            assert(pso_ok(p0[j], sv, ps, nb, bm, ps_lo(sv, nt as int, j), ps_lo(sv, nt as int, j + 1)));
            assert(li_out_ok(l0[j], sv, ps, dlo, dhi, k2, nb, bm, li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1)));
            lemma_split(n_l(sv) as int, nt as int, j, j + 1);
            if q.fit {
                assert forall|u: int| 0 <= u < nb implies lrecs(sv, ps, dlo, dhi, bkeys(k2, bm, u), li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1))
                    == #[trigger] lrecs(sv, ps, dlo, dhi, bkeys(keys, bm, u), li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1)) by {
                    lemma_narrow_lrecs(k2, keys, sv, ps, dlo, dhi, bm, u, li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1));
                }
                assert(brec_ok(q.brec@, q.roff@, q.rcnt@, nb, sv, ps, dlo, dhi, keys, bm, li_lo(sv, nt as int, j), li_lo(sv, nt as int, j + 1)));
            }
        }
        let so = ScanOut { bps: p.bps, poff: p.poff, pcnt: p.pcnt, brec: q.brec, roff: q.roff, rcnt: q.rcnt, fit: p.fit && q.fit };
        rev.push(so);
        t = t + 1;
    }
    let mut out: Vec<ScanOut> = Vec::new();
    let mut t2: usize = 0;
    while t2 < nt
        invariant
            t2 <= nt, rev@.len() == nt - t2, out@.len() == t2,
            forall|i: int| 0 <= i < nt - t2 ==> scan_ok(#[trigger] rev@[i], nt as int, nt - 1 - i, sv, ps, keys, dlo, dhi, nb, bm),
            forall|i: int| 0 <= i < t2 ==> #[trigger] scan_ok(out@[i], nt as int, i, sv, ps, keys, dlo, dhi, nb, bm),
        decreases nt - t2,
    {
        let ghost r0 = rev@;
        let s = rev.pop().unwrap();
        proof {
            assert(s == r0[nt - t2 - 1]);
            assert(rev@ =~= r0.drop_last());
        }
        out.push(s);
        t2 = t2 + 1;
    }
    out
}

} // verus!
