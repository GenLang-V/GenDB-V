//! Phase B of the general path: the order map is built from the lists of qualifying (order key, code) pairs
//! (`common::codemap_build`), then `nt` tasks over equal ranges of lineitem rows probe it (`gscan::MapTask`), and
//! their group accumulators are merged (`driver::totals_ok`: the group sums over all lineitem rows).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::model::*;
use crate::agent::contrib::*;
use crate::agent::rows::*;
use crate::agent::gscan::*;
use crate::agent::driver::*;
use crate::agent::gmaps::CMAX;
use crate::agent::common::codemap::*;
use crate::agent::common::codemap_build::*;
use crate::agent::common::exact_sum::*;

verus! {

/// Of `SAMPLES` evenly spaced lineitem rows (all rows when fewer), the number whose supplier key passes the supplier
/// filter, and the number tested: the share of rows that supplier-first mode sends on to the order filter. The
/// share of rows, not of suppliers, decides: lineitem may reference the suppliers of one region far more often.
fn supp_sample(sh: &Shared, Ghost(x): Ghost<Ctx>) -> (r: (u64, u64))
    requires shared_ok(*sh, x), sh.fast, sh.maps,
    ensures r.0 <= r.1,
{
    let nl = sh.c.nl;
    let lsk = sh.c.lsk;
    let ns = if nl < SAMPLES { nl } else { SAMPLES };
    let mut pass: u64 = 0;
    let mut s: usize = 0;
    while s < ns
        invariant
            shared_ok(*sh, x), sh.fast, sh.maps, nl == sh.c.nl, lsk@ == l_sk(x.sv), lsk@.len() == nl,
            ns <= nl, ns <= SAMPLES, s <= ns, pass <= s,
        decreases ns - s,
    {
        let r = scale(s, nl, ns);
        if r < nl && filter_in(&sh.smap.shape, &sh.smap.groups, lsk[r], Ghost(sh.smap), Ghost(sfun(x.sv, x.slots))) {
            pass = pass + 1;
        }
        s = s + 1;
    }
    (pass, ns as u64)
}

/// The indexes of a map's filter (its size in bits).
fn filter_bits(s: &MapShape) -> (b: u64) {
    if s.direct { s.span } else if s.ibits < 64 { 1u64 << s.ibits } else { u64::MAX }
}

/// Sample rows for the work estimate of the scan's row ranges.
pub const SAMPLES: usize = 2048;

/// `a * b / c` for `a <= c`.
fn scale(a: usize, b: usize, c: usize) -> (r: usize)
    requires a <= c, 0 < c,
    ensures r <= b,
{
    proof {
        assert((a as int) * (b as int) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF_FFFF_FFFF) by (nonlinear_arith)
            requires 0 <= a <= 0xFFFF_FFFF_FFFF_FFFF, 0 <= b <= 0xFFFF_FFFF_FFFF_FFFF;
        assert((a as int) * (b as int) <= (c as int) * (b as int)) by (nonlinear_arith) requires 0 <= a <= c, 0 <= b;
        assert(((a as int) * (b as int)) / (c as int) <= b) by (nonlinear_arith)
            requires (a as int) * (b as int) <= (c as int) * (b as int), 0 < c, 0 <= b, 0 <= (a as int) * (b as int);
    }
    let p: u128 = (a as u128) * (b as u128);
    (p / (c as u128)) as usize
}

/// The ends of the `nt` row ranges of the scan. Equal ranges, unless the rows that pass the filters cluster: then
/// ranges of equal estimated work, a passing row counting as 17 rows (its code lookup, entry and gathers). The
/// estimate tests `SAMPLES` evenly spaced rows against the filters (the
/// order filter, and in supplier-first mode the supplier filter); it is used only when the sampled passing rows
/// are far from even over the equal ranges (a chi-square statistic above three times the range count), so that
/// sampling noise does not unbalance evenly spread work. The ranges never affect the result.
fn scan_cuts(sh: &Shared, omap: &CodeMap, sf: bool, nt: usize, Ghost(x): Ghost<Ctx>) -> (cuts: Vec<usize>)
    requires shared_ok(*sh, x), sh.fast, sh.maps, map_means(*omap, ofun(x)), 1 <= nt <= MAX_WORKERS,
    ensures cuts@.len() == nt,
{
    let nl = sh.c.nl;
    let lok = sh.c.lok;
    let lsk = sh.c.lsk;
    let mut cuts: Vec<usize> = Vec::new();
    let ns = if nl < SAMPLES { nl } else { SAMPLES };
    // The passing sample rows, and their count in each equal range.
    let mut hit: Vec<bool> = Vec::new();
    let mut per: Vec<u64> = vec![0u64; nt];
    let mut nh: u64 = 0;
    let mut s: usize = 0;
    while s < ns
        invariant
            shared_ok(*sh, x), sh.fast, sh.maps, map_means(*omap, ofun(x)), nl == sh.c.nl, lok@ == l_ok(x.sv),
            lsk@ == l_sk(x.sv), lok@.len() == nl, lsk@.len() == nl, ns <= nl, ns <= SAMPLES, s <= ns, hit@.len() == s,
            per@.len() == nt, 1 <= nt <= MAX_WORKERS, nh <= s, forall|u: int| 0 <= u < nt ==> #[trigger] per@[u] <= SAMPLES,
        decreases ns - s,
    {
        let r = scale(s, nl, ns);
        let h = if r < nl {
            filter_in(&omap.shape, &omap.groups, lok[r], Ghost(*omap), Ghost(ofun(x)))
                && (!sf || filter_in(&sh.smap.shape, &sh.smap.groups, lsk[r], Ghost(sh.smap), Ghost(sfun(x.sv, x.slots))))
        } else {
            false
        };
        hit.push(h);
        if h {
            let t = scale(s, nt, ns);
            if t < nt {
                let v = per[t];
                if v < SAMPLES as u64 {
                    put(&mut per, t, v + 1);
                }
            }
            nh = nh + 1;
        }
        s = s + 1;
    }
    // Chi-square of the per-range counts against even spread, scaled by the mean (`nh / nt` per range).
    let mut chi: u128 = 0;
    let mut t: usize = 0;
    while t < nt
        invariant t <= nt, per@.len() == nt, 1 <= nt <= MAX_WORKERS, nh <= SAMPLES,
            forall|u: int| 0 <= u < nt ==> #[trigger] per@[u] <= SAMPLES, chi <= (t as u128) * 0x4_0000_0000,
        decreases nt - t,
    {
        let pt = per[t];
        proof {
            assert((pt as int) * (nt as int) <= 2048 * 64) by (nonlinear_arith) requires pt <= 2048, nt <= 64, 0 <= pt, 0 <= nt;
        }
        let o = (pt as u128) * (nt as u128);
        let d = if o > nh as u128 { o - nh as u128 } else { nh as u128 - o };
        proof {
            assert(d <= 0x2_0000);
            assert((d as int) * (d as int) <= 0x4_0000_0000) by (nonlinear_arith) requires 0 <= d <= 0x2_0000;
        }
        chi = chi + d * d;
        t = t + 1;
    }
    // chi / (nh * nt) is the statistic; weighted ranges when it exceeds 3 * nt and enough rows passed.
    proof {
        assert((nt as int) * (nh as int) <= 64 * 2048) by (nonlinear_arith) requires 0 <= nt <= 64, 0 <= nh <= 2048;
        assert((nt as int) * (nh as int) * (nt as int) <= 64 * 2048 * 64) by (nonlinear_arith)
            requires 0 <= nt <= 64, 0 <= (nt as int) * (nh as int) <= 64 * 2048;
    }
    let tn = (nt as u128) * (nh as u128);
    let skewed = nh >= 32 && chi > 3 * (tn * (nt as u128));
    let total: u128 = (ns as u128) + (nh as u128) * 16;
    let mut acc: u128 = 0;
    let mut s: usize = 0;
    t = 0;
    while t < nt
        invariant t <= nt, cuts@.len() == t, hit@.len() == ns, ns <= nl, ns <= SAMPLES, s <= ns, 1 <= nt <= MAX_WORKERS,
            acc <= 17 * (s as u128), nh <= SAMPLES, total <= 17 * SAMPLES,
        decreases nt - t,
    {
        let e = if t + 1 == nt {
            nl
        } else if skewed {
            // The first sample at which the estimated work reaches (t + 1) / nt of the total.
            let goal = (scale(t + 1, total as usize, nt)) as u128;
            while s < ns && acc < goal
                invariant s <= ns, ns <= SAMPLES, hit@.len() == ns, acc <= 17 * (s as u128),
                decreases ns - s,
            {
                acc = acc + 1 + if hit[s] { 16 } else { 0 };
                s = s + 1;
            }
            if ns > 0 { scale(s, nl, ns) } else { nl }
        } else {
            scale(t + 1, nl, nt)
        };
        cuts.push(e);
        t = t + 1;
    }
    cuts
}

/// Phase B of the general path with `nt` tasks.
pub fn map_scan_all(sh: &Arc<Shared>, lists: Arc<Vec<PairList>>, nt: usize, dispatch: &mut Dispatch, Ghost(x): Ghost<Ctx>)
    -> (r: Result<Option<Vec<Acc>>, WorkerFailure>)
    requires
        shared_ok(**sh, x), sh.fast, sh.maps, 1 <= nt <= MAX_WORKERS, lists_ok((*lists)@, ofun(x), CMAX as u32),
    ensures r matches Ok(Some(t)) ==> totals_ok(t@, **sh, x),
{
    let shr: &Shared = &**sh;
    let ghost sv = x.sv;
    let nl = shr.c.nl;
    let ng = shr.ng;
    let omap = match build_map(&lists, shr.c.no, nt, CMAX as u32, Ghost(ofun(x)), dispatch) {
        Ok(Some(m)) => m,
        Ok(None) => return Ok(None),
        Err(e) => return Err(e),
    };
    // Supplier first when the order filter is large (beyond the L2 cache) and much larger than the supplier filter,
    // and at most half of the sampled rows pass the supplier filter: most rows then skip the costly order probe for
    // a cheap supplier probe (the supplier keys are streamed in addition).
    let obits = filter_bits(&omap.shape) as u128;
    let sbits = filter_bits(&shr.smap.shape) as u128;
    let sf = if obits >= 0x40_0000 && obits >= 8 * sbits {
        let (sp, sn) = supp_sample(shr, Ghost(x));
        2 * (sp as u128) <= sn as u128
    } else {
        false
    };
    let cuts = scan_cuts(shr, &omap, sf, nt, Ghost(x));
    let om = Arc::new(omap);
    let mut tasks: Vec<MapTask> = Vec::new();
    let mut ca: usize = 0;
    let ghost mut cas: Seq<int> = seq![0int];
    let mut t: usize = 0;
    while t < nt
        invariant
            shared_ok(*shr, x), shr == &**sh, shr.fast, shr.maps, sv == x.sv, 1 <= nt <= MAX_WORKERS, t <= nt,
            map_means(*om, ofun(x)),
            nl == shr.c.nl, ng == shr.ng, cuts@.len() == nt,
            tasks@.len() == t, cas.len() == t + 1, cas[t as int] == ca, cas[0] == 0, ca <= nl,
            forall|u: int| 0 <= u < t ==> #[trigger] cas[u] <= cas[u + 1],
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && *tasks@[u].sh == *shr && tasks@[u].x@ == x
                && tasks@[u].ca == cas[u] && tasks@[u].cb == cas[u + 1],
            t == nt ==> ca == nl,
        decreases nt - t,
    {
        let cb = if t + 1 == nt {
            nl
        } else {
            let e = cuts[t];
            if e > nl { nl } else if e < ca { ca } else { e }
        };
        let task = MapTask { sh: sh.clone(), omap: om.clone(), sf, ca, cb, x: Ghost(x) };
        proof { assert(task.pre()); }
        tasks.push(task);
        proof { cas = cas.push(cb as int); }
        ca = cb;
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let mut totals = zeros(ng);
    let mut u: usize = 0;
    while u < nt
        invariant
            shared_ok(*shr, x), sv == x.sv, ng == shr.ng, nl == shr.c.nl,
            u <= nt, outs@.len() == nt, tv.len() == nt, cas.len() == nt + 1, cas[0] == 0, cas[nt as int] == nl,
            forall|w: int| 0 <= w < nt ==> #[trigger] tv[w].post(outs@[w]),
            forall|w: int| 0 <= w < nt ==> *(#[trigger] tv[w]).sh == *shr && tv[w].x@ == x
                && tv[w].ca == cas[w] && tv[w].cb == cas[w + 1],
            forall|w: int| 0 <= w < nt ==> #[trigger] cas[w] <= cas[w + 1],
            totals@.len() == ng,
            forall|g: int| 0 <= g < ng ==> acc_ok(#[trigger] totals@[g],
                gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, g, 0, cas[u as int]),
                gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, g, 0, cas[u as int]),
                gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, g, 0, cas[u as int])),
            0 <= cas[u as int],
        decreases nt - u,
    {
        proof { assert(tv[u as int].post(outs@[u as int])); }
        let ghost (lo, hi) = (cas[u as int], cas[u as int + 1]);
        let mut g: usize = 0;
        while g < ng
            invariant
                shared_ok(*shr, x), sv == x.sv, ng == shr.ng, u < nt, outs@.len() == nt, totals@.len() == ng, g <= ng,
                0 <= lo <= hi, lo == cas[u as int], hi == cas[u as int + 1],
                outs@[u as int].accs@.len() == ng,
                forall|h: int| 0 <= h < ng ==> acc_ok(#[trigger] outs@[u as int].accs@[h],
                    gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, h, lo, hi), gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, h, lo, hi),
                    gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, h, lo, hi)),
                forall|h: int| 0 <= h < ng ==> acc_ok(#[trigger] totals@[h],
                    gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g { hi } else { lo }),
                    gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g { hi } else { lo }),
                    gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g { hi } else { lo })),
            decreases ng - g,
        {
            let ghost gi = g as int;
            let ghost (s1, m1, n1) = (gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, 0, lo), gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, 0, lo),
                gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, 0, lo));
            let ghost (s2, m2, n2) = (gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, lo, hi), gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, lo, hi),
                gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, gi, lo, hi));
            let ghost t0 = totals@;
            let mut a = Acc { sum: totals[g].sum, mass: totals[g].mass, cnt: totals[g].cnt, over: totals[g].over };
            acc_merge(&mut a, &outs[u].accs[g], Ghost(s1), Ghost(m1), Ghost(n1), Ghost(s2), Ghost(m2), Ghost(n2));
            put(&mut totals, g, a);
            proof {
                lemma_range_split(sv, x.rp, x.pd, x.t, shr.gids@, gi, 0, lo, hi);
                assert forall|h: int| 0 <= h < ng implies acc_ok(#[trigger] totals@[h],
                    gsum_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g + 1 { hi } else { lo }),
                    gabs_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g + 1 { hi } else { lo }),
                    gcnt_r(sv, x.rp, x.pd, x.t, shr.gids@, h, 0, if h < g + 1 { hi } else { lo })) by {
                    if h != gi { assert(totals@[h] == t0[h]); }
                }
            }
            g = g + 1;
        }
        u = u + 1;
    }
    Ok(Some(totals))
}

} // verus!
