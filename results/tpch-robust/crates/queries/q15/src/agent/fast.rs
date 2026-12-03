//! The fast path: per-slot SUMs and presence flags over all `lineitem` rows (slots: `keymap`), then the largest SUM
//! and the supplier rows whose slot holds it.
//!
//! 1. `keymap::build_map` chooses the key map from the supplier keys of the call.
//! 2. Parallel (`par_tables`): phase 1 over row ranges of equal estimated work (`plan_bounds`: a sample of shipdates
//!    per row group, taken by one task per worker (`sample_groups`), estimates its qualifying rows, so qualifying rows
//!    that cluster in a part of the table spread over the workers), phase 2 over slot ranges (`part`). Serial (one worker or few rows): one dense table on the
//!    calling thread (`Ident` and `Direct` keys, or few slots), or phase 1 and phase 2 of `part` run on the calling
//!    thread (a large `Hash` map: the lookups then stay inside one cached region at a time).
//! 3. The merged tables (`MergeOut`: slot range, `i128` SUMs, flags, their best) cover the slots in order (`tables_ok`) and
//!    give the largest SUM over the present slots; only the tables whose own best equals it are searched for the
//!    slots holding it (`collect_slots`). Their supplier rows are put in key order (`common::msort`), and the order
//!    is checked.
//!
//! A declined scan (a key without a slot, or a term outside `i64`) answers `None`; so do `2^32` or more suppliers,
//! a key map that cannot be built, a failed task round and picks that are not in key order after the sort. The
//! caller then takes the general path. SUMs never decline: the dense tables carry a high word, the merged tables
//! are `i128`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::link::query::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::selection::*;
use crate::agent::common::bitsel::lemma_range_filter_skip;
use crate::agent::common::msort::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::bounds::*;
use crate::agent::keymap::*;
use crate::agent::scan::*;
use crate::agent::fastspec::*;
use crate::agent::groups::*;
use crate::agent::answer::{pick_of, idxs_ok};
use crate::agent::part::*;

verus! {

/// Fewer rows than this per worker take the serial scan.
pub const MIN_PAR_ROWS: usize = 131072;

/// Phase-1 row ranges per worker (the ranges have equal estimated work; a few per worker absorb estimate errors).
pub const TASKS_PER_WORKER: usize = 2;

/// Row groups of the work estimate per phase-1 range.
pub const GROUPS_PER_TASK: usize = 32;

/// Sampled runs of consecutive shipdates per row group.
pub const SAMPLE_RUNS: usize = 4;

/// Shipdates per sampled run (4 cache lines).
pub const RUN_ROWS: usize = 64;

/// Estimated work of one row (its shipdate test), in the unit of `HIT_WEIGHT`.
pub const SCAN_WEIGHT: u64 = 1;

/// Estimated work of one qualifying row (its gathers and its entry or table update).
pub const HIT_WEIGHT: u64 = 12;

/// Slots of one dense-mode merge range at least.
pub const MIN_MERGE_SLOTS: usize = 256;

/// The map behind a shared handle.
pub open spec fn mapv(a: &Arc<KeyMap>) -> KeyMap {
    **a
}

/// The merged tables cover the slots `[0, nslots)` in order.
pub open spec fn tables_ok(ms: Seq<MergeOut>, c: Cols, w: DayWindow, m: KeyMap) -> bool {
    &&& ms.len() >= 1
    &&& ms[0].a == 0
    &&& forall|u: int| 0 <= u < ms.len() ==> merged_ok(#[trigger] ms[u], c, w, m)
    &&& forall|u: int| 0 <= u < ms.len() - 1 ==> (#[trigger] ms[u]).a + ms[u].vals@.len() == ms[u + 1].a
    &&& ms.last().a + ms.last().vals@.len() == nslots(m)
}

/// A scan's outcome: the tables, and every qualifying row has an `i64` term and a slot.
pub open spec fn scan_ok(ms: Seq<MergeOut>, c: Cols, w: DayWindow, m: KeyMap) -> bool {
    &&& tables_ok(ms, c, w, m)
    &&& terms_ok(c, w, 0, c.n as int)
    &&& keyed_ok(c, w, m, 0, c.n as int)
}

/// The partition width exponent of `Ident` / `Direct` slots for `ns` slots and `workers` workers: ranges of
/// 2^10 .. 2^24 slots, about 2 to 8 per worker.
pub fn part_shift(ns: usize, workers: usize) -> (shift: u32)
    requires workers <= MAX_WORKERS,
    ensures 10 <= shift <= 24,
{
    let mut shift: u32 = 14;
    while shift > 10 && (ns >> shift) < 2 * workers
        invariant 10 <= shift <= 14, workers <= MAX_WORKERS,
        decreases shift,
    {
        shift = shift - 1;
    }
    while shift < 24 && (ns >> shift) > 8 * workers
        invariant 10 <= shift <= 24, workers <= MAX_WORKERS,
        decreases 24 - shift,
    {
        shift = shift + 1;
    }
    shift
}

/// The first row of chunk `t` of `chunk` rows (the last chunk ends at `n`).
pub fn chunk_lo_exec(t: usize, chunk: usize, n: usize) -> (r: usize)
    requires chunk >= 1,
    ensures r <= n, r as int == if t * chunk < n { t * chunk } else { n as int },
{
    match t.checked_mul(chunk) {
        Some(x) => if x < n { x } else { n },
        None => n,
    }
}

/// The estimated work of the rows `[lo, hi)`: their count plus `HIT_WEIGHT` times their qualifying rows estimated from
/// `SAMPLE_RUNS` evenly spaced runs of `run` consecutive shipdates (a run costs a few cache lines, and its many
/// samples keep the estimate's noise low; at most `2^40`).
pub fn sample_weight(c: &Cols, blo: u32, span: u32, lo: usize, hi: usize, run: usize) -> (wt: u64)
    requires cols_wf(*c), lo <= hi <= c.n, run <= RUN_ROWS,
    ensures wt <= 0x100_0000_0000,
{
    let rows = hi - lo;
    let step = rows / SAMPLE_RUNS;
    let mut hits: u64 = 0;
    let mut taken: u64 = 0;
    let mut k: usize = 0;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(rows as int, SAMPLE_RUNS as int);
        vstd::arithmetic::div_mod::lemma_mod_bound(rows as int, SAMPLE_RUNS as int);
    }
    while k < SAMPLE_RUNS
        invariant
            cols_wf(*c), lo <= hi <= c.n, rows == hi - lo, SAMPLE_RUNS * step <= rows, run <= RUN_ROWS,
            hits <= taken, taken <= k * RUN_ROWS, k <= SAMPLE_RUNS,
        decreases SAMPLE_RUNS - k,
    {
        proof {
            assert(k * step <= SAMPLE_RUNS * step) by (nonlinear_arith) requires k <= SAMPLE_RUNS, step >= 0;
        }
        let a = lo + k * step;
        let e = if hi - a > run { a + run } else { hi };
        let mut r = a;
        while r < e
            invariant
                cols_wf(*c), a <= r <= e, e <= hi, hi <= c.n, e - a <= RUN_ROWS, k < SAMPLE_RUNS, run <= RUN_ROWS,
                hits <= taken + (r - a), taken <= k * RUN_ROWS,
            decreases e - r,
        {
            let biased = (c.ship[r] as i64 + 0x8000_0000i64) as u32;
            if biased.wrapping_sub(blo) < span {
                hits = hits + 1;
            }
            r = r + 1;
        }
        taken = taken + (e - a) as u64;
        k = k + 1;
    }
    let rows64 = (rows as u64) % 0x1_0000_0000;
    proof {
        assert(hits <= 256);
        assert(hits * rows64 <= 256 * 0xFFFF_FFFFu64) by (nonlinear_arith) requires hits <= 256, rows64 <= 0xFFFF_FFFFu64;
    }
    let est: u64 = if taken == 0 { 0 } else { hits * rows64 / taken };
    proof {
        if taken > 0 {
            assert(hits * rows64 <= taken * rows64) by (nonlinear_arith) requires hits <= taken;
            vstd::arithmetic::div_mod::lemma_div_is_ordered(hits * rows64 as int, taken * rows64 as int, taken as int);
            vstd::arithmetic::div_mod::lemma_div_by_multiple(rows64 as int, taken as int);
            assert(taken * rows64 == rows64 * taken) by (nonlinear_arith);
        }
    }
    rows64 * SCAN_WEIGHT + est * HIT_WEIGHT
}

/// The estimated work of the row groups `[g0, g1)` (group `g`: the rows `[g * gw, (g + 1) * gw)` cut at `n`).
pub fn group_weights(c: &Cols, blo: u32, span: u32, g0: usize, g1: usize, gw: usize, run: usize) -> (wts: Vec<u64>)
    requires cols_wf(*c), g0 <= g1, gw >= 1, run <= RUN_ROWS,
    ensures wts@.len() == g1 - g0,
{
    let n = c.n;
    let mut wts: Vec<u64> = Vec::with_capacity(g1 - g0);
    let mut g: usize = g0;
    while g < g1
        invariant cols_wf(*c), n == c.n, gw >= 1, g0 <= g <= g1, wts@.len() == g - g0, run <= RUN_ROWS,
        decreases g1 - g,
    {
        let lo = chunk_lo_exec(g, gw, n);
        let hi = chunk_lo_exec(g + 1, gw, n);
        let wt = if lo <= hi { sample_weight(c, blo, span, lo, hi, run) } else { 0 };
        wts.push(wt);
        g = g + 1;
    }
    wts
}

/// The estimate of the row groups `[g0, g1)` as a task (the samples are cache misses: on the calling thread alone
/// they cost about a millisecond per call).
/// The same task also checks the supplier keys `[k0, k1)` against `base + i` (`chunk_dense`), so the check of a
/// dense key run costs no serial pass and no task round of its own.
pub struct SampleTask {
    pub c: Cols,
    pub blo: u32,
    pub span: u32,
    pub g0: usize,
    pub g1: usize,
    pub gw: usize,
    pub run: usize,
    pub keys: &'static [i64],
    pub base: i64,
    pub k0: usize,
    pub k1: usize,
}

impl WorkerTask for SampleTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& self.g0 <= self.g1
        &&& self.gw >= 1
        &&& self.run <= RUN_ROWS
        &&& self.k0 <= self.k1 <= self.keys@.len() < 0x1_0000_0000
        &&& self.base as int + self.keys@.len() - 1 <= i64::MAX
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        &&& out.0@.len() == self.g1 - self.g0
        &&& out.1 ==> forall|i: int| self.k0 <= i < self.k1 ==> #[trigger] self.keys@[i] as int == self.base as int + i
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.g0 as u64, self.g1 as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let wts = group_weights(&self.c, self.blo, self.span, self.g0, self.g1, self.gw, self.run);
        let d = chunk_dense(self.keys, self.base, self.k0, self.k1);
        (wts, d)
    }
}

/// The supplier keys are `keys[0] + i` in row order.
pub open spec fn dense_keys(keys: Seq<i64>) -> bool {
    &&& keys.len() >= 1
    &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] keys[i] as int == keys[0] as int + i
}

/// The estimated work of every row group: with `workers >= 2`, one task per worker over consecutive groups; the
/// tasks also check whether the keys are a dense run in row order (`true`: they are; `false` with `workers >= 2`:
/// they are not, or the check did not run).
pub fn sample_groups(c: &Cols, blo: u32, span: u32, groups: usize, gw: usize, run: usize, workers: usize,
    dispatch: &mut Dispatch, keys: &'static [i64]) -> (r: (Vec<u64>, bool))
    requires cols_wf(*c), gw >= 1, run <= RUN_ROWS, 1 <= workers <= MAX_WORKERS, groups <= 0x1000_0000,
        keys@.len() < 0x1_0000_0000,
    ensures r.0@.len() == groups, r.1 ==> dense_keys(keys@),
{
    if workers < 2 || groups < 2 {
        return (group_weights(c, blo, span, 0, groups, gw, run), false);
    }
    let k = workers;
    let per = groups / k + 1;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(groups as int, k as int);
        assert(k * per > groups) by (nonlinear_arith)
            requires per == groups / k + 1, groups == k * (groups / k) + groups % k, groups % k < k;
    }
    let ns = keys.len();
    let (base, kn) = match dense_base(keys, ns) {
        Some(b) => (b, ns),
        None => (0i64, 0usize),
    };
    let kq = kn / k;
    proof {
        assert(kn <= ns && ns < 0x1_0000_0000);
        assert(kq * 2 <= kn) by (nonlinear_arith) requires kq == kn / k, k >= 2;
    }
    let kper = kq + 1;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(kn as int, k as int);
        assert(k * kper > kn) by (nonlinear_arith)
            requires kper == kn / k + 1, kn == k * (kn / k) + kn % k, kn % k < k;
        assert(kper == kn / k + 1);
    }
    let mut tasks: Vec<SampleTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            cols_wf(*c), gw >= 1, run <= RUN_ROWS, per >= 1, kper >= 1, t <= k, tasks@.len() == t,
            kn <= ns, ns == keys@.len(), ns < 0x1_0000_0000, base as int + ns - 1 <= i64::MAX,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre()
                && tasks@[u].g0 as int == (if u * per < groups { u * per } else { groups as int })
                && tasks@[u].g1 as int == (if (u + 1) * per < groups { (u + 1) * per } else { groups as int })
                && tasks@[u].k0 as int == (if u * kper < kn { u * kper } else { kn as int })
                && tasks@[u].k1 as int == (if (u + 1) * kper < kn { (u + 1) * kper } else { kn as int })
                && tasks@[u].keys == keys && tasks@[u].base == base,
        decreases k - t,
    {
        let g0 = chunk_lo_exec(t, per, groups);
        let g1 = chunk_lo_exec(t + 1, per, groups);
        let k0 = chunk_lo_exec(t, kper, kn);
        let k1 = chunk_lo_exec(t + 1, kper, kn);
        proof {
            assert(t * per <= (t + 1) * per) by (nonlinear_arith) requires per >= 1;
            assert(t * kper <= (t + 1) * kper) by (nonlinear_arith) requires kper >= 1;
        }
        tasks.push(SampleTask { c: *c, blo, span, g0, g1, gw, run, keys, base, k0, k1 });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => return (group_weights(c, blo, span, 0, groups, gw, run), false),
    };
    let mut wts: Vec<u64> = Vec::with_capacity(groups);
    let mut all = true;
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            outs@.len() == k, tv.len() == k, t <= k, per >= 1, k * per > groups, kper >= 1, k * kper > kn,
            ns == keys@.len(), kn <= ns, kn == ns && ns >= 1 ==> base == keys@[0],
            forall|u: int| 0 <= u < k ==> #[trigger] tv[u].post(outs@[u]),
            forall|u: int| 0 <= u < k ==> (#[trigger] tv[u]).g0 as int == (if u * per < groups { u * per } else { groups as int })
                && tv[u].g1 as int == (if (u + 1) * per < groups { (u + 1) * per } else { groups as int })
                && tv[u].k0 as int == (if u * kper < kn { u * kper } else { kn as int })
                && tv[u].k1 as int == (if (u + 1) * kper < kn { (u + 1) * kper } else { kn as int })
                && tv[u].keys == keys && tv[u].base == base,
            wts@.len() == (if t * per < groups { t * per } else { groups as int }),
            all ==> forall|i: int| 0 <= i < (if t * kper < kn { t * kper } else { kn as int })
                ==> #[trigger] keys@[i] as int == base as int + i,
        decreases k - t,
    {
        proof {
            assert(tv[t as int].post(outs@[t as int]));
            assert(t * kper <= (t + 1) * kper) by (nonlinear_arith) requires kper >= 1;
        }
        all = all && outs[t].1;
        let o = &outs[t].0;
        proof {
            assert(tv[t as int].post(outs@[t as int]));
        }
        let mut j: usize = 0;
        let ghost w0 = wts@.len();
        while j < o.len()
            invariant j <= o@.len(), wts@.len() == w0 + j,
            decreases o@.len() - j,
        {
            wts.push(o[j]);
            j = j + 1;
        }
        t = t + 1;
    }
    proof {
        assert(k * per > groups);
        assert(k * kper > kn);
    }
    (wts, all && kn == ns && ns >= 1)
}

/// Row range boundaries for `nt` phase-1 tasks with equal estimated work: `GROUPS_PER_TASK * nt` row groups, each
/// weighted by `sample_weight`; cuts at group ends. Any outcome of the estimate is a valid partition; a bad estimate
/// only costs balance.
pub fn plan_bounds(c: &Cols, blo: u32, span: u32, nt: usize, workers: usize, dispatch: &mut Dispatch,
    keys: &'static [i64]) -> (r: (Vec<usize>, bool))
    requires cols_wf(*c), 1 <= nt <= 0x1_0000, 1 <= workers <= MAX_WORKERS, keys@.len() < 0x1_0000_0000,
    ensures cuts_ok(r.0@, c.n as int), r.0@.len() == nt + 1, r.1 ==> dense_keys(keys@),
{
    let n = c.n;
    let groups = GROUPS_PER_TASK * nt;
    proof {
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(n as int, 2, groups as int);
    }
    let gw = n / groups + 1;
    // runs of at most gw / 4096 rows: the serial estimate reads at most about n / 1024 shipdates
    let run = if gw / 4096 < RUN_ROWS { gw / 4096 } else { RUN_ROWS };
    let (wts, dense) = sample_groups(c, blo, span, groups, gw, run, workers, dispatch, keys);
    let mut total: u64 = 0;
    let mut g: usize = 0;
    while g < groups
        invariant wts@.len() == groups, g <= groups,
        decreases groups - g,
    {
        let wt = wts[g];
        total = if total <= u64::MAX - wt { total + wt } else { u64::MAX };
        g = g + 1;
    }
    let mut bounds: Vec<usize> = Vec::new();
    bounds.push(0);
    let mut cum: u64 = 0;
    let mut g: usize = 0;
    let mut t: usize = 1;
    while t < nt
        invariant
            1 <= t <= nt, nt <= 0x1_0000, bounds@.len() == t, bounds@[0] == 0, wts@.len() == groups, g <= groups, gw >= 1,
            forall|u: int| 0 <= u < bounds@.len() ==> #[trigger] bounds@[u] <= n,
            forall|u: int| 0 <= u < bounds@.len() - 1 ==> #[trigger] bounds@[u] <= bounds@[u + 1],
        decreases nt - t,
    {
        proof {
            assert((total as u128) * (t as u128) <= 0xFFFF_FFFF_FFFF_FFFFu128 * 0x1_0000u128) by (nonlinear_arith)
                requires total <= 0xFFFF_FFFF_FFFF_FFFFu64, t <= 0x1_0000;
        }
        let target = (total as u128 * t as u128 / nt as u128) as u64;
        while g < groups && cum < target
            invariant g <= groups, wts@.len() == groups,
            decreases groups - g,
        {
            cum = if cum <= u64::MAX - wts[g] { cum + wts[g] } else { u64::MAX };
            g = g + 1;
        }
        let cut = chunk_lo_exec(g, gw, n);
        let prev = bounds[bounds.len() - 1];
        bounds.push(if cut > prev { cut } else { prev });
        t = t + 1;
    }
    bounds.push(n);
    (bounds, dense)
}

/// The serial dense scan of all rows into one table over all slots.
pub fn serial_dense(c: &Cols, w: DayWindow, blo: u32, span: u32, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>)
    -> (r: Option<Vec<MergeOut>>)
    requires cols_wf(*c), test_ok(w, blo, span), map_wf(*m, keys),
    ensures r matches Some(ms) ==> scan_ok(ms@, *c, w, *m),
{
    let ns = slot_count(m, Ghost(keys));
    let mut table = zeros_i64(ns);
    let mut hw: Vec<i64> = Vec::new();
    let mut seen = falses(ns);
    let mut sel = vec![0u32; BLOCK_ROWS];
    let mut kb = vec![0i64; BLOCK_ROWS];
    let mut terms = vec![0i64; BLOCK_ROWS];
    if !scan_range(c, w, blo, span, m, Ghost(keys), 0, c.n, &mut table, &mut hw, &mut seen, &mut sel, &mut kb, &mut terms) {
        return None;
    }
    let vals = match widen(&table, &hw) {
        Some(v) => v,
        None => return None,
    };
    proof {
        lemma_widen_ok(table@, hw@, vals@, seen@, *c, w, *m, 0, 0, c.n as int);
    }
    let (found, best) = table_best(&vals, &seen);
    let o = MergeOut { ok: true, a: 0, vals, seen, found, best };
    let mut ms: Vec<MergeOut> = Vec::new();
    ms.push(o);
    proof {
        assert(ms@[0] == o);
        assert(merged_ok(o, *c, w, *m));
    }
    Some(ms)
}

/// The slots `[a, b)` of route `p`.
pub fn part_range(m: &KeyMap, pshift: u32, p: usize, ns: usize, Ghost(keys): Ghost<Seq<i64>>) -> (r: (usize, usize))
    requires map_wf(*m, keys), 1 <= pshift <= 30, p < nparts(*m, pshift), ns == nslots(*m),
    ensures r.0 == part_lo(*m, pshift, p as int), r.1 == part_lo(*m, pshift, p + 1), r.0 <= r.1 <= ns,
{
    proof {
        lemma_part_lo(*m, pshift, p as int);
        lemma_nparts(*m, keys, pshift);
    }
    match m {
        KeyMap::Ident { .. } | KeyMap::Direct { .. } => {
            let wd = pow2_exec(pshift);
            (chunk_lo_exec(p, wd, ns), chunk_lo_exec(p + 1, wd, ns))
        },
        KeyMap::Hash { rbits, lbits, .. } => {
            let l = pow2_exec(*lbits);
            proof {
                vstd::arithmetic::power2::lemma_pow2_pos(*rbits as nat);
                assert((p + 1) * l <= pow2(*rbits as nat) * l) by (nonlinear_arith)
                    requires p + 1 <= pow2(*rbits as nat), l >= 1;
                assert(p * l <= (p + 1) * l) by (nonlinear_arith) requires l >= 1, p >= 0;
            }
            (chunk_lo_exec(p, l, ns), chunk_lo_exec(p + 1, l, ns))
        },
    }
}

/// A map has between 1 and `2^31 + 1` routes.
pub proof fn lemma_nparts(m: KeyMap, keys: Seq<i64>, pshift: u32)
    requires map_wf(m, keys), 1 <= pshift <= 30,
    ensures 1 <= nparts(m, pshift) <= 0x8000_0001,
{
    vstd::arithmetic::power2::lemma_pow2_pos(pshift as nat);
    match m {
        KeyMap::Ident { ns, .. } => {
            lemma_half(ns as int, pshift);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(ns as int, pow2(pshift as nat));
        },
        KeyMap::Direct { span, .. } => {
            lemma_half(span as int, pshift);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(span as int, pow2(pshift as nat));
        },
        KeyMap::Hash { rbits, .. } => {
            vstd::arithmetic::power2::lemma_pow2_pos(rbits as nat);
            if rbits < 16 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(rbits as nat, 16);
            }
            vstd::arithmetic::power2::lemma2_to64();
        },
    }
}

/// Phase 2 of every route on the calling thread.
pub fn route_merges(outs: Vec<PartOut>, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>, pshift: u32,
    Ghost(bounds): Ghost<Seq<usize>>, Ghost(c): Ghost<Cols>, Ghost(w): Ghost<DayWindow>) -> (r: Option<Vec<MergeOut>>)
    requires map_wf(*m, keys), 1 <= pshift <= 30, parts_ok(outs@, bounds, false, c, w, *m, pshift),
    ensures
        r matches Some(ms) ==> tables_ok(ms@, c, w, *m)
            && forall|p: int| 0 <= p < nparts(*m, pshift) ==> #[trigger] routes_keyed(c, w, *m, pshift, p),
{
    let np = part_count(m, pshift, Ghost(keys));
    let ns = slot_count(m, Ghost(keys));
    proof {
        lemma_nparts(*m, keys, pshift);
    }
    let ghost go = outs@;
    proof {
        assert forall|t: int| 0 <= t < go.len() implies (#[trigger] go[t]).lists@.len() == np by {
            assert(part_ok(go[t], false, c, w, *m, pshift, bounds[t] as int, bounds[t + 1] as int));
        }
    }
    let mut rb = transpose_lists(outs, np);
    let none: Vec<PartOut> = Vec::new();
    let mut ms: Vec<MergeOut> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            map_wf(*m, keys), 1 <= pshift <= 30, parts_ok(go, bounds, false, c, w, *m, pshift),
            rb@.len() == np - p,
            forall|i: int| 0 <= i < rb@.len() ==> bundle_ok((#[trigger] rb@[i])@, go, np - 1 - i),
            np == nparts(*m, pshift), np >= 1, ns == nslots(*m), p <= np, ms@.len() == p,
            forall|u: int| 0 <= u < p ==> (#[trigger] ms@[u]).a == part_lo(*m, pshift, u)
                && ms@[u].a + ms@[u].vals@.len() == part_lo(*m, pshift, u + 1)
                && merged_ok(ms@[u], c, w, *m) && routes_keyed(c, w, *m, pshift, u),
        decreases np - p,
    {
        let (a, b) = part_range(m, pshift, p, ns, Ghost(keys));
        let ghost i0 = rb@.len() - 1;
        let bundle = rb.pop().unwrap();
        proof {
            assert(bundle_ok(bundle@, go, np - 1 - i0));
        }
        let o = run_merge(&none, &bundle, Ghost(go), m, Ghost(keys), false, p, a, b, Ghost(bounds), Ghost(c), Ghost(w),
            Ghost(pshift));
        if !o.ok {
            return None;
        }
        ms.push(o);
        p = p + 1;
    }
    proof {
        lemma_part_lo(*m, pshift, 0);
        lemma_part_lo(*m, pshift, np - 1);
        assert(np >= 1);
        assert forall|p: int| 0 <= p < nparts(*m, pshift) implies #[trigger] routes_keyed(c, w, *m, pshift, p) by {
            assert(ms@[p].a == part_lo(*m, pshift, p));
        }
        assert forall|u: int| 0 <= u < ms@.len() - 1 implies (#[trigger] ms@[u]).a + ms@[u].vals@.len() == ms@[u + 1].a by {
            assert(ms@[u + 1].a == part_lo(*m, pshift, u + 1));
        }
    }
    Some(ms)
}

/// A qualifying row of `[lo, hi)` makes its key's count there positive.
pub proof fn lemma_row_gc(c: Cols, w: DayWindow, r: int, lo: int, hi: int)
    requires cols_wf(c), 0 <= lo <= r < hi <= c.n, p_ship(c, w)(r),
    ensures gc(c, w, c.supp@[r] as int, lo, hi) > 0,
{
    lemma_gc_row(c, w, r, lo, hi);
}

/// A key with a row in `[0, bounds[t])` has a route (from the ranges' lists).
pub proof fn lemma_route_range(outs: Seq<PartOut>, bounds: Seq<usize>, c: Cols, w: DayWindow, m: KeyMap, pshift: u32,
    k: i64, t: int)
    requires lists_all_ok(outs, bounds, c, w, m, pshift), 0 <= t <= outs.len(), gc(c, w, k as int, 0, bounds[t] as int) > 0,
    ensures 0 <= route_spec(m, pshift, k) < nparts(m, pshift),
    decreases t,
{
    if t == 0 {
        lemma_gs_empty(c, w, k as int, 0);
    } else {
        lemma_bounds_mono(bounds, c.n as int, t);
        lemma_bounds_mono(bounds, c.n as int, t - 1);
        assert(bounds[t - 1] <= bounds[t]);
        lemma_gs_split(c, w, k as int, 0, bounds[t - 1] as int, bounds[t] as int);
        assert(lists_ok(outs[t - 1].lists@, c, w, m, pshift, bounds[t - 1] as int, bounds[t] as int));
        if gc(c, w, k as int, 0, bounds[t - 1] as int) > 0 {
            lemma_route_range(outs, bounds, c, w, m, pshift, k, t - 1);
        }
    }
}

/// The ranges' needs together: every qualifying row of `[0, bounds[t])` has an `i64` term (and, dense, a slot).
pub proof fn lemma_ranges_ok(outs: Seq<PartOut>, bounds: Seq<usize>, dense: bool, c: Cols, w: DayWindow, m: KeyMap,
    pshift: u32, t: int)
    requires parts_ok(outs, bounds, dense, c, w, m, pshift), 0 <= t <= outs.len(),
    ensures terms_ok(c, w, 0, bounds[t] as int), dense ==> keyed_ok(c, w, m, 0, bounds[t] as int),
    decreases t,
{
    if t > 0 {
        lemma_ranges_ok(outs, bounds, dense, c, w, m, pshift, t - 1);
        assert(part_ok(outs[t - 1], dense, c, w, m, pshift, bounds[t - 1] as int, bounds[t] as int));
        assert(outs[t - 1].ok);
    }
}

/// List mode: every qualifying row's key has a slot, from the routes' merges.
pub proof fn lemma_keyed_lists(outs: Seq<PartOut>, bounds: Seq<usize>, c: Cols, w: DayWindow, m: KeyMap, pshift: u32)
    requires
        cols_wf(c),
        parts_ok(outs, bounds, false, c, w, m, pshift),
        forall|p: int| 0 <= p < nparts(m, pshift) ==> #[trigger] routes_keyed(c, w, m, pshift, p),
    ensures keyed_ok(c, w, m, 0, c.n as int),
{
    assert(lists_all_ok(outs, bounds, c, w, m, pshift)) by {
        assert forall|t: int| 0 <= t < outs.len() implies
            lists_ok((#[trigger] outs[t]).lists@, c, w, m, pshift, bounds[t] as int, bounds[t + 1] as int) by {
            assert(part_ok(outs[t], false, c, w, m, pshift, bounds[t] as int, bounds[t + 1] as int));
        }
    }
    assert forall|r: int| 0 <= r < c.n && #[trigger] p_ship(c, w)(r) implies has_slot(m, c.supp@[r]) by {
        let k = c.supp@[r];
        lemma_row_gc(c, w, r, 0, c.n as int);
        assert(bounds[outs.len() as int] == c.n);
        lemma_route_range(outs, bounds, c, w, m, pshift, k, outs.len() as int);
        let p = route_spec(m, pshift, k);
        assert(routes_keyed(c, w, m, pshift, p));
    }
}

/// The serial list scan: phase 1 of all rows, then phase 2 of every route, on the calling thread.
pub fn serial_lists(c: &Cols, w: DayWindow, blo: u32, span: u32, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>, pshift: u32)
    -> (r: Option<Vec<MergeOut>>)
    requires cols_wf(*c), test_ok(w, blo, span), map_wf(*m, keys), 1 <= pshift <= 30,
    ensures r matches Some(ms) ==> scan_ok(ms@, *c, w, *m),
{
    let part = run_part(c, w, blo, span, m, Ghost(keys), 0, c.n, false, pshift);
    if !part.ok {
        return None;
    }
    let mut outs: Vec<PartOut> = Vec::new();
    outs.push(part);
    let ghost bounds = seq![0usize, c.n];
    proof {
        assert(outs@[0] == part);
        assert(parts_ok(outs@, bounds, false, *c, w, *m, pshift));
    }
    let ghost go = outs@;
    let ms = match route_merges(outs, m, Ghost(keys), pshift, Ghost(bounds), Ghost(*c), Ghost(w)) {
        Some(ms) => ms,
        None => return None,
    };
    proof {
        lemma_keyed_lists(go, bounds, *c, w, *m, pshift);
        lemma_ranges_ok(go, bounds, false, *c, w, *m, pshift, 1);
    }
    Some(ms)
}

/// Phase-1 row ranges: `TASKS_PER_WORKER` per worker, fewer when the ranges would hold under `MIN_PAR_ROWS` rows.
pub fn phase1_tasks(n: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= 0x1_0000,
{
    let mut nt = TASKS_PER_WORKER * workers;
    if n / MIN_PAR_ROWS < nt {
        nt = n / MIN_PAR_ROWS + 1;
    }
    nt
}

/// The parallel scan: phase 1 over planned row ranges (`plan_bounds`), phase 2 over slot ranges.
pub fn par_tables(c: &Cols, w: DayWindow, blo: u32, span: u32, map: &Arc<KeyMap>, Ghost(keys): Ghost<Seq<i64>>,
    workers: usize, dispatch: &mut Dispatch, bounds: Vec<usize>) -> (r: Option<Vec<MergeOut>>)
    requires cols_wf(*c), test_ok(w, blo, span), map_wf(**map, keys), 2 <= workers <= MAX_WORKERS,
        cuts_ok(bounds@, c.n as int), 2 <= bounds@.len() <= 0x1_0001,
    ensures r matches Some(ms) ==> scan_ok(ms@, *c, w, **map),
{
    let ghost m = mapv(map);
    let n = c.n;
    let nt = bounds.len() - 1;
    let ns = slot_count(&**map, Ghost(keys));
    let dense = ns <= DENSE_MAX_SLOTS;
    let pshift = match &**map {
        KeyMap::Ident { ns, .. } => part_shift(*ns, workers),
        KeyMap::Direct { span, .. } => part_shift(*span, workers),
        KeyMap::Hash { .. } => 10,
    };
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_wf(*c), test_ok(w, blo, span), map_wf(m, keys), m == **map, 1 <= pshift <= 30,
            cuts_ok(bounds@, n as int), bounds@.len() == nt + 1, n == c.n, t <= nt, tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].lo == bounds@[u]
                && tasks@[u].hi == bounds@[u + 1] && tasks@[u].c == *c && tasks@[u].w == w && *tasks@[u].map == m
                && tasks@[u].dense == dense && tasks@[u].pshift == pshift,
        decreases nt - t,
    {
        let lo = bounds[t];
        let hi = bounds[t + 1];
        proof {
            lemma_bounds_mono(bounds@, n as int, t + 1);
            assert(bounds@[t as int] <= bounds@[t + 1]);
        }
        tasks.push(PartTask { c: *c, w, blo, span, map: map.clone(), keys: Ghost(keys), lo, hi, dense, pshift });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => return None,
    };
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < outs@.len() implies part_ok(#[trigger] outs@[u], dense, *c, w, m, pshift,
            bounds@[u] as int, bounds@[u + 1] as int) by {
            assert(tv[u].post(outs@[u]));
        }
        assert(parts_ok(outs@, bounds@, dense, *c, w, m, pshift));
    }
    let ghost go = outs@;
    let (np, width) = merge_count(&**map, ns, dense, pshift, workers, Ghost(keys));
    let (shared, mut rb) = if dense {
        (Arc::new(outs), Vec::new())
    } else {
        proof {
            assert forall|t: int| 0 <= t < go.len() implies (#[trigger] go[t]).lists@.len() == np by {
                assert(part_ok(go[t], false, *c, w, m, pshift, bounds@[t] as int, bounds@[t + 1] as int));
            }
        }
        let rb = transpose_lists(outs, np);
        let none: Vec<PartOut> = Vec::new();
        (Arc::new(none), rb)
    };
    let mut mtasks: Vec<MergeTask> = Vec::new();
    let mut u: usize = 0;
    while u < np
        invariant
            map_wf(m, keys), m == **map, 1 <= pshift <= 30, ns == nslots(m), u <= np, mtasks@.len() == u, np >= 1,
            parts_ok(go, bounds@, dense, *c, w, m, pshift),
            dense ==> shared@ == go,
            !dense ==> rb@.len() == np - u,
            !dense ==> forall|i: int| 0 <= i < rb@.len() ==> bundle_ok((#[trigger] rb@[i])@, go, np - 1 - i),
            !dense ==> np == nparts(m, pshift),
            dense ==> np * width > ns && width >= 1,
            forall|v: int| 0 <= v < u ==> (#[trigger] mtasks@[v]).pre() && mtasks@[v].go@ == go && *mtasks@[v].map == m && mtasks@[v].c@ == *c
                && mtasks@[v].w@ == w && mtasks@[v].dense == dense && mtasks@[v].p == v && mtasks@[v].pshift == pshift
                && mtasks@[v].a == (if dense { if v * width < ns { v * width } else { ns as int } } else { part_lo(m, pshift, v) })
                && mtasks@[v].b == (if dense { if (v + 1) * width < ns { (v + 1) * width } else { ns as int } } else { part_lo(m, pshift, v + 1) }),
        decreases np - u,
    {
        let (a, b) = if dense {
            (chunk_lo_exec(u, width, ns), chunk_lo_exec(u + 1, width, ns))
        } else {
            part_range(&**map, pshift, u, ns, Ghost(keys))
        };
        proof {
            if dense {
                assert(u * width <= (u + 1) * width) by (nonlinear_arith) requires width >= 1, u >= 0;
            }
        }
        let bundle: Vec<Vec<(i64, i64)>> = if dense {
            Vec::new()
        } else {
            let ghost i0 = rb@.len() - 1;
            let x = rb.pop().unwrap();
            proof {
                assert(bundle_ok(x@, go, np - 1 - i0));
            }
            x
        };
        mtasks.push(MergeTask { outs: shared.clone(), lists: bundle, go: Ghost(go), map: map.clone(), keys: Ghost(keys), bounds: Ghost(bounds@),
            dense, p: u, a, b, c: Ghost(*c), w: Ghost(w), pshift });
        u = u + 1;
    }
    let ghost mv = mtasks@;
    let mouts = match fork_join(dispatch, mtasks) {
        Ok(o) => o,
        Err(_) => return None,
    };
    let mut v: usize = 0;
    while v < mouts.len()
        invariant v <= mouts@.len(), forall|x: int| 0 <= x < v ==> (#[trigger] mouts@[x]).ok,
        decreases mouts@.len() - v,
    {
        if !mouts[v].ok {
            return None;
        }
        v = v + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < mouts@.len() implies mv[x].post(#[trigger] mouts@[x]) by {}
        assert(np * width > ns || !dense);
        lemma_part_lo(m, pshift, 0);
        lemma_part_lo(m, pshift, np - 1);
        assert(tables_ok(mouts@, *c, w, m)) by {
            assert forall|x: int| 0 <= x < mouts@.len() implies merged_ok(#[trigger] mouts@[x], *c, w, m) by {
                assert(mv[x].post(mouts@[x]));
            }
            assert forall|x: int| 0 <= x < mouts@.len() - 1 implies (#[trigger] mouts@[x]).a + mouts@[x].vals@.len() == mouts@[x + 1].a by {
                assert(mv[x].post(mouts@[x]));
                assert(mv[x + 1].post(mouts@[x + 1]));
            }
            assert(mv[np - 1].post(mouts@[np - 1]));
            if dense {
                assert((np - 1 + 1) * width > ns);
            }
        }
        lemma_ranges_ok(go, bounds@, dense, *c, w, m, pshift, nt as int);
        if !dense {
            assert forall|p: int| 0 <= p < nparts(m, pshift) implies #[trigger] routes_keyed(*c, w, m, pshift, p) by {
                assert(mv[p].post(mouts@[p]));
            }
            lemma_keyed_lists(go, bounds@, *c, w, m, pshift);
        }
    }
    Some(mouts)
}

/// The phase-2 tasks: dense mode, about one slot range of `width` slots per worker; list mode, one per route.
pub fn merge_count(m: &KeyMap, ns: usize, dense: bool, pshift: u32, workers: usize, Ghost(keys): Ghost<Seq<i64>>)
    -> (r: (usize, usize))
    requires map_wf(*m, keys), ns == nslots(*m), 1 <= pshift <= 30, 1 <= workers <= MAX_WORKERS,
        dense ==> ns <= DENSE_MAX_SLOTS,
    ensures
        1 <= r.0, r.1 >= 1,
        !dense ==> r.0 == nparts(*m, pshift),
        dense ==> r.0 * r.1 > ns,
{
    if dense {
        let mut g = workers;
        if ns / MIN_MERGE_SLOTS + 1 < g {
            g = ns / MIN_MERGE_SLOTS + 1;
        }
        let width = ns / g + 1;
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ns as int, g as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(ns as int, g as int);
            assert(g * width > ns) by (nonlinear_arith)
                requires width == ns / g + 1, ns == g * (ns / g) + ns % g, ns % g < g, g >= 1;
        }
        (g, width)
    } else {
        proof {
            lemma_nparts(*m, keys, pshift);
        }
        (part_count(m, pshift, Ghost(keys)), 1)
    }
}

/// Slot ranges covered by the first `u` tables.
pub open spec fn tend(ms: Seq<MergeOut>, u: int, ns: int) -> int {
    if u < ms.len() { ms[u].a as int } else { ns }
}

/// The table-level best: `found` when some table has a present slot, `best` the largest table best.
pub open spec fn tables_best(ms: Seq<MergeOut>, found: bool, best: int) -> bool {
    &&& found == exists|x: int| 0 <= x < ms.len() && #[trigger] ms[x].found
    &&& forall|x: int| 0 <= x < ms.len() && #[trigger] ms[x].found ==> ms[x].best <= best
    &&& found ==> exists|x: int| 0 <= x < ms.len() && #[trigger] ms[x].found && ms[x].best == best
    &&& !found ==> best == 0
}

/// Slot `s` lies in some table, from table `x` on.
pub proof fn lemma_find_table(ms: Seq<MergeOut>, ns: int, s: int, x: int)
    requires
        0 <= x < ms.len(), tend(ms, x, ns) <= s < ns,
        forall|y: int| 0 <= y < ms.len() ==> (#[trigger] ms[y]).a + ms[y].vals@.len() == tend(ms, y + 1, ns),
    ensures exists|y: int| 0 <= y < ms.len() && #[trigger] ms[y].a <= s < ms[y].a + ms[y].vals@.len(),
    decreases ms.len() - x,
{
    if s < tend(ms, x + 1, ns) {
        assert(ms[x].a <= s < ms[x].a + ms[x].vals@.len());
    } else {
        lemma_find_table(ms, ns, s, x + 1);
    }
}

/// The table-level best is the best over the present slots.
pub proof fn lemma_best_slots(ms: Seq<MergeOut>, c: Cols, w: DayWindow, m: KeyMap, found: bool, best: int)
    requires tables_ok(ms, c, w, m), tables_best(ms, found, best),
    ensures best_ok(c, w, m, found, best),
{
    let ns = nslots(m);
    lemma_tables_order(ms, ns);
    assert forall|s: int| 0 <= s < ns && #[trigger] spresent(c, w, m, s) implies found && ssum(c, w, m, s) <= best by {
        assert(tend(ms, 0, ns) == 0);
        lemma_find_table(ms, ns, s, 0);
        let y = choose|y: int| 0 <= y < ms.len() && #[trigger] ms[y].a <= s < ms[y].a + ms[y].vals@.len();
        assert(merged_ok(ms[y], c, w, m));
        lemma_table_slots(ms[y], c, w, m);
        let jj = s - ms[y].a;
        assert(ms[y].seen@[jj] == spresent(c, w, m, ms[y].a + jj));
        assert(ms[y].a + jj == s);
        assert(ms[y].found);
        assert(ms[y].vals@[jj] <= ms[y].best);
    }
    if found {
        let x = choose|x: int| 0 <= x < ms.len() && #[trigger] ms[x].found && ms[x].best == best;
        assert(merged_ok(ms[x], c, w, m));
        lemma_table_slots(ms[x], c, w, m);
        let jj = choose|jj: int| 0 <= jj < ms[x].vals@.len() && #[trigger] ms[x].seen@[jj] && ms[x].vals@[jj] == ms[x].best;
        let s = ms[x].a + jj;
        assert(ms[x].seen@[jj] == spresent(c, w, m, s));
        assert(s < ns);
        assert(spresent(c, w, m, s) && ssum(c, w, m, s) == best);
    }
}

/// The largest SUM over the present slots (`found`: some slot is present), and the present slots holding it, in slot
/// order; only the tables whose own best is that SUM are searched.
pub fn collect_slots(ms: &Vec<MergeOut>, Ghost(c): Ghost<Cols>, Ghost(w): Ghost<DayWindow>, Ghost(m): Ghost<KeyMap>)
    -> (r: (Vec<usize>, i128, bool))
    requires tables_ok(ms@, c, w, m), nslots(m) < 0x1_0000_0000,
    ensures
        best_ok(c, w, m, r.2, r.1 as int),
        idxs_ok(r.0@, range_filter(0, nslots(m), best_slot(c, w, m, r.1 as int)), nslots(m) as usize),
{
    let ghost ns = nslots(m);
    let ghost mv = ms@;
    proof {
        lemma_tables_order(mv, ns);
    }
    let mut best: i128 = 0;
    let mut found = false;
    let mut u: usize = 0;
    while u < ms.len()
        invariant
            mv == ms@, u <= mv.len(),
            found == exists|x: int| 0 <= x < u && #[trigger] mv[x].found,
            forall|x: int| 0 <= x < u && #[trigger] mv[x].found ==> mv[x].best <= best,
            found ==> exists|x: int| 0 <= x < u && #[trigger] mv[x].found && mv[x].best == best,
            !found ==> best == 0,
        decreases mv.len() - u,
    {
        if ms[u].found && (!found || ms[u].best > best) {
            best = ms[u].best;
            found = true;
        }
        u = u + 1;
    }
    proof {
        lemma_best_slots(mv, c, w, m, found, best as int);
    }
    let ghost bs = best_slot(c, w, m, best as int);
    let mut idxs: Vec<usize> = Vec::new();
    let mut u: usize = 0;
    proof {
        assert(tend(mv, 0, ns) == 0);
    }
    while u < ms.len()
        invariant
            tables_ok(mv, c, w, m), mv == ms@, ns == nslots(m), ns < 0x1_0000_0000, u <= mv.len(),
            forall|x: int| 0 <= x <= mv.len() ==> 0 <= #[trigger] tend(mv, x, ns) <= ns,
            forall|x: int| 0 <= x < mv.len() ==> (#[trigger] mv[x]).a + mv[x].vals@.len() == tend(mv, x + 1, ns),
            tables_best(mv, found, best as int),
            bs == best_slot(c, w, m, best as int),
            idxs_ok(idxs@, range_filter(0, tend(mv, u as int, ns), bs), ns as usize),
        decreases mv.len() - u,
    {
        let o = &ms[u];
        proof {
            assert(merged_ok(mv[u as int], c, w, m));
            lemma_table_slots(mv[u as int], c, w, m);
        }
        let ghost a = o.a as int;
        if o.found && o.best == best {
            let mut j: usize = 0;
            while j < o.vals.len()
                invariant
                    *o == mv[u as int], a == o.a, a + o.vals@.len() == tend(mv, u + 1, ns), tend(mv, u + 1, ns) <= ns,
                    ns < 0x1_0000_0000, j <= o.vals@.len(), o.seen@.len() == o.vals@.len(),
                    forall|jj: int| 0 <= jj < o.vals@.len() ==> #[trigger] o.seen@[jj] == spresent(c, w, m, a + jj)
                        && o.vals@[jj] as int == ssum(c, w, m, a + jj),
                    bs == best_slot(c, w, m, best as int),
                    idxs_ok(idxs@, range_filter(0, a + j, bs), ns as usize),
                decreases o.vals@.len() - j,
            {
                proof {
                    lemma_range_filter_step(0, a + j, bs);
                    assert(o.seen@[j as int] == spresent(c, w, m, a + j));
                }
                if o.seen[j] && o.vals[j] == best {
                    let ghost old_idxs = idxs@;
                    idxs.push(o.a + j);
                    proof {
                        let sel = range_filter(0, a + j, bs);
                        assert(range_filter(0, a + j + 1, bs) == sel.push(a + j));
                        assert forall|t: int| 0 <= t < sel.len() + 1 implies (#[trigger] idxs@[t]) as int == sel.push(a + j)[t]
                            && sel.push(a + j)[t] < ns by {
                            if t < sel.len() {
                                assert(idxs@[t] == old_idxs[t]);
                            }
                        }
                    }
                } else {
                    proof {
                        assert(!bs(a + j));
                    }
                }
                j = j + 1;
            }
        } else {
            proof {
                assert forall|s: int| a <= s < tend(mv, u + 1, ns) implies !#[trigger] bs(s) by {
                    if bs(s) {
                        let jj = s - a;
                        assert(o.seen@[jj] == spresent(c, w, m, a + jj));
                        assert(a + jj == s);
                        assert(o.found);
                        assert(o.vals@[jj] <= o.best);
                        assert(mv[u as int].found);
                    }
                }
                lemma_range_filter_skip(0, a, tend(mv, u + 1, ns), bs);
            }
        }
        u = u + 1;
    }
    proof {
        assert(tend(mv, mv.len() as int, ns) == ns);
    }
    (idxs, best, found)
}

/// The tables' starts climb from 0 to `ns`.
pub proof fn lemma_tables_order(ms: Seq<MergeOut>, ns: int)
    requires ms.len() >= 1, ms[0].a == 0,
        forall|u: int| 0 <= u < ms.len() - 1 ==> (#[trigger] ms[u]).a + ms[u].vals@.len() == ms[u + 1].a,
        ms.last().a + ms.last().vals@.len() == ns,
    ensures
        forall|x: int| 0 <= x <= ms.len() ==> 0 <= #[trigger] tend(ms, x, ns) <= ns,
        forall|x: int| 0 <= x < ms.len() ==> (#[trigger] ms[x]).a + ms[x].vals@.len() == tend(ms, x + 1, ns),
{
    assert forall|x: int| 0 <= x < ms.len() implies (#[trigger] ms[x]).a + ms[x].vals@.len() == tend(ms, x + 1, ns) by {}
    assert forall|x: int| 0 <= x <= ms.len() implies 0 <= #[trigger] tend(ms, x, ns) <= ns by {
        lemma_tend_bound(ms, ns, x);
    }
}

/// One table start lies in `[0, ns]`.
pub proof fn lemma_tend_bound(ms: Seq<MergeOut>, ns: int, x: int)
    requires ms.len() >= 1, ms[0].a == 0, 0 <= x <= ms.len(),
        forall|u: int| 0 <= u < ms.len() - 1 ==> (#[trigger] ms[u]).a + ms[u].vals@.len() == ms[u + 1].a,
        ms.last().a + ms.last().vals@.len() == ns,
    ensures 0 <= tend(ms, x, ns) <= ns,
    decreases ms.len() - x,
{
    if x < ms.len() {
        lemma_tend_bound(ms, ns, x + 1);
        assert(ms[x].a + ms[x].vals@.len() == tend(ms, x + 1, ns));
    }
}

/// A merged table's flags and values are the presence and SUMs of its slots.
pub proof fn lemma_table_slots(o: MergeOut, c: Cols, w: DayWindow, m: KeyMap)
    requires merged_ok(o, c, w, m),
    ensures
        o.seen@.len() == o.vals@.len(),
        forall|jj: int| 0 <= jj < o.vals@.len() ==> #[trigger] o.seen@[jj] == spresent(c, w, m, o.a + jj)
            && o.vals@[jj] as int == ssum(c, w, m, o.a + jj),
{
    assert forall|jj: int| 0 <= jj < o.vals@.len() implies #[trigger] o.seen@[jj] == spresent(c, w, m, o.a + jj)
        && o.vals@[jj] as int == ssum(c, w, m, o.a + jj) by {
        assert(match slot_key(m, o.a + jj) {
            Some(k) => o.vals@[jj] as int == gs(c, w, k as int, 0, c.n as int) && o.seen@[jj] == (gc(c, w, k as int, 0, c.n as int) > 0),
            None => o.vals@[jj] == 0 && !o.seen@[jj],
        });
    }
}

/// The picked supplier rows: valid rows, strictly increasing keys, exactly the rows satisfying `p`.
pub open spec fn picks_ok(idxs: Seq<usize>, keys: Seq<i64>, p: spec_fn(int) -> bool) -> bool {
    &&& forall|t: int| 0 <= t < idxs.len() ==> (#[trigger] idxs[t]) < keys.len()
    &&& forall|t: int, u: int| 0 <= t < u < idxs.len() ==> keys[#[trigger] idxs[t] as int] < keys[#[trigger] idxs[u] as int]
    &&& forall|i: int| 0 <= i < keys.len() ==> (#[trigger] p(i) <==> exists|t: int| 0 <= t < idxs.len() && idxs[t] == i)
}

/// The supplier row of every slot in `slots` (the list `sel`, every slot holding a key), with its key.
pub fn slot_rows(slots: &Vec<usize>, m: &KeyMap, keys: &[i64], Ghost(gk): Ghost<Seq<i64>>, Ghost(sel): Ghost<Seq<int>>)
    -> (picks: Vec<(i64, usize)>)
    requires
        map_wf(*m, gk), keys@ == gk,
        idxs_ok(slots@, sel, nslots(*m) as usize),
        forall|u: int| 0 <= u < sel.len() ==> 0 <= #[trigger] sel[u] < nslots(*m) && slot_key(*m, sel[u]) is Some,
    ensures
        picks@.len() == sel.len(),
        forall|u: int| 0 <= u < sel.len() ==> (#[trigger] picks@[u]).1 as int == slot_row(*m, sel[u])
            && picks@[u].1 < gk.len() && picks@[u].0 == gk[picks@[u].1 as int],
{
    let mut picks: Vec<(i64, usize)> = Vec::new();
    let mut t: usize = 0;
    while t < slots.len()
        invariant
            map_wf(*m, gk), keys@ == gk, idxs_ok(slots@, sel, nslots(*m) as usize),
            forall|u: int| 0 <= u < sel.len() ==> 0 <= #[trigger] sel[u] < nslots(*m) && slot_key(*m, sel[u]) is Some,
            t <= slots@.len(), picks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] picks@[u]).1 as int == slot_row(*m, sel[u])
                && picks@[u].1 < gk.len() && picks@[u].0 == gk[picks@[u].1 as int],
        decreases slots@.len() - t,
    {
        let s = slots[t];
        proof {
            assert(sel[t as int] == s as int);
        }
        let row = row_of(m, s, Ghost(gk));
        picks.push((keys[row], row));
        t = t + 1;
    }
    picks
}

/// The picks in key order (a permutation): as they are when their keys already increase (slot order is key order
/// for `Ident` and `Direct` maps), else a merge sort (parallel chunks when there are many).
pub fn sort_picks(picks: Vec<(i64, usize)>, workers: usize, dispatch: &mut Dispatch) -> (r: Vec<(i64, usize)>)
    requires 1 <= workers <= MAX_WORKERS,
    ensures r@.to_multiset() == picks@.to_multiset(),
{
    if picks.len() < 2 || keys_increase(&picks) { picks } else { par_sort(picks, workers, dispatch) }
}

/// The rows of `sorted`, when their keys strictly increase (`None` otherwise).
pub fn increasing_rows(sorted: &Vec<(i64, usize)>, keys: &[i64]) -> (r: Option<Vec<usize>>)
    requires forall|u: int| 0 <= u < sorted@.len() ==> (#[trigger] sorted@[u]).1 < keys@.len(),
    ensures
        r matches Some(idxs) ==> idxs@.len() == sorted@.len()
            && (forall|u: int| 0 <= u < idxs@.len() ==> (#[trigger] idxs@[u]) == sorted@[u].1)
            && (forall|u: int, v: int| 0 <= u < v < idxs@.len() ==> keys@[#[trigger] idxs@[u] as int] < keys@[#[trigger] idxs@[v] as int]),
{
    let mut idxs: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < sorted.len()
        invariant
            forall|u: int| 0 <= u < sorted@.len() ==> (#[trigger] sorted@[u]).1 < keys@.len(),
            t <= sorted@.len(), idxs@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] idxs@[u]) == sorted@[u].1,
            forall|u: int, v: int| 0 <= u < v < t ==> keys@[#[trigger] idxs@[u] as int] < keys@[#[trigger] idxs@[v] as int],
        decreases sorted@.len() - t,
    {
        let row = sorted[t].1;
        if t > 0 && keys[idxs[t - 1]] >= keys[row] {
            return None;
        }
        let ghost before = idxs@;
        idxs.push(row);
        proof {
            assert forall|u: int, v: int| 0 <= u < v < t + 1 implies keys@[#[trigger] idxs@[u] as int] < keys@[#[trigger] idxs@[v] as int] by {
                if v == t && u < t - 1 {
                    assert(keys@[before[u] as int] < keys@[before[t - 1] as int]);
                }
                if v < t {
                    assert(idxs@[u] == before[u] && idxs@[v] == before[v]);
                }
            }
        }
        t = t + 1;
    }
    Some(idxs)
}

/// A member of a sequence is a member of every sequence with the same multiset.
pub proof fn lemma_ms_contains<A>(a: Seq<A>, b: Seq<A>, e: A)
    requires a.to_multiset() == b.to_multiset(), a.contains(e),
    ensures b.contains(e),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert(a.to_multiset().count(e) > 0);
    assert(b.to_multiset().count(e) > 0);
}

/// The picked rows: from the slots holding the largest SUM, through any permutation, to supplier rows in key order.
pub proof fn lemma_picks(c: Cols, w: DayWindow, m: KeyMap, keys: Seq<i64>, best: int, k: SuppKeys, srows: Seq<Row>,
    sel: Seq<int>, picks: Seq<(i64, usize)>, sorted: Seq<(i64, usize)>, idxs: Seq<usize>)
    requires
        cols_wf(c),
        terms_ok(c, w, 0, c.n as int),
        keyed_ok(c, w, m, 0, c.n as int),
        map_wf(m, keys),
        keys_match(k, srows),
        k.keys@ == keys,
        sel == range_filter(0, nslots(m), best_slot(c, w, m, best)),
        picks.len() == sel.len(),
        forall|u: int| 0 <= u < sel.len() ==> (#[trigger] picks[u]).1 as int == slot_row(m, sel[u]) && picks[u].1 < keys.len(),
        sorted.to_multiset() == picks.to_multiset(),
        idxs.len() == sorted.len(),
        forall|u: int| 0 <= u < idxs.len() ==> (#[trigger] idxs[u]) == sorted[u].1,
        forall|u: int, v: int| 0 <= u < v < idxs.len() ==> keys[#[trigger] idxs[u] as int] < keys[#[trigger] idxs[v] as int],
    ensures picks_ok(idxs, keys, pick_of(g_of(w), crows(c), srows, best)),
{
    let bs = best_slot(c, w, m, best);
    let pk = pick_of(g_of(w), crows(c), srows, best);
    picks.to_multiset_ensures();
    sorted.to_multiset_ensures();
    lemma_range_filter_bounds(0, nslots(m), bs);
    assert forall|t: int| 0 <= t < idxs.len() implies (#[trigger] idxs[t]) < keys.len() by {
        assert(sorted.contains(sorted[t]));
        lemma_ms_contains(sorted, picks, sorted[t]);
        let u = choose|u: int| 0 <= u < picks.len() && picks[u] == sorted[t];
    }
    assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] pk(i) <==> exists|t: int| 0 <= t < idxs.len() && idxs[t] == i) by {
        lemma_fast_pick(c, w, m, keys, best, k, srows, i);
        if pk(i) {
            let s = choose|s: int| 0 <= s < nslots(m) && #[trigger] bs(s) && slot_row(m, s) == i;
            lemma_range_filter_has(0, nslots(m), bs, s);
            let u = choose|u: int| 0 <= u < sel.len() && sel[u] == s;
            assert(picks[u].1 as int == i);
            assert(picks.contains(picks[u]));
            lemma_ms_contains(picks, sorted, picks[u]);
            let v = choose|v: int| 0 <= v < sorted.len() && sorted[v] == picks[u];
            assert(idxs[v] as int == i);
        }
        if exists|t: int| 0 <= t < idxs.len() && idxs[t] == i {
            let v = choose|v: int| 0 <= v < idxs.len() && idxs[v] == i;
            assert(sorted.contains(sorted[v]));
            lemma_ms_contains(sorted, picks, sorted[v]);
            let u = choose|u: int| 0 <= u < picks.len() && picks[u] == sorted[v];
            lemma_range_filter_members(0, nslots(m), bs, u);
            assert(bs(sel[u]) && slot_row(m, sel[u]) == i);
        }
    }
}

/// The fast path (see the module header).
pub fn fast_path(c: &Cols, k: &SuppKeys, w: DayWindow, workers: usize, dispatch: &mut Dispatch,
    Ghost(srows): Ghost<Seq<Row>>) -> (r: Result<Option<(Vec<usize>, i128)>, WorkerFailure>)
    requires
        cols_wf(*c),
        keys_match(*k, srows),
        keys_unique(k.keys@),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(Some((idxs, best))) ==> {
            &&& group_caps(g_of(w), crows(*c))
            &&& best as int == max_sum(g_of(w), crows(*c))
            &&& picks_ok(idxs@, k.keys@, pick_of(g_of(w), crows(*c), srows, best as int))
        },
{
    let ns = k.ns;
    if ns as u64 >= 0x1_0000_0000u64 {
        return Ok(None);
    }
    let ghost keys = k.keys@;
    let (blo, span) = make_test(w);
    let n = c.n;
    let par = workers >= 2 && n >= 2 * MIN_PAR_ROWS;
    let mut bounds: Vec<usize> = Vec::new();
    let mut dense = false;
    if par {
        let nt = phase1_tasks(n, workers);
        let (b, d) = plan_bounds(c, blo, span, nt, workers, dispatch, k.keys);
        bounds = b;
        dense = d;
    }
    let map = if dense {
        Arc::new(KeyMap::Ident { base: k.keys[0], ns })
    } else {
        match build_map(k.keys, ns, !par, workers, dispatch, Ghost(keys)) {
            Some(m) => Arc::new(m),
            None => return Ok(None),
        }
    };
    let ghost m = mapv(&map);
    let nsl = slot_count(&*map, Ghost(keys));
    let hash = match &*map {
        KeyMap::Hash { .. } => true,
        _ => false,
    };
    let got: Option<Vec<MergeOut>>;
    if par {
        got = par_tables(c, w, blo, span, &map, Ghost(keys), workers, dispatch, bounds);
    } else if !hash || nsl <= DENSE_MAX_SLOTS {
        got = serial_dense(c, w, blo, span, &*map, Ghost(keys));
    } else {
        got = serial_lists(c, w, blo, span, &*map, Ghost(keys), 10);
    }
    let ms = match got {
        Some(ms) => ms,
        None => return Ok(None),
    };
    let (slots, best, found) = collect_slots(&ms, Ghost(*c), Ghost(w), Ghost(m));
    let ghost bs = best_slot(*c, w, m, best as int);
    let ghost sel = range_filter(0, nslots(m), bs);
    proof {
        lemma_range_filter_bounds(0, nslots(m), bs);
        assert forall|u: int| 0 <= u < sel.len() implies 0 <= #[trigger] sel[u] < nslots(m) && slot_key(m, sel[u]) is Some by {
            lemma_range_filter_members(0, nslots(m), bs, u);
        }
    }
    let picks = slot_rows(&slots, &*map, k.keys, Ghost(keys), Ghost(sel));
    let ghost pv = picks@;
    let sorted = sort_picks(picks, workers, dispatch);
    proof {
        assert forall|u: int| 0 <= u < sorted@.len() implies (#[trigger] sorted@[u]).1 < k.keys@.len() by {
            assert(sorted@.contains(sorted@[u]));
            lemma_ms_contains(sorted@, pv, sorted@[u]);
            let v = choose|v: int| 0 <= v < pv.len() && pv[v] == sorted@[u];
        }
    }
    let idxs = match increasing_rows(&sorted, k.keys) {
        Some(ix) => ix,
        None => return Ok(None),
    };
    proof {
        lemma_fast_caps(*c, w, m);
        lemma_fast_max(*c, w, m, found, best as int);
        lemma_picks(*c, w, m, keys, best as int, *k, srows, sel, pv, sorted@, idxs@);
    }
    Ok(Some((idxs, best)))
}

} // verus!
