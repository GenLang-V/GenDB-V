//! The score `(F, G)` of a version on a dataset, by the kind's aggregate.
//!
//! Definitions (the cell, its state and its time: `super::cell`):
//! - `F` is the number of finished cells;
//! - `G` combines the cell times by the kind's [`Aggregate`]:
//!   - **total** (the engine kind; [`score`], [`SCORE_RULE`]): at one scale and the timing binding, the **total at w**
//!     is the sum of the cell times at worker count `w`, and `G` the sum over worker counts of `total_w / target_w`,
//!     where `target_w` is the faster baseline's total at `w` (`super::baselines::Baselines::totals`; DuckDB's when
//!     Umbra did not time every template, `super::baselines::target_of`);
//!   - **geometric** (the template kind; [`geometric_score`], [`GEOMETRIC_RULE`]): the geometric mean over the cells of
//!     each cell's time over its target (the faster baseline's time at that cell), every cell weighing equally;
//!   - one dataset's cells with their baselines (`super::cell::TargetedCell`) are scored by either aggregate
//!     ([`Aggregate::dataset_score`]: [`total_score`], whose totals sum the cells' DuckDB and Umbra times as
//!     `super::baselines::Baselines::totals` sums the saved ones, or [`geometric_score`]), with the same `G` per worker
//!     count ([`DatasetScore`]);
//! - **better** means a larger `F`, or the same `F` and a smaller `G` ([`Score::is_better_than`]); the noise-aware
//!   comparison of two scores is `super::noise::classify`;
//! - a **group** of datasets (several workloads, or the cases of a step) combines its members' scores at equal weight
//!   ([`Aggregate::group`]): `F` summed, `G` the mean (total) or the geometric mean (geometric) of the members' `G`.
//!
//! `G` is kept in integer billionths ([`NormalizedTime`]). Under the total aggregate each `total_w / target_w` is
//! floored to a billionth before the sum, so the decision compares integers; the geometric mean is floating point over
//! recorded integers, floored to a billionth. The milestone "beats both at this scale" ([`ScaleScore::beats_both`]) is
//! every cell finished and every total below both baseline totals: a report, never a stop. Units: nanoseconds (`_ns`).
//! Arithmetic over recorded cells only; no performance claim.
//!
//! A run of several workloads (`engine.workloads`) decides every submission by the
//! **combined score** ([`CombinedScore`], [`COMBINED_RULE`]): `F` the sum of every counted workload's `F_w` and `G` the
//! sum of every counted workload's `G_w`, each `(F_w, G_w)` the workload's score at its own scale; better is ordered as
//! above. [`SCORE_RULE`] stays the rule recorded with every scale score, so the records of runs of one workload are
//! unchanged.

use super::baselines::{Baselines, TotalsError, target_of};
use super::cell::{CellResult, CellStatus, TargetedCell};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

/// The rule as recorded with every score of the total aggregate.
pub const SCORE_RULE: &str = "a cell (template, worker count) is finished when its warm call and its hot calls each ended within the call limit and \
its answers agreed with the saved answers; its time is its median hot call, or the call limit when unfinished; F = finished cells; \
G = sum over worker counts of (sum of cell times) / (the faster baseline's total), in billionths; a version is better than another \
with a larger F, or the same F and a smaller G";

/// The rule as recorded with every score of the geometric aggregate.
pub const GEOMETRIC_RULE: &str = "a cell (binding, worker count) is finished when its warm call and its hot calls each ended within the call limit and \
its answers agreed with the saved answers; its time is its median hot call, or the call limit when unfinished; F = finished cells; \
G = the geometric mean over the cells of (cell time) / (the faster baseline's time at that cell), every cell weighing equally, floored to a billionth; \
a version is better than another with a larger F, or the same F and a smaller G";

/// How a kind combines its cells' times into `G` (module documentation; the kind's `aggregate`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Aggregate {
    /// The engine kind: per worker count the total over the faster baseline's total, summed ([`score`]).
    Total,
    /// The template kind: the geometric mean over the cells of time over target ([`geometric_score`]).
    Geometric,
}

impl Aggregate {
    /// The score of a group of datasets at equal weight (module documentation): `F` summed, `G` the mean (total) or
    /// the geometric mean (geometric) of the members' `G`; `None` for no member.
    pub fn group(self, scores: &[Score]) -> Option<Score> {
        let n = u64::try_from(scores.len()).ok().filter(|n| *n > 0)?;
        let finished = scores.iter().map(|s| s.finished).sum();
        let billionths = match self {
            Self::Total => u64::try_from(scores.iter().map(|s| u128::from(s.normalized_time.billionths())).sum::<u128>() / u128::from(n)).ok()?,
            Self::Geometric => geometric_billionths(scores.iter().map(|s| s.normalized_time.as_f64()))?,
        };
        Some(Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) })
    }

    /// The score of one dataset's `cells` under this aggregate, with the call limit `call_limit_ns`.
    pub fn dataset_score(self, cells: &[TargetedCell], call_limit_ns: u64) -> Result<DatasetScore, ScoreError> {
        match self {
            Self::Total => total_score(cells, call_limit_ns),
            Self::Geometric => geometric_score(cells, call_limit_ns),
        }
    }

    /// Each cell's share of its dataset's `G` under this aggregate, in the order of `cells` (the noise of identical code
    /// resamples them, `super::noise`): the cell time over the faster baseline's total at its worker count (total; the
    /// shares of a dataset sum to its `G`), or over the cell's own target (geometric; their geometric mean is its `G`).
    pub fn cell_shares(self, cells: &[TargetedCell], call_limit_ns: u64) -> Result<Vec<f64>, ScoreError> {
        match self {
            Self::Total => {
                let targets = worker_targets(cells)?;
                Ok(cells.iter().map(|c| c.cell.time_ns(call_limit_ns) as f64 / targets[&c.workers] as f64).collect())
            }
            Self::Geometric => Ok(cells.iter().map(|c| c.cell.time_ns(call_limit_ns).max(1) as f64 / c.target_ns.max(1) as f64).collect()),
        }
    }

    /// Per worker count of `cells`, the time that this aggregate there compares the cells' times with, in ns (the time of
    /// a value of 1, which a success test must stay below): the faster baseline's total of the cells there (total), or
    /// the geometric mean of their targets (geometric: the geometric mean of time over target is the geometric mean of
    /// the times over it). A cell without a baseline time, or a target of 0, is an error.
    pub fn target_by_workers(self, cells: &[TargetedCell]) -> Result<BTreeMap<usize, f64>, ScoreError> {
        match self {
            Self::Total => Ok(worker_targets(cells)?.into_iter().map(|(workers, target)| (workers, target as f64)).collect()),
            Self::Geometric => {
                // Per worker count: the sum of the targets' logarithms and their count.
                let mut logs: BTreeMap<usize, (f64, usize)> = BTreeMap::new();
                for cell in cells {
                    if cell.target_ns == 0 {
                        return Err(ScoreError(format!("cell {} {} at {} workers has a target of 0 ns", cell.template, cell.binding, cell.workers)));
                    }
                    let (sum, n) = logs.entry(cell.workers).or_insert((0.0, 0));
                    *sum += (cell.target_ns as f64).ln();
                    *n += 1;
                }
                Ok(logs.into_iter().map(|(workers, (sum, n))| (workers, (sum / n as f64).exp())).collect())
            }
        }
    }

    /// The rule of this aggregate's score, as records state it.
    pub fn rule(self) -> &'static str {
        match self {
            Self::Total => SCORE_RULE,
            Self::Geometric => GEOMETRIC_RULE,
        }
    }
}

/// The geometric mean of positive `values` in billionths, floored; `None` for none, or for a value that is not
/// positive and finite.
fn geometric_billionths(values: impl Iterator<Item = f64>) -> Option<u64> {
    let (mut sum, mut n) = (0.0f64, 0usize);
    for value in values {
        if !(value.is_finite() && value > 0.0) {
            return None;
        }
        sum += value.ln();
        n += 1;
    }
    (n > 0).then(|| ((sum / n as f64).exp() * 1e9).floor() as u64)
}

/// A record that cannot be scored as this module needs it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoreError(pub String);

impl fmt::Display for ScoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ScoreError {}

impl From<TotalsError> for ScoreError {
    fn from(error: TotalsError) -> Self {
        Self(error.0)
    }
}

/// `G` in integer billionths. JSON: its decimal text (`"2.345678901"`), exact and free of floating point.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct NormalizedTime {
    billionths: u64,
}

impl NormalizedTime {
    pub const fn from_billionths(billionths: u64) -> Self {
        Self { billionths }
    }

    pub fn billionths(self) -> u64 {
        self.billionths
    }

    /// For display and reports only.
    pub fn as_f64(self) -> f64 {
        self.billionths as f64 / 1e9
    }

    /// `floor(total_ns * 10^9 / target_ns)`; a zero target is an error.
    fn of(total_ns: u64, target_ns: u64) -> Result<Self, ScoreError> {
        if target_ns == 0 {
            return Err(ScoreError("a baseline total of 0 ns cannot normalize a total".into()));
        }
        let billionths = u128::from(total_ns) * 1_000_000_000 / u128::from(target_ns);
        u64::try_from(billionths).map(Self::from_billionths).map_err(|_| ScoreError(format!("{total_ns} / {target_ns} does not fit in billionths")))
    }
}

impl fmt::Display for NormalizedTime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{:09}", self.billionths / 1_000_000_000, self.billionths % 1_000_000_000)
    }
}

impl Serialize for NormalizedTime {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for NormalizedTime {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        let refuse = || serde::de::Error::custom(format!("{text:?} is not a normalized time with 9 fractional digits"));
        let (whole, fraction) = text.split_once('.').ok_or_else(refuse)?;
        if fraction.len() != 9 || !whole.bytes().chain(fraction.bytes()).all(|b| b.is_ascii_digit()) || whole.is_empty() {
            return Err(refuse());
        }
        let whole: u64 = whole.parse().map_err(|_| refuse())?;
        let fraction: u64 = fraction.parse().map_err(|_| refuse())?;
        whole.checked_mul(1_000_000_000).and_then(|w| w.checked_add(fraction)).map(Self::from_billionths).ok_or_else(refuse)
    }
}

/// The score `(F, G)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Score {
    /// F: finished cells.
    pub finished: usize,
    /// G: the cells' times over their targets, combined by the kind's aggregate.
    pub normalized_time: NormalizedTime,
}

impl Score {
    /// `Greater` when `self` is better than `other`: more finished cells, or as many and a smaller normalized time.
    pub fn rank_against(&self, other: &Score) -> Ordering {
        self.finished.cmp(&other.finished).then_with(|| other.normalized_time.cmp(&self.normalized_time))
    }

    /// Strictly better (an equal score is not better).
    pub fn is_better_than(&self, other: &Score) -> bool {
        self.rank_against(other) == Ordering::Greater
    }
}

/// One scored cell.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ScoredCell {
    pub template: String,
    pub workers: usize,
    pub status: CellStatus,
    /// The cell time (finished: the median capped at the limit; otherwise the limit).
    pub time_ns: u64,
    /// The faster baseline's median of this template at this worker count (the per-cell gap's denominator).
    pub faster_baseline_ns: u64,
}

/// The totals of one worker count.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WorkerScore {
    pub workers: usize,
    pub cells: usize,
    pub finished: usize,
    /// Sum of the cell times.
    pub total_ns: u64,
    pub duckdb_ns: u64,
    /// Umbra's total, `None` when Umbra did not time every template (`super::baselines::BaselineCell::umbra_ns`).
    pub umbra_ns: Option<u64>,
    /// The faster baseline total (`super::baselines::target_of`) and its engine.
    pub target_ns: u64,
    pub target_engine: &'static str,
    /// `total_ns / target_ns`, floored to a billionth.
    pub normalized: NormalizedTime,
    /// Every cell finished and the total is below both baseline totals (below DuckDB's when Umbra's does not exist).
    pub below_both: bool,
}

/// The score of one version at one scale under the total aggregate, with every cell and the per-worker totals.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ScaleScore {
    pub binding: String,
    pub call_limit_ns: u64,
    pub score: Score,
    /// Number of cells (templates times worker counts).
    pub cells_total: usize,
    pub workers: Vec<WorkerScore>,
    pub cells: Vec<ScoredCell>,
    /// The milestone: every cell finished and every total below both baseline totals (a report, never a stop).
    pub beats_both: bool,
    pub rule: &'static str,
}

impl ScaleScore {
    /// The worker count where `template`'s cell time is largest relative to the faster baseline's median (the
    /// largest gap; the first such count on ties), or `None` for a template without cells. The profile pass profiles
    /// each template there.
    pub fn largest_gap_workers(&self, template: &str) -> Option<usize> {
        let mut best: Option<&ScoredCell> = None;
        for cell in self.cells.iter().filter(|c| c.template == template) {
            // a/b > c/d exactly, with b, d > 0 (u128 products of u64 values).
            let larger = best.is_none_or(|b| {
                u128::from(cell.time_ns) * u128::from(b.faster_baseline_ns.max(1)) > u128::from(b.time_ns) * u128::from(cell.faster_baseline_ns.max(1))
            });
            if larger {
                best = Some(cell);
            }
        }
        best.map(|c| c.workers)
    }
}

/// The rule of the combined score of a run of several workloads (module documentation), recorded with it.
pub const COMBINED_RULE: &str = "the combined score of a run of several workloads: F = the sum of every counted workload's F, G = the sum of every \
counted workload's G (each at its own scale, in exact billionths); a version is better than another with a larger F, or the same F and a smaller G; \
there is no guard per workload";

/// The combined score of a run of several workloads (module documentation): the sums over the counted workloads, the
/// cells summed likewise, and which workloads were summed (in run order).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CombinedScore {
    pub score: Score,
    pub cells: usize,
    pub workloads: Vec<String>,
}

impl CombinedScore {
    /// The sum of `scores` (`(workload, its score, its cells)`, counted workloads only). An overflow is an error.
    pub fn of(scores: &[(&str, Score, usize)]) -> Result<Self, ScoreError> {
        let (mut finished, mut billionths, mut cells) = (0usize, 0u64, 0usize);
        for (name, score, workload_cells) in scores {
            finished = finished.checked_add(score.finished).ok_or_else(|| ScoreError(format!("the combined F overflows at {name}")))?;
            billionths = billionths.checked_add(score.normalized_time.billionths()).ok_or_else(|| ScoreError(format!("the combined G overflows at {name}")))?;
            cells = cells.checked_add(*workload_cells).ok_or_else(|| ScoreError(format!("the combined cells overflow at {name}")))?;
        }
        Ok(Self { score: Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) }, cells, workloads: scores.iter().map(|(n, _, _)| n.to_string()).collect() })
    }

    /// Strictly better ([`Score::is_better_than`] of the sums).
    pub fn is_better_than(&self, other: &CombinedScore) -> bool {
        self.score.is_better_than(&other.score)
    }
}

/// Score `cells` at `binding` against `baselines` at each count of `workers`, with the call limit `call_limit_ns`
/// (the total aggregate). Every template with a baseline cell must have exactly one cell at every worker count, and
/// no other cell may be given.
pub fn score(baselines: &Baselines, binding: &str, workers: &[usize], call_limit_ns: u64, cells: &[CellResult]) -> Result<ScaleScore, ScoreError> {
    if workers.is_empty() || call_limit_ns == 0 {
        return Err(ScoreError("a score needs at least one worker count and a positive call limit".into()));
    }
    let templates = baselines.templates();
    let mut by_cell: BTreeMap<(&str, usize), CellStatus> = BTreeMap::new();
    for cell in cells {
        if !templates.contains(cell.template.as_str()) || !workers.contains(&cell.workers) {
            return Err(ScoreError(format!("cell {} at {} workers is not a cell of this scale", cell.template, cell.workers)));
        }
        if by_cell.insert((cell.template.as_str(), cell.workers), cell.status).is_some() {
            return Err(ScoreError(format!("two results for {} at {} workers", cell.template, cell.workers)));
        }
    }
    let mut scored = Vec::new();
    let mut per_workers = Vec::new();
    for &w in workers {
        let (duckdb_ns, umbra_ns) = baselines.totals(&templates, binding, w)?;
        let (target_ns, target_engine) = target_of(duckdb_ns, umbra_ns);
        let (mut total_ns, mut finished) = (0u64, 0usize);
        for &template in &templates {
            let status = *by_cell.get(&(template, w)).ok_or_else(|| ScoreError(format!("no result for {template} at {w} workers")))?;
            let baseline = baselines.cell(template, binding, w).expect("every template of `templates` has its baseline cells (checked by totals)");
            let time_ns = status.time_ns(call_limit_ns);
            total_ns = total_ns.checked_add(time_ns).ok_or_else(|| ScoreError("total time overflows".into()))?;
            finished += usize::from(status.is_finished());
            scored.push(ScoredCell { template: template.to_string(), workers: w, status, time_ns, faster_baseline_ns: baseline.faster_ns() });
        }
        per_workers.push(WorkerScore {
            workers: w,
            cells: templates.len(),
            finished,
            total_ns,
            duckdb_ns,
            umbra_ns,
            target_ns,
            target_engine,
            normalized: NormalizedTime::of(total_ns, target_ns)?,
            below_both: finished == templates.len() && total_ns < duckdb_ns && umbra_ns.is_none_or(|umbra| total_ns < umbra),
        });
    }
    let finished = per_workers.iter().map(|w| w.finished).sum();
    let billionths = per_workers.iter().try_fold(0u64, |sum, w| sum.checked_add(w.normalized.billionths())).ok_or_else(|| ScoreError("G overflows".into()))?;
    let cells_total = templates.len() * workers.len();
    Ok(ScaleScore {
        binding: binding.to_string(),
        call_limit_ns,
        score: Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) },
        cells_total,
        beats_both: finished == cells_total && per_workers.iter().all(|w| w.below_both),
        workers: per_workers,
        cells: scored,
        rule: SCORE_RULE,
    })
}

/// The score of one dataset under either aggregate ([`Aggregate::dataset_score`]), with the same `G` per worker count.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DatasetScore {
    pub score: Score,
    pub cells: usize,
    /// Per worker count, `G` over its cells: the total over the faster baseline's total (total), or the geometric mean
    /// of time over target (geometric). Below 1 at a worker count beats the faster baseline there.
    pub by_workers: BTreeMap<usize, NormalizedTime>,
    pub rule: &'static str,
}

/// The faster baseline's total at each worker count of `cells` (`super::baselines::target_of` over the sums of the
/// cells' DuckDB and Umbra times; DuckDB's when Umbra did not time every cell there). A cell without DuckDB's time, or
/// a total of 0, is an error.
fn worker_targets(cells: &[TargetedCell]) -> Result<BTreeMap<usize, u64>, ScoreError> {
    let mut sums: BTreeMap<usize, (u64, Option<u64>)> = BTreeMap::new();
    for cell in cells {
        let duckdb = cell.duckdb_ns.ok_or_else(|| ScoreError(format!("cell {} {} at {} workers has no DuckDB time: the total aggregate sums the baselines", cell.template, cell.binding, cell.workers)))?;
        let (total_duckdb, total_umbra) = sums.entry(cell.workers).or_insert((0, Some(0)));
        *total_duckdb = total_duckdb.checked_add(duckdb).ok_or_else(|| ScoreError("a baseline total overflows".into()))?;
        *total_umbra = total_umbra.zip(cell.umbra_ns).and_then(|(total, umbra)| total.checked_add(umbra));
    }
    sums.into_iter()
        .map(|(workers, (duckdb, umbra))| match target_of(duckdb, umbra) {
            (0, _) => Err(ScoreError(format!("a baseline total of 0 ns at {workers} workers"))),
            (target, _) => Ok((workers, target)),
        })
        .collect()
}

/// Score `cells` (each with DuckDB's time and Umbra's where it timed the cell) under the total aggregate, with the call
/// limit `call_limit_ns`: per worker count the sum of the cell times over the faster baseline's total of the same cells,
/// floored to a billionth; `G` their sum ([`score`] over saved baselines computes the same). No cell or a zero call limit
/// is an error.
pub fn total_score(cells: &[TargetedCell], call_limit_ns: u64) -> Result<DatasetScore, ScoreError> {
    if cells.is_empty() || call_limit_ns == 0 {
        return Err(ScoreError("a total score needs at least one cell and a positive call limit".into()));
    }
    let targets = worker_targets(cells)?;
    let mut by_workers = BTreeMap::new();
    let mut billionths = 0u64;
    for (&workers, &target) in &targets {
        let total = cells.iter().filter(|c| c.workers == workers).try_fold(0u64, |sum, c| sum.checked_add(c.cell.time_ns(call_limit_ns))).ok_or_else(|| ScoreError("total time overflows".into()))?;
        let normalized = NormalizedTime::of(total, target)?;
        billionths = billionths.checked_add(normalized.billionths()).ok_or_else(|| ScoreError("G overflows".into()))?;
        by_workers.insert(workers, normalized);
    }
    let finished = cells.iter().filter(|c| c.cell.is_finished()).count();
    Ok(DatasetScore { score: Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) }, cells: cells.len(), by_workers, rule: SCORE_RULE })
}

/// Score `cells` (each with its target) under the geometric aggregate (module documentation), with the call limit
/// `call_limit_ns`. No cell, a zero target or a zero call limit is an error.
pub fn geometric_score(cells: &[TargetedCell], call_limit_ns: u64) -> Result<DatasetScore, ScoreError> {
    if cells.is_empty() || call_limit_ns == 0 {
        return Err(ScoreError("a geometric score needs at least one cell and a positive call limit".into()));
    }
    if let Some(cell) = cells.iter().find(|c| c.target_ns == 0) {
        return Err(ScoreError(format!("cell {} at {} workers has a target of 0 ns", cell.binding, cell.workers)));
    }
    let mut workers: Vec<usize> = cells.iter().map(|c| c.workers).collect();
    workers.sort_unstable();
    workers.dedup();
    let by_workers = workers.iter().map(|&w| Ok((w, mean_over_target(cells.iter().filter(|c| c.workers == w), call_limit_ns)?))).collect::<Result<BTreeMap<_, _>, ScoreError>>()?;
    let finished = cells.iter().filter(|c| c.cell.is_finished()).count();
    Ok(DatasetScore { score: Score { finished, normalized_time: mean_over_target(cells.iter(), call_limit_ns)? }, cells: cells.len(), by_workers, rule: GEOMETRIC_RULE })
}

/// The geometric mean over `cells` of the cell time (the call limit for an unfinished cell) over its target.
fn mean_over_target<'c>(cells: impl Iterator<Item = &'c TargetedCell>, call_limit_ns: u64) -> Result<NormalizedTime, ScoreError> {
    let ratios = cells.map(|c| c.cell.time_ns(call_limit_ns).max(1) as f64 / c.target_ns as f64);
    geometric_billionths(ratios).map(NormalizedTime::from_billionths).ok_or_else(|| ScoreError("a cell's time over its target is not a positive number".into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use gendb_runtime::worker::UnfinishedReason;

    /// Two templates, two worker counts. Totals: 1 worker DuckDB 30 ms, Umbra 12 ms (target Umbra); 32 workers DuckDB
    /// 3 ms, Umbra 4 ms (target DuckDB).
    const TARGETS: &str = r#"{
        "Q01": {"v0": {"1": {"duckdb_ms": 10, "umbra_ms": 8, "target_ms": 8, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 2, "umbra_ms": 3, "target_ms": 2, "agreement": "exact-order"}}},
        "Q02": {"v0": {"1": {"duckdb_ms": 20, "umbra_ms": 4, "target_ms": 4, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 1, "umbra_ms": 1, "target_ms": 1, "agreement": "exact-order"}}}
    }"#;
    const LIMIT: u64 = 60_000_000_000;

    fn finished(template: &str, workers: usize, median_ns: u64) -> CellResult {
        CellResult { template: template.into(), workers, status: CellStatus::Finished { median_ns } }
    }

    fn unfinished(template: &str, workers: usize, reason: UnfinishedReason) -> CellResult {
        CellResult { template: template.into(), workers, status: CellStatus::Unfinished { reason } }
    }

    fn scored(cells: &[CellResult]) -> ScaleScore {
        score(&Baselines::from_targets_json(TARGETS).unwrap(), "v0", &[1, 32], LIMIT, cells).unwrap()
    }

    /// G is the sum over worker counts of total / faster baseline total, exactly in billionths.
    #[test]
    fn normalization_divides_each_total_by_the_faster_baseline() {
        let s = scored(&[finished("Q01", 1, 6_000_000), finished("Q02", 1, 6_000_000), finished("Q01", 32, 1_000_000), finished("Q02", 32, 2_000_000)]);
        assert_eq!((s.workers[0].target_ns, s.workers[0].target_engine), (12_000_000, "umbra"));
        assert_eq!((s.workers[1].target_ns, s.workers[1].target_engine), (3_000_000, "duckdb"));
        assert_eq!(s.workers[0].normalized, NormalizedTime::from_billionths(1_000_000_000), "12 ms / 12 ms");
        assert_eq!(s.workers[1].normalized, NormalizedTime::from_billionths(1_000_000_000), "3 ms / 3 ms");
        assert_eq!(s.score, Score { finished: 4, normalized_time: NormalizedTime::from_billionths(2_000_000_000) });
        assert!(!s.beats_both, "equal totals are not below");
        let s = scored(&[finished("Q01", 1, 1_000_000), finished("Q02", 1, 2_000_000), finished("Q01", 32, 1_000_000), finished("Q02", 32, 1)]);
        assert_eq!(s.workers[0].normalized.billionths(), 250_000_000, "3 ms / 12 ms");
        assert_eq!(s.workers[1].normalized.billionths(), 333_333_666, "1.000001 ms / 3 ms, floored");
        assert!(s.beats_both);
        assert_eq!(serde_json::to_value(s.score).unwrap(), serde_json::json!({"finished": 4, "normalized_time": "0.583333666"}));
        assert_eq!(serde_json::from_value::<Score>(serde_json::to_value(s.score).unwrap()).unwrap(), s.score);
    }

    /// A training set with a statement timed on DuckDB alone: Umbra's total does not exist, so
    /// DuckDB's total is the target at every worker count, the statement's faster baseline is DuckDB's median, and the
    /// milestone needs every total below DuckDB's.
    #[test]
    fn a_statement_on_duckdb_alone_makes_duckdb_the_target() {
        let text = r#"{
            "Q01": {"v0": {"1": {"duckdb_ms": 10, "umbra_ms": 8, "target_ms": 8, "agreement": "exact-order"}}},
            "U07": {"v0": {"1": {"duckdb_ms": 5, "target_ms": 5, "agreement": "duckdb_only"}}}
        }"#;
        let baselines = Baselines::from_targets_json(text).unwrap();
        let s = score(&baselines, "v0", &[1], LIMIT, &[finished("Q01", 1, 4_000_000), finished("U07", 1, 2_000_000)]).unwrap();
        assert_eq!((s.workers[0].duckdb_ns, s.workers[0].umbra_ns, s.workers[0].target_ns, s.workers[0].target_engine), (15_000_000, None, 15_000_000, "duckdb"));
        assert_eq!(s.workers[0].normalized.billionths(), 400_000_000, "6 ms / 15 ms");
        assert_eq!(s.cells.iter().map(|c| (c.template.as_str(), c.faster_baseline_ns)).collect::<Vec<_>>(), [("Q01", 8_000_000), ("U07", 5_000_000)]);
        assert!(s.beats_both && s.workers[0].below_both, "below DuckDB, the only baseline with a total");
        assert_eq!(serde_json::to_value(&s.workers[0]).unwrap()["umbra_ns"], serde_json::Value::Null);
        let slow = score(&baselines, "v0", &[1], LIMIT, &[finished("Q01", 1, 9_000_000), finished("U07", 1, 6_000_000)]).unwrap();
        assert!(!slow.beats_both, "15 ms is not below DuckDB's 15 ms");
    }

    /// An unfinished or unchecked cell counts the call limit, and a finished median above the limit is capped.
    #[test]
    fn unfinished_cells_count_the_limit() {
        let s = scored(&[
            unfinished("Q01", 1, UnfinishedReason::OverTimeLimit),
            CellResult { template: "Q02".into(), workers: 1, status: CellStatus::Unchecked { median_ns: 5 } },
            unfinished("Q01", 32, UnfinishedReason::OverMemoryLimit),
            finished("Q02", 32, LIMIT + 7),
        ]);
        assert_eq!(s.score.finished, 1);
        assert_eq!(s.workers[0].total_ns, 2 * LIMIT);
        assert_eq!(s.workers[1].total_ns, 2 * LIMIT, "a finished median is capped at the limit");
        assert_eq!(s.cells.iter().map(|c| c.time_ns).collect::<Vec<_>>(), [LIMIT, LIMIT, LIMIT, LIMIT]);
        assert_eq!(s.workers[0].normalized.billionths(), 10_000_000_000_000, "120 s / 12 ms");
    }

    /// Better = more finished cells first, then a smaller G; an equal score is not better.
    #[test]
    fn ordering_is_finished_cells_then_normalized_time() {
        let fast_unfinished = scored(&[finished("Q01", 1, 1), finished("Q02", 1, 1), finished("Q01", 32, 1), unfinished("Q02", 32, UnfinishedReason::ChildFailure)]);
        let slow_finished = scored(&[finished("Q01", 1, 59_000_000_000), finished("Q02", 1, 59_000_000_000), finished("Q01", 32, 59_000_000_000), finished("Q02", 32, 59_000_000_000)]);
        assert!(fast_unfinished.score.normalized_time < slow_finished.score.normalized_time);
        assert!(slow_finished.score.is_better_than(&fast_unfinished.score), "F decides first");
        let faster = scored(&[finished("Q01", 1, 1), finished("Q02", 1, 1), finished("Q01", 32, 1), finished("Q02", 32, 1)]);
        assert!(faster.score.is_better_than(&slow_finished.score) && !slow_finished.score.is_better_than(&faster.score), "then G");
        assert!(!faster.score.is_better_than(&faster.score), "equal is not better");
        assert_eq!(faster.score.rank_against(&faster.score), Ordering::Equal);
    }

    /// Every cell of the scale exactly once; nothing else.
    #[test]
    fn every_cell_exactly_once() {
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        let three = [finished("Q01", 1, 1), finished("Q02", 1, 1), finished("Q01", 32, 1)];
        assert!(score(&baselines, "v0", &[1, 32], LIMIT, &three).unwrap_err().0.contains("no result for Q02 at 32"));
        let mut five = three.to_vec();
        five.extend([finished("Q02", 32, 1), finished("Q02", 32, 2)]);
        assert!(score(&baselines, "v0", &[1, 32], LIMIT, &five).unwrap_err().0.contains("two results"));
        let mut other = three.to_vec();
        other.extend([finished("Q02", 32, 1), finished("Q03", 32, 1)]);
        assert!(score(&baselines, "v0", &[1, 32], LIMIT, &other).unwrap_err().0.contains("not a cell of this scale"));
        assert!(score(&baselines, "v0", &[1, 64], LIMIT, &[]).is_err(), "no baseline at 64 workers");
        assert!(score(&baselines, "v0", &[1, 32], 0, &[]).is_err());
    }

    /// The largest gap: the worker count with the largest cell time over the faster baseline median.
    #[test]
    fn largest_gap_picks_the_worst_ratio() {
        // Q01: 1 worker 16 ms / 8 ms = 2; 32 workers 6 ms / 2 ms = 3. Q02: 1 worker 40 ms / 4 = 10; 32 workers 1 ms / 1 = 1.
        let s = scored(&[finished("Q01", 1, 16_000_000), finished("Q02", 1, 40_000_000), finished("Q01", 32, 6_000_000), finished("Q02", 32, 1_000_000)]);
        assert_eq!((s.largest_gap_workers("Q01"), s.largest_gap_workers("Q02"), s.largest_gap_workers("Q09")), (Some(32), Some(1), None));
    }

    /// The combined score of a run of several workloads: the sums of F, G and the cells over the counted workloads; a
    /// larger combined F wins first, then a smaller combined G, so a loss on one workload is accepted when another gains
    /// more (no guard); an equal sum is not better.
    #[test]
    fn the_combined_score_sums_the_counted_workloads() {
        let score = |finished: usize, billionths: u64| Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) };
        let parent = CombinedScore::of(&[("tpch", score(12, 2_545_797_717), 12), ("sec", score(18, 15_343_889_487), 18)]).unwrap();
        assert_eq!((parent.score.finished, parent.score.normalized_time.to_string(), parent.cells), (30, "17.889687204".to_string(), 30));
        assert_eq!(parent.workloads, ["tpch", "sec"]);
        // Slower on tpch, faster on sec by more: better in sum.
        let mixed = CombinedScore::of(&[("tpch", score(12, 2_600_000_000), 12), ("sec", score(18, 13_948_990_443), 18)]).unwrap();
        assert!(mixed.is_better_than(&parent) && !parent.is_better_than(&mixed));
        // Faster on tpch, slower on sec by more: worse in sum.
        let worse = CombinedScore::of(&[("tpch", score(12, 2_000_000_000), 12), ("sec", score(18, 16_000_000_000), 18)]).unwrap();
        assert!(!worse.is_better_than(&parent));
        // One more finished cell decides first, whatever G.
        let more = CombinedScore::of(&[("tpch", score(12, 9_000_000_000), 12), ("sec", score(18, 99_000_000_000), 18)]).unwrap();
        let fewer = CombinedScore::of(&[("tpch", score(11, 1), 12), ("sec", score(18, 1), 18)]).unwrap();
        assert!(more.is_better_than(&fewer));
        assert!(!parent.is_better_than(&parent.clone()), "equal is not better");
        assert!(CombinedScore::of(&[("a", score(1, u64::MAX), 1), ("b", score(1, 1), 1)]).is_err(), "an overflow is refused");
        assert_eq!(serde_json::to_value(&parent).unwrap(), serde_json::json!({"score":{"finished":30,"normalized_time":"17.889687204"},"cells":30,"workloads":["tpch","sec"]}));
    }

    #[test]
    fn normalized_time_text_is_exact() {
        for (billionths, text) in [(0, "0.000000000"), (2_345_678_901, "2.345678901"), (1, "0.000000001")] {
            let t = NormalizedTime::from_billionths(billionths);
            assert_eq!(t.to_string(), text);
            assert_eq!(serde_json::from_value::<NormalizedTime>(serde_json::json!(text)).unwrap(), t);
        }
        for bad in ["1.5", "1", "-1.000000000", "1.00000000x", ".000000001"] {
            assert!(serde_json::from_value::<NormalizedTime>(serde_json::json!(bad)).is_err(), "{bad}");
        }
    }

    fn targeted(binding: &str, workers: usize, cell: CellStatus, target_ns: u64) -> TargetedCell {
        TargetedCell { template: "Q18".into(), binding: binding.into(), workers, cell, target_ns, duckdb_ns: None, umbra_ns: None, hot_calls: None }
    }

    /// The total aggregate over targeted cells with their baselines is the score over the saved baselines of the same
    /// cells ([`score`]), per worker count and in sum; a worker count with a cell Umbra did not time takes DuckDB's total;
    /// a cell without DuckDB's time is refused. Each cell's share of G sums to it.
    #[test]
    fn the_total_aggregate_over_targeted_cells_is_the_saved_baselines_score() {
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        let results = [finished("Q01", 1, 6_000_000), finished("Q02", 1, 6_000_000), finished("Q01", 32, 1_000_000), unfinished("Q02", 32, UnfinishedReason::OverTimeLimit)];
        let saved = score(&baselines, "v0", &[1, 32], LIMIT, &results).unwrap();
        let cells: Vec<TargetedCell> = results
            .iter()
            .map(|r| {
                let b = baselines.cell(&r.template, "v0", r.workers).unwrap();
                TargetedCell { template: r.template.clone(), binding: "v0".into(), workers: r.workers, cell: r.status, target_ns: b.faster_ns(), duckdb_ns: Some(b.duckdb_ns), umbra_ns: b.umbra_ns, hot_calls: None }
            })
            .collect();
        let total = total_score(&cells, LIMIT).unwrap();
        assert_eq!(total.score, saved.score);
        assert_eq!(total.by_workers.values().copied().collect::<Vec<_>>(), saved.workers.iter().map(|w| w.normalized).collect::<Vec<_>>());
        let shares: f64 = Aggregate::Total.cell_shares(&cells, LIMIT).unwrap().iter().sum();
        assert!((shares - saved.score.normalized_time.as_f64()).abs() < 1e-6, "{shares}");
        let mut duckdb_alone = cells.clone();
        duckdb_alone[0].umbra_ns = None;
        assert_eq!(total_score(&duckdb_alone, LIMIT).unwrap().by_workers[&1], NormalizedTime::from_billionths(400_000_000), "12 ms over DuckDB's 30 ms");
        duckdb_alone[0].duckdb_ns = None;
        assert!(total_score(&duckdb_alone, LIMIT).is_err() && total_score(&[], LIMIT).is_err());
    }

    /// The geometric aggregate: G is the geometric mean over the cells of time over target (each cell weighing the
    /// same), also per worker count; an unfinished cell counts the call limit; no cell or a zero target is refused.
    #[test]
    fn the_geometric_aggregate_is_the_geometric_mean_of_time_over_target() {
        let done = |median_ns: u64| CellStatus::Finished { median_ns };
        let cells = [targeted("v0", 1, done(50), 100), targeted("v1", 1, done(400), 100), targeted("v0", 2, done(100), 100), targeted("v1", 2, done(100), 100)];
        let g = geometric_score(&cells, LIMIT).unwrap();
        assert_eq!((g.score.finished, g.cells), (4, 4));
        assert_eq!(g.by_workers[&1], NormalizedTime::from_billionths(1_414_213_562), "sqrt(0.5 * 4)");
        assert_eq!(g.by_workers[&2], NormalizedTime::from_billionths(1_000_000_000));
        assert!((g.score.normalized_time.as_f64() - 2f64.powf(0.25)).abs() < 1e-8, "{g:?}");
        let stopped = [targeted("v0", 1, CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }, 1_000), targeted("v0", 2, done(1_000), 1_000)];
        let g = geometric_score(&stopped, 4_000).unwrap();
        assert_eq!((g.score.finished, g.by_workers[&1]), (1, NormalizedTime::from_billionths(4_000_000_000)), "an unfinished cell at the call limit");
        assert!(geometric_score(&[], LIMIT).is_err() && geometric_score(&[targeted("v0", 1, done(1), 0)], LIMIT).is_err());
    }

    /// The time a success test compares with, per worker count (the feedback's target of each test): the geometric mean
    /// of the targets (geometric: its value times this target is the geometric mean of the times, also beyond 18 s), or
    /// the faster baseline's total (total).
    #[test]
    fn the_target_of_a_worker_count_is_the_aggregate_of_the_targets() {
        let done = |median_ns: u64| CellStatus::Finished { median_ns };
        let cells = [targeted("v0", 1, done(50), 100), targeted("v1", 1, done(400), 400), targeted("v0", 2, done(30_000_000_000), 60_000_000_000)];
        let targets = Aggregate::Geometric.target_by_workers(&cells).unwrap();
        assert!((targets[&1] - 200.0).abs() < 1e-9 && (targets[&2] - 6e10).abs() < 1.0, "{targets:?}");
        let value = geometric_score(&cells, LIMIT * 100).unwrap().by_workers[&1].as_f64();
        assert!((value * targets[&1] - (50.0f64 * 400.0).sqrt()).abs() < 1e-6, "the value times the target is the geometric mean of the times");
        assert!(Aggregate::Geometric.target_by_workers(&[targeted("v0", 1, done(1), 0)]).is_err());
        let with = |cell: TargetedCell, duckdb: u64, umbra: Option<u64>| TargetedCell { duckdb_ns: Some(duckdb), umbra_ns: umbra, ..cell };
        let baselines = [with(targeted("v0", 1, done(5), 10), 30, Some(10)), with(targeted("v1", 1, done(5), 20), 20, Some(20))];
        assert_eq!(Aggregate::Total.target_by_workers(&baselines).unwrap()[&1], 30.0, "Umbra's total 30 against DuckDB's 50");
    }

    /// A group at equal weight: F summed; G the mean (total) or the geometric mean (geometric) of the members' G.
    #[test]
    fn a_group_weighs_its_members_equally_by_the_aggregate() {
        let score = |finished: usize, billionths: u64| Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) };
        assert_eq!(Aggregate::Total.group(&[score(12, 2_000_000_000), score(6, 1_000_000_001)]), Some(score(18, 1_500_000_000)), "F summed, G averaged");
        let geometric = Aggregate::Geometric.group(&[score(2, 500_000_000), score(3, 2_000_000_000)]).unwrap();
        assert!(geometric.finished == 5 && geometric.normalized_time.billionths().abs_diff(1_000_000_000) <= 1, "the geometric mean of 0.5 and 2: {geometric:?}");
        assert_eq!(Aggregate::Total.group(&[]), None);
        assert_eq!(Aggregate::Geometric.group(&[score(1, 0)]), None, "a G of 0 has no logarithm");
        assert_eq!((Aggregate::Total.rule(), Aggregate::Geometric.rule()), (SCORE_RULE, GEOMETRIC_RULE));
    }
}
