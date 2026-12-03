//! The noise of identical code. An **A/A race** is the interleaved race (`super::race`) with the same version on both
//! sides; its cells give the distribution of a comparison's ratio under "no change", and a difference inside that
//! distribution's central 95% is "equal within noise". The engine's intervals are reports (`gendb engine aa-race` and
//! the identical-code races a run times anyway, `engine::aa_race`; its acceptance does not read them); the step of
//! robust code synthesis decides by its interval ([`classify`], `generalization::score`).
//!
//! The noise is measured on the quantity that is compared (one function for both kinds and both aggregates,
//! [`noise_of_datasets`]; the engine's report of one scored race, [`noise_of_race`]): A/A races on every dataset of the
//! score, and the interval of that score's `G`:
//! - every cell gives each side's cell time as the score counts it (`super::cell::CellStatus::time_ns`: its median hot
//!   call, the call limit when unfinished) over the cell's share of the target under the kind's aggregate
//!   (`super::score::Aggregate`): under the total aggregate the faster baseline's total at its worker count
//!   (`super::score::WorkerScore::target_ns`), so that the sum over a dataset's cells of a side is that side's `G` there
//!   ([`normalized_cells`]); under the geometric aggregate the cell's own target, so that the geometric mean over a
//!   dataset's cells is that side's `G` there;
//! - the statistic is the ratio `G_B / G_A` (side B the race's candidate side) of the score every comparison of two
//!   versions reports ([`classify`]): per side `G = G_given + G_cases`, `G_given` over the given datasets and `G_cases`
//!   over the held cases, each its datasets' `G` at equal weight (the mean under the total aggregate, the geometric mean
//!   under the geometric one; one dataset is its own), as `generalization::score::two_part` scores a comparison; over
//!   one dataset this is `Σb / Σa` (total, [`resampled_ratios`]) or the geometric mean of the cells' `b / a`
//!   (geometric);
//! - the cells are resampled with replacement within each dataset (the bootstrap; [`RESAMPLES`] resamples, each drawing
//!   as many cells of every dataset as it has, by a SplitMix64 generator from the recorded seed, so the interval is the
//!   same for the same seed), each resample giving the statistic over its cells;
//! - the two sides of an A/A race are exchangeable (identical code; the order alternates, ABBA), so a resampled ratio `r`
//!   is as likely as `1/r`: the no-change distribution counts each resample both ways, symmetric in the logarithm and
//!   centered on 1;
//! - the **noise interval** is its central [`CENTRAL_PERCENT`]% (the usual convention of statistics, not a tuned value):
//!   `[1/h, h]` with `h` the nearest-rank 95th percentile of `max(r, 1/r)`. The record also keeps the central 95% of the
//!   resampled ratios themselves (`resampled_central`), which is not centered on 1 when the race's own ratio is not.
//!
//! [`classify`] decides a comparison of a base and a candidate by the score's order with the interval: more finished
//! cells is better and fewer worse (a count has no noise); with as many, a ratio of normalized times below the interval
//! is better, above it worse, inside it equal within noise ([`Difference`]).
//!
//! Arithmetic over recorded cells only (floating point: a report, never a decision of acceptance); no performance claim.

use super::race::RaceReport;
use super::score::{Aggregate, ScaleScore, Score};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};

/// Bootstrap resamples per interval.
pub const RESAMPLES: usize = 10_000;
/// The central share of the no-change distribution that is noise, in percent.
pub const CENTRAL_PERCENT: usize = 95;
/// The seed of every interval GenDB computes (recorded with it).
pub const DEFAULT_SEED: u64 = 0x6e6f_6973_655f_6161;
/// A noise record's file beside its race (`noise.json`).
pub const NOISE_FILE: &str = "noise.json";

/// The rule as recorded with every noise record of the total aggregate.
pub const NOISE_RULE: &str = "the noise of identical code: an A/A race (one version on both sides of the interleaved race) on every dataset of the \
score compared; per cell each side's time as the score counts it over the faster baseline's total at its worker count (a dataset's cells sum to the \
side's G there); the statistic G_B / G_A of that score, G = G_given + G_cases (G_given the mean of the given datasets' G, G_cases the mean of the \
held cases' G; one dataset is its own); the cells resampled with replacement within each dataset (10000 resamples, SplitMix64 from the recorded \
seed), each resampled ratio r counted as r and 1/r (the sides are exchangeable); the noise interval is the central 95% of that distribution, \
[1/h, h] with h the nearest-rank 95th percentile of max(r, 1/r)";

/// The rule as recorded with every noise record of the geometric aggregate.
pub const GEOMETRIC_NOISE_RULE: &str = "the noise of identical code: an A/A race (one version on both sides of the interleaved race) on every dataset of \
the score compared; per cell each side's time as the score counts it over the cell's target (their geometric mean is the side's G on the dataset); \
the statistic G_B / G_A of that score, G = G_given + G_cases (G_given the geometric mean of the given datasets' G, G_cases that of the held cases' \
G; one dataset is its own); the cells resampled with replacement within each dataset (10000 resamples, SplitMix64 from the recorded seed), each \
resampled ratio r counted as r and 1/r (the sides are exchangeable); the noise interval is the central 95% of that distribution, [1/h, h] with h the \
nearest-rank 95th percentile of max(r, 1/r)";

/// A ratio range `[low, high]` (candidate over base; below 1 the candidate is faster).
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct NoiseInterval {
    pub low: f64,
    pub high: f64,
}

impl NoiseInterval {
    /// Whether `ratio` lies inside (bounds included).
    pub fn contains(&self, ratio: f64) -> bool {
        self.low <= ratio && ratio <= self.high
    }
}

/// One dataset of the score whose noise is measured ([`noise_of_datasets`]): its A/A race and each cell's normalized
/// time on both sides.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct NoiseDataset {
    /// The dataset's name in the score (`generalization::score::GIVEN`, a counted workload, or a held case).
    pub name: String,
    /// A given dataset (its `G` is part of `G_given`); else a held case (`G_cases`).
    pub given: bool,
    /// The version timed against itself there, and that race's record.
    pub version: String,
    pub race: PathBuf,
    /// Per cell, side A's and side B's time as the score counts it over the cell's share of the target
    /// (`super::score::Aggregate::cell_shares`).
    pub pairs: Vec<(f64, f64)>,
    /// Pairs where exactly one side finished.
    pub one_side_unfinished: usize,
    /// Pairs left out of `pairs` because a side did not finish (the step's noise counts only cells where both sides
    /// finished; absent in older records: none left out).
    #[serde(default)]
    pub left_out: usize,
}

/// The noise record of the A/A races over the datasets of a score.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Noise {
    pub format_version: u32,
    /// The first dataset's A/A race (every race: `datasets`).
    pub race: PathBuf,
    /// The two sides' labels as the race recorded them.
    pub sides: [String; 2],
    pub seed: u64,
    pub resamples: usize,
    /// Cells resampled (every cell of every dataset).
    pub cells: usize,
    /// Pairs where exactly one side finished (they enter with the call limit, as in the score).
    pub one_side_unfinished: usize,
    /// Every dataset of the score and its A/A race (absent in records made before the noise covered several datasets:
    /// one race on the given data).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub datasets: Vec<NoiseDataset>,
    /// The race's own ratio `G_B / G_A`.
    pub observed_ratio: f64,
    /// The central 95% of the resampled ratios (not mirrored).
    pub resampled_central: NoiseInterval,
    /// The noise interval (mirrored, centered on 1).
    pub interval: NoiseInterval,
    pub rule: String,
}

/// Why no interval could be computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoiseError(pub String);

impl fmt::Display for NoiseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for NoiseError {}

/// SplitMix64 (Steele, Lea and Flood 2014): a small deterministic generator, enough for resampling indices.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// An index in `0..n` (`n > 0`), by the multiply-shift reduction.
    fn index(&mut self, n: usize) -> usize {
        ((u128::from(self.next()) * n as u128) >> 64) as usize
    }
}

/// Each cell's normalized time on both sides `(a, b)` of a race's scores (module documentation): the cell time over the
/// faster baseline's total at its worker count. Refused: scores of different cells.
pub fn normalized_cells(a: &ScaleScore, b: &ScaleScore) -> Result<Vec<(f64, f64)>, NoiseError> {
    let target = |score: &ScaleScore| -> BTreeMap<usize, u64> { score.workers.iter().map(|w| (w.workers, w.target_ns)).collect() };
    let (targets_a, targets_b) = (target(a), target(b));
    let times_b: BTreeMap<(&str, usize), u64> = b.cells.iter().map(|c| ((c.template.as_str(), c.workers), c.time_ns)).collect();
    if a.cells.len() != times_b.len() {
        return Err(NoiseError("the two sides were scored over different cells".into()));
    }
    a.cells
        .iter()
        .map(|cell| {
            let time_b = times_b.get(&(cell.template.as_str(), cell.workers)).ok_or_else(|| NoiseError(format!("{} at {} workers has one side only", cell.template, cell.workers)))?;
            let (Some(&ta), Some(&tb)) = (targets_a.get(&cell.workers), targets_b.get(&cell.workers)) else {
                return Err(NoiseError(format!("no baseline total at {} workers", cell.workers)));
            };
            if ta == 0 || tb == 0 || cell.time_ns == 0 || *time_b == 0 {
                return Err(NoiseError(format!("{} at {} workers: a zero time or baseline total cannot be resampled", cell.template, cell.workers)));
            }
            Ok((cell.time_ns as f64 / ta as f64, *time_b as f64 / tb as f64))
        })
        .collect()
}

/// The statistic `Σb / Σa` over `resamples` bootstrap resamples of `cells` (module documentation, the total aggregate),
/// drawn from `seed`.
pub fn resampled_ratios(cells: &[(f64, f64)], seed: u64, resamples: usize) -> Vec<f64> {
    let mut generator = SplitMix64(seed);
    let n = cells.len();
    (0..resamples)
        .map(|_| {
            let (mut a, mut b) = (0.0, 0.0);
            for _ in 0..n {
                let (x, y) = cells[generator.index(n)];
                a += x;
                b += y;
            }
            b / a
        })
        .collect()
}

/// The nearest-rank percentile `per_mille / 1000` of sorted `values` (non-empty).
fn percentile(sorted: &[f64], per_mille: usize) -> f64 {
    let rank = (per_mille * sorted.len()).div_ceil(1000).max(1);
    sorted[rank.min(sorted.len()) - 1]
}

/// `(noise interval, resampled central)` of resampled ratios (module documentation): the mirrored central
/// [`CENTRAL_PERCENT`]%, and the plain central share of the ratios themselves.
pub fn intervals_of(ratios: &[f64]) -> Result<(NoiseInterval, NoiseInterval), NoiseError> {
    if ratios.is_empty() || ratios.iter().any(|r| !r.is_finite() || *r <= 0.0) {
        return Err(NoiseError("the resampled ratios are empty or not positive".into()));
    }
    let mut sorted = ratios.to_vec();
    sorted.sort_by(f64::total_cmp);
    let tail = (1000 - CENTRAL_PERCENT * 10) / 2;
    let central = NoiseInterval { low: percentile(&sorted, tail), high: percentile(&sorted, 1000 - tail) };
    let mut spreads: Vec<f64> = ratios.iter().map(|r| r.max(1.0 / r)).collect();
    spreads.sort_by(f64::total_cmp);
    let h = percentile(&spreads, CENTRAL_PERCENT * 10);
    Ok((NoiseInterval { low: 1.0 / h, high: h }, central))
}

/// Each pair's values as the aggregate accumulates them over a dataset: the share itself (total: summed) or its
/// logarithm (geometric: averaged, then exponentiated).
fn accumulated(aggregate: Aggregate, share: f64) -> f64 {
    match aggregate {
        Aggregate::Total => share,
        Aggregate::Geometric => share.ln(),
    }
}

/// A dataset's `G` from its `n` cells' accumulated values `sum` ([`accumulated`]).
fn dataset_g(aggregate: Aggregate, sum: f64, n: usize) -> f64 {
    match aggregate {
        Aggregate::Total => sum,
        Aggregate::Geometric => (sum / n as f64).exp(),
    }
}

/// The datasets' `G` at equal weight (module documentation): the mean (total) or the geometric mean (geometric); one
/// dataset is its own; `None` for none.
fn grouped_g(aggregate: Aggregate, values: &[f64]) -> Option<f64> {
    match values {
        [] => None,
        [one] => Some(*one),
        many => Some(match aggregate {
            Aggregate::Total => many.iter().sum::<f64>() / many.len() as f64,
            Aggregate::Geometric => (many.iter().map(|g| g.ln()).sum::<f64>() / many.len() as f64).exp(),
        }),
    }
}

/// One side's `G = G_given + G_cases` from each dataset's `(given, G)`.
fn two_part_g(aggregate: Aggregate, parts: &[(bool, f64)]) -> f64 {
    let of = |given: bool| parts.iter().filter(|(g, _)| *g == given).map(|(_, value)| *value).collect::<Vec<f64>>();
    let cases = grouped_g(aggregate, &of(false));
    let given = grouped_g(aggregate, &of(true)).unwrap_or(0.0);
    cases.map_or(given, |cases| given + cases)
}

/// The statistic `G_B / G_A` of the score over `datasets` (module documentation) with each dataset's cells chosen by
/// `pick(dataset, k)` for `k` in `0..n` (`n` its cells): the observed cells (`pick` the identity) or a resample.
fn score_ratio(aggregate: Aggregate, datasets: &[NoiseDataset], mut pick: impl FnMut(usize, usize) -> usize) -> f64 {
    let (mut a, mut b) = (Vec::with_capacity(datasets.len()), Vec::with_capacity(datasets.len()));
    for (d, dataset) in datasets.iter().enumerate() {
        let n = dataset.pairs.len();
        let (mut sum_a, mut sum_b) = (0.0, 0.0);
        for k in 0..n {
            let (x, y) = dataset.pairs[pick(d, k)];
            sum_a += accumulated(aggregate, x);
            sum_b += accumulated(aggregate, y);
        }
        a.push((dataset.given, dataset_g(aggregate, sum_a, n)));
        b.push((dataset.given, dataset_g(aggregate, sum_b, n)));
    }
    two_part_g(aggregate, &b) / two_part_g(aggregate, &a)
}

/// The noise record of A/A races over `datasets`, the datasets of a score compared under `aggregate` (module
/// documentation): the interval of the score's `G_B / G_A`, the cells resampled within each dataset from `seed`; `sides`
/// the two sides' labels. Refused: no given dataset, a dataset without cells, a normalized time that is not a positive
/// number.
pub fn noise_of_datasets(aggregate: Aggregate, datasets: Vec<NoiseDataset>, sides: [String; 2], seed: u64) -> Result<Noise, NoiseError> {
    if !datasets.iter().any(|d| d.given) {
        return Err(NoiseError("an A/A race without a given dataset".into()));
    }
    if let Some(empty) = datasets.iter().find(|d| d.pairs.is_empty()) {
        return Err(NoiseError(format!("an A/A race without cells on {}", empty.name)));
    }
    if datasets.iter().flat_map(|d| &d.pairs).any(|(a, b)| !(a.is_finite() && b.is_finite() && *a > 0.0 && *b > 0.0)) {
        return Err(NoiseError("a cell's normalized time is not a positive number".into()));
    }
    let observed_ratio = score_ratio(aggregate, &datasets, |_, k| k);
    let mut generator = SplitMix64(seed);
    let resampled: Vec<f64> = (0..RESAMPLES).map(|_| score_ratio(aggregate, &datasets, |d, _| generator.index(datasets[d].pairs.len()))).collect();
    let (interval, resampled_central) = intervals_of(&resampled)?;
    let rule = match aggregate {
        Aggregate::Total => NOISE_RULE,
        Aggregate::Geometric => GEOMETRIC_NOISE_RULE,
    };
    Ok(Noise {
        format_version: 1,
        race: datasets[0].race.clone(),
        sides,
        seed,
        resamples: RESAMPLES,
        cells: datasets.iter().map(|d| d.pairs.len()).sum(),
        one_side_unfinished: datasets.iter().map(|d| d.one_side_unfinished).sum(),
        observed_ratio,
        resampled_central,
        interval,
        rule: rule.to_string(),
        datasets,
    })
}

/// The noise record of the engine's scored A/A race `report` recorded at `race` (the total aggregate, one given dataset
/// at the race's binding; module documentation), resampled from `seed`.
pub fn noise_of_race(report: &RaceReport, race: &Path, seed: u64) -> Result<Noise, NoiseError> {
    let pairs = normalized_cells(&report.parent_score, &report.candidate_score)?;
    let one_side_unfinished = report.pairs.iter().filter(|p| p.timing.parent.status.is_finished() != p.timing.candidate.status.is_finished()).count();
    let dataset = NoiseDataset { name: report.binding.clone(), given: true, version: report.parent.clone(), race: race.to_path_buf(), pairs, one_side_unfinished, left_out: 0 };
    noise_of_datasets(Aggregate::Total, vec![dataset], [report.parent.clone(), report.candidate.clone()], seed)
}

/// How a candidate compares with a base under a noise interval.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Difference {
    Better,
    EqualWithinNoise,
    Worse,
}

/// One comparison: its difference, the ratio of normalized times when both finished as many cells, and the reason.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Comparison {
    pub difference: Difference,
    /// `G_candidate / G_base` (`None` when the finished cells differ, or the base's `G` is 0).
    pub normalized_time_ratio: Option<f64>,
    pub reason: String,
}

/// A ratio (candidate over base) against `interval`: below it better, above it worse, inside equal within noise.
pub fn classify_ratio(ratio: f64, interval: &NoiseInterval) -> Difference {
    if ratio < interval.low {
        Difference::Better
    } else if ratio > interval.high {
        Difference::Worse
    } else {
        Difference::EqualWithinNoise
    }
}

/// The candidate's score against the base's under `interval` (module documentation).
pub fn classify(base: &Score, candidate: &Score, interval: &NoiseInterval) -> Comparison {
    let cells = |s: &Score| s.finished;
    if cells(candidate) != cells(base) {
        let difference = if cells(candidate) > cells(base) { Difference::Better } else { Difference::Worse };
        return Comparison { difference, normalized_time_ratio: None, reason: format!("finished cells {} vs {} (base first): a count, no noise applies", base.finished, candidate.finished) };
    }
    let (g_base, g_candidate) = (base.normalized_time.billionths(), candidate.normalized_time.billionths());
    if g_base == 0 {
        let difference = if g_candidate == 0 { Difference::EqualWithinNoise } else { Difference::Worse };
        return Comparison { difference, normalized_time_ratio: None, reason: "the base's normalized time is 0".into() };
    }
    let ratio = g_candidate as f64 / g_base as f64;
    let difference = classify_ratio(ratio, interval);
    let reason = format!("as many finished cells ({}); normalized time ratio {ratio:.4} against the noise interval [{:.4}, {:.4}]", base.finished, interval.low, interval.high);
    Comparison { difference, normalized_time_ratio: Some(ratio), reason }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    use crate::evaluation::baselines::Baselines;
    use crate::evaluation::cell::{CellResult, CellStatus};
    use crate::evaluation::race::{PairTiming, RacePair, SideCell, SideSource};
    use crate::evaluation::score::{NormalizedTime, score};

    const TARGETS: &str = r#"{
        "Q01": {"v0": {"1": {"duckdb_ms": 10, "umbra_ms": 8, "target_ms": 8, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 2, "umbra_ms": 3, "target_ms": 2, "agreement": "exact-order"}}},
        "Q02": {"v0": {"1": {"duckdb_ms": 20, "umbra_ms": 4, "target_ms": 4, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 1, "umbra_ms": 1, "target_ms": 1, "agreement": "exact-order"}}}
    }"#;
    const LIMIT: u64 = 60_000_000_000;
    const MS: u64 = 1_000_000;

    fn scored(medians: &[(&str, usize, u64)]) -> ScaleScore {
        let cells: Vec<CellResult> = medians.iter().map(|(t, w, ms)| CellResult { template: t.to_string(), workers: *w, status: CellStatus::Finished { median_ns: ms * MS } }).collect();
        score(&Baselines::from_targets_json(TARGETS).unwrap(), "v0", &[1, 32], LIMIT, &cells).unwrap()
    }

    /// An A/A race report of the canned cells (side A, side B), every pair finished on both sides.
    pub(crate) fn aa_report(a: &[(&str, usize, u64)], b: &[(&str, usize, u64)]) -> RaceReport {
        let (parent_score, candidate_score) = (scored(a), scored(b));
        let side = |ms: u64| SideCell { status: CellStatus::Finished { median_ns: ms * MS }, source: SideSource::Measured, timed: None, unfinished: None };
        let pairs = a.iter().zip(b).map(|((t, w, x), (_, _, y))| RacePair { template: t.to_string(), binding: "v0".into(), workers: *w,
            timing: PairTiming { run_order: vec![], load_average: None, quiet_wait: None, parent: side(*x), candidate: side(*y), candidate_over_parent: Some(*y as f64 / *x as f64) }, retimed: None }).collect();
        RaceReport { parent: "v000 (side A)".into(), candidate: "v000 (side B)".into(), binding: "v0".into(), window_start_unix_ms: 0, window_end_unix_ms: 1, pairs, calls_per_cell: 4,
            candidate_better: candidate_score.score.is_better_than(&parent_score.score), parent_score, candidate_score, children_run: 8, parent_children_skipped: 0, retimed_pairs: 0,
            reused: None, rule: crate::evaluation::race::RACE_RULE }
    }

    pub(crate) const SIDE_A: [(&str, usize, u64); 4] = [("Q01", 1, 6), ("Q02", 1, 6), ("Q01", 32, 1), ("Q02", 32, 2)];
    pub(crate) const SIDE_B: [(&str, usize, u64); 4] = [("Q01", 1, 7), ("Q02", 1, 5), ("Q01", 32, 1), ("Q02", 32, 2)];

    /// Each cell's normalized time sums to its side's G; the race's own ratio is G_B / G_A.
    #[test]
    fn normalized_cells_sum_to_each_sides_normalized_time() {
        let report = aa_report(&SIDE_A, &SIDE_B);
        let cells = normalized_cells(&report.parent_score, &report.candidate_score).unwrap();
        let (a, b) = cells.iter().fold((0.0, 0.0), |(a, b), (x, y)| (a + x, b + y));
        assert!((a - report.parent_score.score.normalized_time.as_f64()).abs() < 1e-6, "{a}");
        assert!((b - report.candidate_score.score.normalized_time.as_f64()).abs() < 1e-6, "{b}");
        let other = scored(&[("Q01", 1, 6), ("Q02", 1, 6), ("Q01", 32, 1), ("Q02", 32, 2)]);
        let mut fewer = other.clone();
        fewer.cells.pop();
        assert!(normalized_cells(&other, &fewer).is_err(), "different cells are refused");
    }

    /// The bootstrap is deterministic for a seed, differs for another seed, and resamples the cells' sums.
    #[test]
    fn the_bootstrap_is_deterministic_for_a_seed() {
        let cells = [(1.0, 1.1), (2.0, 1.8), (0.5, 0.55), (3.0, 3.0)];
        let first = resampled_ratios(&cells, 42, 1000);
        assert_eq!(first, resampled_ratios(&cells, 42, 1000), "the same seed gives the same resamples");
        assert_ne!(first, resampled_ratios(&cells, 43, 1000), "another seed draws others");
        assert_eq!(first.len(), 1000);
        let (lowest, highest) = (cells.iter().map(|(a, b)| b / a).fold(f64::MAX, f64::min), cells.iter().map(|(a, b)| b / a).fold(0.0, f64::max));
        assert!(first.iter().all(|r| *r >= lowest - 1e-12 && *r <= highest + 1e-12), "a ratio of sums lies between the cells' ratios");
        let report = aa_report(&SIDE_A, &SIDE_B);
        let (one, two) = (noise_of_race(&report, Path::new("aa.json"), 7).unwrap(), noise_of_race(&report, Path::new("aa.json"), 7).unwrap());
        assert_eq!(one, two, "the record is the same for the same seed");
    }

    /// The noise interval is symmetric in the logarithm and contains 1; it covers the race's own ratio; identical cells
    /// give the point [1, 1]; a noisier race gives a wider interval.
    #[test]
    fn the_noise_interval_is_centered_on_one_and_widens_with_noise() {
        let report = aa_report(&SIDE_A, &SIDE_B);
        let noise = noise_of_race(&report, Path::new("aa.json"), DEFAULT_SEED).unwrap();
        let NoiseInterval { low, high } = noise.interval;
        assert!(low < 1.0 && 1.0 < high, "{low} {high}");
        assert!((low * high - 1.0).abs() < 1e-12, "[1/h, h]");
        assert!(noise.interval.contains(noise.observed_ratio) && noise.interval.contains(1.0 / noise.observed_ratio));
        assert!(noise.resampled_central.contains(noise.observed_ratio));
        assert_eq!((noise.cells, noise.resamples, noise.one_side_unfinished), (4, RESAMPLES, 0));
        let same = noise_of_race(&aa_report(&SIDE_A, &SIDE_A), Path::new("aa.json"), DEFAULT_SEED).unwrap();
        assert_eq!((same.interval, same.observed_ratio), (NoiseInterval { low: 1.0, high: 1.0 }, 1.0), "identical times: no noise");
        let noisier = noise_of_race(&aa_report(&SIDE_A, &[("Q01", 1, 9), ("Q02", 1, 4), ("Q01", 32, 1), ("Q02", 32, 3)]), Path::new("aa.json"), DEFAULT_SEED).unwrap();
        assert!(noisier.interval.high > high, "{} > {high}", noisier.interval.high);
        assert!(intervals_of(&[]).is_err() && intervals_of(&[1.0, f64::NAN]).is_err());
        assert_eq!(percentile(&[1.0, 2.0, 3.0, 4.0], 950), 4.0, "nearest rank");
        assert_eq!(percentile(&[1.0, 2.0, 3.0, 4.0], 25), 1.0);
    }

    /// Classification: the finished cells decide first; with as many, the ratio of normalized times against the
    /// interval (bounds inside).
    #[test]
    fn classification_is_finished_cells_then_the_ratio_against_the_interval() {
        let interval = NoiseInterval { low: 0.95, high: 1.0 / 0.95 };
        let score = |finished: usize, billionths: u64| Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) };
        let base = score(12, 2_000_000_000);
        let c = |s: Score| classify(&base, &s, &interval);
        assert_eq!(c(score(12, 1_800_000_000)).difference, Difference::Better);
        assert_eq!(c(score(12, 1_960_000_000)).difference, Difference::EqualWithinNoise);
        assert_eq!(c(score(12, 2_090_000_000)).difference, Difference::EqualWithinNoise);
        assert_eq!(c(score(12, 2_200_000_000)).difference, Difference::Worse);
        assert_eq!(c(score(12, 1_900_000_000)).difference, Difference::EqualWithinNoise, "the low bound is inside");
        assert_eq!(c(score(12, 1_800_000_000)).normalized_time_ratio, Some(0.9));
        let more = c(score(13, 9_000_000_000));
        assert_eq!((more.difference, more.normalized_time_ratio), (Difference::Better, None), "one more finished cell wins whatever G");
        assert_eq!(c(score(11, 1)).difference, Difference::Worse);
        assert_eq!(classify(&score(1, 0), &score(1, 0), &interval).difference, Difference::EqualWithinNoise);
        assert_eq!(classify_ratio(0.5, &interval), Difference::Better);
        assert_eq!(serde_json::to_value(Difference::EqualWithinNoise).unwrap(), serde_json::json!("equal_within_noise"));
    }

    fn dataset(name: &str, given: bool, pairs: &[(f64, f64)]) -> NoiseDataset {
        NoiseDataset { name: name.into(), given, version: "0000".into(), race: PathBuf::from(format!("{name}/race.json")), pairs: pairs.to_vec(), one_side_unfinished: 0, left_out: 0 }
    }

    fn sides() -> [String; 2] {
        ["0000 (side A)".into(), "0000 (side B)".into()]
    }

    /// One given dataset under the geometric aggregate: the statistic is the geometric mean of the cells' ratios (the
    /// ratio of the two sides' geometric G, whatever each cell's target); identical cells give the point [1, 1]; the rule
    /// names it; a dataset without cells, a time that is not positive, or no given dataset is refused.
    #[test]
    fn the_geometric_noise_of_one_dataset_is_the_ratio_of_geometric_means() {
        let cells = [(0.5, 0.55), (2.0, 1.8), (1.0, 1.0), (4.0, 4.4)];
        let noise = noise_of_datasets(Aggregate::Geometric, vec![dataset("given", true, &cells)], sides(), DEFAULT_SEED).unwrap();
        assert!((noise.observed_ratio.ln() - (1.1f64.ln() * 2.0 + 0.9f64.ln()) / 4.0).abs() < 1e-12, "{}", noise.observed_ratio);
        assert!(noise.interval.low < 1.0 && 1.0 < noise.interval.high && (noise.interval.low * noise.interval.high - 1.0).abs() < 1e-12);
        assert_eq!((noise.cells, noise.rule.as_str(), noise.race.as_path(), noise.datasets.len()), (4, GEOMETRIC_NOISE_RULE, Path::new("given/race.json"), 1));
        let same = noise_of_datasets(Aggregate::Geometric, vec![dataset("given", true, &[(1.0, 1.0), (3.0, 3.0)])], sides(), DEFAULT_SEED).unwrap();
        assert_eq!(same.interval, NoiseInterval { low: 1.0, high: 1.0 });
        assert!(noise_of_datasets(Aggregate::Geometric, vec![dataset("given", true, &[])], sides(), DEFAULT_SEED).is_err());
        assert!(noise_of_datasets(Aggregate::Total, vec![dataset("given", true, &[(0.0, 1.0)])], sides(), DEFAULT_SEED).is_err());
        assert!(noise_of_datasets(Aggregate::Geometric, vec![dataset("skew", false, &cells)], sides(), DEFAULT_SEED).is_err(), "no given dataset");
    }

    /// Under the total aggregate one dataset gives exactly the ratio of sums and its bootstrap (the engine's A/A race,
    /// `noise_of_race`, reads as before).
    #[test]
    fn the_total_noise_of_one_dataset_is_the_bootstrap_of_the_ratio_of_sums() {
        let cells = [(1.0, 1.1), (2.0, 1.8), (0.5, 0.55), (3.0, 3.0)];
        let noise = noise_of_datasets(Aggregate::Total, vec![dataset("given", true, &cells)], sides(), 42).unwrap();
        let (interval, central) = intervals_of(&resampled_ratios(&cells, 42, RESAMPLES)).unwrap();
        assert_eq!((noise.interval, noise.resampled_central), (interval, central));
        assert_eq!(noise.observed_ratio, cells.iter().map(|c| c.1).sum::<f64>() / cells.iter().map(|c| c.0).sum::<f64>());
    }

    /// Several datasets (module documentation): the statistic is the ratio of the two-part G of the score (the given
    /// datasets' G at equal weight plus the cases' G at equal weight), each dataset resampled within itself; a noisy case
    /// widens the interval of G beyond the given data's; the record lists every dataset.
    #[test]
    fn the_noise_of_several_datasets_is_that_of_the_two_part_g() {
        let given = [(1.0, 1.02), (2.0, 1.96), (1.5, 1.5), (0.8, 0.81)];
        let quiet_case = [(4.0, 4.04), (3.0, 2.97)];
        let noisy_case = [(400.0, 520.0), (380.0, 300.0), (410.0, 470.0)];
        let g = |pairs: &[(f64, f64)], side: usize| (pairs.iter().map(|p| if side == 0 { p.0 } else { p.1 }.ln()).sum::<f64>() / pairs.len() as f64).exp();
        let two = |side: usize| g(&given, side) + (g(&quiet_case, side) * g(&noisy_case, side)).sqrt();
        let all = noise_of_datasets(Aggregate::Geometric, vec![dataset("given", true, &given), dataset("quiet", false, &quiet_case), dataset("noisy", false, &noisy_case)], sides(), DEFAULT_SEED).unwrap();
        assert!((all.observed_ratio - two(1) / two(0)).abs() < 1e-12, "{} vs {}", all.observed_ratio, two(1) / two(0));
        assert_eq!((all.cells, all.datasets.iter().map(|d| (d.name.as_str(), d.given)).collect::<Vec<_>>()), (9, vec![("given", true), ("quiet", false), ("noisy", false)]));
        let given_only = noise_of_datasets(Aggregate::Geometric, vec![dataset("given", true, &given)], sides(), DEFAULT_SEED).unwrap();
        assert!(all.interval.high > given_only.interval.high * 1.05, "the noisy case widens the interval of G: {:?} against {:?}", all.interval, given_only.interval);
        // Two given datasets weigh equally (the mean of their G under the total aggregate), and the cases add.
        let total = noise_of_datasets(Aggregate::Total, vec![dataset("a", true, &[(1.0, 2.0)]), dataset("b", true, &[(3.0, 2.0)]), dataset("c", false, &[(1.0, 1.0)])], sides(), DEFAULT_SEED).unwrap();
        assert!((total.observed_ratio - (2.0 + 1.0) / (2.0 + 1.0)).abs() < 1e-12, "(mean(2, 2) + 1) / (mean(1, 3) + 1): {}", total.observed_ratio);
        assert_eq!(noise_of_datasets(Aggregate::Total, vec![dataset("a", true, &given)], sides(), 9).unwrap(), noise_of_datasets(Aggregate::Total, vec![dataset("a", true, &given)], sides(), 9).unwrap(), "deterministic for a seed");
    }
}
