//! A cell and its state: one statement at one binding and one worker count on one dataset. Its state is what a timing
//! recorded ([`CellStatus`]); its target is the faster baseline's time at that cell ([`TargetedCell`]).
//!
//! A cell is **finished** when its warm call and its hot calls each ended within the call limit and every answer agreed
//! with the saved answers; otherwise it is unfinished with its reason (over the time limit, over the memory limit, a
//! child failure), or unchecked when every call ended within the limit but no saved answer was compared (never counted
//! as finished: finishing requires agreement). The **cell time** is the median hot call of a finished cell (capped at
//! the limit), and the call limit otherwise ([`CellStatus::time_ns`]). How many hot calls a recorded cell's time was
//! taken from is kept with it where the step recorded it ([`TargetedCell::hot_calls`]).
//!
//! **A cliff cell** ([`TargetedCell::is_cliff`]): a cell that is not finished, or whose time (the time its ratio uses)
//! is above its **cliff limit**, the larger of [`CLIFF_FLOOR_NS`] and [`CLIFF_TARGET_FACTOR`] times its target (the
//! faster of DuckDB and Umbra there; [`cliff_limit_ns`]). The step stops a query call at the cell's **stop limit**
//! ([`stop_limit_ns`]): the cliff limit, at least [`STOP_FLOOR_NS`] (the first call of a fresh process maps the
//! storage: its warm call can take 2.0 to 2.4 s while the hot calls take 0.1 s against a cliff limit of 1.4 s, so a
//! stop at the cliff limit would make such a cell a cliff cell by its first call alone); a hot call above the cliff
//! limit ends the cell after it (`super::runner::CliffLimits`). A cell stopped at its stop limit, below the call limit,
//! is **above the cliff limit** ([`CellStatus::AboveBound`]; recorded `above_bound`).

use gendb_runtime::worker::UnfinishedReason;
use serde::{Deserialize, Serialize};

/// The factor of the cliff limit over a cell's target (module documentation).
pub const CLIFF_TARGET_FACTOR: u64 = 10;
/// The floor of the cliff limit (module documentation).
pub const CLIFF_FLOOR_NS: u64 = 1_000_000_000;
/// The floor of the stop limit (module documentation): a call is stopped at the larger of this and the cell's cliff
/// limit, so that the first call of a fresh process, which maps the storage, is not cut at a cliff limit of 1 s.
pub const STOP_FLOOR_NS: u64 = 10_000_000_000;
/// The cliff rule as records and the prompt state it.
pub const CLIFF_RULE: &str = "a cliff cell is a cell that is not finished, or whose time (the median hot call that its ratio uses) is above its cliff limit: the larger of 1 s and 10 times its target (the faster of DuckDB and Umbra there); GenDB stops a call at the larger of 10 s and the cliff limit (the cell is then above the cliff limit), and a hot call above the cliff limit ends the cell (no further call; its time is that call)";

/// The cliff limit of a cell whose target is `target_ns` (module documentation).
pub fn cliff_limit_ns(target_ns: u64) -> u64 {
    target_ns.saturating_mul(CLIFF_TARGET_FACTOR).max(CLIFF_FLOOR_NS)
}

/// The stop limit of a cell whose target is `target_ns` (module documentation); `None` without a target (0): such a
/// cell keeps the runner's call limit.
pub fn stop_limit_ns(target_ns: u64) -> Option<u64> {
    (target_ns > 0).then(|| cliff_limit_ns(target_ns).max(STOP_FLOOR_NS))
}

/// The cliff rule in the words of CURRENT FACTS, from the constants: what a cliff cell is and where GenDB stops a call.
pub fn cliff_rule_words() -> String {
    format!("a cell that does not finish, or whose time is above its cliff limit, the larger of {} s and {CLIFF_TARGET_FACTOR} times its target. GenDB stops each hot call at the larger of {} s and the cliff limit (the cell is then above the cliff limit), and a first hot call above the cliff limit ends the cell (its time is that call)",
        bound_seconds(CLIFF_FLOOR_NS), bound_seconds(STOP_FLOOR_NS))
}

/// How the tables and answers show a cell above the cliff limit: `above the cliff limit (> 10 s)`.
pub fn above_cliff_text(bound_ns: u64) -> String {
    format!("above the cliff limit (> {} s)", bound_seconds(bound_ns))
}

/// The state of one cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CellStatus {
    /// Every call ended within the call limit and every answer agreed with the saved answers.
    Finished { median_ns: u64 },
    /// A call stopped at a limit, or the child failed.
    Unfinished { reason: UnfinishedReason },
    /// Every call ended within the call limit, but no answer was compared with saved answers: not finished.
    Unchecked { median_ns: u64 },
    /// Above the cliff limit (module documentation): a call ran past the cell's stop limit `bound_ns` (below the call
    /// limit), where GenDB stopped it. Not finished: a cliff cell.
    AboveBound { bound_ns: u64 },
}

impl CellStatus {
    pub fn is_finished(&self) -> bool {
        matches!(self, Self::Finished { .. })
    }

    /// The cell time: a finished cell's median capped at `call_limit_ns`, else `call_limit_ns` (also above the cliff
    /// limit: such a cell counts as an unfinished one).
    pub fn time_ns(&self, call_limit_ns: u64) -> u64 {
        match self {
            Self::Finished { median_ns } => (*median_ns).min(call_limit_ns),
            Self::Unfinished { .. } | Self::Unchecked { .. } | Self::AboveBound { .. } => call_limit_ns,
        }
    }
}

/// A bound in seconds as the tables show an above-the-bound cell (`> 10 s`): whole seconds, else one decimal.
pub fn bound_seconds(bound_ns: u64) -> String {
    if bound_ns % 1_000_000_000 == 0 { format!("{}", bound_ns / 1_000_000_000) } else { format!("{:.1}", bound_ns as f64 / 1e9) }
}

/// One cell's state at one binding, as the timing or an interleaved comparison recorded it (the binding is the
/// matrix's one timing binding).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CellResult {
    pub template: String,
    pub workers: usize,
    pub status: CellStatus,
}

/// One cell with its binding, its state and its target: the faster baseline's time at that cell on the same data
/// (a saved baseline cell's `faster_ns`, or a template run's runtime target), and, where the dataset's baselines give
/// them, DuckDB's and Umbra's times there (the total aggregate sums them per worker count; a template run's targets
/// carry neither). The cell of both aggregates over a dataset (`super::score::Aggregate::dataset_score`) and of the
/// step's records.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TargetedCell {
    pub template: String,
    pub binding: String,
    pub workers: usize,
    pub cell: CellStatus,
    pub target_ns: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub duckdb_ns: Option<u64>,
    /// Absent when Umbra did not time this cell (`super::baselines::BaselineCell::umbra_ns`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub umbra_ns: Option<u64>,
    /// The hot calls whose median is the cell's time, where the step's timing recorded them (3 by the cell protocol;
    /// 1 where the first hot call was above the cliff limit, `super::runner::CliffLimits`, or for a version timed for
    /// information); absent for a cell not run (known unfinished, or a recorded state) and in records written before it
    /// was kept.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hot_calls: Option<u32>,
}

impl TargetedCell {
    /// Whether the cell is a cliff cell (module documentation): not finished, or its time, capped at `call_limit_ns` as
    /// its ratio takes it, above its cliff limit.
    pub fn is_cliff(&self, call_limit_ns: u64) -> bool {
        !self.cell.is_finished() || self.cell.time_ns(call_limit_ns) > cliff_limit_ns(self.target_ns)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cell(state: CellStatus, target_ns: u64) -> TargetedCell {
        TargetedCell { template: "Q15".into(), binding: "v0".into(), workers: 64, cell: state, target_ns, duckdb_ns: None, umbra_ns: None, hot_calls: None }
    }

    /// The cliff limit is the larger of 1 s and 10 times the target; a cell is a cliff cell when it is not finished or
    /// its time is above that limit (strictly); the stop limit is the cliff limit, at least 10 s, and none without a
    /// target.
    #[test]
    fn a_cliff_cell_is_unfinished_or_above_ten_times_its_target_and_one_second() {
        const LIMIT: u64 = 60_000_000_000;
        let finished = |ms: u64| CellStatus::Finished { median_ns: ms * 1_000_000 };
        // Q15 at 64 workers: target 140 ms, hot calls 0.1 s: no cliff; at 1.5 s: a cliff (above 1.4 s).
        assert_eq!(cliff_limit_ns(140_000_000), 1_400_000_000);
        assert!(!cell(finished(100), 140_000_000).is_cliff(LIMIT) && cell(finished(1_500), 140_000_000).is_cliff(LIMIT));
        // A small target: the floor of 1 s (target 7 ms, 0.94 s: 134 times the target but below 1 s).
        assert!(!cell(finished(940), 7_000_000).is_cliff(LIMIT) && cell(finished(1_001), 7_000_000).is_cliff(LIMIT));
        assert!(!cell(finished(1_000), 7_000_000).is_cliff(LIMIT), "at the limit is not above it");
        for state in [CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }, CellStatus::AboveBound { bound_ns: STOP_FLOOR_NS }, CellStatus::Unchecked { median_ns: 1 }] {
            assert!(cell(state, 140_000_000).is_cliff(LIMIT), "{state:?}");
        }
        assert_eq!((stop_limit_ns(140_000_000), stop_limit_ns(3_000_000_000), stop_limit_ns(0)), (Some(STOP_FLOOR_NS), Some(30_000_000_000), None));
        assert_eq!(above_cliff_text(10_000_000_000), "above the cliff limit (> 10 s)");
    }
}
