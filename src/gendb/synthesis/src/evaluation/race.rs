//! Interleaved timing of two versions in one window (same-window relative performance only, never absolute medians
//! compared across time on a shared host), for both kinds of code under test: the engine's acceptance
//! (`engine::acceptance`) and the step of robust code synthesis (`generalization::measurements`).
//!
//! The two sides are the **parent** (the incumbent: an engine branch head, or the main-line head when a branch head
//! challenges it; the step's head) and the **candidate**. Every cell of the setup (statement at its binding x worker
//! count) is run for both sides back to back under one lease, in fresh worker children through each side's
//! [`CellRunner`]. Each side makes the setup's hot calls ([`RaceSetup::calls`], the evaluation plan's,
//! `super::protocol`: in development 1 warm call and the run's `engine.timed_calls` hot calls, by default 3; the median
//! hot call is the cell's time, and a call over the limit ends the side's cell unfinished). **The within-cell order**:
//! with at least two hot calls, each side's calls are split over two children (`super::runner::child_calls`: each 1
//! warm call, the first child the smaller half of the hot calls) run A B B A, so that each side runs first in the pair
//! once and an effect of position (the first child after other work, a mode of the host that changes within the pair)
//! falls on both sides alike; the side that starts (A) alternates across consecutive cells. With one hot call, one
//! child per side (A B). **The cliff limits** ([`RaceSetup::cliff_limits`], `super::runner::CliffLimits`; the step's
//! races): each call is stopped at the cell's stop limit (the larger of 10 s and its cliff limit, the larger of 1 s and
//! 10 times its target), and the side's cell is then above the cliff limit; a side whose first child's hot call is
//! above the cliff limit runs no second child there, and its time there is that one hot call. An A/A race (the noise)
//! runs the same pattern, so a remaining order effect shows in the noise. The other side of a cell that one side did
//! not finish is run as usual: it continues alone there (`super::runner`, unfinished cells). An A/A race has the same
//! version on both sides (`super::noise`, [`race_one_version`]): there a cell that the side run first did not finish is
//! not run on the other side, which records it unfinished with the same reason ([`SideSource::SameVersion`]), since no
//! further call of a version is made on a cell it did not finish in one measurement.
//!
//! Each pair first passes the **quiet-moment gate** (`super::quiet`: it waits, at most ten minutes, until the
//! host's other load, its runnable tasks now, is below a quarter of the CPUs; the wait is recorded with the
//! pair), then takes the
//! caller's timing lease for both of its children (the host's `HostLocks::timing`, the same queue every timing on the
//! host shares; or one cell of a timing window that the caller holds for the whole race, `query::host_locks`); the load
//! average (`/proc/loadavg`) is recorded after the lease is taken, before the first child ([`this_host`]).
//!
//! Skips (each saves up to one call limit per call):
//! - a side's second child of a cell when its first child's hot call is above the cliff limit (above;
//!   [`RaceTiming::cliff_children_skipped`]);
//! - a side whose version is known not to finish the cell on this dataset ([`RaceSetup::known_unfinished`], a recorded
//!   fact of the caller, `generalization::measurements`) is not run: it keeps that state ([`SideSource::KnownUnfinished`]);
//!   when both sides are known so, the pair takes no gate and no lease;
//! - when the parent's record at this scale says the cell did not finish, the parent is not run again: only the
//!   candidate runs, and the parent keeps its recorded state (whether the candidate finishes or not);
//! - when the candidate ran first and did not finish, and the parent's record says the cell finished, the parent is not
//!   run again: the finished count decides that cell, and the parent's recorded median stands in (from another window;
//!   it can matter only when the finished counts tie overall).
//!
//! **Re-timing**. The
//! host is shared with other services, and a burst of their load can push a cell over the call limit: then the finished
//! counts, which decide first, are decided by the host. After the main pass every pair is checked against the parent's
//! recorded time `R` for the cell at this scale and binding ([`suspicion`]); a pair is **suspicious** when a side run in
//! this window
//! - did not finish while `R` is below the call limit (whatever `R` is, so a cell recorded near the
//!   limit is re-timed too); or
//! - took more than `2 R` while `R` is below half the call limit.
//!
//! The candidate has no record of its own at the scale, so the parent's recorded time stands in for it (the version it
//! builds on). Without a finished parent record there is no reference and nothing is suspicious. Every suspicious pair
//! is timed again once at the end of the race, in the same way (the gate, one lease, the skips; the order alternating
//! across the re-timed pairs), and its re-timed result is used; the pair keeps its first result and the reason
//! ([`Retimed`]). Nothing is re-timed twice. [`retime_recorded`] applies the same re-timing to the pairs of an earlier
//! race of the same two versions (`gendb engine re-evaluate`, `engine::re_evaluation`). The parent's record names its
//! cells by template and worker count ([`CellResult`]), so a race given one runs one binding.
//!
//! The race's timing ([`RaceTiming`]: every pair, the window, the counts) is the kind's to score. The engine scores
//! every side's cells with the total aggregate against the saved baselines ([`RaceTiming::scored`], `super::score`):
//! the candidate wins when its score is better ([`super::score::Score::is_better_than`]); the step scores them with the
//! kind's aggregate and its noise-aware order (`generalization::score`). A runner error (an answer the saved answers do
//! not allow, a tool failure) ends the comparison with that side named ([`RaceError`]): a wrong answer refuses the
//! submission and is flagged for the operator. Times are wall times in the children; no performance claim.

use super::baselines::Baselines;
use super::cell::{CellResult, CellStatus};
use super::quiet::{HostClock, QuietGate, QuietWait, other_load};
use super::runner::{CLIFF_LIMITS_RULE, CellRecord, CellRequest, CellRunner, CellTiming, CliffLimits, LoadAverage, TimedStatement, UnfinishedCell, cell_directory, child_calls,
    merge_children, read_cell, read_load_average};
use super::score::{ScaleScore, ScoreError, score};
use crate::controller::records::{now_unix_ms, read_json};
use gendb_verification::admission::AdmissionError;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

/// The timing rule (module documentation), the start of [`RACE_RULE`].
macro_rules! timing_rule {
    () => {
        "same-window interleaved timing: per official cell, parent and candidate back to back under one timing lease, each side \
1 warm call then the evaluation plan's hot calls (calls_per_cell; the cell's time the median hot call, and a call over the limit ends that side's cell \
unfinished), each side's calls split over two fresh children (each 1 warm call and half of the hot calls) run A B B A within the cell, the \
starting side alternating across consecutive cells (one child per side with one hot call); before each pair GenDB waits (at most 10 minutes) \
until the host's other load (its runnable tasks now, the race's own calls ended; a busy reading confirmed over one second) is below a quarter of the CPUs, and records the wait and the load average; a parent recorded as \
unfinished at this scale is not run again, nor is a parent recorded as finished when the candidate (run first) did not finish; after the main pass a pair \
is timed again once, in the same way, when a side did not finish while the parent's recorded time for the cell is below the limit, or took more than twice \
that time while it is below half the limit (the parent's recorded time stands in for the candidate), and the re-timed \
result is used (both kept)"
    };
}

/// The timing rule as recorded with every race's timing ([`RaceTiming`]).
pub const TIMING_RULE: &str = timing_rule!();

/// The timing rule of an A/A race ([`race_one_version`]).
pub const ONE_VERSION_TIMING_RULE: &str = concat!(timing_rule!(), "; one version on both sides (an A/A race): a cell that the side run first did not finish \
is not run on the other side, which records it unfinished with the same reason");

/// The engine's comparison rule as recorded with every scored report ([`RaceReport`]).
pub const RACE_RULE: &str = concat!(timing_rule!(), "; the candidate is accepted when its score is better (more finished cells, or as many and a smaller normalized time)");

/// One side of the comparison.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Side {
    Parent,
    Candidate,
}

/// One version in the comparison: its name in records and the runner of its cells.
pub struct Contender<'a, R: ?Sized> {
    pub version: &'a str,
    pub runner: &'a R,
}

/// What the comparison runs.
pub struct RaceSetup<'a> {
    /// The statements, no variant (the engine: every template at the timing binding; a template: its benchmark
    /// bindings).
    pub statements: &'a [TimedStatement],
    pub workers: &'a [usize],
    /// The call limit the runners apply (unfinished cells count it; timed cells are judged against it).
    pub call_limit_ns: u64,
    /// Calls per side of a cell, the first warm (`super::protocol::EvaluationPlan::cell_calls`).
    pub calls: u32,
    /// The parent's recorded cells at this scale (its official timing or its last comparison), for the skips and the
    /// re-timing rule; `None` when it has no record at this scale (then it always runs, and nothing is re-timed). Given
    /// only for statements at one binding.
    pub parent_record: Option<&'a [CellResult]>,
    /// Evidence root: `<work>/<statement>/w<workers>/{parent,candidate}` (`super::runner::cell_directory`), re-timed
    /// pairs under `<work>/retime/`.
    pub work: &'a Path,
    /// The cells each side's version is known not to finish on this dataset ([`KnownUnfinished`]); `None`: none.
    pub known_unfinished: Option<&'a KnownUnfinished>,
    /// The cliff limits of each cell (module documentation; the step's races); `None`: every call under the call limit,
    /// every child run.
    pub cliff_limits: Option<&'a CliffLimits>,
}

/// The cells each side's version is known not to finish on the race's dataset, by `(statement, binding, workers)`, with
/// the recorded state: that side is not run there (module documentation).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct KnownUnfinished {
    pub parent: BTreeMap<(String, String, usize), CellStatus>,
    pub candidate: BTreeMap<(String, String, usize), CellStatus>,
}

impl KnownUnfinished {
    /// One side's known cells.
    pub fn of(&self, side: Side) -> &BTreeMap<(String, String, usize), CellStatus> {
        match side {
            Side::Parent => &self.parent,
            Side::Candidate => &self.candidate,
        }
    }
}

/// What the host gives a comparison: its timing lease, its load average and its quiet-moment gate
/// (`super::quiet::QuietGate::wait`; `None`: no gate, as in tests).
pub struct RaceHost<L, A, Q> {
    pub timing_lease: L,
    pub load_average: A,
    pub wait_for_quiet: Q,
}

/// This host's comparison under `timing_lease` (the host's `HostLocks::timing`, or `TimingWindow::cell` of a window the
/// caller holds): `/proc/loadavg` and the host's quiet-moment gate (`super::quiet::QuietGate::for_host`).
pub fn this_host<L>(timing_lease: L) -> RaceHost<L, fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>> {
    let gate = QuietGate::for_host();
    RaceHost { timing_lease, load_average: read_load_average, wait_for_quiet: move || {
        let asked = std::time::Instant::now();
        let wait = gate.wait(|| other_load(gate.threshold), &HostClock::start());
        crate::query::time_ledger::add_wait(crate::query::time_ledger::HostWait::Quiet, asked.elapsed());
        Some(wait)
    } }
}

/// How a side's cell state was obtained.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SideSource {
    /// Run in this window.
    Measured,
    /// Taken from the parent's record at this scale (a skip).
    ParentRecord,
    /// Taken from the other side of an A/A race: the version did not finish the cell on the side run first, so it is
    /// not run again (unfinished, with that side's reason).
    SameVersion,
    /// The version is known not to finish the cell on this dataset ([`KnownUnfinished`]): not run, its recorded state.
    KnownUnfinished,
}

/// One side's cell.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SideCell {
    pub status: CellStatus,
    pub source: SideSource,
    /// The measured cell (absent when taken from the record).
    pub timed: Option<CellTiming>,
    pub unfinished: Option<UnfinishedCell>,
}

impl SideCell {
    /// A side's cell from its record (a stop below `call_limit_ns`, at the cell's stop limit, is above the cliff limit:
    /// `super::runner::UnfinishedCell::status`).
    fn measured(record: CellRecord, call_limit_ns: u64) -> Self {
        match record {
            CellRecord::Timed(timing) => Self { status: timing.status(Some(call_limit_ns)), source: SideSource::Measured, timed: Some(timing), unfinished: None },
            CellRecord::Unfinished(cell) => Self { status: cell.status(call_limit_ns), source: SideSource::Measured, timed: None, unfinished: Some(cell) },
        }
    }

    fn recorded(status: CellStatus) -> Self {
        Self { status, source: SideSource::ParentRecord, timed: None, unfinished: None }
    }

    /// The other side's unfinished state of an A/A race's cell (module documentation).
    fn same_version(status: CellStatus) -> Self {
        Self { status, source: SideSource::SameVersion, timed: None, unfinished: None }
    }

    /// The recorded state of a cell the side's version is known not to finish ([`KnownUnfinished`]).
    fn known(status: CellStatus) -> Self {
        Self { status, source: SideSource::KnownUnfinished, timed: None, unfinished: None }
    }
}

/// One timing of one cell pair: the gate's wait, the order the children ran in, the load average before them, both
/// sides, and the candidate/parent median ratio when both finished (report only).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PairTiming {
    /// The sides run in this window, in run order (one side when the parent was skipped).
    pub run_order: Vec<Side>,
    pub load_average: Option<LoadAverage>,
    /// The quiet-moment gate's wait before the pair (absent in races timed before the gate existed).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quiet_wait: Option<QuietWait>,
    pub parent: SideCell,
    pub candidate: SideCell,
    pub candidate_over_parent: Option<f64>,
}

impl PairTiming {
    /// One side's cell.
    pub fn side(&self, side: Side) -> &SideCell {
        match side {
            Side::Parent => &self.parent,
            Side::Candidate => &self.candidate,
        }
    }
}

/// A pair's first timing when it was timed again (module documentation), and why.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Retimed {
    pub reason: String,
    pub first_pass: PairTiming,
}

/// One cell of the comparison: the timing used (the re-timed one when `retimed` is set). Its record has the timing's
/// fields at the top level (`PairRecord`), as every reader of `race.json` expects.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(from = "PairRecord", into = "PairRecord")]
pub struct RacePair {
    pub template: String,
    pub binding: String,
    pub workers: usize,
    pub timing: PairTiming,
    pub retimed: Option<Retimed>,
}

/// A pair as `race.json` holds it: the timing's fields beside the cell's. (Spelled out rather than `#[serde(flatten)]`,
/// which cannot read this workspace's numbers back: serde_json's `arbitrary_precision` buffers them as maps.)
#[derive(Clone, Serialize, Deserialize)]
struct PairRecord {
    template: String,
    binding: String,
    workers: usize,
    run_order: Vec<Side>,
    load_average: Option<LoadAverage>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    quiet_wait: Option<QuietWait>,
    parent: SideCell,
    candidate: SideCell,
    candidate_over_parent: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    retimed: Option<Retimed>,
}

impl From<PairRecord> for RacePair {
    fn from(r: PairRecord) -> Self {
        let timing = PairTiming { run_order: r.run_order, load_average: r.load_average, quiet_wait: r.quiet_wait, parent: r.parent, candidate: r.candidate, candidate_over_parent: r.candidate_over_parent };
        Self { template: r.template, binding: r.binding, workers: r.workers, timing, retimed: r.retimed }
    }
}

impl From<RacePair> for PairRecord {
    fn from(p: RacePair) -> Self {
        let t = p.timing;
        Self { template: p.template, binding: p.binding, workers: p.workers, run_order: t.run_order, load_average: t.load_average, quiet_wait: t.quiet_wait, parent: t.parent,
            candidate: t.candidate, candidate_over_parent: t.candidate_over_parent, retimed: p.retimed }
    }
}

/// The earlier race whose pairs a report reuses ([`retime_recorded`]).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ReusedPairs {
    pub race: PathBuf,
    pub window_start_unix_ms: u64,
    pub window_end_unix_ms: u64,
    pub pairs: usize,
}

/// The timing of two versions in one window (module documentation), before any score.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct RaceTiming {
    pub parent: String,
    pub candidate: String,
    /// The window of this timing (a re-evaluation's: its re-timing only; `reused` names the earlier one).
    pub window_start_unix_ms: u64,
    pub window_end_unix_ms: u64,
    pub pairs: Vec<RacePair>,
    /// Calls per side of a cell, the first warm.
    pub calls_per_cell: u32,
    /// The call limit the cells were judged against.
    pub call_limit_ns: u64,
    /// Children run in this window (the main pass and the re-timing), and parent children skipped there by the rules
    /// above.
    pub children_run: usize,
    pub parent_children_skipped: usize,
    /// Children of an A/A race not run because the version did not finish the cell on the side run first ([`SideSource::SameVersion`]; absent when none).
    #[serde(skip_serializing_if = "is_zero")]
    pub same_version_skipped: usize,
    /// Children not run because their version is known not to finish the cell ([`SideSource::KnownUnfinished`]; absent
    /// when none).
    #[serde(skip_serializing_if = "is_zero")]
    pub known_unfinished_skipped: usize,
    /// Second children not run because the hot call of the side's first child of the cell was above the cliff limit
    /// (absent when none).
    #[serde(skip_serializing_if = "is_zero")]
    pub cliff_children_skipped: usize,
    /// The cliff limits, when the race applied them ([`RaceSetup::cliff_limits`]).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cliff_limits_rule: Option<&'static str>,
    /// Pairs timed again (module documentation); each such pair keeps its first result under `retimed`.
    pub retimed_pairs: usize,
    /// The earlier race whose pairs were reused (a re-evaluation); absent for a race timed whole.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reused: Option<ReusedPairs>,
    pub rule: &'static str,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

impl RaceTiming {
    /// One side's state of every cell, as `(statement, binding, workers, state)` in pair order.
    pub fn side(&self, side: Side) -> Vec<(&str, &str, usize, CellStatus)> {
        self.pairs.iter().map(|p| (p.template.as_str(), p.binding.as_str(), p.workers, p.timing.side(side).status)).collect()
    }

    /// The engine's report of this timing (module documentation): both sides scored over the cells at `workers` against
    /// `baselines` (the total aggregate, one binding), and whether the candidate's score is better.
    pub fn scored(self, baselines: &Baselines, workers: &[usize]) -> Result<RaceReport, RaceError> {
        let binding = self.pairs.first().map(|p| p.binding.clone()).ok_or_else(|| ScoreError("a comparison needs at least one cell".into()))?;
        if self.pairs.iter().any(|p| p.binding != binding) {
            return Err(ScoreError("a scored comparison runs one binding: the timing binding".into()).into());
        }
        let results = |side: Side| -> Vec<CellResult> { self.pairs.iter().map(|p| CellResult { template: p.template.clone(), workers: p.workers, status: p.timing.side(side).status }).collect() };
        let parent_score = score(baselines, &binding, workers, self.call_limit_ns, &results(Side::Parent))?;
        let candidate_score = score(baselines, &binding, workers, self.call_limit_ns, &results(Side::Candidate))?;
        Ok(RaceReport {
            parent: self.parent,
            candidate: self.candidate,
            binding,
            window_start_unix_ms: self.window_start_unix_ms,
            window_end_unix_ms: self.window_end_unix_ms,
            candidate_better: candidate_score.score.is_better_than(&parent_score.score),
            retimed_pairs: self.retimed_pairs,
            pairs: self.pairs,
            calls_per_cell: self.calls_per_cell,
            parent_score,
            candidate_score,
            children_run: self.children_run,
            parent_children_skipped: self.parent_children_skipped,
            reused: self.reused,
            rule: RACE_RULE,
        })
    }
}

/// The engine's comparison of two versions in one window: a [`RaceTiming`] scored ([`RaceTiming::scored`]).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct RaceReport {
    pub parent: String,
    pub candidate: String,
    pub binding: String,
    /// The window of this report's timings (a re-evaluation's: its re-timing only; `reused` names the earlier one).
    pub window_start_unix_ms: u64,
    pub window_end_unix_ms: u64,
    pub pairs: Vec<RacePair>,
    /// Calls per side of a cell, the first warm.
    pub calls_per_cell: u32,
    pub parent_score: ScaleScore,
    pub candidate_score: ScaleScore,
    /// The candidate's score is better than the parent's.
    pub candidate_better: bool,
    /// Children run in this report's window (the main pass and the re-timing), and parent children skipped there by the
    /// rules above.
    pub children_run: usize,
    pub parent_children_skipped: usize,
    /// Pairs timed again (module documentation); each such pair keeps its first result under `retimed`.
    pub retimed_pairs: usize,
    /// The earlier race whose pairs were reused (a re-evaluation); absent for a race timed whole.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reused: Option<ReusedPairs>,
    pub rule: &'static str,
}

/// An earlier race read back for re-timing ([`retime_recorded`]): who was timed, how, and every pair.
#[derive(Clone, Debug, Deserialize)]
pub struct RecordedRace {
    #[serde(skip)]
    pub file: PathBuf,
    pub parent: String,
    pub binding: String,
    pub calls_per_cell: u32,
    pub window_start_unix_ms: u64,
    pub window_end_unix_ms: u64,
    pub pairs: Vec<RacePair>,
}

impl RecordedRace {
    /// The race recorded at `file` (a `race.json` written from a [`RaceReport`]).
    pub fn read(file: &Path) -> Result<Self, String> {
        let mut race: Self = read_json(file).map_err(|e| e.to_string())?;
        race.file = file.to_path_buf();
        Ok(race)
    }
}

/// Why a comparison ended without a report.
#[derive(Debug)]
pub enum RaceError {
    /// A side's cell runner failed (an answer the saved answers do not allow, a refused statement, a tool failure).
    Cell { side: Side, version: String, template: String, workers: usize, error: AdmissionError },
    /// The timing lease could not be taken.
    Lease(String),
    /// The cells could not be scored (missing baselines, malformed setup).
    Score(ScoreError),
}

impl fmt::Display for RaceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cell { side, version, template, workers, error } => write!(f, "{side:?} {version}: {template} at {workers} workers: {error}"),
            Self::Lease(reason) => write!(f, "timing lease: {reason}"),
            Self::Score(error) => write!(f, "score: {error}"),
        }
    }
}

impl std::error::Error for RaceError {}

impl From<ScoreError> for RaceError {
    fn from(error: ScoreError) -> Self {
        Self::Score(error)
    }
}

/// Whether the pair `timing` is suspicious under the re-timing rule (module documentation), given the parent's recorded
/// state of the cell at this scale and the call limit: the reason when it is. Only sides run in this window count.
pub fn suspicion(timing: &PairTiming, parent_recorded: Option<CellStatus>, call_limit_ns: u64) -> Option<String> {
    let Some(CellStatus::Finished { median_ns: recorded }) = parent_recorded else { return None };
    if recorded >= call_limit_ns {
        return None;
    }
    let seconds = |ns: u64| format!("{:.1} s", ns as f64 / 1e9);
    let twice = recorded.saturating_mul(2);
    let suspicious: Vec<String> = [("the parent", &timing.parent), ("the candidate", &timing.candidate)]
        .into_iter()
        .filter(|(_, side)| side.source == SideSource::Measured)
        .filter_map(|(name, side)| match side.status {
            CellStatus::Unfinished { .. } => Some(format!("{name} did not finish")),
            CellStatus::Finished { median_ns } | CellStatus::Unchecked { median_ns } if twice < call_limit_ns && median_ns > twice => {
                Some(format!("{name} took {}, more than twice the recorded time", seconds(median_ns)))
            }
            _ => None,
        })
        .collect();
    (!suspicious.is_empty())
        .then(|| format!("{}; the parent's recorded time for this cell is {}, below the {} limit", suspicious.join(" and "), seconds(recorded), seconds(call_limit_ns)))
}

/// Children run, parent children skipped, children of an A/A race not run ([`SideSource::SameVersion`]), children of
/// versions known not to finish ([`SideSource::KnownUnfinished`]), and second children of cells whose first hot call
/// was above the cliff limit.
#[derive(Clone, Copy, Debug, Default)]
struct Counts {
    children_run: usize,
    parent_children_skipped: usize,
    same_version_skipped: usize,
    known_unfinished_skipped: usize,
    cliff_children_skipped: usize,
}

/// Whom a race times: two versions, or one version on both sides (an A/A race, [`race_one_version`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Versions {
    Two,
    One,
}

/// The parent's recorded state of every cell at this scale.
fn recorded_statuses(record: Option<&[CellResult]>) -> BTreeMap<(String, usize), CellStatus> {
    record.into_iter().flatten().map(|c| ((c.template.clone(), c.workers), c.status)).collect()
}

/// Time `parent` and `candidate` interleaved over every cell of `setup` (see the module notes), each pair after the
/// host's quiet-moment gate and under one timing lease, the load average recorded before each pair; and re-time the
/// suspicious pairs once.
pub fn race<P: CellRunner + ?Sized, C: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    parent: Contender<'_, P>,
    candidate: Contender<'_, C>,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
) -> Result<RaceTiming, RaceError> {
    race_versions(setup, parent, candidate, host, Versions::Two)
}

/// An A/A race (`super::noise`): one version on both sides, `side_a` as the parent side and `side_b` as the candidate
/// side, timed as [`race`] times two versions, except that a cell the version did not finish on the side run first is
/// not run on the other side (module documentation). Its timing records [`ONE_VERSION_TIMING_RULE`].
pub fn race_one_version<A: CellRunner + ?Sized, B: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    side_a: Contender<'_, A>,
    side_b: Contender<'_, B>,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
) -> Result<RaceTiming, RaceError> {
    race_versions(setup, side_a, side_b, host, Versions::One)
}

/// [`race`] or [`race_one_version`], by `versions`.
fn race_versions<P: CellRunner + ?Sized, C: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    parent: Contender<'_, P>,
    candidate: Contender<'_, C>,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
    versions: Versions,
) -> Result<RaceTiming, RaceError> {
    check_statements(setup)?;
    let recorded = recorded_statuses(setup.parent_record);
    let window_start_unix_ms = now_unix_ms();
    let mut counts = Counts::default();
    let mut pairs = Vec::new();
    for (index, (statement, workers)) in setup.statements.iter().flat_map(|s| setup.workers.iter().map(move |&w| (s, w))).enumerate() {
        let parent_recorded = recorded.get(&(statement.template.clone(), workers)).copied();
        let dir = cell_directory(setup.work, setup.statements, statement, workers);
        let timing = run_pair(setup, &parent, &candidate, statement, workers, index % 2 == 0, parent_recorded, &dir, host, &mut counts, versions)?;
        pairs.push(RacePair { template: statement.template.clone(), binding: statement.binding.clone(), workers, timing, retimed: None });
    }
    retime(setup, &parent, &candidate, pairs, &recorded, counts, window_start_unix_ms, None, host, versions)
}

/// The re-timing of an earlier race of the same two versions (`recorded`, at this scale and its one binding, every
/// cell of `setup`): its suspicious pairs (module documentation) timed again once, the others kept as recorded. A pair
/// already re-timed is not timed again.
pub fn retime_recorded<P: CellRunner + ?Sized, C: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    parent: Contender<'_, P>,
    candidate: Contender<'_, C>,
    recorded_race: RecordedRace,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
) -> Result<RaceTiming, RaceError> {
    check_statements(setup)?;
    let binding = one_binding(setup.statements)?;
    let malformed = |what: String| RaceError::Score(ScoreError(format!("{}: {what}", recorded_race.file.display())));
    if recorded_race.parent != parent.version || recorded_race.binding != binding || recorded_race.calls_per_cell != setup.calls {
        return Err(malformed(format!(
            "the recorded race timed parent {} at binding {} with {} calls per cell, not {} at {binding} with {}",
            recorded_race.parent, recorded_race.binding, recorded_race.calls_per_cell, parent.version, setup.calls
        )));
    }
    let cells: BTreeSet<(String, usize)> = setup.statements.iter().flat_map(|s| setup.workers.iter().map(move |&w| (s.template.clone(), w))).collect();
    let recorded_cells: BTreeSet<(String, usize)> = recorded_race.pairs.iter().map(|p| (p.template.clone(), p.workers)).collect();
    if cells != recorded_cells || recorded_race.pairs.len() != cells.len() {
        return Err(malformed("the recorded pairs are not exactly the official cells of this scale".into()));
    }
    let reused = ReusedPairs {
        race: recorded_race.file.clone(),
        window_start_unix_ms: recorded_race.window_start_unix_ms,
        window_end_unix_ms: recorded_race.window_end_unix_ms,
        pairs: recorded_race.pairs.len(),
    };
    let recorded = recorded_statuses(setup.parent_record);
    retime(setup, &parent, &candidate, recorded_race.pairs, &recorded, Counts::default(), now_unix_ms(), Some(reused), host, Versions::Two)
}

/// Re-time the suspicious pairs of `pairs` once (module documentation): the race's timing.
#[allow(clippy::too_many_arguments)]
fn retime<P: CellRunner + ?Sized, C: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    parent: &Contender<'_, P>,
    candidate: &Contender<'_, C>,
    mut pairs: Vec<RacePair>,
    recorded: &BTreeMap<(String, usize), CellStatus>,
    mut counts: Counts,
    window_start_unix_ms: u64,
    reused: Option<ReusedPairs>,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
    versions: Versions,
) -> Result<RaceTiming, RaceError> {
    let suspicious: Vec<(usize, String)> = pairs
        .iter()
        .enumerate()
        .filter(|(_, pair)| pair.retimed.is_none())
        .filter_map(|(i, pair)| suspicion(&pair.timing, recorded.get(&(pair.template.clone(), pair.workers)).copied(), setup.call_limit_ns).map(|reason| (i, reason)))
        .collect();
    for (k, (i, reason)) in suspicious.iter().enumerate() {
        let (template, binding, workers) = (pairs[*i].template.clone(), pairs[*i].binding.clone(), pairs[*i].workers);
        let statement = setup.statements.iter().find(|s| s.template == template && s.binding == binding).ok_or_else(|| ScoreError(format!("pair {template} at {binding} is not a statement of this race")))?;
        let dir = cell_directory(&setup.work.join("retime"), setup.statements, statement, workers);
        let parent_recorded = recorded.get(&(template.clone(), workers)).copied();
        let timing = run_pair(setup, parent, candidate, statement, workers, k % 2 == 0, parent_recorded, &dir, host, &mut counts, versions)?;
        let first_pass = std::mem::replace(&mut pairs[*i].timing, timing);
        pairs[*i].retimed = Some(Retimed { reason: reason.clone(), first_pass });
    }
    Ok(RaceTiming {
        parent: parent.version.to_string(),
        candidate: candidate.version.to_string(),
        window_start_unix_ms,
        window_end_unix_ms: now_unix_ms(),
        retimed_pairs: pairs.iter().filter(|p| p.retimed.is_some()).count(),
        pairs,
        calls_per_cell: setup.calls,
        call_limit_ns: setup.call_limit_ns,
        children_run: counts.children_run,
        parent_children_skipped: counts.parent_children_skipped,
        same_version_skipped: counts.same_version_skipped,
        known_unfinished_skipped: counts.known_unfinished_skipped,
        cliff_children_skipped: counts.cliff_children_skipped,
        cliff_limits_rule: setup.cliff_limits.map(|_| CLIFF_LIMITS_RULE),
        reused,
        rule: match versions {
            Versions::Two => TIMING_RULE,
            Versions::One => ONE_VERSION_TIMING_RULE,
        },
    })
}

/// Time one cell pair (module documentation): the gate, then one lease for both children, the load average, the sides
/// in order (parent first when `parent_first`) under the skip rules (and, for one version, the A/A rule), evidence under
/// `dir`.
#[allow(clippy::too_many_arguments)]
fn run_pair<P: CellRunner + ?Sized, C: CellRunner + ?Sized, Lease>(
    setup: &RaceSetup<'_>,
    parent: &Contender<'_, P>,
    candidate: &Contender<'_, C>,
    statement: &TimedStatement,
    workers: usize,
    parent_first: bool,
    parent_recorded: Option<CellStatus>,
    dir: &Path,
    host: &RaceHost<impl Fn() -> Result<Lease, String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>>,
    counts: &mut Counts,
    versions: Versions,
) -> Result<PairTiming, RaceError> {
    let known = |side: Side| setup.known_unfinished.and_then(|k| k.of(side).get(&(statement.template.clone(), statement.binding.clone(), workers)).copied());
    let (parent_known, candidate_known) = (known(Side::Parent), known(Side::Candidate));
    if let (Some(parent), Some(candidate)) = (parent_known, candidate_known) {
        // Neither side runs: no gate, no lease.
        counts.known_unfinished_skipped += 2;
        return Ok(PairTiming { run_order: vec![], load_average: None, quiet_wait: None, parent: SideCell::known(parent), candidate: SideCell::known(candidate), candidate_over_parent: None });
    }
    let order = match parent_recorded {
        Some(status) if !status.is_finished() => vec![Side::Candidate],
        _ if parent_first => vec![Side::Parent, Side::Candidate],
        _ => vec![Side::Candidate, Side::Parent],
    };
    let order: Vec<Side> = order.into_iter().filter(|side| known(*side).is_none()).collect();
    // The within-cell order (module documentation): each side's calls in two children, run A B B A, so that each side
    // runs first in the pair once; with one hot call per side one child each.
    let splits = child_calls(setup.calls);
    let children: Vec<(Side, usize)> = match order.as_slice() {
        [first, second] if splits.len() == 2 => vec![(*first, 0), (*second, 0), (*second, 1), (*first, 1)],
        sides => sides.iter().flat_map(|side| (0..splits.len()).map(move |k| (*side, k))).collect(),
    };
    // A pair with no side to run takes no gate and no lease.
    let runs = !children.is_empty();
    let quiet_wait = if runs { (host.wait_for_quiet)() } else { None };
    let _lease = if runs { Some((host.timing_lease)().map_err(RaceError::Lease)?) } else { None };
    let load_average = if runs { (host.load_average)() } else { None };
    let index = |side: Side| usize::from(side == Side::Candidate);
    let (mut records, mut copied): ([Vec<CellRecord>; 2], [Option<SideCell>; 2]) = ([vec![], vec![]], [None, None]);
    let mut run_order = vec![];
    let unfinished = |records: &[CellRecord]| records.iter().find_map(|r| r.unfinished(setup.call_limit_ns));
    for (side, k) in children {
        let (own, other) = (index(side), 1 - index(side));
        // A side ends at its first unfinished child: no further call of a version on a cell it did not finish.
        if copied[own].is_some() || unfinished(&records[own]).is_some() {
            continue;
        }
        // The cliff limits (module documentation): a first child whose hot call is above the cliff limit is the side's cell.
        if k > 0 && records[own].len() == 1 && setup.cliff_limits.is_some_and(|limits| limits.ends_cell(statement, workers, &records[own][0])) {
            counts.cliff_children_skipped += 1;
            continue;
        }
        let other_unfinished = unfinished(&records[other]).or_else(|| copied[other].as_ref().map(|c| c.status).filter(|s| !s.is_finished()));
        if side == Side::Parent && records[own].is_empty() && other_unfinished.is_some() && parent_recorded.is_some_and(|s| s.is_finished()) {
            continue;
        }
        // One version: a cell it did not finish on the side run first is not run again (module documentation).
        if let (Versions::One, Some(status)) = (versions, other_unfinished) {
            if records[own].is_empty() {
                copied[own] = Some(SideCell::same_version(status));
                counts.same_version_skipped += 1;
            }
            continue;
        }
        // Each call stopped at the cell's stop limit under the cliff limits (module documentation).
        let cell = CellRequest { call_limit_ns: setup.cliff_limits.and_then(|limits| limits.stop(statement, workers)), ..CellRequest::new(statement, workers, splits[k]) };
        let place = if k == 0 { side_name(side).to_string() } else { format!("{}-{}", side_name(side), k + 1) };
        let (version, record) = match side {
            Side::Parent => (parent.version, parent.runner.run_cell(cell, &dir.join(&place))),
            Side::Candidate => (candidate.version, candidate.runner.run_cell(cell, &dir.join(&place))),
        };
        let measured = record.and_then(|r| read_cell(cell, r)).map_err(|error| RaceError::Cell {
            side,
            version: version.to_string(),
            template: statement.template.clone(),
            workers,
            error,
        })?;
        records[own].push(measured);
        run_order.push(side);
        counts.children_run += 1;
    }
    let [parent_records, candidate_records] = records;
    let [parent_copied, candidate_copied] = copied;
    let side_cell = |records: Vec<CellRecord>, copied: Option<SideCell>| copied.or_else(|| merge_children(records).map(|record| SideCell::measured(record, setup.call_limit_ns)));
    let (parent_cell, candidate_cell) = (side_cell(parent_records, parent_copied), side_cell(candidate_records, candidate_copied));
    let parent_cell = match (parent_cell, parent_known) {
        (Some(cell), _) => cell,
        (None, Some(status)) => {
            counts.known_unfinished_skipped += 1;
            SideCell::known(status)
        }
        (None, None) => {
            counts.parent_children_skipped += 1;
            SideCell::recorded(parent_recorded.expect("the parent is skipped only when it has a record"))
        }
    };
    let candidate_cell = match (candidate_cell, candidate_known) {
        (Some(cell), _) => cell,
        (None, Some(status)) => {
            counts.known_unfinished_skipped += 1;
            SideCell::known(status)
        }
        (None, None) => panic!("the candidate side runs, is known, or takes the first side's state in an A/A race, in every pair"),
    };
    let candidate_over_parent = match (parent_cell.status, candidate_cell.status) {
        (CellStatus::Finished { median_ns: p }, CellStatus::Finished { median_ns: c }) => Some(c as f64 / p.max(1) as f64),
        _ => None,
    };
    Ok(PairTiming { run_order, load_average, quiet_wait, parent: parent_cell, candidate: candidate_cell, candidate_over_parent })
}

/// A side's evidence directory name in a cell.
fn side_name(side: Side) -> &'static str {
    match side {
        Side::Parent => "parent",
        Side::Candidate => "candidate",
    }
}

/// The statements a race runs: at least one, no variant, and one binding when the parent's record is given (it names
/// its cells by template and worker count).
fn check_statements(setup: &RaceSetup<'_>) -> Result<(), RaceError> {
    if setup.statements.is_empty() {
        return Err(ScoreError("a comparison needs at least one statement".into()).into());
    }
    if setup.statements.iter().any(|s| s.variant.is_some()) {
        return Err(ScoreError("a comparison runs the official statements: templates only, no variant".into()).into());
    }
    if setup.parent_record.is_some() {
        one_binding(setup.statements)?;
    }
    Ok(())
}

/// The one binding of `statements` (non-empty), or a refusal when they have several.
fn one_binding(statements: &[TimedStatement]) -> Result<String, RaceError> {
    let first = statements.first().ok_or_else(|| ScoreError("a comparison needs at least one statement".into()))?;
    if statements.iter().any(|s| s.binding != first.binding) {
        return Err(ScoreError("a comparison with a parent record or a recorded race runs one binding: the timing binding".into()).into());
    }
    Ok(first.binding.clone())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluation::protocol::{DEFAULT_TIMED_CALLS, FINAL, development};
    use crate::evaluation::runner::parse_load_average;
    use gendb_runtime::worker::UnfinishedReason;
    use serde_json::{Value, json};
    use std::cell::RefCell;

    const TARGETS: &str = r#"{
        "Q01": {"v0": {"1": {"duckdb_ms": 10, "umbra_ms": 8, "target_ms": 8, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 2, "umbra_ms": 3, "target_ms": 2, "agreement": "exact-order"}}},
        "Q02": {"v0": {"1": {"duckdb_ms": 20, "umbra_ms": 4, "target_ms": 4, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 1, "umbra_ms": 1, "target_ms": 1, "agreement": "exact-order"}}}
    }"#;
    const LIMIT: u64 = 1_000_000_000;
    const MS: u64 = 1_000_000;

    /// The shared log of both canned runners and the gate: `side template w<workers> leases=<held>[ retime]`, and
    /// `quiet leases=<held>` for each wait of the gate.
    struct Log {
        lines: RefCell<Vec<String>>,
        leases: RefCell<u32>,
    }

    /// A canned side: each cell's record from `cell(template, workers, n)`, `n` counting this side's earlier runs of
    /// the cell: `Some(median)` finished (every call of the cell's calls equal to it), or stopped in its warm call at the
    /// cell's own call limit when the median is above it (the stop limit under the cliff limits); `None` stopped at the
    /// time limit in its warm call.
    struct Canned<'a> {
        side: &'static str,
        log: &'a Log,
        cell: fn(&str, usize, u32) -> Option<u64>,
        runs: RefCell<BTreeMap<(String, usize), u32>>,
    }

    fn canned<'a>(side: &'static str, log: &'a Log, cell: fn(&str, usize, u32) -> Option<u64>) -> Canned<'a> {
        Canned { side, log, cell, runs: RefCell::new(BTreeMap::new()) }
    }

    impl CellRunner for Canned<'_> {
        fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
            let name = cell.statement.name();
            // A side's second child of a cell (the within-cell order) works in `<side>-2`.
            let leaf = work.file_name().and_then(|n| n.to_str()).unwrap_or_default().to_string();
            let second = leaf == format!("{}-2", self.side);
            assert!(leaf == self.side || second, "{}", work.display());
            let cell_dir = work.parent().unwrap();
            let binding = if cell_dir.ends_with(format!("{name}/w{}", cell.workers)) { "" } else { cell.statement.binding.as_str() };
            assert!(cell_dir.ends_with(Path::new(name).join(binding).join(format!("w{}", cell.workers))), "{}", work.display());
            let retime = if work.components().any(|c| c.as_os_str() == "retime") { " retime" } else { "" };
            let child = if second { " 2" } else { "" };
            self.log.lines.borrow_mut().push(format!("{}{child} {name} w{} leases={}{retime}", self.side, cell.workers, self.log.leases.borrow()));
            // `n` counts the side's earlier pairs of the cell: both children of one pair see the same `n`.
            let n = {
                let mut runs = self.runs.borrow_mut();
                let n = runs.entry((name.to_string(), cell.workers)).or_default();
                if !second {
                    *n += 1;
                }
                *n - 1
            };
            let stopped = |limit: u64| json!({"status":"unfinished","warm_wall_ns":null,"hot_wall_ns":[],"median_hot_wall_ns":null,
                "unfinished":{"reason":"over_time_limit","statement":0,"workers":cell.workers,"repetition":0,"elapsed_ns":limit,"limit":limit,"anon_bytes":null,"peak_anon_bytes":null}});
            Ok(match ((self.cell)(name, cell.workers, n), cell.call_limit_ns) {
                (Some(median), Some(own)) if median > own => stopped(own),
                (Some(median), _) => json!({"status":"saved_answers_agree","warm_wall_ns":median,"hot_wall_ns":vec![median; cell.calls as usize - 1],"median_hot_wall_ns":median}),
                (None, _) => stopped(LIMIT),
            })
        }
    }

    struct Lease<'a>(&'a RefCell<u32>);
    impl Drop for Lease<'_> {
        fn drop(&mut self) {
            *self.0.borrow_mut() -= 1;
        }
    }

    fn statements() -> Vec<TimedStatement> {
        ["Q01", "Q02"].iter().map(|t| TimedStatement { template: t.to_string(), variant: None, binding: "v0".into(), ast: vec![1] }).collect()
    }

    /// The gate's record of one wait (as `QuietGate::wait` returns it).
    fn waited(ms: u64) -> QuietWait {
        QuietWait { threshold: 16.0, max_wait_ms: 600_000, first: Some(18.0), last: Some(15.0), waited_ms: ms, timed_out: false, measure: None }
    }

    /// A host whose lease counts its holders in the log, whose load average counts up per pair (1.25, 2.25, ...) and
    /// whose gate logs each wait with the leases held then.
    fn host<'a>(log: &'a Log, loads: &'a RefCell<u32>) -> RaceHost<impl Fn() -> Result<Lease<'a>, String> + 'a, impl Fn() -> Option<LoadAverage> + 'a, impl Fn() -> Option<QuietWait> + 'a> {
        RaceHost {
            timing_lease: move || {
                *log.leases.borrow_mut() += 1;
                Ok::<_, String>(Lease(&log.leases))
            },
            load_average: move || {
                *loads.borrow_mut() += 1;
                parse_load_average(&format!("{}.25 5.50 6.75 3/1234 99", loads.borrow()))
            },
            wait_for_quiet: move || {
                log.lines.borrow_mut().push(format!("quiet leases={}", log.leases.borrow()));
                Some(waited(1000))
            },
        }
    }

    /// A host without a gate or a lease (errors and plan tests).
    fn bare_host() -> RaceHost<impl Fn() -> Result<(), String>, impl Fn() -> Option<LoadAverage>, impl Fn() -> Option<QuietWait>> {
        RaceHost { timing_lease: || Ok::<_, String>(()), load_average: || None, wait_for_quiet: || None }
    }

    fn setup_with<'a>(statements: &'a [TimedStatement], record: Option<&'a [CellResult]>) -> RaceSetup<'a> {
        RaceSetup { statements, workers: &[1, 32], call_limit_ns: LIMIT, calls: development(DEFAULT_TIMED_CALLS).cell_calls, parent_record: record, work: Path::new("work"), known_unfinished: None,
            cliff_limits: None }
    }

    fn run(log: &Log, parent: fn(&str, usize, u32) -> Option<u64>, candidate: fn(&str, usize, u32) -> Option<u64>, record: Option<&[CellResult]>) -> Result<RaceReport, RaceError> {
        let statements = statements();
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        let loads = RefCell::new(0u32);
        let (p, c) = (canned("parent", log, parent), canned("candidate", log, candidate));
        let setup = setup_with(&statements, record);
        race(&setup, Contender { version: "v001", runner: &p }, Contender { version: "b1-a002", runner: &c }, &host(log, &loads))?.scored(&baselines, setup.workers)
    }

    fn new_log() -> Log {
        Log { lines: RefCell::new(vec![]), leases: RefCell::new(0) }
    }

    /// The runner log without the gate's lines.
    fn cells_run(log: &Log) -> Vec<String> {
        log.lines.borrow().iter().filter(|l| !l.starts_with("quiet")).cloned().collect()
    }

    fn finished(template: &str, workers: usize, median_ns: u64) -> CellResult {
        CellResult { template: template.into(), workers, status: CellStatus::Finished { median_ns } }
    }

    /// The within-cell order: each side's calls in two children run A B B A in every cell, the starting side alternating
    /// across cells (parent first, then candidate first); every child of a pair holds the one lease of that pair, every
    /// lease is released, each pair records the load average read under its lease, and the gate waits before each pair
    /// with no lease held, its wait recorded with the pair.
    #[test]
    fn pairs_alternate_under_one_lease_each_with_load_averages() {
        let log = new_log();
        let report = run(&log, |_, w, _| Some(10_000_000 * w as u64), |_, w, _| Some(5_000_000 * w as u64), None).unwrap();
        assert_eq!(*log.lines.borrow(), [
            "quiet leases=0", "parent Q01 w1 leases=1", "candidate Q01 w1 leases=1", "candidate 2 Q01 w1 leases=1", "parent 2 Q01 w1 leases=1",
            "quiet leases=0", "candidate Q01 w32 leases=1", "parent Q01 w32 leases=1", "parent 2 Q01 w32 leases=1", "candidate 2 Q01 w32 leases=1",
            "quiet leases=0", "parent Q02 w1 leases=1", "candidate Q02 w1 leases=1", "candidate 2 Q02 w1 leases=1", "parent 2 Q02 w1 leases=1",
            "quiet leases=0", "candidate Q02 w32 leases=1", "parent Q02 w32 leases=1", "parent 2 Q02 w32 leases=1", "candidate 2 Q02 w32 leases=1",
        ]);
        assert_eq!(*log.leases.borrow(), 0, "every lease released");
        let orders: Vec<Vec<Side>> = report.pairs.iter().map(|p| p.timing.run_order.clone()).collect();
        assert_eq!(orders[0], [Side::Parent, Side::Candidate, Side::Candidate, Side::Parent]);
        assert_eq!(orders[1], [Side::Candidate, Side::Parent, Side::Parent, Side::Candidate]);
        // Each side's hot calls are its two children's (1 + 2 of the development plan's 3), its warm call the first's.
        assert_eq!(report.pairs[0].timing.parent.timed.as_ref().unwrap().record["children"].as_array().map(Vec::len), Some(2));
        let loads: Vec<f64> = report.pairs.iter().map(|p| p.timing.load_average.as_ref().unwrap().one_minute).collect();
        assert_eq!(loads, [1.25, 2.25, 3.25, 4.25], "one load average per pair, in pair order");
        assert_eq!(report.pairs[0].timing.load_average.as_ref().unwrap().line, "1.25 5.50 6.75 3/1234 99");
        assert!(report.pairs.iter().all(|p| p.timing.quiet_wait == Some(waited(1000))), "each pair records its gate's wait");
        assert!(report.candidate_better, "same finished count, half the time");
        assert_eq!((report.children_run, report.parent_children_skipped, report.retimed_pairs), (16, 0, 0));
        assert_eq!(report.pairs[0].timing.candidate_over_parent, Some(0.5));
        assert!(report.window_start_unix_ms <= report.window_end_unix_ms);
        // The record keeps the fields every reader of race.json uses at the pair's top level.
        let json = serde_json::to_value(&report).unwrap();
        assert_eq!((json["pairs"][0]["candidate_over_parent"].as_f64(), json["pairs"][0]["run_order"][0].as_str()), (Some(0.5), Some("parent")));
        assert_eq!(json["pairs"][0]["quiet_wait"]["waited_ms"], 1000);
        assert!(json["pairs"][0].get("retimed").is_none() && json.get("reused").is_none());
    }

    /// The general line's race: every side of every cell is 1 warm + 3 hot calls (the development plan at the default
    /// `engine.timed_calls`), the median hot call is the cell's time, and the report records the protocol; the final
    /// plan's race makes the same 1 warm + 3 hot calls per side.
    #[test]
    fn a_development_race_cell_is_one_warm_and_three_hot_calls() {
        let log = new_log();
        let report = run(&log, |_, w, _| Some(10_000_000 * w as u64), |_, w, _| Some(5_000_000 * w as u64), None).unwrap();
        assert_eq!(report.calls_per_cell, 4);
        for pair in &report.pairs {
            for side in [&pair.timing.parent, &pair.timing.candidate] {
                let timed = side.timed.as_ref().unwrap();
                assert_eq!((timed.hot_ns.len(), side.status), (3, CellStatus::Finished { median_ns: timed.hot_ns[1] }), "three hot calls, the median the cell's time");
            }
        }
        let statements = statements();
        let setup = RaceSetup { statements: &statements, workers: &[1], call_limit_ns: LIMIT, calls: FINAL.cell_calls, parent_record: None, work: Path::new("work"), known_unfinished: None, cliff_limits: None };
        let log = new_log();
        let (parent, candidate) = (canned("parent", &log, |_, _, _| Some(7)), canned("candidate", &log, |_, _, _| Some(7)));
        let full = race(&setup, Contender { version: "v001", runner: &parent }, Contender { version: "v002", runner: &candidate }, &bare_host()).unwrap();
        assert_eq!((full.calls_per_cell, full.pairs[0].timing.parent.timed.as_ref().unwrap().hot_ns.len()), (4, 3));
    }

    /// The parent recorded as unfinished is never run again (whether the candidate finishes or not); a parent
    /// recorded as finished is skipped when the candidate ran first and did not finish; without a record the parent
    /// always runs. (Where a side does not finish here, the parent's recorded time is at the limit: nothing is re-timed.)
    #[test]
    fn skip_rules() {
        let record = [
            CellResult { template: "Q01".into(), workers: 1, status: CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit } },
            finished("Q01", 32, 7),
            CellResult { template: "Q02".into(), workers: 1, status: CellStatus::Unfinished { reason: UnfinishedReason::OverMemoryLimit } },
            finished("Q02", 32, LIMIT),
        ];
        // The candidate finishes Q01 only; it does not finish Q02 at all.
        let log = new_log();
        let report = run(&log, |_, _, _| Some(8), |t, _, _| (t == "Q01").then_some(4), Some(&record)).unwrap();
        assert_eq!(cells_run(&log), [
            "candidate Q01 w1 leases=1", "candidate 2 Q01 w1 leases=1",  // parent recorded unfinished: not run (candidate finishes)
            "candidate Q01 w32 leases=1", "parent Q01 w32 leases=1", "parent 2 Q01 w32 leases=1", "candidate 2 Q01 w32 leases=1", // candidate first and finished: parent runs
            "candidate Q02 w1 leases=1",                               // parent recorded unfinished: not run (candidate unfinished: its second child not run)
            "candidate Q02 w32 leases=1",                              // candidate first, unfinished; parent recorded finished: skipped
        ]);
        let sources: Vec<SideSource> = report.pairs.iter().map(|p| p.timing.parent.source).collect();
        assert_eq!(sources, [SideSource::ParentRecord, SideSource::Measured, SideSource::ParentRecord, SideSource::ParentRecord]);
        assert_eq!(report.pairs[3].timing.parent.status, CellStatus::Finished { median_ns: LIMIT }, "the recorded median stands in");
        assert_eq!((report.children_run, report.parent_children_skipped, report.retimed_pairs), (8, 3, 0));
        assert_eq!((report.parent_score.score.finished, report.candidate_score.score.finished), (2, 2));
        assert!(report.candidate_better, "same F; G decides: unfinished cells and the parent's recorded Q02 w32 count the limit, and the candidate's Q01 is faster");

        // Parent first (even pair) cannot be skipped by the candidate's result; without a record everything runs, and
        // nothing is re-timed (no reference).
        let log2 = new_log();
        let report = run(&log2, |_, _, _| Some(8), |_, _, _| None, None).unwrap();
        assert_eq!((report.children_run, report.retimed_pairs), (12, 0), "each unfinished candidate stops after its first child");
        assert_eq!(report.candidate_score.score.finished, 0);
        assert!(report.pairs.iter().all(|p| p.timing.candidate.status == CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }));
        assert_eq!(report.candidate_score.workers[0].total_ns, 2 * LIMIT, "unfinished cells count the limit");
    }

    fn side(status: CellStatus, source: SideSource) -> SideCell {
        SideCell { status, source, timed: None, unfinished: None }
    }

    fn pair_timing(parent: SideCell, candidate: SideCell) -> PairTiming {
        PairTiming { run_order: vec![], load_average: None, quiet_wait: None, parent, candidate, candidate_over_parent: None }
    }

    /// The suspicious-pair rule : a side run in this window that did not finish
    /// while the parent's recorded time is below the limit (whatever that time is), or that took more than twice the
    /// recorded time while it is below half the limit; the parent's record stands in for the candidate. A side taken
    /// from the record never counts, and without a finished parent record below the limit nothing is suspicious.
    #[test]
    fn the_suspicious_pair_rule() {
        let unfinished = CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit };
        let done = |ms: u64| CellStatus::Finished { median_ns: ms * MS };
        let (measured, recorded) = (SideSource::Measured, SideSource::ParentRecord);
        let rec = |ms: u64| Some(done(ms));
        let limit = 60_000 * MS;
        // A side did not finish (b1-a003: Q12 recorded at 7.2 s, the candidate run first did not finish and the parent
        // was skipped; Q09 recorded at 42.9 s, the parent did not finish and the candidate finished).
        let candidate_alone = pair_timing(side(done(7_180), recorded), side(unfinished, measured));
        assert_eq!(suspicion(&candidate_alone, rec(7_180), limit).as_deref(),
            Some("the candidate did not finish; the parent's recorded time for this cell is 7.2 s, below the 60.0 s limit"));
        let parent_over = pair_timing(side(unfinished, measured), side(done(42_820), measured));
        assert_eq!(suspicion(&parent_over, rec(42_868), limit).as_deref(),
            Some("the parent did not finish; the parent's recorded time for this cell is 42.9 s, below the 60.0 s limit"), "a recorded time near the limit counts too");
        let both = pair_timing(side(unfinished, measured), side(unfinished, measured));
        assert_eq!(suspicion(&both, rec(45_000), limit).as_deref(),
            Some("the parent did not finish and the candidate did not finish; the parent's recorded time for this cell is 45.0 s, below the 60.0 s limit"));
        assert_eq!(suspicion(&both, rec(60_000), limit), None, "a recorded time at the limit");
        // More than twice the recorded time, below half the limit.
        let slow = pair_timing(side(done(25_000), measured), side(done(9_000), measured));
        assert_eq!(suspicion(&slow, rec(10_000), limit).as_deref(),
            Some("the parent took 25.0 s, more than twice the recorded time; the parent's recorded time for this cell is 10.0 s, below the 60.0 s limit"));
        assert_eq!(suspicion(&slow, rec(12_500), limit), None, "exactly twice is not more than twice");
        let both_slow = pair_timing(side(unfinished, measured), side(done(21_000), measured));
        assert_eq!(suspicion(&both_slow, rec(10_000), limit).as_deref(),
            Some("the parent did not finish and the candidate took 21.0 s, more than twice the recorded time; the parent's recorded time for this cell is 10.0 s, below the 60.0 s limit"));
        // No reference: no record, or a record that did not finish; a recorded side is never suspicious itself.
        assert_eq!(suspicion(&both, None, limit), None);
        assert_eq!(suspicion(&both, Some(unfinished), limit), None);
        assert_eq!(suspicion(&pair_timing(side(unfinished, recorded), side(done(100), measured)), rec(100), limit), None);
        assert_eq!(suspicion(&pair_timing(side(done(100), measured), side(done(150), measured)), rec(100), limit), None, "a normal pair");
    }

    /// The noisy race of the re-timing tests: the parent's first Q01 w1 run and the candidate's first Q01 w32 run do not
    /// finish, and the parent's first Q02 w32 run is slow; every later run is normal. Q02 w1's parent is slower than its
    /// record, but not twice: it is not re-timed.
    fn noisy_parent(template: &str, workers: usize, n: u32) -> Option<u64> {
        match (template, workers, n) {
            ("Q01", 1, 0) => None,
            ("Q02", 32, 0) => Some(300 * MS),
            ("Q02", 1, _) => Some(650 * MS),
            _ => Some(100 * MS),
        }
    }

    fn noisy_candidate(template: &str, workers: usize, n: u32) -> Option<u64> {
        match (template, workers, n) {
            ("Q01", 32, 0) => None,
            ("Q02", 1, _) => Some(550 * MS),
            ("Q02", 32, _) => Some(90 * MS),
            _ => Some(80 * MS),
        }
    }

    fn noisy_record() -> Vec<CellResult> {
        vec![finished("Q01", 1, 100 * MS), finished("Q01", 32, 100 * MS), finished("Q02", 1, 600 * MS), finished("Q02", 32, 100 * MS)]
    }

    /// Done-check: the suspicious pairs are timed again once at the end of the race, after the gate and
    /// under one lease each, the order alternating across them; the re-timed result is used and decides; each re-timed
    /// pair keeps its first result and the reason.
    #[test]
    fn suspicious_pairs_are_timed_again_once_and_the_retimed_result_decides() {
        let log = new_log();
        let record = noisy_record();
        let report = run(&log, noisy_parent, noisy_candidate, Some(&record)).unwrap();
        assert_eq!(cells_run(&log), [
            "parent Q01 w1 leases=1", "candidate Q01 w1 leases=1", "candidate 2 Q01 w1 leases=1", // the parent stops at its unfinished first child
            "candidate Q01 w32 leases=1",                              // the parent is skipped (recorded finished)
            "parent Q02 w1 leases=1", "candidate Q02 w1 leases=1", "candidate 2 Q02 w1 leases=1", "parent 2 Q02 w1 leases=1",
            "candidate Q02 w32 leases=1", "parent Q02 w32 leases=1", "parent 2 Q02 w32 leases=1", "candidate 2 Q02 w32 leases=1",
            "parent Q01 w1 leases=1 retime", "candidate Q01 w1 leases=1 retime", "candidate 2 Q01 w1 leases=1 retime", "parent 2 Q01 w1 leases=1 retime",
            "candidate Q01 w32 leases=1 retime", "parent Q01 w32 leases=1 retime", "parent 2 Q01 w32 leases=1 retime", "candidate 2 Q01 w32 leases=1 retime",
            "parent Q02 w32 leases=1 retime", "candidate Q02 w32 leases=1 retime", "candidate 2 Q02 w32 leases=1 retime", "parent 2 Q02 w32 leases=1 retime",
        ]);
        assert_eq!(log.lines.borrow().iter().filter(|l| *l == "quiet leases=0").count(), 7, "the gate before each of the 4 + 3 pairs, never under a lease");
        assert_eq!((report.children_run, report.parent_children_skipped, report.retimed_pairs), (24, 1, 3));
        let reasons: Vec<Option<&str>> = report.pairs.iter().map(|p| p.retimed.as_ref().map(|r| r.reason.as_str())).collect();
        assert_eq!(reasons, [
            Some("the parent did not finish; the parent's recorded time for this cell is 0.1 s, below the 1.0 s limit"),
            Some("the candidate did not finish; the parent's recorded time for this cell is 0.1 s, below the 1.0 s limit"),
            None,
            Some("the parent took 0.3 s, more than twice the recorded time; the parent's recorded time for this cell is 0.1 s, below the 1.0 s limit"),
        ]);
        let first = &report.pairs[1].retimed.as_ref().unwrap().first_pass;
        assert_eq!((first.run_order.as_slice(), first.parent.source, first.candidate.status), ([Side::Candidate].as_slice(), SideSource::ParentRecord,
            CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }), "the first result is kept");
        assert_eq!(report.pairs[1].timing.run_order, [Side::Candidate, Side::Parent, Side::Parent, Side::Candidate], "the second re-timed pair starts with the candidate");
        assert_eq!(report.pairs[0].timing.run_order, [Side::Parent, Side::Candidate, Side::Candidate, Side::Parent]);
        assert_eq!(report.pairs[1].timing.candidate.status, CellStatus::Finished { median_ns: 80 * MS }, "the re-timed result is used");
        assert_eq!(report.pairs[3].timing.parent.status, CellStatus::Finished { median_ns: 100 * MS });
        assert_eq!(report.pairs[3].timing.load_average.as_ref().unwrap().one_minute, 7.25, "the re-timed pair records its own load average");
        assert_eq!((report.parent_score.score.finished, report.candidate_score.score.finished), (4, 4));
        assert!(report.candidate_better, "the re-timed cells decide: as many finished cells, and faster");
        let json = serde_json::to_value(&report).unwrap();
        assert_eq!(json["pairs"][0]["retimed"]["first_pass"]["parent"]["status"]["status"], "unfinished", "race.json keeps both results");
        assert_eq!(json["retimed_pairs"], 3);
    }

    /// Done-check: an earlier race read back from its record has only its suspicious pairs timed
    /// again (the others are reused as recorded), both sides are scored over the result, and the report names the
    /// reused race; pairs already re-timed are not timed again, and a record of another parent or other cells is
    /// refused.
    #[test]
    fn a_recorded_race_has_only_its_suspicious_pairs_timed_again() {
        let statements = statements();
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        let record = noisy_record();
        // The earlier race, timed before the re-timing rule existed (no parent record given: nothing re-timed).
        let log = new_log();
        let earlier = run(&log, noisy_parent, noisy_candidate, None).unwrap();
        assert_eq!((earlier.retimed_pairs, earlier.parent_score.score.finished, earlier.candidate_score.score.finished), (0, 3, 3));
        let mut recorded: RecordedRace = serde_json::from_value(json!(earlier)).unwrap();
        recorded.file = PathBuf::from("/e/evaluation-0/race.json");
        // Re-evaluation: the second runs of every cell are normal.
        let log = new_log();
        let loads = RefCell::new(0u32);
        let (p, c) = (canned("parent", &log, |t, w, _| noisy_parent(t, w, 1)), canned("candidate", &log, |t, w, _| noisy_candidate(t, w, 1)));
        let setup = setup_with(&statements, Some(&record));
        let report = retime_recorded(&setup, Contender { version: "v001", runner: &p }, Contender { version: "b1-a002", runner: &c }, recorded.clone(), &host(&log, &loads)).unwrap().scored(&baselines, setup.workers).unwrap();
        assert_eq!(cells_run(&log), [
            "parent Q01 w1 leases=1 retime", "candidate Q01 w1 leases=1 retime", "candidate 2 Q01 w1 leases=1 retime", "parent 2 Q01 w1 leases=1 retime",
            "candidate Q01 w32 leases=1 retime", "parent Q01 w32 leases=1 retime", "parent 2 Q01 w32 leases=1 retime", "candidate 2 Q01 w32 leases=1 retime",
            "parent Q02 w32 leases=1 retime", "candidate Q02 w32 leases=1 retime", "candidate 2 Q02 w32 leases=1 retime", "parent 2 Q02 w32 leases=1 retime",
        ], "only the suspicious pairs, in alternating order; Q02 w1 is reused");
        assert_eq!((report.children_run, report.retimed_pairs, report.parent_score.score.finished, report.candidate_score.score.finished), (12, 3, 4, 4));
        assert!(report.candidate_better);
        assert_eq!(report.pairs[2], earlier.pairs[2], "a pair that is not suspicious is reused as recorded");
        assert_eq!(report.reused, Some(ReusedPairs { race: PathBuf::from("/e/evaluation-0/race.json"), window_start_unix_ms: earlier.window_start_unix_ms,
            window_end_unix_ms: earlier.window_end_unix_ms, pairs: 4 }));
        // Read back again, nothing is timed a second time.
        let again: RecordedRace = serde_json::from_value(json!(report)).unwrap();
        let log = new_log();
        let (p, c) = (canned("parent", &log, |_, _, _| None), canned("candidate", &log, |_, _, _| None));
        let same = retime_recorded(&setup, Contender { version: "v001", runner: &p }, Contender { version: "b1-a002", runner: &c }, again, &bare_host()).unwrap().scored(&baselines, setup.workers).unwrap();
        assert!(cells_run(&log).is_empty() && same.candidate_better && same.retimed_pairs == 3);
        // Another parent, or other cells, is refused.
        let wrong = retime_recorded(&setup, Contender { version: "v009", runner: &p }, Contender { version: "b1-a002", runner: &c }, recorded.clone(), &bare_host());
        assert!(matches!(wrong, Err(RaceError::Score(_))));
        let mut fewer = recorded;
        fewer.pairs.pop();
        assert!(matches!(retime_recorded(&setup, Contender { version: "v001", runner: &p }, Contender { version: "b1-a002", runner: &c }, fewer, &bare_host()), Err(RaceError::Score(_))));
    }

    /// The unfinished-cell rule in a race of two versions (module documentation, `super::runner`): a side that does not
    /// finish a cell is run once there, and the other side continues alone on that cell; nothing is run twice (no
    /// parent record: no re-timing).
    #[test]
    fn a_side_that_does_not_finish_a_cell_runs_once_and_the_other_side_continues() {
        let log = new_log();
        // The parent does not finish Q01 at 1 worker (it runs first there), the candidate does not finish Q02 at 32
        // workers (it runs first there).
        let report = run(&log, |t, w, _| (!(t == "Q01" && w == 1)).then_some(10 * MS), |t, w, _| (!(t == "Q02" && w == 32)).then_some(5 * MS), None).unwrap();
        assert_eq!(cells_run(&log), [
            "parent Q01 w1 leases=1", "candidate Q01 w1 leases=1", "candidate 2 Q01 w1 leases=1",
            "candidate Q01 w32 leases=1", "parent Q01 w32 leases=1", "parent 2 Q01 w32 leases=1", "candidate 2 Q01 w32 leases=1",
            "parent Q02 w1 leases=1", "candidate Q02 w1 leases=1", "candidate 2 Q02 w1 leases=1", "parent 2 Q02 w1 leases=1",
            "candidate Q02 w32 leases=1", "parent Q02 w32 leases=1", "parent 2 Q02 w32 leases=1",
        ], "a side stops at its first unfinished child; the other side runs both its children");
        let unfinished = CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit };
        assert_eq!((report.pairs[0].timing.parent.status, report.pairs[0].timing.candidate.status), (unfinished, CellStatus::Finished { median_ns: 5 * MS }));
        assert_eq!((report.pairs[3].timing.candidate.status, report.pairs[3].timing.parent.status), (unfinished, CellStatus::Finished { median_ns: 10 * MS }));
        assert!(report.pairs.iter().all(|p| p.timing.parent.source == SideSource::Measured && p.timing.candidate.source == SideSource::Measured));
        assert_eq!((report.children_run, report.parent_children_skipped, report.retimed_pairs), (14, 0, 0));
        assert_eq!(serde_json::to_value(&report).unwrap()["pairs"][0]["parent"]["unfinished"]["unfinished"]["reason"], "over_time_limit", "the record keeps the reason");
    }

    /// The unfinished-cell rule in an A/A race (module documentation): a cell the version did not finish on the side
    /// run first (ABBA: side A first in even pairs, side B in odd ones) is not run on the other side, which takes that
    /// state with its reason ([`SideSource::SameVersion`]); a cell finished on the first side is run on the second as
    /// usual, whether it finishes there or not. The timing records the A/A rule and the skipped children.
    #[test]
    fn an_aa_race_does_not_run_the_second_side_of_a_cell_the_version_did_not_finish() {
        let statements = statements();
        let setup = setup_with(&statements, None);
        let log = new_log();
        // Side A does not finish Q01 w1 (A first) nor Q02 w32 (B first, finished: A runs, unfinished); side B does not
        // finish Q01 w32 (B first).
        let (a, b) = (canned("parent", &log, |t, w, _| (!matches!((t, w), ("Q01", 1) | ("Q02", 32))).then_some(7 * MS)),
            canned("candidate", &log, |t, w, _| (!(t == "Q01" && w == 32)).then_some(7 * MS)));
        let timing = race_one_version(&setup, Contender { version: "0000", runner: &a }, Contender { version: "0000", runner: &b }, &bare_host()).unwrap();
        assert_eq!(cells_run(&log), [
            "parent Q01 w1 leases=0",                                // A did not finish: B is not run
            "candidate Q01 w32 leases=0",                            // B did not finish: A is not run
            "parent Q02 w1 leases=0", "candidate Q02 w1 leases=0", "candidate 2 Q02 w1 leases=0", "parent 2 Q02 w1 leases=0",
            "candidate Q02 w32 leases=0", "parent Q02 w32 leases=0", // B finished first: A runs (and does not finish); neither runs again
        ]);
        let unfinished = CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit };
        let sides: Vec<(SideSource, SideSource)> = timing.pairs.iter().map(|p| (p.timing.parent.source, p.timing.candidate.source)).collect();
        assert_eq!(sides, [(SideSource::Measured, SideSource::SameVersion), (SideSource::SameVersion, SideSource::Measured), (SideSource::Measured, SideSource::Measured),
            (SideSource::Measured, SideSource::Measured)]);
        assert_eq!((timing.pairs[0].timing.candidate.status, timing.pairs[1].timing.parent.status, timing.pairs[3].timing.parent.status), (unfinished, unfinished, unfinished));
        assert_eq!((timing.pairs[0].timing.run_order.as_slice(), timing.pairs[1].timing.run_order.as_slice()), ([Side::Parent].as_slice(), [Side::Candidate].as_slice()));
        assert_eq!((timing.children_run, timing.same_version_skipped, timing.parent_children_skipped, timing.rule), (8, 2, 0, ONE_VERSION_TIMING_RULE));
        let json = serde_json::to_value(&timing).unwrap();
        assert_eq!((json["pairs"][0]["candidate"]["source"].as_str(), json["pairs"][0]["candidate"]["status"]["reason"].as_str(), json["same_version_skipped"].as_u64()),
            (Some("same_version"), Some("over_time_limit"), Some(2)));
        // Two versions keep the rule of two versions, and a race without such a skip records no count.
        let log = new_log();
        let (a, b) = (canned("parent", &log, |_, _, _| None), canned("candidate", &log, |_, _, _| Some(7 * MS)));
        let two = race(&setup, Contender { version: "0000", runner: &a }, Contender { version: "0001", runner: &b }, &bare_host()).unwrap();
        assert_eq!((two.children_run, two.same_version_skipped, two.rule), (12, 0, TIMING_RULE), "the unfinished parent stops after its first child");
        assert!(serde_json::to_value(&two).unwrap().get("same_version_skipped").is_none());
    }

    /// A side known not to finish a cell (`known_unfinished`, the step's recorded fact) is not run there and keeps its
    /// recorded state ([`SideSource::KnownUnfinished`]); a pair whose both sides are known runs nothing, with no gate and
    /// no lease (an A/A race of a version on cells it cannot finish times nothing there).
    #[test]
    fn a_side_known_not_to_finish_a_cell_is_not_run_there() {
        let statements = statements();
        let unfinished = CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit };
        let cell = |t: &str, w: usize| ((t.to_string(), "v0".to_string(), w), unfinished);
        let known = KnownUnfinished { parent: BTreeMap::from([cell("Q01", 1), cell("Q02", 32)]), candidate: BTreeMap::from([cell("Q02", 32)]) };
        let setup = RaceSetup { known_unfinished: Some(&known), ..setup_with(&statements, None) };
        let log = new_log();
        let loads = RefCell::new(0u32);
        let (p, c) = (canned("parent", &log, |_, _, _| Some(7 * MS)), canned("candidate", &log, |_, _, _| Some(5 * MS)));
        let timing = race(&setup, Contender { version: "0000", runner: &p }, Contender { version: "0001", runner: &c }, &host(&log, &loads)).unwrap();
        assert_eq!(cells_run(&log), ["candidate Q01 w1 leases=1", "candidate 2 Q01 w1 leases=1", "candidate Q01 w32 leases=1", "parent Q01 w32 leases=1", "parent 2 Q01 w32 leases=1",
            "candidate 2 Q01 w32 leases=1", "parent Q02 w1 leases=1", "candidate Q02 w1 leases=1", "candidate 2 Q02 w1 leases=1", "parent 2 Q02 w1 leases=1"]);
        assert_eq!(log.lines.borrow().iter().filter(|l| l.starts_with("quiet")).count(), 3, "the pair with nothing to run takes no gate");
        let sources: Vec<(SideSource, SideSource)> = timing.pairs.iter().map(|p| (p.timing.parent.source, p.timing.candidate.source)).collect();
        assert_eq!(sources, [(SideSource::KnownUnfinished, SideSource::Measured), (SideSource::Measured, SideSource::Measured), (SideSource::Measured, SideSource::Measured),
            (SideSource::KnownUnfinished, SideSource::KnownUnfinished)]);
        assert_eq!((timing.pairs[3].timing.parent.status, timing.pairs[3].timing.candidate.status, timing.pairs[3].timing.load_average.is_none()), (unfinished, unfinished, true));
        assert_eq!((timing.children_run, timing.known_unfinished_skipped), (10, 3));
        assert_eq!(serde_json::to_value(&timing).unwrap()["pairs"][0]["parent"]["source"], "known_unfinished");
        let both = KnownUnfinished { parent: known.parent.clone(), candidate: known.parent.clone() };
        let log = new_log();
        let (a, b) = (canned("parent", &log, |_, _, _| Some(7 * MS)), canned("candidate", &log, |_, _, _| Some(7 * MS)));
        let setup = RaceSetup { known_unfinished: Some(&both), ..setup_with(&statements, None) };
        let aa = race_one_version(&setup, Contender { version: "0000", runner: &a }, Contender { version: "0000", runner: &b }, &bare_host()).unwrap();
        assert_eq!((aa.children_run, aa.known_unfinished_skipped, aa.same_version_skipped), (8, 4, 0), "an A/A race runs neither side on a known cell");
    }

    /// The cliff limits in a race and in an A/A race (as for a submission at about 42 s per call on a case whose target
    /// there is 152 ms). Q01 at 1 worker: each call is stopped at the stop limit (10 s), the side's cell is above the
    /// cliff limit and no further call runs. Q02 at 1 worker (target 100 ms, cliff limit 1 s): a first hot call of 2 s
    /// ends the side's cell, whose time is that one hot call. The other side and the other cells keep both children. In
    /// an A/A race the side run second takes the first side's state where it was stopped. The timing records the rule
    /// and the skipped children; a race without the limits records neither.
    #[test]
    fn a_side_stops_at_the_stop_limit_and_ends_a_cell_above_the_cliff_limit() {
        let statements = statements();
        let targets = [(("Q01".to_string(), "v0".to_string(), 1usize), 152 * MS), (("Q02".to_string(), "v0".to_string(), 1usize), 100 * MS)];
        let limits = CliffLimits::of_targets(targets.iter().map(|(k, t)| (k, *t)));
        let setup = RaceSetup { call_limit_ns: 60_000 * MS, cliff_limits: Some(&limits), ..setup_with(&statements, None) };
        let log = new_log();
        let slow_parent = |t: &str, w: usize, _: u32| Some(match (t, w) {
            ("Q01", 1) => 42_000 * MS,
            ("Q02", 1) => 2_000 * MS,
            _ => 10 * MS,
        });
        let (p, c) = (canned("parent", &log, slow_parent), canned("candidate", &log, |_, _, _| Some(5 * MS)));
        let timing = race(&setup, Contender { version: "0001", runner: &p }, Contender { version: "0002", runner: &c }, &bare_host()).unwrap();
        assert_eq!(cells_run(&log)[..3], ["parent Q01 w1 leases=0", "candidate Q01 w1 leases=0", "candidate 2 Q01 w1 leases=0"], "the stopped parent's second child is not run");
        assert_eq!((timing.children_run, timing.cliff_children_skipped, timing.cliff_limits_rule), (14, 1, Some(CLIFF_LIMITS_RULE)));
        let (q01, q02) = (&timing.pairs[0].timing.parent, &timing.pairs[2].timing.parent);
        assert_eq!(q01.status, CellStatus::AboveBound { bound_ns: 10_000 * MS }, "stopped at the stop limit: above the cliff limit");
        assert_eq!((q02.timed.as_ref().unwrap().hot_ns.len(), q02.status), (1, CellStatus::Finished { median_ns: 2_000 * MS }), "its one hot call above the cliff limit");
        assert_eq!(timing.pairs[0].timing.candidate.timed.as_ref().unwrap().hot_ns.len(), 3);
        // An A/A race of that version: the side run second takes the stopped state on Q01; each side ends after its first
        // child on Q02.
        let log = new_log();
        let (a, b) = (canned("parent", &log, slow_parent), canned("candidate", &log, slow_parent));
        let aa = race_one_version(&setup, Contender { version: "0001", runner: &a }, Contender { version: "0001", runner: &b }, &bare_host()).unwrap();
        assert_eq!((aa.children_run, aa.cliff_children_skipped, aa.same_version_skipped, aa.pairs[0].timing.candidate.status), (11, 2, 1, CellStatus::AboveBound { bound_ns: 10_000 * MS }));
        // Without the limits every side runs both children.
        let log = new_log();
        let (p, c) = (canned("parent", &log, slow_parent), canned("candidate", &log, |_, _, _| Some(5 * MS)));
        let plain = race(&RaceSetup { cliff_limits: None, ..setup }, Contender { version: "0001", runner: &p }, Contender { version: "0002", runner: &c }, &bare_host()).unwrap();
        assert_eq!((plain.children_run, plain.cliff_children_skipped), (16, 0));
        let json = serde_json::to_value(&plain).unwrap();
        assert!(json.get("cliff_children_skipped").is_none() && json.get("cliff_limits_rule").is_none(), "{json}");
    }

    /// A failing runner ends the comparison naming its side. Statements at several bindings (a template's benchmark
    /// bindings) are timed, with each binding's evidence apart, but not with a parent record (it names cells by template
    /// and worker count) and never scored by the engine's report; a variant is refused.
    #[test]
    fn errors_name_the_side() {
        struct Refuses;
        impl CellRunner for Refuses {
            fn run_cell(&self, _: CellRequest<'_>, _: &Path) -> Result<Value, AdmissionError> {
                Err(AdmissionError::execution("rows disagree with the saved answers"))
            }
        }
        let log = new_log();
        let statements = statements();
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        let setup = setup_with(&statements, None);
        let parent = canned("parent", &log, |_, _, _| Some(1));
        let error = race(&setup, Contender { version: "v001", runner: &parent }, Contender { version: "b1-a003", runner: &Refuses }, &bare_host()).unwrap_err();
        assert!(matches!(&error, RaceError::Cell { side: Side::Candidate, version, template, workers: 1, .. } if version == "b1-a003" && template == "Q01"), "{error}");
        let mut mixed = statements.clone();
        mixed[1] = TimedStatement { template: "Q01".into(), binding: "v1".into(), ..mixed[0].clone() };
        let setup = RaceSetup { statements: &mixed, ..setup };
        let log = new_log();
        let (p, c) = (canned("parent", &log, |_, _, _| Some(1)), canned("candidate", &log, |_, _, _| Some(1)));
        let timing = race(&setup, Contender { version: "a", runner: &p }, Contender { version: "b", runner: &c }, &bare_host()).unwrap();
        assert_eq!(timing.side(Side::Candidate).iter().map(|(t, b, w, _)| format!("{t} {b} w{w}")).collect::<Vec<_>>(), ["Q01 v0 w1", "Q01 v0 w32", "Q01 v1 w1", "Q01 v1 w32"]);
        assert!(log.lines.borrow().iter().all(|l| !l.starts_with("quiet")), "no gate on a bare host");
        assert!(matches!(timing.scored(&baselines, &[1, 32]), Err(RaceError::Score(_))), "the engine's report has one binding");
        let record = [finished("Q01", 1, 1)];
        let with_record = RaceSetup { parent_record: Some(&record), ..setup };
        assert!(matches!(race(&with_record, Contender { version: "a", runner: &Refuses }, Contender { version: "b", runner: &Refuses }, &bare_host()), Err(RaceError::Score(_))));
        let mut variant = statements.clone();
        variant[0].variant = Some(crate::evaluation::runner::VariantOf { id: "Q01-wrapped_tables".into(), kind: "wrapped_tables".into() });
        let setup = RaceSetup { statements: &variant, parent_record: None, ..setup };
        assert!(matches!(race(&setup, Contender { version: "a", runner: &Refuses }, Contender { version: "b", runner: &Refuses }, &bare_host()), Err(RaceError::Score(_))));
    }
}
