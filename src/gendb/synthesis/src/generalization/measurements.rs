//! The step's timings, every one by the shared evaluation:
//! versions timed in one window by the interleaved race (`evaluation::race`), a version alone cell by cell
//! (`evaluation::runner::time_cells`), and the noise of an A/A race (`evaluation::noise`). The kind gives each version's
//! storages and cell runner on a dataset and each dataset's cells with their baselines (`Subject`); every answer is
//! compared with the dataset's saved answers by the kind's runner. Every call is bounded by the step's call limit
//! (`cases.call_limit_seconds`), and a call of a version that does not finish ends that cell for that version in that
//! timing: no further call of the version is made on it (`evaluation::runner`, unfinished cells).
//!
//! **The cliff limits** (`evaluation::cell`, `evaluation::runner::CliffLimits`): in
//! every timing here (a race, an A/A race, the head alone on a new case, a version timed for information) each call of a
//! cell is stopped at the cell's stop limit, the larger of 10 s and its cliff limit (the larger of 1 s and 10 times its
//! target), when that is below the call limit; the cell is then above the cliff limit (`evaluation::cell::CellStatus::
//! AboveBound`), a cliff cell, and no further call of it runs. A first hot call above the cliff limit ends the cell too:
//! its time is that one call, and it is a cliff cell by its time.
//!
//! **Calls per cell** (each timing's records state them, [`RACE_CALLS`], [`HEAD_CALLS`], [`INFORMATION_CALLS_TEXT`]; a
//! cell's record keeps its hot calls, `evaluation::cell::TargetedCell::hot_calls`):
//! - every timing that a decision reads (a race, an A/A race, the head alone on a new case) times a cell as one side of
//!   a race times it: 1 warm + 3 hot calls (the development plan's) in two children, the median hot call; a side whose
//!   first child's hot call is above the cliff limit runs no second child, and its time there is that hot call;
//! - a version that is not the head, timed for information (E0 on a new case once it was replaced), runs one pass: 1
//!   warm + 1 hot call per cell in one child ([`INFORMATION_CALLS`]), the hot call stopped at the cell's stop limit (the
//!   warm call at the call limit, `evaluation::runner`). No
//!   decision reads such a cell: the order reads the races of a submission against the head, success the head's own
//!   cells;
//! - every timing here runs under the cold-call rule (`evaluation::runner::ColdRetry`): a call past its
//!   limit while it read its pages from the storage device does not decide its cell; the cell's child runs once more.
//!
//! The given data is one dataset or several (`Subject::given_datasets`: template kind the given data; engine kind every
//! counted workload's), each raced on its own.
//!
//! **A failed setup is not the version's**: a timing on a case whose setup failed (a
//! storage asset that could not be built, the cases' disk limit, a tool failure, a child stopped from outside the job:
//! [`is_setup_failure`]) writes no measurement, so the version stays not timed there and a later race or the session's
//! next preparation times it; only the version's own failure (its code's, or an answer that is not the saved answers')
//! counts as unfinished at the call limit.
//!
//! **The unfinished-cell rule** (do not time what cannot change the decision): a cell that a version did not finish on a
//! dataset in any timing of the step (an A/A race, a race, its timing on a case), unfinished or above the cliff limit, is
//! a recorded fact for that version and dataset ([`recorded_unfinished`]). No later timing runs the version on that
//! cell: a race keeps that side's recorded state (`evaluation::race::KnownUnfinished`; an A/A race runs neither side
//! there), a version timed alone skips it, and the score counts it at the call limit, as an unfinished cell always
//! counts. Such a state has no time, so no time of one window is compared with another's.
//!
//! - **Noise** ([`measure_noise`], the step only), measured only when it can decide: the noise of the head decides only
//!   the order's third step (`score::compare`: `G` beyond the noise). A submission's comparison (its record,
//!   [`on_submission`]) uses the head's own interval when that was measured on exactly the comparison's datasets
//!   (reused: the head and its datasets are unchanged); otherwise, when it reaches that step (both sides have as many
//!   cliff cells and passed as many success tests) with its `G` ratio where an interval could change the decision
//!   (`score::noise_band`: from 1 to the band's upper edge; `score::decided_without_noise` false), that evaluation
//!   measures the head's noise on every dataset of the score the head has none on: the head against itself in one
//!   window per dataset (an A/A race, `evaluation::race::race_one_version`, no parent record: the race's within-cell
//!   order and the cliff limits, the second side not run on a cell the first did not finish, no side on a cell the
//!   version is known not to finish). A ratio below 1 replaces the head whether it lies beyond the noise or inside it
//!   (inside, the newest version wins: `score::compare`) and a ratio above the band is beyond every interval recorded,
//!   so neither needs the noise; the record says how the noise was used (`noise`). Nothing is measured at `case_add`
//!   and nothing after a submission replaces the head: a head's noise is measured once, when a comparison first needs
//!   it, and extended to a case held later when a later comparison needs it. A dataset measured by an earlier head is
//!   raced again by the current one. Each cell's share of its dataset's `G`
//!   (`evaluation::score::Aggregate::cell_shares`); only cells where both sides finished enter the interval (a cell at
//!   the call limit on both sides has no spread, and its constant share would narrow the interval toward 1); a dataset
//!   where the head finished no cell on both sides is `unmeasured` there, with the reason. A dataset that left the
//!   score (a retired case) is dropped. The record names the head (`version`) and each dataset's cells. Two intervals
//!   (`evaluation::noise::noise_of_datasets`): of `G` over every measured dataset (`interval`: the order of a
//!   submission against the head, `score::compare`, which reads it only when it is that head's) and of `G_given` over
//!   the given datasets (`given.interval`: shown with the information against E0 when it is the selected version's; it
//!   decides nothing). Each A/A race is its own window: the interval is of the ratios within each race's pairs, and the
//!   comparison it judges is the ratio of two versions in one window; no time of one window is compared with another's.
//!   Reusing the interval for a later comparison with the same head on the same datasets compares no times either: the
//!   interval is a dimensionless spread of identical code, a property of the head on those datasets on its host,
//!   measured once; each comparison it judges is still the ratio of its own window. Records `noise.json` and its races
//!   `noise-timing[-<version>]/race.json` (`-<name>` for another given dataset, `-case-<name>` for a held case).
//! - **E0 on the given data** ([`record_incumbent_given`], when E0 is evaluated): E0's cells on each given dataset, which
//!   success's given condition judges E0 by, are its own evaluation's (`Subject::evaluated_given_cells`; the template
//!   kind's query evaluation timed each cell alone, 1 warm + 3 hot calls): not timed again. A kind whose evaluation times
//!   no given cell (the engine kind's E0) takes them from side A of E0's first A/A race on that dataset, when a comparison
//!   first needs E0's noise ([`write_given_measurement`]).
//! - **A submission** ([`on_submission`], the step only): the head (`score::head_chain` over the recorded versions)
//!   raced against the submission on every given dataset and on every held case. The record is the evaluation's field
//!   [`STEP_FIELD`]; each race's record and evidence are under the submission's records (`records::StepFiles`), and the
//!   submission's cells on each case its measurement there (its cells on the given data are in the record).
//! - **The information against the incumbent** ([`information_at_close`]): at the
//!   session's close, the selected version raced against E0 on every given dataset, once, when it is neither E0 nor a
//!   version that replaced E0 (whose own race was against E0); published, it decides nothing; the window rule needs both
//!   versions in one window. Before that, only a selected version that replaced E0 has it (its own race). Records
//!   `records::StepFiles::information` and the races `given-e0[-<name>]/race.json` under the selected version's records.
//! - **A new case** ([`on_new_case`]): the head alone there (its measurement, which the decisions read: `score::success`
//!   on the cases; [`HEAD_CALLS`]); when E0 is no longer the head, E0 alone there for information ([`INFORMATION_CALLS`];
//!   it decides nothing: the decisions read the head's cells on a case and a submission's race against the head). Other
//!   earlier versions are not timed again. No noise is measured.
//!
//! A subject without a timed score (`SubjectFacts::scored` false: the template kind's storage session) is never timed.
//!
//! A measurement of a version on a held case (`records::StepFiles::measurement`, format 2): `timed` with its cells and
//! the other side of its race (`against`), or `failed` with the failure, which counts as unfinished cells at the call
//! limit; a version timed alone records each unfinished cell as such; `calls` states its calls per cell. The races of
//! the step carry no parent record: a template's cells span its benchmark bindings, and a parent record names cells by
//! template and worker count (`evaluation::race`), so no pair is skipped or re-timed.
//!
//! Trust: host code; the timings and answer checks are the shared evaluation's and the kind's runner's.

use super::case_set::CaseSet;
use super::records::StepFiles;
use super::score::{self, GIVEN};
use super::subject::{DatasetCells, E0, StepTiming, Subject, Version};
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::evaluation::cell::{CellStatus, TargetedCell};
use crate::evaluation::noise::{DEFAULT_SEED, Noise, NoiseDataset, NoiseInterval, noise_of_datasets};
use crate::evaluation::protocol::{DEFAULT_TIMED_CALLS, development};
use crate::evaluation::race::{Contender, KnownUnfinished, RaceError, RaceSetup, RaceTiming, Side, SideSource, race, race_one_version, this_host};
use crate::evaluation::runner::{CellPlan, CliffLimits, ColdRetry, LeasedRunner, time_cells};
use gendb_runtime::worker::LeaseFrom;
use crate::evaluation::score::Aggregate;
use crate::tools::bench::Workbench;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The evaluation's field of the step's record of a submission (module documentation).
pub const STEP_FIELD: &str = "step";

/// Calls per cell of a version timed for information (module documentation): 1 warm + 1 hot.
pub const INFORMATION_CALLS: u32 = 2;

/// The calls per cell of each timing, as its records state them (module documentation).
pub const RACE_CALLS: &str = "raced in one window: per side 1 warm + 3 hot calls in two children, the median hot call; 1 warm + 1 hot call where the side's first hot call was above the cliff limit; each hot call stopped at the larger of 10 s and the cliff limit (above the cliff limit), the warm call at the call limit";
pub const HEAD_CALLS: &str = "the selected version alone, each cell as one side of a race times it: 1 warm + 3 hot calls in two children, the median hot call; 1 warm + 1 hot call where the first hot call was above the cliff limit; each hot call stopped at the larger of 10 s and the cliff limit (above the cliff limit), the warm call at the call limit";
pub const INFORMATION_CALLS_TEXT: &str = "information (not the selected version): one pass, 1 warm + 1 hot call per cell in one child, the hot call stopped at the larger of 10 s and the cliff limit (above the cliff limit) when that is below the call limit, the warm call at the call limit";

/// Calls per cell of every timing of the step that a decision reads (1 warm + 3 hot, the development plan's).
fn cell_calls() -> u32 {
    development(DEFAULT_TIMED_CALLS).cell_calls
}

/// How the step times a version alone on a held case (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Alone {
    /// The head: its measurement there, which the decisions read; each cell as one side of a race times it.
    Head,
    /// A version that is not the head: one pass for information, [`INFORMATION_CALLS`] per cell.
    Information,
}

impl Alone {
    /// Its calls per cell as the records state them.
    fn calls(self) -> &'static str {
        match self {
            Alone::Head => HEAD_CALLS,
            Alone::Information => INFORMATION_CALLS_TEXT,
        }
    }
}

/// The cliff limits of every cell of `cells` (module documentation; `evaluation::runner::CliffLimits`).
fn cliff_limits(cells: &DatasetCells) -> CliffLimits {
    CliffLimits::of_targets(cells.targets.iter().map(|(cell, target)| (cell, target.target_ns)))
}

/// One cell with its baselines from `cells` (none known: target 0, which no score accepts), and the hot calls its
/// time was taken from (`None` for a cell that did not finish or was not run).
fn with_target(template: &str, binding: &str, workers: usize, cell: CellStatus, hot_calls: Option<u32>, cells: &DatasetCells) -> TargetedCell {
    let target = cells.targets.get(&(template.to_string(), binding.to_string(), workers));
    let hot_calls = hot_calls.filter(|_| !matches!(cell, CellStatus::Unfinished { .. }));
    TargetedCell { template: template.to_string(), binding: binding.to_string(), workers, cell, target_ns: target.map_or(0, |t| t.target_ns),
        duckdb_ns: target.and_then(|t| t.duckdb_ns), umbra_ns: target.and_then(|t| t.umbra_ns), hot_calls }
}

/// The cells of one side of `timing` with their baselines from `cells`, each with its hot calls where that side ran it.
fn targeted(timing: &RaceTiming, side: Side, cells: &DatasetCells) -> Vec<TargetedCell> {
    timing
        .pairs
        .iter()
        .map(|pair| {
            let own = pair.timing.side(side);
            let hot_calls = own.timed.as_ref().filter(|_| own.source == SideSource::Measured).and_then(|t| u32::try_from(t.hot_ns.len()).ok());
            with_target(&pair.template, &pair.binding, pair.workers, own.status, hot_calls, cells)
        })
        .collect()
}

/// A failure of a timing as the step records it: the side that failed (when a cell of one side failed), its class and
/// its message.
fn failure(side: Option<&str>, class: &str, error: String) -> Value {
    json!({"side":side,"class":class,"error":error})
}

/// What a race's error was, as a failure.
fn race_failure(error: RaceError) -> Value {
    match error {
        RaceError::Cell { side, version, template, workers, error } => {
            let side = if side == Side::Parent { "head" } else { "candidate" };
            failure(Some(side), error.class.name(), format!("{version}: {template} at {workers} workers: {}", error.message))
        }
        other => failure(None, "tool_failure", other.to_string()),
    }
}

/// The step's machine for one subject: the subject, its bench and cases.
struct Timer<'a, S: Subject> {
    subject: &'a S,
    bench: &'a mut Workbench,
    cases: &'a mut CaseSet<S::Dataset>,
}

impl<S: Subject> Timer<'_, S> {
    fn limit_seconds(&self) -> u64 {
        self.cases.settings.call_limit_seconds
    }

    /// The held case `name`, prepared for the subject.
    fn held(&mut self, name: &str) -> Result<S::Dataset, AdmissionError> {
        self.cases.dataset(self.subject, self.bench, name)
    }

    /// `version`'s runner on `dataset`, its storages built under `out`.
    fn runner(&mut self, version: &Version, dataset: Option<&S::Dataset>, out: &Path) -> Result<S::Runner, AdmissionError> {
        let storages = self.subject.build_storages(self.bench, version, dataset, out)?;
        self.subject.runner(self.bench, version, dataset, storages, self.limit_seconds())
    }

    /// Race `parent` (side `head`) against `candidate` on the dataset `name` (`given`: a given dataset, `dataset` its
    /// data; a held case otherwise) with evidence under `dir`: the dataset's entry of a step record (`dataset`, `given`,
    /// `status` `raced` with both sides' cells, or `failed` with the failure; the race's record `dir/race.json`; the
    /// window) and, when raced, the timing and the dataset's cells. The cliff limits apply to every cell.
    fn race(&mut self, name: &str, given: Option<Option<&S::Dataset>>, parent: &Version, candidate: &Version, dir: &Path) -> (Value, Option<(RaceTiming, DatasetCells)>) {
        let started = now_unix_ms();
        let outcome = (|| -> Result<(RaceTiming, DatasetCells), Value> {
            let setup_failure = |e: AdmissionError| failure(None, e.class.name(), e.message);
            let held = match given {
                Some(dataset) => dataset.cloned(),
                None => Some(self.held(name).map_err(setup_failure)?),
            };
            let dataset = held.as_ref();
            let cells = self.subject.cells(self.bench, dataset).map_err(setup_failure)?;
            let parent_runner = self.runner(parent, dataset, &dir.join("storages-head")).map_err(setup_failure)?;
            let candidate_runner = self.runner(candidate, dataset, &dir.join("storages-candidate")).map_err(setup_failure)?;
            // The unfinished-cell rule (module documentation).
            let given_dataset = given.is_some();
            let known = KnownUnfinished { parent: recorded_unfinished(self.subject, &self.cases.files, parent, name, given_dataset),
                candidate: recorded_unfinished(self.subject, &self.cases.files, candidate, name, given_dataset) };
            let limits = cliff_limits(&cells);
            let setup = RaceSetup { statements: &cells.statements, workers: &cells.workers, call_limit_ns: self.limit_seconds() * 1_000_000_000, calls: cell_calls(), parent_record: None,
                work: &dir.join("race"), known_unfinished: Some(&known), cliff_limits: Some(&limits) };
            // One timing window for the whole race; each child's calls in a cell of it, so no lease per pair (`query::host_locks`).
            let window = self.bench.config.locks.timing_window().map_err(|e| failure(None, "tool_failure", format!("timing lease: {e}")))?;
            let take_cell = || window.cell();
            let cell = LeaseFrom::new(&take_cell);
            // The cold-call rule on both sides (module documentation).
            let limit_ns = self.limit_seconds() * 1_000_000_000;
            let (parent_cold, candidate_cold) = (ColdRetry { runner: &parent_runner, call_limit_ns: limit_ns }, ColdRetry { runner: &candidate_runner, call_limit_ns: limit_ns });
            let (parent_runner, candidate_runner) = (LeasedRunner { runner: &parent_cold, lease: &cell }, LeasedRunner { runner: &candidate_cold, lease: &cell });
            let (parent_side, candidate_side) = (Contender { version: &parent.label, runner: &parent_runner }, Contender { version: &candidate.label, runner: &candidate_runner });
            let host = this_host(|| Ok::<(), String>(()));
            // One version on both sides (the noise) is an A/A race.
            let timing = if parent.number == candidate.number { race_one_version(&setup, parent_side, candidate_side, &host) } else { race(&setup, parent_side, candidate_side, &host) }
                .map_err(race_failure)?;
            Ok((timing, cells))
        })();
        let record = dir.join("race.json");
        let head = |entry: Value| {
            let mut entry = entry;
            entry["dataset"] = json!(name);
            entry["given"] = json!(given.is_some());
            entry["head"] = json!(parent.number);
            entry["candidate"] = json!(candidate.number);
            entry
        };
        match outcome {
            Ok((timing, cells)) => {
                let written = std::fs::create_dir_all(dir).map_err(|e| e.to_string()).and_then(|()| write_json_atomic(&record, &json!(timing)).map_err(|e| e.to_string()));
                let entry = head(json!({"status":"raced","cells":{"head":targeted(&timing, Side::Parent, &cells),"candidate":targeted(&timing, Side::Candidate, &cells)},
                    "race":record,"record_error":written.err(),"window":{"start_unix_ms":timing.window_start_unix_ms,"end_unix_ms":timing.window_end_unix_ms},"calls":RACE_CALLS}));
                (entry, Some((timing, cells)))
            }
            Err(failure) => (head(json!({"status":"failed","failure":failure,"window":{"start_unix_ms":started,"end_unix_ms":now_unix_ms()}})), None),
        }
    }

    /// `version` alone on the held case `name` as `how` times it (module documentation) with evidence under `dir`, set up
    /// on the session's bench (the case's dataset and cells, the recorded unfinished cells, the version's runner over the
    /// case): [`AloneTiming::time`] then times it, possibly on another thread (`case_add`: its timing runs beside the
    /// session's other jobs), and gives its cells (an unfinished cell recorded as such; a cell it is known not to finish
    /// keeps that state untimed, the unfinished-cell rule), or the failure (a cell whose answer was refused, or a failed
    /// setup).
    fn alone_setup(&mut self, name: &str, version: &Version, dir: &Path, how: Alone) -> Result<AloneTiming<S::Runner>, Value> {
        let setup_failure = |e: AdmissionError| failure(None, e.class.name(), e.message);
        let dataset = self.held(name).map_err(setup_failure)?;
        let cells = self.subject.cells(self.bench, Some(&dataset)).map_err(setup_failure)?;
        let known = recorded_unfinished(self.subject, &self.cases.files, version, name, false);
        let runner = self.runner(version, Some(&dataset), &dir.join("storages")).map_err(setup_failure)?;
        Ok(AloneTiming { locks: self.bench.config.locks.clone(), label: version.label.clone(), dir: dir.to_path_buf(), how, cells, known, runner, limit_ns: self.limit_seconds() * 1_000_000_000 })
    }
}

/// A version timed alone on a held case, set up ([`Timer::alone_setup`]) and not yet timed.
struct AloneTiming<R> {
    locks: crate::query::host_locks::HostLocks,
    label: String,
    dir: PathBuf,
    how: Alone,
    cells: DatasetCells,
    known: BTreeMap<(String, String, usize), CellStatus>,
    runner: R,
    limit_ns: u64,
}

impl<R: crate::evaluation::runner::CellRunner> AloneTiming<R> {
    /// Time every cell not known unfinished in one timing window, each child's calls in a cell of it
    /// (`query::host_locks`): the cells, or the failure ([`Timer::alone_setup`]).
    fn time(self) -> Result<Vec<TargetedCell>, Value> {
        let AloneTiming { locks, label, dir, how, cells, known, runner, limit_ns: limit } = self;
        let limits = cliff_limits(&cells);
        let plan = match how {
            Alone::Head => CellPlan::AsRaceSide { calls: cell_calls(), call_limit_ns: limit, limits: &limits },
            Alone::Information => CellPlan::OneChild { calls: INFORMATION_CALLS, bounds: Some(&limits) },
        };
        let mut out: Vec<TargetedCell> = vec![];
        let window = locks.timing_window().map_err(|e| failure(None, "tool_failure", format!("timing lease: {e}")))?;
        let take_cell = || window.cell();
        let cell = LeaseFrom::new(&take_cell);
        let cold = ColdRetry { runner: &runner, call_limit_ns: limit };
        let leased = LeasedRunner { runner: &cold, lease: &cell };
        for statement in &cells.statements {
            let mut workers = vec![];
            for &w in &cells.workers {
                match known.get(&(statement.template.clone(), statement.binding.clone(), w)) {
                    Some(state) => out.push(with_target(&statement.template, &statement.binding, w, *state, None, &cells)),
                    None => workers.push(w),
                }
            }
            if workers.is_empty() {
                continue;
            }
            let timed = time_cells(&leased, std::slice::from_ref(statement), &workers, plan, &dir.join("cells").join(&statement.binding), || Ok::<(), String>(()), true)
                .map_err(|e| failure(None, e.class.name(), e.message))?;
            if let Some(failed) = timed.failed.first() {
                return Err(failure(None, &failed.class, format!("{label}: {} at {} workers: {}", failed.template, failed.workers, failed.error)));
            }
            out.extend(timed.cells.iter().map(|c| with_target(&c.template, &c.binding, c.workers, c.status(Some(limit)), u32::try_from(c.hot_ns.len()).ok(), &cells)));
            out.extend(timed.unfinished.iter().map(|c| with_target(&c.template, &c.binding, c.workers, c.status(limit), None, &cells)));
        }
        drop(leased);
        drop(cold);
        drop(cell);
        drop(window);
        Ok(out)
    }
}

/// The cells `version` did not finish on the dataset `name` (`given`: a given dataset, else a held case) in the step's
/// recorded timings, with their recorded states: the unfinished-cell rule's facts (module documentation). Read from the
/// races recorded in every version's evaluation (`STEP_FIELD`: on the given data and the held cases, against E0 too), the
/// measurements on the held case (each version's own cells and the other side of its race), and the A/A races of the
/// noise. A failed timing records no cell.
pub fn recorded_unfinished<S: Subject>(subject: &S, files: &StepFiles, version: &Version, name: &str, given: bool) -> BTreeMap<(String, String, usize), CellStatus> {
    unfinished_in(&subject.versions(), files, version, name, given)
}

/// [`recorded_unfinished`] over the recorded `versions`.
fn unfinished_in(versions: &[Version], files: &StepFiles, version: &Version, name: &str, given: bool) -> BTreeMap<(String, String, usize), CellStatus> {
    let mut known = BTreeMap::new();
    let mut add = |cells: &Value| {
        for cell in cells.as_array().into_iter().flatten() {
            let (Some(template), Some(binding), Some(workers)) = (cell["template"].as_str(), cell["binding"].as_str(), cell["workers"].as_u64()) else { continue };
            if let Ok(state @ (CellStatus::Unfinished { .. } | CellStatus::AboveBound { .. })) = serde_json::from_value::<CellStatus>(cell["cell"].clone()) {
                known.insert((template.to_string(), binding.to_string(), workers as usize), state);
            }
        }
    };
    // A race on a held case before its present build was counted timed a replaced build (a rebuild under the same
    // name; `case_set::counted_since`).
    let since = if given { 0 } else { super::case_set::counted_since(files, name) };
    for other in versions {
        let step = &other.evaluation[STEP_FIELD];
        for entry in step["datasets"].as_array().into_iter().flatten().chain(step["against_e0"].as_array().into_iter().flatten()) {
            if entry["dataset"] != json!(name) || entry["given"] != json!(given) || entry["status"] != "raced" || entry["window"]["start_unix_ms"].as_u64().is_some_and(|start| start < since) {
                continue;
            }
            for (side, number) in [("head", &entry["head"]), ("candidate", &entry["candidate"])] {
                if number.as_u64() == Some(u64::from(version.number)) {
                    add(&entry["cells"][side]);
                }
            }
        }
        if !given && let Some(record) = StepFiles::measurement_record(&other.records, name).filter(|r| r["status"] == "timed") {
            if record["iteration"].as_u64() == Some(u64::from(version.number)) {
                add(&record["cells"]);
            }
            if record["against"]["iteration"].as_u64() == Some(u64::from(version.number)) {
                add(&record["against"]["cells"]);
            }
        }
    }
    let noise: Value = read_json(&files.noise()).unwrap_or(Value::Null);
    for dataset in noise["datasets"].as_array().into_iter().flatten().chain(noise["unmeasured"].as_array().into_iter().flatten()) {
        if dataset["name"] != json!(name) || dataset["given"] != json!(given) || dataset["version"] != json!(version.label) {
            continue;
        }
        let race: Value = dataset["race"].as_str().and_then(|race| read_json(Path::new(race)).ok()).unwrap_or(Value::Null);
        for pair in race["pairs"].as_array().into_iter().flatten() {
            for side in ["parent", "candidate"] {
                add(&json!([{"template":pair["template"],"binding":pair["binding"],"workers":pair["workers"],"cell":pair[side]["status"]}]));
            }
        }
    }
    known
}

/// The signals that end a child from outside its job (an operator, the user's or a run's stop, the host's memory
/// killer) as a child failure's record names them, with their names: SIGHUP, SIGINT, SIGKILL, SIGTERM. A child ended by
/// one of them says nothing about its code.
const OUTSIDE_SIGNALS: [(&str, &str); 4] = [("signal Some(1)", "SIGHUP"), ("signal Some(2)", "SIGINT"), ("signal Some(9)", "SIGKILL"), ("signal Some(15)", "SIGTERM")];

/// The outside signal ([`OUTSIDE_SIGNALS`]) that ended a child, by name, from a failure's text; `None` otherwise.
pub fn outside_stop(error: &str) -> Option<&'static str> {
    OUTSIDE_SIGNALS.iter().find(|(text, _)| error.contains(text)).map(|(_, name)| *name)
}

/// Whether the failure `failure` of a timing (`{side, class, error}`) is a failed setup, not the version's: a
/// missing input (a storage asset that could not be built, a source without its
/// asset), a refusal (the cases' disk limit), a tool failure, an unsupported capability, a write stopped at the host's
/// free-space reserve, or a child ended by a signal from outside its job ([`OUTSIDE_SIGNALS`]). Only the version's
/// own failure (an execution failure of its code, an answer that is not the saved answers') and a call stopped at its
/// limit (a timed cell, never a failure) count against it.
pub fn is_setup_failure(failure: &Value) -> bool {
    let error = failure["error"].as_str().unwrap_or_default();
    match failure["class"].as_str() {
        Some("missing_input" | "refusal" | "tool_failure" | "unsupported_capability") => true,
        Some("execution_failure") => error.contains("insufficient_storage") || outside_stop(error).is_some(),
        _ => false,
    }
}

/// The measurement record of `version` on the held case `case` (module documentation): its `cells`, the other side of
/// its race (`against`, the other version's number and cells), or the `failure`; its calls per cell (`calls`); written
/// to its place. A failed setup ([`is_setup_failure`]) writes no measurement: the version stays not timed on the case
/// (`case_timing` reads `None`, never unfinished), so a later race or the session's next preparation times it
/// ([`unmeasured_held_cases`]); its record is kept beside the place (`<case>.setup-failed.json`) and returned with
/// status `not_measured`.
fn write_measurement(case: &str, version: &Version, cells: Option<&Value>, against: Option<(u32, &Value)>, failure: Option<&Value>, race: Option<&Path>, calls: &str) -> Value {
    let out = StepFiles::measurement(&version.records, case);
    if cells.is_none()
        && let Some(failure) = failure.filter(|f| is_setup_failure(f))
    {
        let record = json!({"format_version":2,"case":case,"iteration":version.number,"version":version.label,"status":"not_measured","failure":failure,
            "failure_class":failure["class"],"error":failure["error"],"race":race,"calls":calls,"evidence":out,"at_unix_ms":now_unix_ms(),
            "meaning":"the timing's setup failed (a storage asset not built, the cases' disk limit, a tool failure or a stop from outside): nothing about the version; it is not timed on this case yet, and a later race or the session's next preparation times it"});
        let file = out.with_extension("setup-failed.json");
        let _ = file.parent().map(std::fs::create_dir_all).transpose().map_err(drop).and_then(|_| write_json_atomic(&file, &record).map_err(drop));
        return record;
    }
    let record = match (cells, failure) {
        (Some(cells), _) => json!({"format_version":2,"case":case,"iteration":version.number,"version":version.label,"status":"timed","cells":cells,
            "against":against.map(|(v, c)| json!({"iteration":v,"cells":c})),"race":race,"calls":calls,"evidence":out,"at_unix_ms":now_unix_ms()}),
        (None, failure) => json!({"format_version":2,"case":case,"iteration":version.number,"version":version.label,"status":"failed","failure":failure,"failure_class":failure.map(|f| f["class"].clone()),
            "error":failure.map(|f| f["error"].clone()),"race":race,"calls":calls,"evidence":out,"at_unix_ms":now_unix_ms(),
            "meaning":"the version did not finish this case's cells (a failed child, an answer that is not the saved answers', or a failed setup): they count as unfinished, at the call limit"}),
    };
    let _ = std::fs::create_dir_all(&out).map_err(drop).and_then(|()| write_json_atomic(&out.with_extension("json"), &record).map_err(drop));
    record
}

/// E0's measurement on the given dataset `name` from its first A/A race there (module documentation; a kind whose
/// evaluation times no given cell): side A of that race (its cells with their baselines, the race and its window), or
/// the race's failure; written to its place (`records::StepFiles::given_measurement`).
fn write_given_measurement(name: &str, e0: &Version, entry: &Value) -> Value {
    let record = match entry["status"].as_str() {
        Some("raced") => json!({"format_version":1,"dataset":name,"iteration":e0.number,"version":e0.label,"status":"timed","cells":entry["cells"]["head"],"race":entry["race"],
            "source":"race_against_itself","window":entry["window"],"at_unix_ms":now_unix_ms(),
            "meaning":"the incumbent's cells on a given dataset: side A of its first race against itself there (success's given condition judges the incumbent by them)"}),
        _ => json!({"format_version":1,"dataset":name,"iteration":e0.number,"version":e0.label,"status":"failed","failure":entry["failure"],"window":entry["window"],"at_unix_ms":now_unix_ms()}),
    };
    let file = StepFiles::given_measurement(&e0.records, name);
    let _ = file.parent().map(std::fs::create_dir_all).transpose().map_err(drop).and_then(|_| write_json_atomic(&file, &record).map_err(drop));
    record
}

/// E0's measurement on each given dataset from its own evaluation `evaluation` (module documentation): the kind's
/// evaluated cells (`Subject::evaluated_given_cells`) with the dataset's baselines, written to their places
/// (`records::StepFiles::given_measurement`) unless one is recorded already; nothing outside the step, without an
/// eligible E0, or for a kind whose evaluation times no given cell. A dataset whose evaluated cells do not cover its
/// cells gets no record (its first A/A race records it then). No timing.
pub fn record_incumbent_given<S: Subject>(subject: &S, bench: &Workbench, cases: &CaseSet<S::Dataset>, evaluation: &Value) -> Result<(), AdmissionError> {
    if !cases.is_step() || !subject.facts().scored {
        return Ok(());
    }
    let Some(e0) = subject.versions().into_iter().find(|v| v.number == E0) else { return Ok(()) };
    let limit_ns = cases.settings.call_limit_seconds * 1_000_000_000;
    let Some(evaluated) = subject.evaluated_given_cells(evaluation, limit_ns) else { return Ok(()) };
    let given = subject.given_datasets();
    for (name, measured) in evaluated {
        let file = StepFiles::given_measurement(&e0.records, &name);
        if file.is_file() {
            continue;
        }
        let dataset = given.iter().find(|(n, _)| *n == name).ok_or_else(|| AdmissionError::tool(format!("the evaluation names {name}, which is no given dataset")))?.1.as_ref();
        let cells = subject.cells(bench, dataset)?;
        let (mut targeted, mut cold_calls) = (vec![], vec![]);
        for (template, binding, workers) in cells.targets.keys() {
            let Some(found) = measured.iter().find(|m| m.template == *template && m.binding == *binding && m.workers == *workers) else { return Ok(()) };
            targeted.push(with_target(template, binding, *workers, found.cell, Some(found.hot_calls), &cells));
            cold_calls.extend(found.cold_calls.iter().map(|c| json!({"template":template,"binding":binding,"workers":workers,"call":c["call"],"wall_ns":c["wall_ns"],"read_bytes":c["read_bytes"]})));
        }
        // The calls the cold-call rule left out (`evaluation::runner::cold_call`), with the rule.
        let cold = (!cold_calls.is_empty()).then(|| json!({"rule":crate::evaluation::runner::COLD_CALL_RULE,"calls":cold_calls}));
        let record = json!({"format_version":1,"dataset":name,"iteration":e0.number,"version":e0.label,"status":"timed","cells":targeted,"source":"evaluation","cold_calls":cold,
            "evaluation":evaluation["evaluation_record"],"calls":"the incumbent's own evaluation: each cell alone in one child, 1 warm + 3 hot calls, the median hot call","window":null,
            "at_unix_ms":now_unix_ms(),"meaning":"the incumbent's cells on a given dataset: its own evaluation timed each cell alone (success's given condition judges the incumbent by them; not timed again)"});
        std::fs::create_dir_all(file.parent().unwrap_or(&file)).map_err(AdmissionError::tool)?;
        write_json_atomic(&file, &record).map_err(AdmissionError::tool)?;
    }
    Ok(())
}

/// The noise interval of `G` recorded in `files`, when measured (whichever version it is of).
fn recorded_interval(files: &StepFiles) -> Option<NoiseInterval> {
    read_json::<Value>(&files.noise()).ok().and_then(|n| serde_json::from_value(n["interval"].clone()).ok())
}

/// The noise interval of `G` recorded in `files` when it is the version `label`'s own (module documentation: a head is
/// judged by its own noise).
fn interval_of(files: &StepFiles, label: &str) -> Option<NoiseInterval> {
    read_json::<Value>(&files.noise()).ok().filter(|n| n["version"] == json!(label)).and_then(|n| serde_json::from_value(n["interval"].clone()).ok())
}

/// The interval of `G` of the head `label`'s own noise when its record covers exactly the datasets `wanted` (`(name,
/// given)`: a comparison's), each measured there, unmeasured or failed (module documentation: reused while the head
/// and its datasets are unchanged).
fn own_interval_on(files: &StepFiles, label: &str, wanted: &[(String, bool)]) -> Option<NoiseInterval> {
    let noise: Value = read_json(&files.noise()).ok().filter(|n: &Value| n["version"] == json!(label))?;
    let mut covered: Vec<(String, bool)> = ["datasets", "unmeasured", "failed"].iter().flat_map(|list| noise[*list].as_array().into_iter().flatten())
        .filter_map(|d| Some((d["name"].as_str()?.to_string(), d["given"].as_bool()?))).collect();
    let mut wanted = wanted.to_vec();
    for list in [&mut covered, &mut wanted] {
        list.sort();
        list.dedup();
    }
    (covered == wanted).then(|| serde_json::from_value(noise["interval"].clone()).ok()).flatten()
}

/// How a comparison used the head's noise (module documentation), as its record keeps it (`noise`): `source` measured
/// in this evaluation, reused (measured for an earlier comparison with the same head on the same datasets), not needed
/// (decided by a count, by a ratio at or above 1, or by a ratio beyond the band `score::noise_band`), or failed; the
/// band of a comparison with `held_cases` held cases; and when the interval it was judged by was measured.
fn noise_use(source: &str, files: &StepFiles, held_cases: usize) -> Value {
    let measured = (source == "measured" || source == "reused").then(|| read_json::<Value>(&files.noise()).ok().map(|n| n["measured_unix_ms"].clone())).flatten();
    let band = score::noise_band(held_cases);
    json!({"source":source,"band":{"low":band.low,"high":band.high},"measured_unix_ms":measured,"band_rule":score::NOISE_BAND_RULE})
}

/// The current head of `subject` (module documentation; `None` without E0), with the noise interval of `files`.
fn current_head<S: Subject>(subject: &S, files: &StepFiles) -> Option<Version> {
    let versions = subject.versions();
    let chain = score::head_chain(versions.iter().map(|v| (v.number, &v.evaluation[STEP_FIELD])), recorded_interval(files).as_ref());
    chain.last().and_then(|h| versions.into_iter().find(|v| v.number == *h))
}

/// The evidence directory of `version`'s A/A race on the dataset `name` (`given`: a given dataset, else a held case);
/// a later selected version's races beside E0's, named by its label.
fn noise_timing(files: &StepFiles, name: &str, given: bool, version: &Version) -> PathBuf {
    let dir = files.noise_timing();
    let base = dir.file_name().unwrap_or_default().to_string_lossy().to_string();
    let base = if version.number == E0 { base } else { format!("{base}-{}", version.label) };
    match (given, name == GIVEN) {
        (true, true) => dir.with_file_name(base),
        (true, false) => dir.with_file_name(format!("{base}-{name}")),
        (false, _) => dir.with_file_name(format!("{base}-case-{name}")),
    }
}

/// The head alone (and E0 for information when it is no longer the head) on the newly held case `name` (module
/// documentation): per version its number, its role, its calls per cell and its measurement. No noise is measured.
pub fn on_new_case<S: Subject>(subject: &S, bench: &mut Workbench, cases: &mut CaseSet<S::Dataset>, name: &str) -> Vec<Value> {
    new_case_timing(subject, bench, cases, name).run()
}

/// [`on_new_case`] set up on the session's bench (each version's runner over the case, [`Timer::alone_setup`]), to be
/// timed by [`NewCaseTiming::run`], possibly on another thread: `case_add`'s timing runs beside the session's other
/// jobs (`case_tools::add_part`).
pub fn new_case_timing<S: Subject>(subject: &S, bench: &mut Workbench, cases: &mut CaseSet<S::Dataset>, name: &str) -> NewCaseTiming<S::Runner> {
    let untimed = |reason: &str| NewCaseTiming { name: name.to_string(), versions: vec![], untimed: Some(json!({"status":"not_timed","reason":reason})) };
    if !subject.facts().scored {
        return untimed("this session has no timed versions; the sessions that hold the case time their code on it");
    }
    let files = cases.files.clone();
    let Some(head) = current_head(subject, &files) else {
        return untimed("the incumbent (E0) has no exact verified evaluation: nothing to time");
    };
    let mut setup = |version: Version, how: Alone| {
        let timing = (Timer { subject, bench: &mut *bench, cases: &mut *cases }).alone_setup(name, &version, &StepFiles::measurement(&version.records, name), how);
        (version, how, timing)
    };
    // The head first, then E0 for information when it is no longer the head (module documentation).
    let e0 = subject.versions().into_iter().find(|v| v.number == E0 && head.number != E0);
    let mut versions = vec![setup(head, Alone::Head)];
    versions.extend(e0.map(|e0| setup(e0, Alone::Information)));
    NewCaseTiming { name: name.to_string(), versions, untimed: None }
}

/// The timing of a newly held case, set up ([`new_case_timing`]): the head and, for information, E0.
pub struct NewCaseTiming<R> {
    name: String,
    /// Each version with how it is timed and its setup (or the setup's failure), the head first.
    versions: Vec<(Version, Alone, Result<AloneTiming<R>, Value>)>,
    /// Why nothing is timed (`on_new_case`'s single entry).
    untimed: Option<Value>,
}

impl<R: crate::evaluation::runner::CellRunner> NewCaseTiming<R> {
    /// Time each version in a window of its own and write its measurement on the case: per version its number, its
    /// role, its calls per cell and its measurement, E0's entry first ([`on_new_case`]).
    pub fn run(self) -> Vec<Value> {
        let NewCaseTiming { name, versions, untimed } = self;
        if let Some(untimed) = untimed {
            return vec![untimed];
        }
        let mut entries: Vec<Value> = versions
            .into_iter()
            .map(|(version, how, setup)| {
                let record = match setup.and_then(AloneTiming::time) {
                    Ok(cells) => write_measurement(&name, &version, Some(&json!(cells)), None, None, None, how.calls()),
                    Err(failure) => write_measurement(&name, &version, None, None, Some(&failure), None, how.calls()),
                };
                match how {
                    Alone::Head => json!({"iteration":version.number,"version":if version.number == E0 { "incumbent" } else { "head" },"label":version.label,"calls":HEAD_CALLS,"timing":record}),
                    Alone::Information => json!({"iteration":E0,"version":"incumbent","label":version.label,"calls":INFORMATION_CALLS_TEXT,"timing":record}),
                }
            })
            .collect();
        entries.reverse();
        entries
    }
}

/// The held cases on which the selected version has no measurement: a `case_add` whose timing an interrupted run lost
/// (the case was held, then the run stopped before its timing). [`on_new_case`] times them again (`step_role`, at the
/// session's preparation).
pub fn unmeasured_held_cases<S: Subject>(subject: &S, cases: &CaseSet<S::Dataset>) -> Vec<String> {
    let Some(head) = current_head(subject, &cases.files).filter(|_| cases.is_step() && subject.facts().scored) else { return vec![] };
    cases.held().unwrap_or_default().into_iter().map(|c| c.name).filter(|name| StepFiles::measurement_record(&head.records, name).is_none()).collect()
}

/// A recorded version as [`case_timing`] reads it: its number, its label and where its records are.
pub type RecordedAt<'a> = (u32, &'a str, &'a Path);

/// A version's timing on the held case `case` as the facts, the step's success and the pages read it: its
/// own measurement record there (timed or failed); else, when it was the head of a later version's
/// race on the case, that side of the earliest such race, marked `source` `race`. Both are the version's own median per
/// cell in one window by the same calls per cell (`HEAD_CALLS`: each cell as one side of a race times it; `RACE_CALLS`),
/// each cell's ratio is over a target from other runs in any case; so a race side stands in where the head's timing at
/// `case_add` was lost (a run stopped during `case_add`, and a later submission's race timed E0 there). `None`:
/// the version was not timed there (a timing still running, or interrupted): not timed yet, never unfinished.
pub fn case_timing(versions: &[RecordedAt<'_>], case: &str, number: u32) -> Option<Value> {
    let (_, label, records) = versions.iter().find(|(n, _, _)| *n == number)?;
    if let Some(own) = StepFiles::measurement_record(records, case) {
        return Some(own);
    }
    let mut others: Vec<&RecordedAt<'_>> = versions.iter().filter(|(n, _, _)| *n != number).collect();
    others.sort_by_key(|(n, _, _)| *n);
    others.into_iter().find_map(|(other, _, records)| {
        let raced = StepFiles::measurement_record(records, case).filter(|r| r["status"] == "timed" && r["against"]["iteration"].as_u64() == Some(u64::from(number)))?;
        Some(json!({"format_version":2,"case":case,"iteration":number,"version":label,"status":"timed","cells":raced["against"]["cells"],"against":{"iteration":other,"cells":raced["cells"]},
            "race":raced["race"],"calls":RACE_CALLS,"source":"race","at_unix_ms":raced["at_unix_ms"],
            "meaning":"no measurement of its own on this case: its side of the earliest race in which it was the head here (its own median per cell in that window)"}))
    })
}

/// [`case_timing`] over the subject's recorded versions.
pub fn version_case_timing(versions: &[Version], case: &str, number: u32) -> Option<Value> {
    let recorded: Vec<RecordedAt<'_>> = versions.iter().map(|v| (v.number, v.label.as_str(), v.records.as_path())).collect();
    case_timing(&recorded, case, number)
}

/// How the facts and the answers name a version: the incumbent, a submission of this session, or its label.
pub fn version_name<S: Subject>(subject: &S, label: &str) -> String {
    match subject.versions().into_iter().find(|v| v.label == label) {
        Some(v) if v.number == E0 => "the incumbent".into(),
        Some(Version { iteration: Some(i), .. }) => format!("submission {i}"),
        _ => format!("version {label}"),
    }
}

/// The noise on the held case `name` as `case_add` says it (module documentation): the selected version's noise there
/// when an earlier comparison measured it, else when GenDB measures it (`case_add` measures none).
pub fn noise_on<S: Subject>(subject: &S, files: &StepFiles, name: &str) -> String {
    let noise: Value = read_json(&files.noise()).unwrap_or(Value::Null);
    let head = current_head(subject, files).map(|h| h.label);
    let measured = noise["datasets"].as_array().into_iter().flatten().find(|d| d["name"] == json!(name) && d["given"] == false && d["version"].as_str() == head.as_deref());
    match measured {
        Some(d) => format!("{} against itself in one window, {} cells where both sides finished (measured for an earlier comparison).", version_name(subject, d["version"].as_str().unwrap_or_default()),
            d["pairs"].as_array().map_or(0, Vec::len)),
        None => "not measured now. GenDB times the selected version against itself on a dataset only when a comparison needs its noise: a submission with as many cliff cells and passed success tests as the selected version, with a ratio of G from 1 to the band's edge that CURRENT FACTS, Step score names. It does so in that submission's evaluation.".into(),
    }
}

/// The step's timing of the new verified submission `candidate` (module documentation); the record `Null` outside the
/// step.
pub fn on_submission<S: Subject>(subject: &S, bench: &mut Workbench, cases: &mut CaseSet<S::Dataset>, candidate: &Version) -> StepTiming {
    if !cases.is_step() || !subject.facts().scored {
        return StepTiming::default();
    }
    let not_timed = |record: Value, reason: String| StepTiming { record, replaces_head: false, reason, given: vec![] };
    let files = cases.files.clone();
    let aggregate: Aggregate = subject.facts().aggregate;
    let limit_ns = cases.settings.call_limit_seconds * 1_000_000_000;
    let Some(head) = current_head(subject, &files) else {
        let reason = "the incumbent (E0) has no exact verified evaluation: nothing to compare with".to_string();
        return not_timed(json!({"head":null,"status":"no_head","reason":reason}), reason);
    };
    let held: Vec<String> = cases.held().unwrap_or_default().into_iter().map(|c| c.name).collect();
    let given_datasets = subject.given_datasets();
    let mut timer = Timer { subject, bench, cases };
    let (mut datasets, mut given) = (vec![], vec![]);
    for (name, dataset) in &given_datasets {
        let dir = StepFiles::given_race(&candidate.records, name, false);
        let (entry, raced) = timer.race(name, Some(dataset.as_ref()), &head, candidate, &dir);
        if let Some((timing, _)) = raced {
            given.push((name.clone(), timing, dir.join("race.json")));
        }
        datasets.push(entry);
    }
    for name in &held {
        let (entry, _) = timer.race(name, None, &head, candidate, &StepFiles::measurement(&candidate.records, name));
        let race = entry["race"].as_str().map(PathBuf::from);
        match entry["status"].as_str() {
            Some("raced") => write_measurement(name, candidate, Some(&entry["cells"]["candidate"]), Some((head.number, &entry["cells"]["head"])), None, race.as_deref(), RACE_CALLS),
            _ => write_measurement(name, candidate, None, None, Some(&entry["failure"]), None, RACE_CALLS),
        };
        datasets.push(entry);
    }
    let mut record = json!({"format_version":2,"head":head.number,"head_label":head.label,"candidate":candidate.number,"candidate_label":candidate.label,
        "aggregate":aggregate,"call_limit_ns":limit_ns,"datasets":datasets,"against_e0":null});
    // The head's noise (module documentation), judged by its own only: reused when measured on exactly these datasets;
    // else measured now on the datasets it lacks, only when the ratio lies inside the band where an interval could
    // change the decision (`score::noise_band`); else not needed.
    let wanted: Vec<(String, bool)> = record["datasets"].as_array().into_iter().flatten().filter_map(|d| Some((d["dataset"].as_str()?.to_string(), score::is_given(d)))).collect();
    let (interval, source) = match own_interval_on(&files, &head.label, &wanted) {
        Some(interval) => (Some(interval), "reused"),
        None if score::decided_without_noise(&record).unwrap_or(true) => (None, "not_needed"),
        None => match measure_noise(subject, &mut *timer.bench, &mut *timer.cases) {
            Ok(()) => (interval_of(&files, &head.label), "measured"),
            Err(error) => {
                record["noise_error"] = json!(format!("the noise of identical code could not be measured: {error}"));
                (interval_of(&files, &head.label), "failed")
            }
        },
    };
    record["noise_interval"] = json!(interval);
    let decision = score::compare(&record, interval.as_ref());
    // A reused interval that judged nothing (a count decided) was not needed.
    let source = if source == "reused" && !decision.as_ref().is_ok_and(|d| matches!(d.rule, score::RULE_SCORE | score::RULE_NOISE)) { "not_needed" } else { source };
    record["noise"] = noise_use(source, &files, wanted.iter().filter(|(_, given)| !given).count());
    let (replaces_head, reason) = decision.as_ref().map_or_else(|error| (false, format!("the step's comparison failed: {error}")), |d| (d.replaces_head, d.reason.clone()));
    record["decision"] = decision.map_or_else(|error| json!({"error":error}), |d| d.view());
    StepTiming { record, replaces_head, reason, given }
}

/// The information against the incumbent at the session's close (module documentation): the selected version (the
/// head) raced against E0 on every given dataset, once, its record written (`records::StepFiles::information`) and
/// returned. Nothing is timed (and the recorded information, if any, returned) when the head is E0, when it replaced E0
/// (its own race was against E0), when its record holds races against E0 already (records of an older format), when the
/// record exists, or outside a step with a timed score.
pub fn information_at_close<S: Subject>(subject: &S, bench: &mut Workbench, cases: &mut CaseSet<S::Dataset>) -> Value {
    if !cases.is_step() || !subject.facts().scored {
        return Value::Null;
    }
    let Some(head) = current_head(subject, &cases.files) else { return Value::Null };
    let step = &head.evaluation[STEP_FIELD];
    if head.number == E0 || step["head"].as_u64() == Some(u64::from(E0)) || step["against_e0"].is_array() {
        return Value::Null;
    }
    let file = StepFiles::information(&head.records);
    if let Ok(recorded) = read_json::<Value>(&file) {
        return recorded;
    }
    let Some(e0) = subject.versions().into_iter().find(|v| v.number == E0) else { return Value::Null };
    let mut timer = Timer { subject, bench, cases };
    let races: Vec<Value> = subject.given_datasets().iter().map(|(name, dataset)| timer.race(name, Some(dataset.as_ref()), &e0, &head, &StepFiles::given_race(&head.records, name, true)).0).collect();
    let record = json!({"format_version":1,"version":head.label,"iteration":head.number,"races":races,"calls":RACE_CALLS,"at_unix_ms":now_unix_ms(),
        "meaning":"information: the selected version at the session's close against the incumbent on each given dataset in one window; it decides nothing"});
    let written = file.parent().map(std::fs::create_dir_all).transpose().map_err(|e| e.to_string()).and_then(|_| write_json_atomic(&file, &record).map_err(|e| e.to_string()));
    if let Err(error) = written {
        let mut record = record;
        record["record_error"] = json!(error);
        return record;
    }
    record
}

/// A held case whose A/A race failed, as `noise.json` lists it (`failed`): it is not raced again and its cells are
/// not in the interval.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
struct FailedNoise {
    name: String,
    given: bool,
    failure: Value,
    /// The version raced there (absent in older records).
    #[serde(default)]
    version: String,
}

/// A held case where the version timed against itself finished no cell on both sides, as `noise.json` lists it
/// (`unmeasured`): no cell there enters the interval; the next head raced there may finish cells, so a later head races
/// it again.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
struct UnmeasuredNoise {
    name: String,
    given: bool,
    version: String,
    race: PathBuf,
    reason: String,
}

/// The noise of the current head (module documentation): every dataset of the score the head has no A/A race on raced
/// now, the intervals of `G` and `G_given` recorded. A failed race on a given dataset fails it (no interval); on a held
/// case the failure is recorded (`failed`) and the case's cells stay out of the interval. Nothing outside the step,
/// without E0, or when every dataset is covered.
pub fn measure_noise<S: Subject>(subject: &S, bench: &mut Workbench, cases: &mut CaseSet<S::Dataset>) -> Result<(), AdmissionError> {
    let Some(head) = current_head(subject, &cases.files) else { return Ok(()) };
    let files = cases.files.clone();
    if !cases.is_step() || !subject.facts().scored {
        return Ok(());
    }
    // The datasets of the score now: every given dataset, then every held case.
    let given_datasets = subject.given_datasets();
    let held: Vec<String> = cases.held().map_err(AdmissionError::tool)?.into_iter().map(|c| c.name).collect();
    let wanted: Vec<(String, bool)> = given_datasets.iter().map(|(name, _)| (name.clone(), true)).chain(held.into_iter().map(|name| (name, false))).collect();
    let in_score = |name: &str, given: bool| wanted.iter().any(|(n, g)| n == name && *g == given);
    // A record without its datasets (made before the noise covered the cases) is measured again.
    let recorded: Value = read_json(&files.noise()).unwrap_or(Value::Null);
    let recorded_datasets: Vec<NoiseDataset> = serde_json::from_value::<Noise>(recorded.clone()).map(|n| n.datasets).unwrap_or_default();
    let recorded_failed: Vec<FailedNoise> = serde_json::from_value(recorded["failed"].clone()).unwrap_or_default();
    let recorded_unmeasured: Vec<UnmeasuredNoise> = serde_json::from_value(recorded["unmeasured"].clone()).unwrap_or_default();
    // The noise is the head's own (module documentation): a dataset measured by another version is raced again by it.
    let mut datasets: Vec<NoiseDataset> = recorded_datasets.iter().filter(|d| in_score(&d.name, d.given) && d.version == head.label).cloned().collect();
    let mut failed: Vec<FailedNoise> = recorded_failed.iter().filter(|f| in_score(&f.name, f.given) && f.version == head.label).cloned().collect();
    let mut unmeasured: Vec<UnmeasuredNoise> = recorded_unmeasured.iter().filter(|u| in_score(&u.name, u.given) && u.version == head.label).cloned().collect();
    let covered = |name: &str, given: bool, datasets: &[NoiseDataset], failed: &[FailedNoise], unmeasured: &[UnmeasuredNoise]| {
        datasets.iter().any(|d| d.name == name && d.given == given) || failed.iter().any(|f| f.name == name && f.given == given) || unmeasured.iter().any(|u| u.name == name && u.given == given)
    };
    let missing: Vec<(String, bool)> = wanted.iter().filter(|(name, given)| !covered(name, *given, &datasets, &failed, &unmeasured)).cloned().collect();
    if missing.is_empty() && datasets.len() == recorded_datasets.len() && failed.len() == recorded_failed.len() && unmeasured.len() == recorded_unmeasured.len() {
        return Ok(());
    }
    let aggregate = subject.facts().aggregate;
    let limit_ns = cases.settings.call_limit_seconds * 1_000_000_000;
    let mut timer = Timer { subject, bench, cases };
    for (name, given) in missing {
        let dir = noise_timing(&files, &name, given, &head);
        let data = given_datasets.iter().find(|(n, _)| given && *n == name).and_then(|(_, d)| d.as_ref());
        let (entry, raced) = timer.race(&name, given.then_some(data), &head, &head, &dir);
        let race = dir.join("race.json");
        // E0's cells on a given dataset when its kind's evaluation recorded none (module documentation).
        if given && head.number == E0 && !StepFiles::given_measurement(&head.records, &name).is_file() {
            write_given_measurement(&name, &head, &entry);
        }
        let Some((timing, cells)) = raced else {
            if given {
                return Err(AdmissionError::execution(format!("the A/A race of {} on {name} failed: {}", head.label, entry["failure"])));
            }
            failed.push(FailedNoise { name: name.clone(), given, failure: entry["failure"].clone(), version: head.label.clone() });
            continue;
        };
        let shares = |side: Side| aggregate.cell_shares(&targeted(&timing, side, &cells), limit_ns).map_err(|e| AdmissionError::tool(format!("the A/A race on {name}: {e}")));
        // Only cells where both sides finished enter the interval (module documentation).
        let both_finished: Vec<bool> = timing.pairs.iter().map(|p| p.timing.parent.status.is_finished() && p.timing.candidate.status.is_finished()).collect();
        let pairs: Vec<(f64, f64)> = shares(Side::Parent)?.into_iter().zip(shares(Side::Candidate)?).zip(&both_finished).filter(|(_, both)| **both).map(|(pair, _)| pair).collect();
        let one_side_unfinished = timing.pairs.iter().filter(|p| p.timing.parent.status.is_finished() != p.timing.candidate.status.is_finished()).count();
        let left_out = both_finished.iter().filter(|both| !**both).count();
        if pairs.is_empty() {
            let reason = format!("{} finished no cell of {name} on both sides of its race against itself ({left_out} cells left out)", head.label);
            if given {
                return Err(AdmissionError::execution(format!("the noise on {name}: {reason}")));
            }
            unmeasured.retain(|u| !(u.name == name && u.given == given));
            unmeasured.push(UnmeasuredNoise { name: name.clone(), given, version: head.label.clone(), race: race.clone(), reason });
        } else {
            datasets.push(NoiseDataset { name: name.clone(), given, version: head.label.clone(), race: race.clone(), pairs, one_side_unfinished, left_out });
        }
    }
    // The order of the score: the given datasets, then the cases.
    datasets.sort_by_key(|d| wanted.iter().position(|w| w.0 == d.name && w.1 == d.given));
    // Every dataset is the head's own (`version`): a new head measures every dataset again.
    let sides = ["side A".to_string(), "side B".to_string()];
    let noise = noise_of_datasets(aggregate, datasets.clone(), sides.clone(), DEFAULT_SEED).map_err(|e| AdmissionError::tool(format!("the noise of the A/A races: {e}")))?;
    let given_only: Vec<NoiseDataset> = datasets.into_iter().filter(|d| d.given).collect();
    let given = noise_of_datasets(aggregate, given_only, sides, DEFAULT_SEED).map_err(|e| AdmissionError::tool(format!("the noise of the A/A races on the given data: {e}")))?;
    let mut record = json!(noise);
    record["given"] = json!({"interval":given.interval,"observed_ratio":given.observed_ratio,"cells":given.cells,"resampled_central":given.resampled_central,
        "meaning":"the noise of G_given alone (the given datasets): shown with the information against the incumbent when it is the selected version's; it decides nothing"});
    record["failed"] = json!(failed);
    record["unmeasured"] = json!(unmeasured);
    record["version"] = json!(head.label);
    record["measured_unix_ms"] = json!(now_unix_ms());
    record["meaning"] = json!("the noise of identical code of the head (`version`): the interval of G over every measured dataset of the score (the given data and every held case, each that version raced against itself in one window), over the cells where both sides finished; measured in the evaluation of a submission whose comparison with that head needed it (as many cliff cells and passed success tests, and a ratio of G from 1 to the band's upper edge), on every dataset it lacked then; a held case whose A/A race failed is listed under failed, one where the version finished no cell on both sides under unmeasured (raced again by a later head), and both are left out");
    std::fs::create_dir_all(files.dir()).map_err(AdmissionError::tool)?;
    write_json_atomic(&files.noise(), &record).map_err(AdmissionError::tool)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The unfinished-cell rule's facts: a version's unfinished cells and its cells above the cliff limit on a dataset come
    /// from its measurement on a held case (its own cells, or the other side of its race), from every recorded race of the
    /// step (as head or candidate, on the given data or a case), and from the noise's A/A race of that version; finished
    /// cells, other datasets and other versions' cells are not facts of it.
    #[test]
    fn a_version_keeps_the_cells_it_did_not_finish_on_a_dataset() {
        let session = crate::controller::test_support::scratch_root("unfinished-cells");
        let files = StepFiles::of(&session);
        let unfinished = json!({"status":"unfinished","reason":"over_time_limit"});
        let finished = json!({"status":"finished","median_ns":5});
        let cell = |binding: &str, workers: u64, state: &Value| json!({"template":"Q1","binding":binding,"workers":workers,"cell":state,"target_ns":10});
        let version = |number: u32, evaluation: Value| Version { number, label: format!("{number:04}"), records: files.iteration(number), iteration: Some(number),
            frozen_dir: files.iteration(number).join("frozen"), candidate: Value::Null, library: PathBuf::new(), evaluation };
        // E0 measured on the case at case_add: b1 at 1 worker unfinished, at 32 finished.
        let measurement = StepFiles::measurement(&files.iteration(0), "skew");
        std::fs::create_dir_all(measurement.parent().unwrap()).unwrap();
        write_json_atomic(&measurement.with_extension("json"), &json!({"format_version":2,"case":"skew","iteration":0,"status":"timed",
            "cells":[cell("b1", 1, &unfinished), cell("b1", 32, &finished), cell("b3", 64, &json!({"status":"above_bound","bound_ns":10_000_000_000u64}))],"against":null})).unwrap();
        // Submission 1 raced against E0 on the given data and on the case.
        let race = |dataset: &str, given: bool, head: Value| json!({"dataset":dataset,"given":given,"status":"raced","head":0,"candidate":1,
            "cells":{"head":head,"candidate":[cell("b1", 64, &finished)]}});
        let one = version(1, json!({"step":{"datasets":[race("given", true, json!([cell("v0", 64, &unfinished)])), race("skew", false, json!([cell("b1", 64, &unfinished)]))],"against_e0":null}}));
        // E0's A/A race on the case: b2 at 1 worker unfinished on its first side.
        let aa = session.join("generalization/noise-timing-case-skew/race.json");
        std::fs::create_dir_all(aa.parent().unwrap()).unwrap();
        write_json_atomic(&aa, &json!({"pairs":[{"template":"Q1","binding":"b2","workers":1,"parent":{"status":unfinished,"source":"measured"},
            "candidate":{"status":unfinished,"source":"same_version"}},{"template":"Q1","binding":"b2","workers":32,"parent":{"status":finished},"candidate":{"status":finished}}]})).unwrap();
        write_json_atomic(&files.noise(), &json!({"datasets":[{"name":"skew","given":false,"version":"0000","race":aa,"pairs":[[1.0, 1.0]],"one_side_unfinished":0}]})).unwrap();
        let e0 = version(0, Value::Null);
        let versions = [e0.clone(), one.clone()];
        let keys = |known: BTreeMap<(String, String, usize), CellStatus>| known.into_keys().map(|(_, b, w)| format!("{b}/{w}")).collect::<Vec<_>>();
        assert_eq!(keys(unfinished_in(&versions, &files, &e0, "skew", false)), ["b1/1", "b1/64", "b2/1", "b3/64"], "a cell above the cliff limit is a fact too");
        assert_eq!(keys(unfinished_in(&versions, &files, &e0, "given", true)), ["v0/64"]);
        assert!(unfinished_in(&versions, &files, &one, "skew", false).is_empty(), "the submission finished its cells");
        assert!(unfinished_in(&versions, &files, &e0, "other", false).is_empty());
        // A head is judged by its own noise only: the recorded interval is E0's here, not submission 1's.
        write_json_atomic(&files.noise(), &json!({"version":"0000","interval":{"low":0.97,"high":1.03}})).unwrap();
        assert_eq!((interval_of(&files, "0000").map(|i| i.high), interval_of(&files, "0001")), (Some(1.03), None));
        std::fs::remove_dir_all(&session).unwrap();
    }

    /// A race side's cells carry the hot calls their times were taken from (the slow-cell rule's 1, else 3), none for a
    /// side not run or not finished; a cell's baselines come from the dataset's cells.
    #[test]
    fn a_race_records_each_cells_hot_calls() {
        use crate::evaluation::race::{PairTiming, RacePair, SideCell};
        use crate::evaluation::runner::CellTiming;
        use crate::generalization::subject::CellTarget;
        let timed = |hot: Vec<u64>| CellTiming { template: "Q21".into(), variant: None, binding: "n1".into(), workers: 1, status: "saved_answers_agree".into(), checked: true,
            warm_ns: hot[0], median_ns: hot[0], hot_ns: hot, record: Value::Null, load_average: None };
        let side = |status: CellStatus, source: SideSource, timing: Option<CellTiming>| SideCell { status, source, timed: timing, unfinished: None };
        let pair = |binding: &str, parent: SideCell, candidate: SideCell| RacePair { template: "Q21".into(), binding: binding.into(), workers: 1,
            timing: PairTiming { run_order: vec![], load_average: None, quiet_wait: None, parent, candidate, candidate_over_parent: None }, retimed: None };
        let finished = |ns: u64| CellStatus::Finished { median_ns: ns };
        let unfinished = CellStatus::Unfinished { reason: gendb_runtime::worker::UnfinishedReason::OverTimeLimit };
        let timing = RaceTiming { parent: "0001".into(), candidate: "0002".into(), window_start_unix_ms: 0, window_end_unix_ms: 0, calls_per_cell: 4, call_limit_ns: 60_000_000_000,
            children_run: 0, parent_children_skipped: 0, same_version_skipped: 0, known_unfinished_skipped: 0, cliff_children_skipped: 1, cliff_limits_rule: None, retimed_pairs: 0, reused: None,
            rule: "", pairs: vec![
                pair("n1", side(finished(42_182_543_813), SideSource::Measured, Some(timed(vec![42_182_543_813]))), side(finished(9), SideSource::Measured, Some(timed(vec![9, 8, 10])))),
                pair("n3", side(unfinished, SideSource::KnownUnfinished, None), side(unfinished, SideSource::Measured, None)),
            ] };
        let cells = DatasetCells { statements: vec![], workers: vec![1],
            targets: BTreeMap::from([(("Q21".to_string(), "n1".to_string(), 1), CellTarget { target_ns: 151_975_000, duckdb_ns: Some(364_140_000), umbra_ns: Some(151_975_000) })]) };
        let hot = |side: Side| targeted(&timing, side, &cells).iter().map(|c| c.hot_calls).collect::<Vec<_>>();
        assert_eq!((hot(Side::Parent), hot(Side::Candidate)), (vec![Some(1), None], vec![Some(3), None]));
        let parent = targeted(&timing, Side::Parent, &cells);
        assert_eq!((parent[0].target_ns, parent[1].target_ns), (151_975_000, 0), "n3 has no target in these cells");
        assert_eq!(serde_json::to_value(&parent[0]).unwrap()["hot_calls"], 1, "the record states the hot calls");
        assert!(serde_json::to_value(&parent[1]).unwrap().get("hot_calls").is_none());
    }

    /// The head's interval is reused while the head and its datasets are unchanged: its own record
    /// covering exactly the comparison's datasets (measured, unmeasured or failed there); not another head's, not with a
    /// case held since, nor with a case that left the score.
    #[test]
    fn the_heads_noise_is_reused_on_the_same_datasets_only() {
        let session = crate::controller::test_support::scratch_root("noise-reuse");
        let files = StepFiles::of(&session);
        std::fs::create_dir_all(files.dir()).unwrap();
        write_json_atomic(&files.noise(), &json!({"version":"0003","interval":{"low":0.9884,"high":1.0117},"measured_unix_ms":5,
            "datasets":[{"name":"given","given":true},{"name":"timeorder","given":false}],"unmeasured":[{"name":"small","given":false}],"failed":[]})).unwrap();
        let wanted = |names: &[(&str, bool)]| names.iter().map(|(n, g)| (n.to_string(), *g)).collect::<Vec<_>>();
        let same = wanted(&[("small", false), ("given", true), ("timeorder", false)]);
        assert_eq!(own_interval_on(&files, "0003", &same).map(|i| i.low), Some(0.9884), "same head, same datasets (any order)");
        assert!(own_interval_on(&files, "0004", &same).is_none(), "another head");
        assert!(own_interval_on(&files, "0003", &wanted(&[("given", true), ("timeorder", false), ("small", false), ("batches", false)])).is_none(), "a case held since");
        assert!(own_interval_on(&files, "0003", &wanted(&[("given", true), ("timeorder", false)])).is_none(), "a case that left the score");
        let used = noise_use("reused", &files, 2);
        assert_eq!((used["source"].as_str(), used["measured_unix_ms"].as_u64(), used["band"]["low"].as_f64()), (Some("reused"), Some(5), Some(0.86)), "{used}");
        assert!(noise_use("not_needed", &files, 2)["measured_unix_ms"].is_null());
        std::fs::remove_dir_all(&session).unwrap();
    }

    /// A version's timing on a case (where a run was stopped during `case_add` and submission 1's race then timed E0
    /// there, E0 counts as timed on the case): its own measurement first;
    /// else its side of the earliest race in which it was the head there, marked `source` race; else none (not timed
    /// yet). A failed own timing stands.
    #[test]
    fn a_version_without_its_own_measurement_on_a_case_has_its_side_of_a_race() {
        let session = crate::controller::test_support::scratch_root("case-timing");
        let files = StepFiles::of(&session);
        let unfinished = json!({"status":"unfinished","reason":"over_time_limit"});
        let cell = |workers: u64, state: &Value| json!({"template":"Q10","binding":"a0","workers":workers,"cell":state,"target_ns":242_000_000u64});
        let write = |version: u32, record: Value| {
            let file = StepFiles::measurement(&files.iteration(version), "shuffled").with_extension("json");
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            write_json_atomic(&file, &record).unwrap();
        };
        // Submission 1 raced E0 (the head then) on the case; submission 2 raced submission 1 there.
        write(1, json!({"format_version":2,"case":"shuffled","iteration":1,"status":"timed","cells":[cell(1, &json!({"status":"finished","median_ns":363_000_000u64}))],
            "against":{"iteration":0,"cells":[cell(1, &unfinished)]},"race":"/r1/race.json","at_unix_ms":7}));
        write(2, json!({"format_version":2,"case":"shuffled","iteration":2,"status":"timed","cells":[cell(1, &json!({"status":"finished","median_ns":300_000_000u64}))],
            "against":{"iteration":1,"cells":[cell(1, &json!({"status":"finished","median_ns":360_000_000u64}))]},"race":"/r2/race.json"}));
        let (r0, r1, r2, r3) = (files.iteration(0), files.iteration(1), files.iteration(2), files.iteration(3));
        let versions: Vec<RecordedAt<'_>> = vec![(0, "0000", &r0), (1, "0001", &r1), (2, "0002", &r2), (3, "0003", &r3)];
        let e0 = case_timing(&versions, "shuffled", 0).unwrap();
        assert_eq!((e0["source"].as_str(), e0["status"].as_str(), e0["against"]["iteration"].as_u64(), e0["cells"][0]["cell"]["status"].as_str(), e0["calls"].as_str()),
            (Some("race"), Some("timed"), Some(1), Some("unfinished"), Some(RACE_CALLS)), "E0's side of submission 1's race: {e0}");
        assert_eq!(case_timing(&versions, "shuffled", 1).unwrap()["cells"][0]["cell"]["median_ns"], 363_000_000u64, "its own measurement first");
        assert!(case_timing(&versions, "shuffled", 3).is_none(), "not timed there: not timed yet");
        assert!(case_timing(&versions, "other", 0).is_none());
        write(0, json!({"format_version":2,"case":"shuffled","iteration":0,"status":"failed","error":"execution_failure"}));
        assert_eq!(case_timing(&versions, "shuffled", 0).unwrap()["status"], "failed", "a failed own timing stands");
        std::fs::remove_dir_all(&session).unwrap();
    }

    /// A failed setup is not the version's: a storage asset that could not be built, a
    /// source without its asset, the cases' disk limit, a tool failure or a child ended from outside writes no
    /// measurement, so the version stays not timed on the case (`case_timing` `None`: a later race or the session's next
    /// preparation times it, never unfinished) and the failure is kept beside it; the code's own failure (another signal,
    /// an answer that is not the saved answers') is recorded as before and counts as unfinished.
    #[test]
    fn a_failed_setup_leaves_the_case_unmeasured() {
        let failure = |class: &str, error: &str| json!({"side":null,"class":class,"error":error});
        for setup in [failure("missing_input", "source storage facts of li_ordruns has no asset for the current data; build it first"),
            failure("refusal", "case_disk_limit: this needs 3.29 GB and 0 B of 40.00 GB are free for your session's cases."), failure("tool_failure", "the race's setup failed"),
            failure("execution_failure", "child worker ended without a status (exit None, signal Some(15); the calling thread unwound or aborted, outside the calling_thread_progress assumption)"),
            failure("execution_failure", "insufficient_storage: the child stopped writing at the free-space reserve (no candidate is implicated)")] {
            assert!(is_setup_failure(&setup), "{setup}");
        }
        for own in [failure("execution_failure", "child worker ended without a status (exit None, signal Some(11); the calling thread unwound or aborted)"),
            failure("execution_failure", "saved_answer_disagreement: v0 at 32 workers: rows disagree")] {
            assert!(!is_setup_failure(&own), "{own}");
        }
        assert_eq!((outside_stop("exit None, signal Some(9);"), outside_stop("signal Some(6)")), (Some("SIGKILL"), None));
        let session = crate::controller::test_support::scratch_root("case-timing-setup-failure");
        let files = StepFiles::of(&session);
        let version = |number: u32| Version { number, label: format!("{number:04}"), records: files.iteration(number), iteration: None, frozen_dir: session.clone(),
            candidate: Value::Null, library: session.clone(), evaluation: Value::Null };
        let record = write_measurement("priocard", &version(0), None, None, Some(&failure("missing_input", "source storage facts of li_ordruns has no asset")), None, HEAD_CALLS);
        assert_eq!(record["status"], "not_measured");
        let measured = StepFiles::measurement(&files.iteration(0), "priocard");
        assert!(!measured.with_extension("json").exists() && measured.with_extension("setup-failed.json").is_file());
        let own = write_measurement("wide", &version(0), None, None, Some(&failure("execution_failure", "saved_answer_disagreement: rows disagree")), None, HEAD_CALLS);
        assert_eq!(own["status"], "failed");
        let r0 = files.iteration(0);
        let versions: Vec<RecordedAt<'_>> = vec![(0, "0000", &r0)];
        assert!(case_timing(&versions, "priocard", 0).is_none(), "a failed setup: not timed yet");
        assert_eq!(case_timing(&versions, "wide", 0).unwrap()["status"], "failed", "the code's own failure stands");
        std::fs::remove_dir_all(&session).unwrap();
    }

    /// A cell that its runner stopped at the cell's own stop limit (below the step's call limit) is above the cliff
    /// limit, not unfinished; a stop
    /// at the call limit, or for memory, is unfinished.
    #[test]
    fn a_cell_stopped_at_its_stop_limit_is_above_the_cliff_limit() {
        use crate::evaluation::runner::UnfinishedCell;
        use gendb_runtime::worker::{StoppedCall, Unfinished, UnfinishedReason};
        let stopped = |reason: fn(StoppedCall) -> Unfinished, limit: u64| {
            let unfinished = reason(StoppedCall { statement: 0, workers: 1, repetition: 0, elapsed_ns: limit, limit, anon_bytes: None, peak_anon_bytes: None, read_bytes: Some(0), samples: None });
            UnfinishedCell { template: "Q10".into(), variant: None, binding: "a0".into(), workers: 1, reason: unfinished.reason(), unfinished, warm_ns: None, hot_ns: vec![], record: Value::Null, load_average: None }
        };
        let limit = 60_000_000_000;
        assert_eq!(stopped(Unfinished::OverTimeLimit, 10_000_000_000).status(limit), CellStatus::AboveBound { bound_ns: 10_000_000_000 });
        assert_eq!(stopped(Unfinished::OverTimeLimit, limit).status(limit), CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit });
        assert_eq!(stopped(Unfinished::OverMemoryLimit, 1 << 30).status(limit), CellStatus::Unfinished { reason: UnfinishedReason::OverMemoryLimit });
        let above = with_target("Q10", "a0", 1, CellStatus::AboveBound { bound_ns: 10_000_000_000 }, None, &DatasetCells { statements: vec![], workers: vec![1], targets: BTreeMap::new() });
        assert_eq!(serde_json::to_value(&above).unwrap()["cell"], json!({"status":"above_bound","bound_ns":10_000_000_000u64}));
        assert!(!above.cell.is_finished() && above.is_cliff(limit), "a cliff cell");
    }
}
