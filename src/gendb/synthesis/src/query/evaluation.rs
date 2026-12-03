//! Tests of a compiled query library over its storage assets: the evaluation of a submission after its whole-crate
//! verification, the author's diagnostic trial/profile jobs, and one cell of a recorded build (the step of robust code
//! synthesis times its races cell by cell). All run the framework checks of `admission::stored_execution`; none is a
//! proof, and none builds data: the storage assets are the admitted (or session-checked) assets of the storage uses for
//! the current capture.

use super::host_locks::{HostLease, HostLocks, TimingWindow};
use super::session::QuerySession;
use crate::evaluation::race::{Contender, RaceError, RaceHost, RaceSetup, Side, race};
use crate::evaluation::runner::{CellRequest, CellRunner, LeasedRunner, TimedStatement, read_load_average};
use gendb_runtime::worker::{CallsLease, ChildFailure, LeaseFrom, Unfinished};
use gendb_verification::admission::execution::{CHILD_TIMEOUT_SECONDS, is_censored};
use std::sync::Arc;
use std::time::{Duration, Instant};
use crate::prompts::{EarlyStop, RuntimeTarget};
use gendb_verification::admission::bindings::CONCRETE_BINDING;
use gendb_artifacts::ContentId;
use gendb_frontend::params::parse_arguments;
use gendb_storage::io::PartAccess;
use gendb_verification::admission::AdmissionError;
use gendb_verification::admission::validation::checked_cell_status;
use gendb_verification::admission::execution::{PROFILE_REPETITIONS, TIMED_REPETITIONS};
use gendb_verification::admission::stored_execution::{
    StorageUseRun, TinyBuilder, TinyCaseSelection, check_stored_cell, check_stored_parameter_refusals, check_stored_prepared_data_measured,
    check_stored_tiny_cases, stored_cells_record,
};
use gendb_verification::obligations::{DeclaredSource, StorageName};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// Kind of a diagnostic local job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrialKind {
    /// 1 warm + [`DEFAULT_TRIAL_HOT_CALLS`] hot calls per cell, or the author's `hot_calls`.
    Trial,
    /// 1 warm + 1 measured call, with per-call dispatch and CPU usage.
    Profile,
}

/// One storage use of a candidate with its asset for the current capture.
#[derive(Clone, Debug)]
pub struct ResolvedStorage {
    pub name: StorageName,
    pub declaration: DeclaredSource,
    pub package: ContentId,
    /// Whether the package is admitted (a workspace storage is admitted at qualification).
    pub admitted: bool,
    /// The storage's checked library.
    pub library: PathBuf,
    /// How its tiny-case assets are built (its library, from columns or from its sources' tiny assets).
    pub tiny: TinyBuilder,
    pub asset: ContentId,
    /// The asset's parts directory in the library.
    pub parts: PathBuf,
    pub storage_bytes: u64,
    pub build_wall_ns: u64,
    /// Whether resolving it built the asset now (its first use for this capture).
    pub asset_built_now: bool,
    /// Whether its builder assumes the run's declared integrity constraints (storage entry v2).
    pub assumes_declared_constraints: bool,
}

impl ResolvedStorage {
    fn run(&self) -> StorageUseRun<'_> {
        StorageUseRun {
            name: &self.name,
            declaration: &self.declaration,
            builder: &self.tiny,
            prepared_parts: &self.parts,
            stored_bytes: self.storage_bytes,
            assumes_declared_constraints: self.assumes_declared_constraints,
        }
    }
}

/// Kernel advice of every evaluation, trial and profile: the default (normal OS readahead, as when serving) and no
/// page drop. Requested bytes and the child's device reads are different quantities, both descriptive; no run is a
/// cold-cache measurement.
fn part_access() -> PartAccess {
    PartAccess::default()
}

/// Hot calls per cell of a local trial (after 1 warm call) unless the author asks for more (`hot_calls`): fast
/// feedback; one sample gives no spread estimate. Official evaluations and final measurements keep 1 warm + 3 hot.
pub const DEFAULT_TRIAL_HOT_CALLS: u32 = 1;

/// Beyond its calls' limits, the time a limited trial child may take to start, map its storages and write its result
/// (seconds; [`QuerySession::trial`] with a call limit).
pub const TRIAL_CHILD_MARGIN_SECONDS: u64 = 120;

/// Annotate each trial cell (`binding`, `workers`, `median_hot_wall_ns`, `hot_wall_ns`) with the user's target at
/// that cell, the spread of its hot calls and its ratio (the median over the target, 3 decimals as text); and, where the
/// objective has an early stop (initial synthesis), its bar (target / factor) and whether the cell meets it.
fn annotate_cells(cells: &mut [Value], targets: &[RuntimeTarget], early_stop: Option<EarlyStop>) {
    for cell in cells {
        let binding = cell["binding"].as_str().unwrap_or(CONCRETE_BINDING).to_string();
        let target = targets.iter().find(|t| t.binding_name() == binding && Some(t.workers as u64) == cell["workers"].as_u64()).map(|t| t.median_ns);
        let samples: Vec<u64> = cell["hot_wall_ns"].as_array().into_iter().flatten().filter_map(Value::as_u64).collect();
        let median = cell["median_hot_wall_ns"].as_u64();
        cell["target_ns"] = json!(target);
        cell["min_hot_ns"] = json!(samples.iter().min());
        cell["max_hot_ns"] = json!(samples.iter().max());
        cell["ratio"] = json!(median.zip(target.filter(|t| *t > 0)).map(|(m, t)| format!("{:.3}", m as f64 / t as f64)));
        if let Some(stop) = early_stop {
            let factor = u64::from(stop.min_speedup.max(1));
            cell["bar_ns"] = json!(target.map(|t| t / factor));
            cell["met_bar"] = json!(median.zip(target).map(|(m, t)| checked_cell_status(&cell["status"]) && u128::from(m) * u128::from(factor) <= u128::from(t)));
        }
    }
}

/// How `score_ns` is computed (recorded with every evaluation).
pub const SCORE_RULE: &str = "geometric mean of the hot medians over every benchmark binding x configured worker count (each cell weighs equally), rounded to whole ns; absent unless every cell was measured";

/// The score of the measurement cells of one evaluation: the geometric mean of their hot medians (`median_ns`, at
/// least 1 ns), every cell weighing equally, rounded to whole nanoseconds (evaluations are qualification evidence, whose
/// records hold no floats). `None` unless exactly `cells` cells have a median: a matrix with a missing cell is not
/// ranked.
pub fn matrix_score(measurements: &[Value], cells: usize) -> Option<u64> {
    let medians: Vec<f64> = measurements.iter().filter_map(|m| m["median_ns"].as_u64()).map(|n| n.max(1) as f64).collect();
    (cells > 0 && medians.len() == cells && measurements.len() == cells).then(|| (medians.iter().map(|m| m.ln()).sum::<f64>() / cells as f64).exp().round() as u64)
}

/// The per-use facts of an evaluation record.
fn storage_record(storages: &[ResolvedStorage]) -> Value {
    json!(storages.iter().map(|s| json!({"name":s.name.as_str(),"package":s.package,"admitted":s.admitted,"asset":s.asset,
        "storage_bytes":s.storage_bytes,"build_wall_ns":s.build_wall_ns,"asset_built_now":s.asset_built_now})).collect::<Vec<_>>())
}

impl QuerySession {
    /// Evaluate a submission's compiled `library` over `storages` in `evaluation_dir`: query the prepared data at every
    /// admission binding and configured worker count (each benchmark cell in its own child, 1 warm + 3 hot calls, in one
    /// timing window of `locks` with one cell lease per child's calls, and the other admission bindings one untimed test
    /// call each under the long-work lease: [`AdmissionLeases`], under every objective), probe out-of-domain arguments and
    /// run every tiny case. The measurements are the cells of the benchmark bindings at every configured worker count;
    /// the score is their [`matrix_score`].
    pub fn evaluate_submission(&self, evaluation_dir: &Path, library: &Path, storages: &[ResolvedStorage], locks: &HostLocks) -> Result<Value, AdmissionError> {
        let execution = evaluation_dir.join("execution");
        let runs: Vec<StorageUseRun<'_>> = storages.iter().map(ResolvedStorage::run).collect();
        let benchmark = &self.statement().benchmark;
        let work = execution.join("query");
        let prepared_data = {
            let leases = AdmissionLeases::new(locks);
            let take_cell = || leases.cell();
            let cell = LeaseFrom::new(&take_cell);
            let checked = check_stored_prepared_data_measured(&self.runner, &self.preflight, &self.references, library, &runs, part_access(), &work, benchmark, &self.worker_counts,
                TIMED_REPETITIONS, Some(&cell), || leases.untimed(), Some(&self.verdicts));
            leases.close();
            checked?
        };
        let refusals = check_stored_parameter_refusals(&self.runner, &self.preflight, library, &runs, &execution.join("parameter-refusals"))?;
        let every_case = TinyCaseSelection::every(&self.preflight, &self.worker_counts);
        let cases = check_stored_tiny_cases(&self.runner, &self.preflight, library, &runs, &execution.join("cases"), &every_case)?;
        let mut record = self.measured(&prepared_data, library, storages);
        record["parameter_refusals"] = refusals;
        record["boundary"] = cases;
        Ok(record)
    }

    /// One cell of a compiled `library` over `storages` in one child (no parameter probe, no tiny case): the admission
    /// binding named `binding` at `workers` workers, `calls` calls (the first warm), every call stopped at
    /// `call_limit_ns` by the child's watchdog, the warm call at `warm_call_limit_ns` instead when given (the call that
    /// reaches its limit is the cell's last), every answer compared as in
    /// an evaluation, the child bounded by `bound` seconds (`admission::stored_execution::check_stored_cell`). The child's
    /// calls run under `calls_lease` (the host's timed-cell lease, from the child's start to the end of its calls), or,
    /// without it, under what the caller holds (the step of robust code synthesis times a recorded verified build cell by
    /// cell in its races, `generalization::subjects::template`). Returns the cell record of `admission::execution` (with
    /// `unfinished` when a call did not finish), with the child's wall time around it (`child_wall_ns`: the process
    /// start, the mapping of the storages, every call and the answer comparison; the wait for `calls_lease` included).
    #[allow(clippy::too_many_arguments)]
    pub fn measure_cell(&self, dir: &Path, library: &Path, storages: &[ResolvedStorage], binding: &str, workers: usize, calls: u32, call_limit_ns: u64, warm_call_limit_ns: Option<u64>,
        bound: Option<u64>, calls_lease: Option<&dyn CallsLease>) -> Result<Value, AdmissionError> {
        let statement = self.statement();
        let index = statement.bindings.iter().position(|b| b.name == binding).ok_or_else(|| AdmissionError::missing_input(format!("{binding} is not an admission binding of this statement")))?;
        let runs: Vec<StorageUseRun<'_>> = storages.iter().map(ResolvedStorage::run).collect();
        let started = std::time::Instant::now();
        let mut cell = check_stored_cell(&self.runner, &self.preflight, &self.references, library, &runs, part_access(), &dir.join("query"), index, workers, calls, Some(call_limit_ns), warm_call_limit_ns,
            bound, calls_lease, Some(&self.verdicts), false)?;
        cell["child_wall_ns"] = json!(started.elapsed().as_nanos() as u64);
        Ok(cell)
    }

    /// An evaluation record's measured part from `prepared_data`: the benchmark bindings' cells as `measurements` and
    /// their [`matrix_score`].
    fn measured(&self, prepared_data: &Value, library: &Path, storages: &[ResolvedStorage]) -> Value {
        let benchmark = self.statement().benchmark_names();
        let measurements: Vec<Value> = prepared_data["cells"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|c| c["binding"].as_str().is_some_and(|b| benchmark.contains(&b)))
            .map(|c| json!({"workers":c["workers"],"status":c["status"],"binding":c["binding"],"arguments":c["arguments"],"median_ns":c["median_hot_wall_ns"],"samples_ns":c["hot_wall_ns"],
                "warm_ns":c["warm_wall_ns"],"calling_thread_share_permille":c["calling_thread_share_permille"],
                "storage_requests":c["storage_requests"],"process_io":c["process_io"],
                "boundary":"wall time of one library query call over the mapped storage parts (hot); storage builds, compile, process start and decoding excluded"}))
            .collect();
        let score = matrix_score(&measurements, benchmark.len() * self.worker_counts.len());
        json!({"measurements":measurements,"score_ns":score,"score_rule":SCORE_RULE,"benchmark_bindings":benchmark,
            "library":library,"storage":storage_record(storages),
            "requested_bytes_meaning":"storage_requests count the verified extent requests of each use (requests, elements, bytes; overlapping or repeated extents count again; saturating); they are not device reads. process_io.read_bytes is the child's device read delta, environment-dependent (page cache)",
            "real_data":prepared_data})
    }

    /// A diagnostic trial or profile of a compiled `library` over `storages` in the local job directory `job`: every
    /// cell in its own child, in one timing window of `locks` with one cell lease per cell, held from the child's start to
    /// the end of its calls (so authors' shell commands and long work run between cells and while a child's answers are
    /// read and compared, and local timings never overlap other timings), as the races time their cells.
    ///
    /// A trial times a matrix: the admission binding named by `arguments`, or every benchmark binding when absent (the
    /// first admission binding for a statement without benchmark bindings), at `workers`, or every configured worker
    /// count when absent; each cell 1 warm + `hot_calls` (default [`DEFAULT_TRIAL_HOT_CALLS`]) hot calls, reported
    /// against the user's target ([`annotate_cells`]). A profile times one cell (`workers` required)
    /// with 1 warm + 1 measured call, each with the pool's phases (one per `fork_join`; the cell's `pool_profile`).
    /// The tiny cases run at the timed worker counts unless `tiny_cases_passed` (an earlier job of identical crate
    /// content and storages passed them; the result says so). `bound`: the author's timeout in seconds of each cell's
    /// child. `call_limit_seconds` (a step session's call limit): every call, the warm one too, is stopped there by the
    /// child's watchdog, as the step's own timings stop it; a stopped cell reads `unfinished` (the calls before it
    /// compared as usual) and the trial goes on with its other cells; each child is then bounded by its calls times the
    /// limit plus [`TRIAL_CHILD_MARGIN_SECONDS`], at most `bound`. Without it (no step) calls are not limited and the
    /// child is bounded by `bound` alone.
    #[allow(clippy::too_many_arguments)]
    pub fn trial(
        &self,
        job: &Path,
        library: &Path,
        storages: &[ResolvedStorage],
        kind: TrialKind,
        workers: Option<usize>,
        hot_calls: Option<u32>,
        bound: Option<u64>,
        call_limit_seconds: Option<u64>,
        arguments: Option<&[String]>,
        tiny_cases_passed: bool,
        locks: &HostLocks,
    ) -> Result<Value, AdmissionError> {
        let workers: Vec<usize> = match workers {
            Some(w) if self.worker_counts.contains(&w) => vec![w],
            Some(_) => return Err(AdmissionError::missing_input(format!("workers must be one of {:?}", self.worker_counts))),
            None if kind == TrialKind::Profile => return Err(AdmissionError::missing_input("profile times one cell: workers is required")),
            None => self.worker_counts.clone(),
        };
        let bindings = match (arguments, kind) {
            (Some(_), _) | (None, TrialKind::Profile) => vec![self.binding_of(arguments)?],
            (None, TrialKind::Trial) if self.statement().benchmark.is_empty() => vec![0],
            (None, TrialKind::Trial) => self.statement().benchmark.clone(),
        };
        let runs: Vec<StorageUseRun<'_>> = storages.iter().map(ResolvedStorage::run).collect();
        let repetitions = match kind {
            TrialKind::Trial => hot_calls.unwrap_or(DEFAULT_TRIAL_HOT_CALLS).saturating_add(1),
            TrialKind::Profile => PROFILE_REPETITIONS,
        };
        let work = job.join("query");
        let limit_ns = call_limit_seconds.map(|s| s.saturating_mul(1_000_000_000));
        let bound = match call_limit_seconds {
            Some(limit) => {
                let calls = u64::from(repetitions).saturating_mul(limit).saturating_add(TRIAL_CHILD_MARGIN_SECONDS);
                Some(bound.map_or(calls, |b| b.min(calls)))
            }
            None => bound,
        };
        let mut cells = vec![];
        {
            super::job_status::plan_children((bindings.len() * workers.len()) as u64);
            let window = locks.timing_window().map_err(AdmissionError::tool)?;
            let take_cell = || window.cell();
            let cell = LeaseFrom::new(&take_cell);
            for &binding in &bindings {
                for &w in &workers {
                    let cell_work = work.join(&self.statement().bindings[binding].name).join(format!("w{w}"));
                    cells.push(check_stored_cell(&self.runner, &self.preflight, &self.references, library, &runs, part_access(), &cell_work, binding, w, repetitions, limit_ns, limit_ns, bound,
                        Some(&cell), Some(&self.verdicts), kind == TrialKind::Profile)?);
                }
            }
        }
        let mut prepared_data = stored_cells_record(&self.preflight, cells, &work, part_access())?;
        if let Some(cells) = prepared_data["cells"].as_array_mut() {
            annotate_cells(cells, &self.runtime_targets, self.early_stop);
        }
        let cases = if tiny_cases_passed && !self.preflight.validation.formal {
            json!({"reused":true,"note":"an earlier job of identical crate content and storages passed every tiny case; not rerun"})
        } else {
            check_stored_tiny_cases(&self.runner, &self.preflight, library, &runs, &job.join("cases"), &TinyCaseSelection::every(&self.preflight, &workers))?
        };
        Ok(json!({"status":"allowed","workers":workers,"bindings":bindings.iter().map(|&b| &self.statement().bindings[b]).collect::<Vec<_>>(),
            "storage":storage_record(storages),"real_data":prepared_data,"boundary":cases}))
    }

    /// The admission binding named by `arguments` (texts of the free parameters in slot order), default the first.
    fn binding_of(&self, arguments: Option<&[String]>) -> Result<usize, AdmissionError> {
        let statement = self.statement();
        let Some(texts) = arguments else { return Ok(0) };
        let values = parse_arguments(&statement.instance.free, texts).map_err(|e| AdmissionError::missing_input(format!("arguments: {e}")))?;
        statement.bindings.iter().position(|b| b.values == values).ok_or_else(|| {
            AdmissionError::missing_input(format!(
                "arguments {texts:?} are not an admission binding; local jobs run at the admission bindings (parameters.json): {:?}",
                statement.bindings.iter().map(|b| &b.texts).collect::<Vec<_>>()
            ))
        })
    }
}

/// One cell of a compiled query library over its storages in one child ([`QuerySession::measure_cell`]): the cell
/// runner of every race of a query crate (the step's, `generalization::subjects::template`, and the A/B trial,
/// [`QuerySession::ab_trial`]). Each call is stopped at the call limit by the child's watchdog, a hot call at the cell's
/// own lower limit where it has one ([`LibraryCellRunner::limits`]); the child is bounded by the sum of its calls' limits
/// (at most `CHILD_TIMEOUT_SECONDS`).
pub struct LibraryCellRunner {
    /// The statement's session on the dataset (its runner, preflight and saved answers).
    pub session: Arc<QuerySession>,
    pub library: PathBuf,
    pub storages: Vec<ResolvedStorage>,
    /// The time limit of one call (the child's watchdog stops a call at it); a cell's child is bounded by its calls
    /// times it.
    pub call_limit_seconds: u64,
}

impl CellRunner for LibraryCellRunner {
    /// The cell's record (`QuerySession::measure_cell`: a call over the call limit ends the cell unfinished); a child
    /// that reached its bound (an execution failure after the bound's time) is the record of an unfinished cell
    /// ([`bounded_child_record`]).
    fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
        self.run(cell, work, None)
    }

    /// The child's calls only under `calls_lease` (`QuerySession::measure_cell`): its answers are read and compared
    /// after the lease is released.
    fn run_cell_leased(&self, cell: CellRequest<'_>, work: &Path, calls_lease: &dyn CallsLease) -> Result<Value, AdmissionError> {
        self.run(cell, work, Some(calls_lease))
    }
}

impl LibraryCellRunner {
    /// [`CellRunner::run_cell`], the child's calls under `calls_lease` when given, each call stopped at its limit
    /// ([`cell_call_limits`]), the child bounded by their sum. The bound runs from the child's start, after the wait for
    /// the lease; a child that reached it is read as an unfinished cell.
    fn run(&self, cell: CellRequest<'_>, work: &Path, calls_lease: Option<&dyn CallsLease>) -> Result<Value, AdmissionError> {
        let (call_limit_ns, warm_call_limit_ns, bound) = cell_call_limits(cell, self.call_limit_seconds);
        let started = Instant::now();
        match self.session.measure_cell(work, &self.library, &self.storages, &cell.statement.binding, cell.workers, cell.calls, call_limit_ns, warm_call_limit_ns, Some(bound), calls_lease) {
            Err(error) if is_censored(&error) => Ok(bounded_child_record(&error, bound, started.elapsed())),
            outcome => outcome,
        }
    }
}

/// The limits of `cell`'s calls under a runner whose call limit is `call_limit_seconds`: `(hot, warm, bound)`: the hot
/// calls' limit (the cell's own when lower than the call limit, `CellRequest::call_limit_ns`: its stop limit,
/// `evaluation::runner::CliffLimits`), the warm call's when it differs (the call limit: the first call of a fresh child
/// maps the storage, and no cell time includes it), and the child's bound in whole seconds, the sum of its calls'
/// limits (at most `CHILD_TIMEOUT_SECONDS`).
pub fn cell_call_limits(cell: CellRequest<'_>, call_limit_seconds: u64) -> (u64, Option<u64>, u64) {
    let runner_limit_ns = call_limit_seconds.saturating_mul(1_000_000_000);
    let hot_ns = cell.limit_under(runner_limit_ns);
    let warm_ns = (hot_ns < runner_limit_ns).then_some(runner_limit_ns);
    let bound_ns = warm_ns.unwrap_or(hot_ns).saturating_add(u64::from(cell.calls.saturating_sub(1)).saturating_mul(hot_ns));
    (hot_ns, warm_ns, bound_ns.div_ceil(1_000_000_000).clamp(1, CHILD_TIMEOUT_SECONDS))
}

/// The host leases of an evaluation's admission calls on the prepared data (`QuerySession::evaluate_submission`): one
/// timing window for the measured cells, opened by the first cell, with a cell lease per child's calls; then the untimed
/// test calls under the long-work lease, the window closed first. Under every objective (an admission run under the
/// correctness objective, as an import's, would otherwise take no lease and run on many cores beside another timing).
pub struct AdmissionLeases<'a> {
    locks: &'a HostLocks,
    window: std::cell::RefCell<Option<TimingWindow>>,
}

impl<'a> AdmissionLeases<'a> {
    pub fn new(locks: &'a HostLocks) -> Self {
        AdmissionLeases { locks, window: std::cell::RefCell::new(None) }
    }

    /// A measured cell's lease: the window (opened by the first cell), then one cell in it.
    pub fn cell(&self) -> Result<HostLease, String> {
        if self.window.borrow().is_none() {
            *self.window.borrow_mut() = Some(self.locks.timing_window()?);
        }
        self.window.borrow().as_ref().expect("opened above").cell()
    }

    /// The untimed tests' lease: the window closed, then long work.
    pub fn untimed(&self) -> Result<HostLease, String> {
        self.close();
        self.locks.long_work()
    }

    /// Close the window, when open.
    pub fn close(&self) {
        drop(self.window.borrow_mut().take());
    }
}

/// The record of a cell whose child reached its bound of `bound` seconds after `elapsed` (`error`: the censored
/// execution failure): unfinished, a child failure with no call observed (which call it was in is unknown).
fn bounded_child_record(error: &AdmissionError, bound: u64, elapsed: Duration) -> Value {
    let stderr = format!("the child did not end within its bound of {bound} s (its calls times the call limit): {}", error.message);
    let unfinished = Unfinished::ChildFailure(ChildFailure { exit_code: None, signal: None, stderr });
    json!({"status":"unfinished","warm_wall_ns":null,"hot_wall_ns":[],"median_hot_wall_ns":null,"unfinished":unfinished,"child_wall_ns":elapsed.as_nanos() as u64,"bound_seconds":bound})
}

/// One version of an A/B trial ([`QuerySession::ab_trial`]): its name in the race and its compiled library over its
/// storages.
pub struct AbVersion<'a> {
    pub name: &'a str,
    pub library: &'a Path,
    pub storages: Vec<ResolvedStorage>,
}

impl QuerySession {
    /// An A/B trial (the `trial` tool with `against`): `this` and `against` raced cell by cell, interleaved in one timing
    /// window, as the step races two versions (`evaluation::race::race`, the within-cell order; `against` the race's
    /// parent side, `this` its candidate side), without the quiet-moment gate (a diagnostic). The cells are the trial's
    /// (`arguments`' binding or every benchmark binding, `workers` or every configured count), each side 1 warm +
    /// `hot_calls` hot calls, every answer compared as in an evaluation, every call bounded by `call_limit_seconds`.
    /// Records the race under `job/race.json`; returns per cell both versions' states and the target.
    #[allow(clippy::too_many_arguments)]
    pub fn ab_trial(
        self: &Arc<Self>,
        job: &Path,
        this: AbVersion<'_>,
        against: AbVersion<'_>,
        workers: Option<usize>,
        hot_calls: Option<u32>,
        arguments: Option<&[String]>,
        call_limit_seconds: u64,
        locks: &HostLocks,
    ) -> Result<Value, AdmissionError> {
        let workers: Vec<usize> = match workers {
            Some(w) if self.worker_counts.contains(&w) => vec![w],
            Some(_) => return Err(AdmissionError::missing_input(format!("workers must be one of {:?}", self.worker_counts))),
            None => self.worker_counts.clone(),
        };
        let statement = self.statement();
        let bindings: Vec<String> = match arguments {
            Some(_) => vec![statement.bindings[self.binding_of(arguments)?].name.clone()],
            None if statement.benchmark.is_empty() => vec![statement.bindings[0].name.clone()],
            None => statement.benchmark_names().into_iter().map(str::to_string).collect(),
        };
        // The race's evidence names the cells `query/<binding>/w<workers>`.
        let statements: Vec<TimedStatement> = bindings.iter().map(|b| TimedStatement { template: "query".into(), variant: None, binding: b.clone(), ast: vec![] }).collect();
        let hot = hot_calls.unwrap_or(DEFAULT_TRIAL_HOT_CALLS).max(1);
        let runner = |version: AbVersion<'_>| LibraryCellRunner { session: self.clone(), library: version.library.to_path_buf(), storages: version.storages, call_limit_seconds };
        let (this_name, against_name) = (this.name.to_string(), against.name.to_string());
        let (this_runner, against_runner) = (runner(this), runner(against));
        let work = job.join("race");
        let setup = RaceSetup { statements: &statements, workers: &workers, call_limit_ns: call_limit_seconds.saturating_mul(1_000_000_000), calls: 1 + hot, parent_record: None, work: &work,
            known_unfinished: None, cliff_limits: None };
        // One window for the race; each child's calls in a cell of it (`query::host_locks`), so no lease per pair.
        let children_per_side = crate::evaluation::runner::child_calls(1 + hot).len();
        super::job_status::plan_children((bindings.len() * workers.len() * 2 * children_per_side) as u64);
        let window = locks.timing_window().map_err(AdmissionError::tool)?;
        let take_cell = || window.cell();
        let cell = LeaseFrom::new(&take_cell);
        let (this_runner, against_runner) = (LeasedRunner { runner: &this_runner, lease: &cell }, LeasedRunner { runner: &against_runner, lease: &cell });
        let host = RaceHost { timing_lease: || Ok::<(), String>(()), load_average: read_load_average, wait_for_quiet: || None };
        let timing = race(&setup, Contender { version: &against_name, runner: &against_runner }, Contender { version: &this_name, runner: &this_runner }, &host).map_err(|error| match error {
            RaceError::Cell { side, version, template: _, workers, error } => AdmissionError::new(error.class, format!("{version} ({}) at {workers} workers: {}", if side == Side::Parent { "against" } else { "this" }, error.message)),
            other => AdmissionError::tool(other.to_string()),
        })?;
        drop(cell);
        drop(window);
        crate::controller::records::write_json_atomic(&job.join("race.json"), &json!(timing)).map_err(AdmissionError::tool)?;
        let target = |binding: &str, workers: usize| self.runtime_targets.iter().find(|t| t.binding_name() == binding && t.workers == workers).map(|t| t.median_ns);
        let cells: Vec<Value> = timing.pairs.iter().map(|p| json!({"binding":p.binding,"workers":p.workers,"target_ns":target(&p.binding, p.workers),
            "this":p.timing.candidate.status,"against":p.timing.parent.status})).collect();
        Ok(json!({"hot_calls":hot,"call_limit_seconds":call_limit_seconds,"cells":cells,"race":job.join("race.json"),"window":{"start_unix_ms":timing.window_start_unix_ms,"end_unix_ms":timing.window_end_unix_ms},
            "rule":"the two versions raced cell by cell in one timing window (the evaluation's race: each side's calls in fresh children, A B B A within a cell with at least two hot calls; each child's calls in a timed cell of the window), without the quiet-moment gate; a diagnostic"}))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A child that reached its bound is read as an unfinished cell (a child failure, no call observed), not as an
    /// error of the race.
    #[test]
    fn a_child_at_its_bound_is_an_unfinished_cell() {
        use crate::evaluation::runner::{CellRecord, read_cell};
        use gendb_runtime::worker::UnfinishedReason;
        let error = AdmissionError::execution("censored: the child did not finish within the requested timeout_seconds=240 (no result, no timing)");
        let record = bounded_child_record(&error, 240, Duration::from_secs(241));
        let statement = TimedStatement { template: "Q18".into(), variant: None, binding: "v0".into(), ast: vec![] };
        let cell = CellRequest::new(&statement, 1, 4);
        match read_cell(cell, record).unwrap() {
            CellRecord::Unfinished(stopped) => assert_eq!((stopped.reason, stopped.hot_ns.len(), stopped.warm_ns), (UnfinishedReason::ChildFailure, 0, None)),
            other => panic!("{other:?}"),
        }
    }

    /// A cell with its own lower limit (its stop limit) stops its hot calls there and
    /// its warm call at the runner's call limit, and the child's bound is the sum; a cell without one stops every call at
    /// the call limit (no warm limit).
    #[test]
    fn a_warm_call_keeps_the_call_limit_and_the_hot_calls_stop_at_the_cells_limit() {
        let statement = TimedStatement { template: "Q15".into(), variant: None, binding: "v0".into(), ast: vec![] };
        let stopped = CellRequest { call_limit_ns: Some(10_000_000_000), ..CellRequest::new(&statement, 64, 2) };
        assert_eq!(cell_call_limits(stopped, 60), (10_000_000_000, Some(60_000_000_000), 70));
        let race_side = CellRequest { calls: 3, ..stopped };
        assert_eq!(cell_call_limits(race_side, 60), (10_000_000_000, Some(60_000_000_000), 80));
        assert_eq!(cell_call_limits(CellRequest::new(&statement, 64, 4), 60), (60_000_000_000, None, 240), "no own limit: the call limit for every call");
        let above = CellRequest { call_limit_ns: Some(90_000_000_000), ..CellRequest::new(&statement, 1, 2) };
        assert_eq!(cell_call_limits(above, 60), (60_000_000_000, None, 120), "an own limit above the call limit does not apply");
    }

    /// An evaluation's measured cells hold the host's timing window (a cell lease each), and its
    /// untimed tests the long-work lease after the window is closed: under every objective.
    #[test]
    fn admission_calls_take_the_timing_window_then_long_work() {
        use crate::query::host_locks::holders;
        let root = crate::controller::test_support::scratch_root("admission-leases");
        std::fs::create_dir_all(&root).unwrap();
        let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        let leases = AdmissionLeases::new(&locks);
        let cell = leases.cell().unwrap();
        assert_eq!((holders(&locks.activity_lock).len(), holders(&locks.long_work_lock()).len()), (1, 1), "the window holds the slot and keeps long work out");
        drop(cell);
        drop(leases.cell().unwrap());
        assert_eq!(holders(&locks.activity_lock).len(), 1, "one window for every measured cell");
        let untimed = leases.untimed().unwrap();
        assert_eq!((holders(&locks.activity_lock).len(), holders(&locks.long_work_lock()).len()), (0, 1), "the untimed tests: long work, no window");
        drop(untimed);
        leases.close();
        assert!(holders(&locks.activity_lock).is_empty() && holders(&locks.long_work_lock()).is_empty());
    }

    /// Every benchmark binding x worker count cell weighs equally; a missing cell leaves the matrix unranked; one binding
    /// is the geometric mean over the worker counts, as before benchmark bindings.
    #[test]
    fn matrix_score_is_the_geometric_mean_of_the_whole_matrix() {
        let cell = |median: u64| json!({"median_ns":median});
        assert_eq!(matrix_score(&[cell(100), cell(400)], 2), Some(200));
        assert_eq!(matrix_score(&[cell(10), cell(1000), cell(100), cell(100)], 4), Some(100));
        assert_eq!(matrix_score(&[cell(100), cell(400)], 4), None, "two of four cells");
        assert_eq!(matrix_score(&[cell(100), json!({"median_ns":null})], 2), None);
        assert_eq!(matrix_score(&[], 0), None);
    }
}
