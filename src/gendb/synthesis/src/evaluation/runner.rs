//! One cell of a version timed in one fresh child, through the kind's [`CellRunner`]: the statements of a timing
//! ([`TimedStatement`]), one cell's request ([`CellRequest`]), its record read back ([`read_cell`]: timed,
//! [`CellTiming`], or unfinished, [`UnfinishedCell`]), the host's load averages ([`LoadAverage`]), and a version's
//! cells timed alone, one child per cell under its own timing lease ([`time_cells`]).
//!
//! The runner owns the call: the engine kind wires it to the worker child of the fixed entry `abi_engine_query` over
//! the engine's storage assets (`engine::role::EngineCells`), the template kind to the query entry of a package over
//! its storage uses (`generalization::subjects::template::TemplateCellRunner`). It returns the cell record of
//! `gendb_verification::admission::execution` (`status`, `warm_wall_ns`, `hot_wall_ns`, `median_hot_wall_ns`, the
//! saved-answer comparison), so the median and the answer check are that code's, not a second implementation here.
//!
//! **Unfinished cells**: a cell whose call was stopped at a limit (or whose child failed) comes back as a record
//! carrying `unfinished` (`gendb_runtime::worker::Unfinished`) with the observations before the stopped call;
//! [`CellTiming::status`] decides a timed cell's status against the call limit.
//!
//! **No further call on an unfinished cell** (one rule for every timing of both kinds: a version alone, a race of two
//! versions, an A/A race). When a call of a version on a cell does not finish (the call limit, a failed child), that
//! cell is unfinished for that version in that measurement, and no further call of that version on that cell is made
//! there: the kind's runner stops the child at that call (its watchdog applies the call limit to every call, so the
//! call that reaches it is the cell's last); a version timed alone runs each cell once ([`time_cells`]); in a race of
//! two versions each side of a cell runs once and the other side continues alone on that cell; in an A/A race the other
//! side, the same version, is not run on it (`super::race::race_one_version`). An answer the saved answers do not allow
//! is a runner error, not a timing: it ends a race (the step records the failure, `generalization::measurements`), and
//! a version timed alone keeps it in [`TimedCells::failed`] when recording failures. The engine kind's re-timing of a
//! suspicious pair (`super::race`, with a parent record) is the one second timing of a cell within a measurement.
//!
//! **A cell in two children** (one side of a race, `super::race`, and a version the step times alone as a race side
//! times it, [`CellPlan::AsRaceSide`]): with at least two hot calls the calls are split over two fresh children
//! ([`child_calls`]: each 1 warm call, the first the smaller half of the hot calls), run one after the other; the cell's
//! time is the median of every child's hot calls ([`merge_children`]). The second child is not run when the first did
//! not finish, or when the first child's hot call is above the cell's cliff limit ([`CliffLimits`]); the cell's time is
//! then that one hot call (a cliff cell), and its record keeps how many hot calls it has.
//!
//! **The cliff limits** ([`CliffLimits`]; `super::cell`): in every timing of the step, each hot call of a cell is
//! stopped at the cell's stop limit (the larger of 10 s and its cliff limit, when below the runner's call limit),
//! passed to the runner as the cell's own call limit ([`CellRequest::call_limit_ns`]); a stopped cell is above the
//! cliff limit (`super::cell::CellStatus::AboveBound`, [`UnfinishedCell::status`]), and no further call of it runs. The
//! warm call of a child keeps the runner's call limit (the first call of a fresh child maps the storage and is in no
//! cell time; a warm call can take twenty times as long as the hot calls): the template kind's runner gives the worker
//! that limit for it (`query::evaluation::cell_call_limits`); the engine kind's runner still stops every call at the
//! cell's own limit (its worker request is built in a file of the reference sources' identity,
//! `gendb_verification::admission::engine`).
//!
//! **A cold call** ([`ColdRetry`], the cold-call rule): a call that ran past its call limit while it read at least
//! [`COLD_READ_FLOOR_BYTES`] from the storage device (`process_io.read_bytes` of a finished call, or the stopped call's
//! `read_bytes` that the worker's watchdog reports) measured the device, not the code: its pages were not in the page
//! cache. Such a cell's child is run once more, in a fresh child (the pages it read are now cached), and that child's
//! outcome is the cell's; the first child's outcome is kept in the record (`cold_retry`). Device reads never decide
//! whether a cell finished.
//!
//! **The lease.** The caller passes the host's timing lease (`HostLocks::timing`, or `TimingWindow::cell` of a window it
//! holds for the whole timing, `query::host_locks`) as `timing_lease`; it is held for exactly one cell (its children),
//! so no other timing, build or author shell command overlaps a cell. Between cells authors' shell commands may run,
//! and long work too unless the caller holds a window. The host's load averages (`/proc/loadavg`) are read once the
//! lease is held and recorded with the cell.
//!
//! Timings are wall time of the call in the child; nothing here is a performance claim.

use super::cell::CellStatus;
use gendb_runtime::worker::{CallsLease, TakenLease, Unfinished, UnfinishedReason};
use gendb_verification::admission::AdmissionError;
use gendb_verification::admission::validation::checked_cell_status;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A variant's identity: its manifest id (`Q07-from_permutation`) and transformation kind (the engine kind's variant
/// matrix: a rewritten form of a template).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VariantOf {
    pub id: String,
    pub kind: String,
}

/// One statement of a timing: a template, or one of its variants, at one binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TimedStatement {
    /// The template's name (`Q01`..`Q22`); a variant names its template.
    pub template: String,
    pub variant: Option<VariantOf>,
    /// The binding's name (`v0`).
    pub binding: String,
    /// The engine kind's input: the engine AST bytes of the statement with the binding substituted (encoded before
    /// timing). Empty for a template package, which is its own statement.
    pub ast: Vec<u8>,
}

impl TimedStatement {
    /// The statement's name in records and evidence paths: the template, or the variant id.
    pub fn name(&self) -> &str {
        self.variant.as_ref().map_or(self.template.as_str(), |v| v.id.as_str())
    }
}

/// The evidence directory of `statement`'s cell at `workers` workers in a timing of `statements` under `work`:
/// `<work>/<statement>/w<workers>`, and `<work>/<statement>/<binding>/w<workers>` when the statements are at more than
/// one binding (a template's benchmark bindings).
pub fn cell_directory(work: &Path, statements: &[TimedStatement], statement: &TimedStatement, workers: usize) -> PathBuf {
    let one_binding = statements.iter().all(|s| s.binding == statement.binding);
    let dir = work.join(statement.name());
    if one_binding { dir } else { dir.join(&statement.binding) }.join(format!("w{workers}"))
}

/// One cell to run: `calls` sequential calls (the first warm) of `statement` at `workers` workers.
#[derive(Clone, Copy, Debug)]
pub struct CellRequest<'a> {
    pub statement: &'a TimedStatement,
    pub workers: usize,
    pub calls: u32,
    /// This cell's own call limit when it is below the runner's (an information timing's bound, module documentation);
    /// `None`: the runner's call limit.
    pub call_limit_ns: Option<u64>,
}

impl<'a> CellRequest<'a> {
    /// A cell under the runner's call limit.
    pub fn new(statement: &'a TimedStatement, workers: usize, calls: u32) -> Self {
        CellRequest { statement, workers, calls, call_limit_ns: None }
    }

    /// The call limit of this cell under a runner whose own limit is `runner_limit_ns`: the lower of the two.
    pub fn limit_under(&self, runner_limit_ns: u64) -> u64 {
        self.call_limit_ns.map_or(runner_limit_ns, |own| own.min(runner_limit_ns))
    }
}

/// Runs one cell in one fresh worker child (module documentation).
pub trait CellRunner {
    /// Run `cell` with evidence under `work` (a new directory), compare every answer with the saved answers of
    /// `cell.statement`'s template at its binding, and return the cell record of `admission::execution`: at least
    /// `status`, `warm_wall_ns`, `hot_wall_ns` (the hot calls in order) and `median_hot_wall_ns`. A call over the call
    /// limit is the cell's last call (module documentation): the record carries `unfinished` and the calls before it.
    /// An answer the claim does not allow, a failed child the kind does not read as unfinished or a refused statement
    /// is an `Err`.
    fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError>;

    /// [`CellRunner::run_cell`] under a timed cell's host lease `calls_lease` (`query::host_locks`): a runner whose
    /// child reports the end of its calls holds it from the child's start to that end only (its answers are read and
    /// compared without it); by default it is held around the whole run.
    fn run_cell_leased(&self, cell: CellRequest<'_>, work: &Path, calls_lease: &dyn CallsLease) -> Result<Value, AdmissionError> {
        let _lease = TakenLease::take(calls_lease).map_err(|e| AdmissionError::tool(format!("timing lease: {e}")))?;
        self.run_cell(cell, work)
    }
}

/// A runner whose every cell runs under one timed cell's lease ([`CellRunner::run_cell_leased`]): what a race or a
/// version timed alone hands its cells when the caller holds the timing window and each child takes a cell
/// (`TimingWindow::cell` as the lease, the race's own lease then none).
pub struct LeasedRunner<'a, R: CellRunner + ?Sized> {
    pub runner: &'a R,
    pub lease: &'a dyn CallsLease,
}

impl<R: CellRunner + ?Sized> CellRunner for LeasedRunner<'_, R> {
    fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
        self.runner.run_cell_leased(cell, work, self.lease)
    }
}

/// The cold-call rule's floor (module documentation): a call that read at least this many bytes from the storage
/// device read data that was not in the page cache. A call's device reads are either pages of its compiled code (at
/// most about 1.4 MB in recorded timings) or data (hundreds of MB and more), so the floor lies well between the two.
pub const COLD_READ_FLOOR_BYTES: u64 = 64 << 20;
/// The cold-call rule as records state it (module documentation).
pub const COLD_CALL_RULE: &str = "the cold-call rule: a call past its call limit that read at least 64 MiB from the storage device (its pages were not in the page cache) does not decide the cell: in a timing that stops a call at the limit, the cell's child is run once more in a fresh child, whose outcome is the cell's (the first child's outcome kept as cold_retry); in a record whose calls ran to their end (an evaluation), the call is left out (a warm call is in no cell time; a cold hot call leaves the median of the others)";

/// The cold call of a cell's record (module documentation), when it has one: the call's index in its child (0 the warm
/// call) and its device reads. A call is cold when it ran past its limit (`warm_limit_ns` for the warm call,
/// `hot_limit_ns` for a hot one) and read at least [`COLD_READ_FLOOR_BYTES`] from the device: the stopped call of an
/// unfinished record (the watchdog's `read_bytes`), or a finished call past its limit (`process_io.read_bytes_per_call`).
pub fn cold_call(record: &Value, warm_limit_ns: u64, hot_limit_ns: u64) -> Option<(u64, u64)> {
    let cold = |bytes: Option<u64>| bytes.filter(|&b| b >= COLD_READ_FLOOR_BYTES);
    let stopped = &record["unfinished"];
    if stopped["reason"] == "over_time_limit" {
        return cold(stopped["read_bytes"].as_u64()).map(|bytes| (stopped["repetition"].as_u64().unwrap_or(0), bytes));
    }
    let reads = record["process_io"]["read_bytes_per_call"].as_array()?;
    let calls = std::iter::once(record["warm_wall_ns"].as_u64()).chain(record["hot_wall_ns"].as_array().into_iter().flatten().map(Value::as_u64));
    let limit = |k: usize| if k == 0 { warm_limit_ns } else { hot_limit_ns };
    calls.zip(reads).enumerate().find_map(|(k, (ns, bytes))| ns.filter(|&ns| ns > limit(k)).and_then(|_| cold(bytes.as_u64())).map(|bytes| (k as u64, bytes)))
}

/// The cold-call rule around a runner (module documentation): a cell's child with a [`cold_call`] is run once more in a
/// fresh child (evidence `<work>-again`), whose record is the cell's, with the first child's outcome under `cold_retry`.
/// `call_limit_ns`: the runner's call limit (the warm call's; a cell's own lower limit applies to its hot calls).
pub struct ColdRetry<'a, R: CellRunner + ?Sized> {
    pub runner: &'a R,
    pub call_limit_ns: u64,
}

impl<R: CellRunner + ?Sized> ColdRetry<'_, R> {
    /// `run` in `work`, and once more in `<work>-again` when its record has a cold call.
    fn retried(&self, cell: CellRequest<'_>, work: &Path, run: impl Fn(&Path) -> Result<Value, AdmissionError>) -> Result<Value, AdmissionError> {
        let first = run(work)?;
        let Some((call, read_bytes)) = cold_call(&first, self.call_limit_ns, cell.limit_under(self.call_limit_ns)) else { return Ok(first) };
        let again = PathBuf::from(format!("{}-again", work.display()));
        let mut second = run(&again)?;
        if let Some(record) = second.as_object_mut() {
            record.insert("cold_retry".into(), json!({"rule":COLD_CALL_RULE,"call":call,"read_bytes":read_bytes,"first":{"evidence":work,"status":first["status"],
                "unfinished":first["unfinished"],"warm_wall_ns":first["warm_wall_ns"],"hot_wall_ns":first["hot_wall_ns"],"process_io":first["process_io"]}}));
        }
        Ok(second)
    }
}

impl<R: CellRunner + ?Sized> CellRunner for ColdRetry<'_, R> {
    fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
        self.retried(cell, work, |w| self.runner.run_cell(cell, w))
    }

    fn run_cell_leased(&self, cell: CellRequest<'_>, work: &Path, calls_lease: &dyn CallsLease) -> Result<Value, AdmissionError> {
        self.retried(cell, work, |w| self.runner.run_cell_leased(cell, w, calls_lease))
    }
}

/// The timing of one cell, read from its record.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CellTiming {
    pub template: String,
    pub variant: Option<VariantOf>,
    pub binding: String,
    pub workers: usize,
    /// The record's comparison status (`saved_answers_agree`, `exact`, ...).
    pub status: String,
    /// Whether the answer was checked (`admission::validation::checked_cell_status`).
    pub checked: bool,
    pub warm_ns: u64,
    pub hot_ns: Vec<u64>,
    pub median_ns: u64,
    /// The runner's full cell record (comparison details, dispatch, usage).
    pub record: Value,
    /// The host's load averages when the cell's lease was taken (absent in records written before they were kept, and
    /// where a comparison records them per pair).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_average: Option<LoadAverage>,
}

impl CellTiming {
    /// The cell's status for the score: finished when its answers were checked and every call (warm and hot) ended
    /// within `call_limit_ns` (when given; a call the watchdog let finish just past the limit is over it), unchecked
    /// when every call ended within the limit but no answer was compared.
    pub fn status(&self, call_limit_ns: Option<u64>) -> CellStatus {
        let within = |ns: u64| call_limit_ns.is_none_or(|limit| ns <= limit);
        if !(within(self.warm_ns) && self.hot_ns.iter().all(|&ns| within(ns))) {
            return CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit };
        }
        match self.checked {
            true => CellStatus::Finished { median_ns: self.median_ns },
            false => CellStatus::Unchecked { median_ns: self.median_ns },
        }
    }

    /// Read the timing of `cell` from the runner's record; a record without its timings is a tool failure.
    fn from_record(cell: CellRequest<'_>, record: Value) -> Result<Self, AdmissionError> {
        let what = format!("cell {} at {} workers", cell.statement.name(), cell.workers);
        let number = |field: &str| record[field].as_u64().ok_or_else(|| AdmissionError::tool(format!("{what}: record without {field}")));
        let hot_ns: Vec<u64> = record["hot_wall_ns"].as_array().into_iter().flatten().filter_map(Value::as_u64).collect();
        if hot_ns.len() != cell.calls.saturating_sub(1) as usize {
            return Err(AdmissionError::tool(format!("{what}: {} hot calls recorded, {} expected", hot_ns.len(), cell.calls.saturating_sub(1))));
        }
        Ok(Self {
            template: cell.statement.template.clone(),
            variant: cell.statement.variant.clone(),
            binding: cell.statement.binding.clone(),
            workers: cell.workers,
            status: record["status"].as_str().unwrap_or_default().to_string(),
            checked: checked_cell_status(&record["status"]),
            warm_ns: number("warm_wall_ns")?,
            median_ns: number("median_hot_wall_ns")?,
            hot_ns,
            record,
            load_average: None,
        })
    }
}

/// A cell whose call did not finish: the stop (or child failure) as the worker reported it, and the calls before it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct UnfinishedCell {
    pub template: String,
    pub variant: Option<VariantOf>,
    pub binding: String,
    pub workers: usize,
    pub reason: UnfinishedReason,
    /// The worker's report: the stopped call (statement, repetition, elapsed time, limit, memory) or the child failure.
    pub unfinished: Unfinished,
    /// The calls that finished before the stop (the first is the warm call).
    pub warm_ns: Option<u64>,
    pub hot_ns: Vec<u64>,
    /// The runner's full cell record.
    pub record: Value,
    /// The host's load averages when the cell's lease was taken (see [`CellTiming::load_average`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_average: Option<LoadAverage>,
}

impl UnfinishedCell {
    /// The cell's state under a runner whose call limit is `call_limit_ns`: above the cliff limit when its call was
    /// stopped at the cell's own lower limit (its stop limit, module documentation); else unfinished with its reason.
    pub fn status(&self, call_limit_ns: u64) -> CellStatus {
        match &self.unfinished {
            Unfinished::OverTimeLimit(stopped) if stopped.limit < call_limit_ns => CellStatus::AboveBound { bound_ns: stopped.limit },
            _ => CellStatus::Unfinished { reason: self.reason },
        }
    }

    fn from_record(cell: CellRequest<'_>, record: Value) -> Result<Self, AdmissionError> {
        let unfinished: Unfinished = serde_json::from_value(record["unfinished"].clone())
            .map_err(|e| AdmissionError::tool(format!("cell {} at {} workers: unreadable unfinished record: {e}", cell.statement.name(), cell.workers)))?;
        Ok(Self {
            template: cell.statement.template.clone(),
            variant: cell.statement.variant.clone(),
            binding: cell.statement.binding.clone(),
            workers: cell.workers,
            reason: unfinished.reason(),
            unfinished,
            warm_ns: record["warm_wall_ns"].as_u64(),
            hot_ns: record["hot_wall_ns"].as_array().into_iter().flatten().filter_map(Value::as_u64).collect(),
            record,
            load_average: None,
        })
    }
}

/// One cell's record as read: timed (every call ended), or unfinished.
#[derive(Clone, Debug, PartialEq)]
pub enum CellRecord {
    Timed(CellTiming),
    Unfinished(UnfinishedCell),
}

/// Read the runner's record of `cell`: [`CellRecord::Unfinished`] when it carries `unfinished`, else its timings (a
/// record without them is a tool failure).
pub fn read_cell(cell: CellRequest<'_>, record: Value) -> Result<CellRecord, AdmissionError> {
    match record.get("unfinished").is_some_and(|u| !u.is_null()) {
        true => UnfinishedCell::from_record(cell, record).map(CellRecord::Unfinished),
        false => CellTiming::from_record(cell, record).map(CellRecord::Timed),
    }
}

impl CellRecord {
    /// The cell's state when it did not finish in this record: a stopped child (above the cliff limit when stopped
    /// below `call_limit_ns`, [`UnfinishedCell::status`]), or a call past `call_limit_ns` that the watchdog let finish
    /// (module documentation, unfinished cells); `None` when it finished (or is unchecked).
    pub fn unfinished(&self, call_limit_ns: u64) -> Option<CellStatus> {
        match self {
            CellRecord::Unfinished(cell) => Some(cell.status(call_limit_ns)),
            CellRecord::Timed(timing) => Some(timing.status(Some(call_limit_ns))).filter(|s| matches!(s, CellStatus::Unfinished { .. })),
        }
    }
}

/// The calls of each child of a cell in two children (module documentation): with at least two hot calls, two
/// children, the first with 1 warm call and the smaller half of the hot calls (so that a cell whose hot call is above
/// its cliff limit can end after it, [`CliffLimits`]), the second with 1 warm call and the rest; with one hot call, one
/// child with every call.
pub fn child_calls(calls: u32) -> Vec<u32> {
    let hot = calls.saturating_sub(1);
    if hot >= 2 { vec![1 + hot / 2, 1 + hot.div_ceil(2)] } else { vec![calls] }
}

/// One cell from its children's records, in run order (module documentation): the unfinished child's record when one did
/// not finish (no child runs after it); else one timing whose hot calls are every child's, its median the middle of them
/// (`ordered[len / 2]`, as one child's), its warm call the first child's, its record every child's record. `None`
/// without a record.
pub fn merge_children(records: Vec<CellRecord>) -> Option<CellRecord> {
    if records.len() <= 1 {
        return records.into_iter().next();
    }
    if let Some(stopped) = records.iter().find(|r| matches!(r, CellRecord::Unfinished(_))) {
        return Some(stopped.clone());
    }
    let timings: Vec<CellTiming> = records.into_iter().filter_map(|r| match r {
        CellRecord::Timed(timing) => Some(timing),
        CellRecord::Unfinished(_) => None,
    }).collect();
    let mut cell = timings.first()?.clone();
    cell.hot_ns = timings.iter().flat_map(|t| t.hot_ns.iter().copied()).collect();
    let mut ordered = cell.hot_ns.clone();
    ordered.sort_unstable();
    cell.median_ns = ordered.get(ordered.len() / 2).copied().unwrap_or(cell.median_ns);
    cell.checked = timings.iter().all(|t| t.checked);
    cell.record = serde_json::json!({"children":timings.iter().map(|t| t.record.clone()).collect::<Vec<_>>()});
    Some(CellRecord::Timed(cell))
}

/// The cliff limits as the records of a timing state them ([`CliffLimits`]).
pub const CLIFF_LIMITS_RULE: &str = "the cliff limits: every hot call of a cell is stopped at the cell's stop limit, the larger of 10 s and its cliff limit (the larger of 1 s and 10 times the cell's target, the faster baseline's time there), when that is below the call limit, and the cell is then above the cliff limit; the warm call of a child is stopped at the call limit (template kind); when the hot call of a side's first child (1 warm and 1 hot call) is above the cliff limit, the side runs no second child there and the cell's time is that one hot call (its record says 1 hot call); every other cell takes the median of 3 hot calls";

/// The cliff limits of a timing's cells (module documentation; `super::cell`): each
/// cell's cliff limit and stop limit by `(statement, binding, workers)`, from its target. A cell without a target (0)
/// has neither: it keeps the runner's call limit and every call. The default has none at all.
///
/// The step judges a cell by its time, the median hot call (`super::cell::TargetedCell::is_cliff`); the stop limit
/// (at least 10 s) applies to the hot calls, and the first call of a fresh process (the warm call, which maps the storage
/// and is in no cell time) keeps the call limit (module documentation); a first hot call above the cliff limit ends the
/// cell: its one hot call is its time, and it is a cliff cell.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CliffLimits {
    /// `(cliff limit, stop limit)` by cell.
    limits: BTreeMap<(String, String, usize), (u64, u64)>,
}

impl CliffLimits {
    /// The limits of every cell with a target (`target_ns`, the faster baseline's time) by `(statement, binding,
    /// workers)`.
    pub fn of_targets<'a>(targets: impl IntoIterator<Item = (&'a (String, String, usize), u64)>) -> CliffLimits {
        let limits = targets.into_iter().filter_map(|(cell, target)| Some((cell.clone(), (super::cell::cliff_limit_ns(target), super::cell::stop_limit_ns(target)?)))).collect();
        CliffLimits { limits }
    }

    fn of(&self, statement: &TimedStatement, workers: usize) -> Option<(u64, u64)> {
        self.limits.get(&(statement.template.clone(), statement.binding.clone(), workers)).copied()
    }

    /// The cliff limit of `statement`'s cell at `workers` workers, when it has a target.
    pub fn cliff(&self, statement: &TimedStatement, workers: usize) -> Option<u64> {
        self.of(statement, workers).map(|(cliff, _)| cliff)
    }

    /// The stop limit of `statement`'s cell at `workers` workers (each call's own limit), when it has a target.
    pub fn stop(&self, statement: &TimedStatement, workers: usize) -> Option<u64> {
        self.of(statement, workers).map(|(_, stop)| stop)
    }

    /// Whether a side whose first child of the cell recorded `first` ends the cell there: a timed child with a hot call
    /// above the cell's cliff limit.
    pub fn ends_cell(&self, statement: &TimedStatement, workers: usize, first: &CellRecord) -> bool {
        let Some(cliff) = self.cliff(statement, workers) else { return false };
        matches!(first, CellRecord::Timed(t) if t.hot_ns.iter().any(|&ns| ns > cliff))
    }
}

/// One cell whose runner returned an error (a failed or bounded child, an answer the saved answers do not allow, an
/// unequal echo, a missing input), with that error's failure class and message.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct FailedCell {
    pub template: String,
    pub variant: Option<VariantOf>,
    pub binding: String,
    pub workers: usize,
    pub class: String,
    pub error: String,
    /// The host's load averages when the cell's lease was taken.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_average: Option<LoadAverage>,
}

/// The host's load averages (`/proc/loadavg`): 1, 5 and 15 minutes, and the raw line (descriptive; recorded with
/// every timing, as the work rules require).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LoadAverage {
    pub one_minute: f64,
    pub five_minutes: f64,
    pub fifteen_minutes: f64,
    pub line: String,
}

/// The load averages of this host now, or `None` when `/proc/loadavg` is unreadable.
pub fn read_load_average() -> Option<LoadAverage> {
    parse_load_average(&std::fs::read_to_string("/proc/loadavg").ok()?)
}

/// The load averages of a `/proc/loadavg` line.
pub fn parse_load_average(line: &str) -> Option<LoadAverage> {
    let mut words = line.split_whitespace();
    let mut next = || words.next()?.parse::<f64>().ok();
    Some(LoadAverage { one_minute: next()?, five_minutes: next()?, fifteen_minutes: next()?, line: line.trim().to_string() })
}

/// The cells of one version timed alone ([`time_cells`]), in run order (statement, then worker count).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TimedCells {
    pub cells: Vec<CellTiming>,
    /// Cells whose runner failed (recording failures only).
    pub failed: Vec<FailedCell>,
    /// Cells whose call did not finish (recording failures only).
    pub unfinished: Vec<UnfinishedCell>,
}

/// How [`time_cells`] runs each cell of a version timed alone.
#[derive(Clone, Copy, Debug)]
pub enum CellPlan<'a> {
    /// `calls` calls (the first warm) in one child; with `bounds` (a version timed for information), each hot call stopped
    /// at the cell's stop limit where it has one ([`CliffLimits::stop`], module documentation), else at the runner's limit.
    OneChild { calls: u32, bounds: Option<&'a CliffLimits> },
    /// `calls` calls in two children as one side of a race runs them (module documentation, a cell in two children),
    /// each hot call stopped at the cell's stop limit under `limits`: the second not run when the first did not finish (a
    /// call past `call_limit_ns`, or stopped) or ends the cell ([`CliffLimits::ends_cell`]).
    AsRaceSide { calls: u32, call_limit_ns: u64, limits: &'a CliffLimits },
}

impl CellPlan<'_> {
    fn calls(&self) -> u32 {
        match self {
            CellPlan::OneChild { calls, .. } | CellPlan::AsRaceSide { calls, .. } => *calls,
        }
    }
}

/// One cell of `statement` at `workers` workers by `plan` (evidence under `dir`; with two children `dir/child-1` and
/// `dir/child-2`): its record (the children's merged), or the runner's error of a child (inner `Err`); a record without
/// its timings is the outer error.
fn run_planned(runner: &(impl CellRunner + ?Sized), plan: CellPlan<'_>, statement: &TimedStatement, workers: usize, dir: &Path) -> Result<Result<CellRecord, AdmissionError>, AdmissionError> {
    let (splits, call_limit_ns) = match plan {
        CellPlan::OneChild { calls, bounds } => (vec![calls], bounds.and_then(|b| b.stop(statement, workers))),
        CellPlan::AsRaceSide { calls, limits, .. } => (child_calls(calls), limits.stop(statement, workers)),
    };
    let mut records = vec![];
    for (k, &calls) in splits.iter().enumerate() {
        if let (CellPlan::AsRaceSide { call_limit_ns, limits, .. }, Some(first)) = (plan, records.first()) {
            if records.iter().any(|r: &CellRecord| r.unfinished(call_limit_ns).is_some()) || limits.ends_cell(statement, workers, first) {
                break;
            }
        }
        let cell = CellRequest { statement, workers, calls, call_limit_ns };
        let work = if splits.len() == 1 { dir.to_path_buf() } else { dir.join(format!("child-{}", k + 1)) };
        match runner.run_cell(cell, &work) {
            Ok(record) => records.push(read_cell(cell, record)?),
            Err(error) => return Ok(Err(error)),
        }
    }
    merge_children(records).map(Ok).ok_or_else(|| AdmissionError::tool(format!("cell {} at {workers} workers: no child ran", statement.name())))
}

/// Run `statements` at every count of `workers` by `plan` (one child per cell, or two as one side of a race), each cell
/// under [`cell_directory`] holding the timing lease. Recording failures (`record_failures`), a cell whose runner fails
/// is kept in [`TimedCells::failed`], an unfinished cell in [`TimedCells::unfinished`], and the timing goes on;
/// otherwise the first failing or unfinished cell ends it with its error (an unfinished cell as an
/// `execution_failure` naming its reason). A failed timing lease or a record without its timings always ends it.
pub fn time_cells<Lease>(
    runner: &(impl CellRunner + ?Sized),
    statements: &[TimedStatement],
    workers: &[usize],
    plan: CellPlan<'_>,
    work: &Path,
    timing_lease: impl Fn() -> Result<Lease, String>,
    record_failures: bool,
) -> Result<TimedCells, AdmissionError> {
    let calls = plan.calls();
    if calls < 2 {
        return Err(AdmissionError::tool(format!("a timed cell needs a warm and at least one hot call, not {calls} calls")));
    }
    let mut timed = TimedCells::default();
    for statement in statements {
        for &w in workers {
            let dir = cell_directory(work, statements, statement, w);
            let (result, load_average) = {
                let _lease = timing_lease().map_err(AdmissionError::tool)?;
                let load_average = read_load_average();
                (run_planned(runner, plan, statement, w, &dir)?, load_average)
            };
            match result {
                Ok(record) => match record {
                    CellRecord::Timed(timing) => timed.cells.push(CellTiming { load_average, ..timing }),
                    CellRecord::Unfinished(stopped) if record_failures => timed.unfinished.push(UnfinishedCell { load_average, ..stopped }),
                    CellRecord::Unfinished(stopped) => {
                        return Err(AdmissionError::execution(format!("cell {} at {w} workers did not finish ({:?}); evidence {}", statement.name(), stopped.reason, dir.display())));
                    }
                },
                Err(e) if record_failures => timed.failed.push(FailedCell {
                    template: statement.template.clone(),
                    variant: statement.variant.clone(),
                    binding: statement.binding.clone(),
                    workers: w,
                    class: e.class.to_string(),
                    error: e.message,
                    load_average,
                }),
                Err(e) => return Err(e),
            }
        }
    }
    Ok(timed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_average_parses() {
        let load = parse_load_average("7.83 9.96 10.91 7/37349 507601\n").unwrap();
        assert_eq!((load.one_minute, load.five_minutes, load.fifteen_minutes), (7.83, 9.96, 10.91));
        assert_eq!(load.line, "7.83 9.96 10.91 7/37349 507601");
        assert!(parse_load_average("x 1 2").is_none());
        assert!(read_load_average().is_some(), "this host has /proc/loadavg");
    }

    /// A version timed alone (module documentation, the unfinished-cell rule): every cell runs once, an unfinished cell
    /// is recorded with its reason and the calls before its stop, and the timing goes on with the next cell; a failing
    /// cell is kept in `failed` when recording failures. Each cell holds the lease alone.
    #[test]
    fn a_version_timed_alone_runs_each_cell_once_and_records_an_unfinished_one() {
        use std::cell::RefCell;
        struct Scripted {
            runs: RefCell<Vec<String>>,
        }
        impl CellRunner for Scripted {
            fn run_cell(&self, cell: CellRequest<'_>, _work: &Path) -> Result<Value, AdmissionError> {
                self.runs.borrow_mut().push(format!("{} w{}", cell.statement.binding, cell.workers));
                let ms = 1_000_000u64;
                Ok(match (cell.statement.binding.as_str(), cell.workers) {
                    // The second call (the first hot one) reached the limit: the warm call before it is kept.
                    ("v0", 32) => serde_json::json!({"status":"unfinished","warm_wall_ns":9 * ms,"hot_wall_ns":[],"median_hot_wall_ns":null,
                        "unfinished":{"reason":"over_time_limit","statement":0,"workers":32,"repetition":1,"elapsed_ns":60_000 * ms,"limit":60_000 * ms,"anon_bytes":null,"peak_anon_bytes":null}}),
                    ("v1", 1) => return Err(AdmissionError::execution("rows disagree with the saved answers")),
                    _ => serde_json::json!({"status":"saved_answers_agree","warm_wall_ns":5 * ms,"hot_wall_ns":[4 * ms, 3 * ms, 5 * ms],"median_hot_wall_ns":4 * ms}),
                })
            }
        }
        let at = |binding: &str| TimedStatement { template: "Q18".into(), variant: None, binding: binding.into(), ast: vec![] };
        let statements = [at("v0"), at("v1")];
        let runner = Scripted { runs: RefCell::new(vec![]) };
        let leases = RefCell::new(0u32);
        let timed = time_cells(&runner, &statements, &[1, 32], CellPlan::OneChild { calls: 4, bounds: None }, Path::new("w"), || {
            *leases.borrow_mut() += 1;
            Ok::<_, String>(())
        }, true).unwrap();
        assert_eq!(*runner.runs.borrow(), ["v0 w1", "v0 w32", "v1 w1", "v1 w32"], "every cell once, in order");
        assert_eq!(*leases.borrow(), 4, "one lease per cell");
        assert_eq!(timed.cells.iter().map(|c| format!("{} w{}", c.binding, c.workers)).collect::<Vec<_>>(), ["v0 w1", "v1 w32"]);
        let stopped = &timed.unfinished[0];
        assert_eq!((stopped.binding.as_str(), stopped.workers, stopped.reason, stopped.warm_ns, stopped.hot_ns.len()), ("v0", 32, UnfinishedReason::OverTimeLimit, Some(9_000_000), 0));
        assert_eq!((timed.failed[0].binding.as_str(), timed.failed[0].workers), ("v1", 1));
        // Without recording failures, the unfinished cell ends the timing there: no later cell runs.
        let runner = Scripted { runs: RefCell::new(vec![]) };
        let error = time_cells(&runner, &statements, &[1, 32], CellPlan::OneChild { calls: 4, bounds: None }, Path::new("w"), || Ok::<_, String>(()), false).unwrap_err();
        assert!(error.message.contains("v0") || error.message.contains("Q18"), "{error}");
        assert_eq!(*runner.runs.borrow(), ["v0 w1", "v0 w32"]);
    }

    /// A cell in two children (one side of a race, and a version timed alone as a race side): 1 warm + 3 hot calls are
    /// split 2 + 3 (the first child the smaller half); `merge_children` keeps every child's hot call and their median.
    #[test]
    fn a_cell_in_two_children_runs_the_smaller_half_first() {
        assert_eq!((child_calls(4), child_calls(2), child_calls(6)), (vec![2, 3], vec![2], vec![3, 4]));
        let statement = TimedStatement { template: "Q21".into(), variant: None, binding: "n1".into(), ast: vec![] };
        let timed = |calls: u32, warm: u64, hot: Vec<u64>| {
            let median = { let mut h = hot.clone(); h.sort_unstable(); h[h.len() / 2] };
            read_cell(CellRequest::new(&statement, 1, calls), serde_json::json!({"status":"saved_answers_agree","warm_wall_ns":warm,"hot_wall_ns":hot,"median_hot_wall_ns":median})).unwrap()
        };
        let merged = merge_children(vec![timed(2, 9, vec![5]), timed(3, 8, vec![7, 3])]).unwrap();
        let CellRecord::Timed(cell) = merged else { panic!("timed") };
        assert_eq!((cell.warm_ns, cell.hot_ns, cell.median_ns, cell.record["children"].as_array().map(Vec::len)), (9, vec![5, 7, 3], 5, Some(2)));
    }

    /// The cliff limits on recorded numbers. Q21, a submission on its case `nations`, binding n1 at 1 worker: target
    /// 151.975 ms, warm 42.263 s and hot 42.183 s: each call is stopped at the stop limit (10 s here), the cell is
    /// above the cliff limit and no further call runs. A first hot call above the cliff limit (2 s against 1 s) ends
    /// the cell after its first child: its time is that one hot call. Q15 at 64 workers (target 140 ms, cliff limit
    /// 1.4 s): a warm call of 2.3 s and hot calls of 0.1 s run both children (the warm call is in no cell time and
    /// keeps the call limit). A cell near its target (the n1 calls with a target of 30 s: limits 300 s) and a fast cell
    /// run both children. A cell without a target keeps the runner's limit.
    #[test]
    fn a_call_stops_at_the_stop_limit_and_a_hot_call_above_the_cliff_limit_ends_the_cell() {
        use std::cell::RefCell;
        use super::super::cell::{STOP_FLOOR_NS, cliff_limit_ns};
        let key = |binding: &str, workers: usize| ("Q21".to_string(), binding.to_string(), workers);
        let at = |binding: &str| TimedStatement { template: "Q21".into(), variant: None, binding: binding.into(), ast: vec![] };
        let targets = [(key("n1", 1), 151_975_000u64), (key("cliff", 1), 100_000_000), (key("warm", 1), 140_000_000), (key("near", 1), 30_000_000_000), (key("fast", 1), 100_000_000), (key("none", 1), 0)];
        let limits = CliffLimits::of_targets(targets.iter().map(|(k, t)| (k, *t)));
        assert_eq!((limits.stop(&at("n1"), 1), limits.cliff(&at("n1"), 1), limits.stop(&at("near"), 1), limits.stop(&at("none"), 1), limits.stop(&at("n1"), 32)),
            (Some(STOP_FLOOR_NS), Some(cliff_limit_ns(151_975_000)), Some(300_000_000_000), None, None));
        /// Each call of a child the canned time of its binding, `(warm, hot)`, stopped as the worker's watchdog stops
        /// it: the warm call at the runner's limit, a hot call at the cell's own limit.
        struct Recorded {
            runs: RefCell<Vec<(String, Option<u64>)>>,
        }
        impl CellRunner for Recorded {
            fn run_cell(&self, cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
                self.runs.borrow_mut().push((format!("{} {}", cell.statement.binding, work.file_name().unwrap().to_string_lossy()), cell.call_limit_ns));
                let (warm, hot): (u64, u64) = match cell.statement.binding.as_str() {
                    "n1" | "near" => (42_263_262_340, 42_182_543_813),
                    "cliff" => (500_000_000, 2_000_000_000),
                    "warm" => (2_316_000_000, 100_000_000),
                    _ => (200_000_000, 50_000_000),
                };
                let stop = |repetition: u64, limit: u64| serde_json::json!({"status":"unfinished","warm_wall_ns":(repetition > 0).then_some(warm),"hot_wall_ns":[],"median_hot_wall_ns":null,
                    "unfinished":{"reason":"over_time_limit","statement":0,"workers":1,"repetition":repetition,"elapsed_ns":limit,"limit":limit,"anon_bytes":null,"peak_anon_bytes":null}});
                if warm > 60_000_000_000 {
                    return Ok(stop(0, 60_000_000_000));
                }
                if hot > cell.limit_under(60_000_000_000) {
                    return Ok(stop(1, cell.limit_under(60_000_000_000)));
                }
                Ok(serde_json::json!({"status":"saved_answers_agree","warm_wall_ns":warm,"hot_wall_ns":vec![hot; cell.calls as usize - 1],"median_hot_wall_ns":hot}))
            }
        }
        let statements = ["n1", "cliff", "warm", "near", "fast", "none"].map(at);
        let runner = Recorded { runs: RefCell::new(vec![]) };
        let plan = CellPlan::AsRaceSide { calls: 4, call_limit_ns: 60_000_000_000, limits: &limits };
        let timed = time_cells(&runner, &statements, &[1], plan, Path::new("w"), || Ok::<_, String>(()), true).unwrap();
        let runs: Vec<String> = runner.runs.borrow().iter().map(|(r, _)| r.clone()).collect();
        assert_eq!(runs, ["n1 child-1", "cliff child-1", "warm child-1", "warm child-2", "near child-1", "near child-2", "fast child-1", "fast child-2", "none child-1", "none child-2"],
            "a stopped cell and a cliff cell end after their first child; the others run both");
        assert_eq!((runner.runs.borrow()[0].1, runner.runs.borrow()[4].1, runner.runs.borrow()[8].1), (Some(STOP_FLOOR_NS), Some(300_000_000_000), None), "each call's own limit");
        assert_eq!(timed.unfinished.iter().map(|c| (c.binding.as_str(), c.status(60_000_000_000))).collect::<Vec<_>>(), [("n1", CellStatus::AboveBound { bound_ns: STOP_FLOOR_NS })],
            "stopped below the call limit: above the cliff limit");
        let hot: Vec<(String, usize, u64)> = timed.cells.iter().map(|c| (c.binding.clone(), c.hot_ns.len(), c.median_ns)).collect();
        assert_eq!(hot[0], ("cliff".to_string(), 1, 2_000_000_000), "the cliff cell's time is its one hot call");
        assert_eq!(hot[1], ("warm".to_string(), 3, 100_000_000), "a slow warm call alone decides nothing");
        assert!(hot[2..].iter().all(|(_, n, _)| *n == 3), "{hot:?}");
    }

    /// The cold-call rule (for example a warm call of Q06 at 1 worker that took 74.8 s and read 4.52 GB from the
    /// device, then hot calls of 2.44–2.61 s): a child whose call passed the limit while it read at least 64 MiB from
    /// the device runs once more in a fresh child, whose record is the cell's (the first kept under `cold_retry`); a
    /// stop without device reads (a slow cell from memory), with the compiled code's few pages (1.4 MB), or a finished
    /// cell with a cold warm call within the limit runs once; a second cold child is not run again. Each attempt takes
    /// the lease of its own.
    #[test]
    fn a_cold_call_past_the_limit_does_not_decide_the_cell() {
        use std::cell::RefCell;
        let ms = 1_000_000u64;
        let stopped = |read_bytes: Option<u64>| serde_json::json!({"status":"unfinished","warm_wall_ns":null,"hot_wall_ns":[],"median_hot_wall_ns":null,
            "unfinished":{"reason":"over_time_limit","statement":0,"workers":1,"repetition":0,"elapsed_ns":60_000 * ms,"limit":60_000 * ms,"anon_bytes":null,"peak_anon_bytes":null,"read_bytes":read_bytes}});
        let finished = |warm: u64, reads: [u64; 4]| serde_json::json!({"status":"saved_answers_agree","warm_wall_ns":warm,"hot_wall_ns":[2_614 * ms, 2_445 * ms, 2_436 * ms],
            "median_hot_wall_ns":2_445 * ms,"process_io":{"read_bytes":reads[3],"read_bytes_per_call":reads}});
        struct Scripted {
            records: RefCell<Vec<Value>>,
            runs: RefCell<Vec<String>>,
        }
        impl CellRunner for Scripted {
            fn run_cell(&self, _cell: CellRequest<'_>, work: &Path) -> Result<Value, AdmissionError> {
                self.runs.borrow_mut().push(work.display().to_string());
                Ok(self.records.borrow_mut().remove(0))
            }
        }
        let statement = TimedStatement { template: "Q06".into(), variant: None, binding: "v0".into(), ast: vec![] };
        let cell = CellRequest::new(&statement, 1, 4);
        let run = |records: Vec<Value>| {
            let runner = Scripted { records: RefCell::new(records), runs: RefCell::new(vec![]) };
            let record = ColdRetry { runner: &runner, call_limit_ns: 60_000 * ms }.run_cell(cell, Path::new("w/child-1")).unwrap();
            (record, runner.runs.into_inner())
        };
        let cold = 4_520_591_360;
        let (record, runs) = run(vec![stopped(Some(cold)), finished(9_000 * ms, [0; 4])]);
        assert_eq!(runs, ["w/child-1", "w/child-1-again"], "a cold stop runs the cell once more");
        assert_eq!((record["status"].as_str(), record["cold_retry"]["read_bytes"].as_u64(), record["cold_retry"]["call"].as_u64()), (Some("saved_answers_agree"), Some(cold), Some(0)), "{record}");
        assert_eq!(record["cold_retry"]["first"]["unfinished"]["reason"], "over_time_limit");
        let (record, runs) = run(vec![finished(74_781 * ms, [cold, 0, 0, 0]), finished(9_000 * ms, [0; 4])]);
        assert_eq!((runs.len(), record["warm_wall_ns"].as_u64()), (2, Some(9_000 * ms)), "a finished warm call past the limit that read from the device");
        for (first, why) in [(stopped(Some(0)), "a stop from memory"), (stopped(Some(1_404_928)), "the code's pages only"), (stopped(None), "an older worker's stop"),
            (finished(24_861 * ms, [3_174_000_000, 0, 0, 0]), "a cold warm call within the limit")] {
            let (record, runs) = run(vec![first.clone()]);
            assert_eq!((runs.len(), record), (1, first), "{why}: one child");
        }
        let (record, runs) = run(vec![stopped(Some(cold)), stopped(Some(cold))]);
        assert_eq!((runs.len(), record["unfinished"]["reason"].as_str()), (2, Some("over_time_limit")), "the second outcome stands, cold or not");
        assert_eq!(cold_call(&stopped(Some(cold)), 60_000 * ms, 60_000 * ms), Some((0, cold)));
        // A cold warm call of 24.9 s is judged against the warm call's limit (the call limit), not a hot call's 10 s.
        let warm_cold = finished(24_861 * ms, [3_174_000_000, 0, 0, 0]);
        assert_eq!((cold_call(&warm_cold, 60_000 * ms, 10_000 * ms), cold_call(&warm_cold, 10_000 * ms, 10_000 * ms)), (None, Some((0, 3_174_000_000))));
    }

    /// A version timed for information (without stop limits a slow version runs every case cell to the call limit):
    /// each cell's calls are stopped at its stop limit, the larger of 10 s and its cliff limit, given to the runner as
    /// the cell's own call limit; a cell without a target keeps the runner's limit, and so does every plan without
    /// bounds.
    #[test]
    fn a_cell_timed_for_information_is_stopped_at_its_stop_limit() {
        use std::cell::RefCell;
        struct Limits {
            seen: RefCell<Vec<(String, Option<u64>)>>,
        }
        impl CellRunner for Limits {
            fn run_cell(&self, cell: CellRequest<'_>, _work: &Path) -> Result<Value, AdmissionError> {
                self.seen.borrow_mut().push((cell.statement.binding.clone(), cell.call_limit_ns));
                Ok(serde_json::json!({"status":"saved_answers_agree","warm_wall_ns":5,"hot_wall_ns":[4],"median_hot_wall_ns":4}))
            }
        }
        let key = |binding: &str| ("Q10".to_string(), binding.to_string(), 1usize);
        let targets = [(key("a0"), 242_000_000u64), (key("big"), 3_000_000_000), (key("none"), 0)];
        let limits = CliffLimits::of_targets(targets.iter().map(|(k, t)| (k, *t)));
        let at = |binding: &str| TimedStatement { template: "Q10".into(), variant: None, binding: binding.into(), ast: vec![] };
        let statements = [at("a0"), at("big"), at("none")];
        let runner = Limits { seen: RefCell::new(vec![]) };
        time_cells(&runner, &statements, &[1], CellPlan::OneChild { calls: 2, bounds: Some(&limits) }, Path::new("w"), || Ok::<_, String>(()), true).unwrap();
        assert_eq!(*runner.seen.borrow(), [("a0".to_string(), Some(super::super::cell::STOP_FLOOR_NS)), ("big".to_string(), Some(30_000_000_000)), ("none".to_string(), None)]);
        assert_eq!(CellRequest { call_limit_ns: Some(30_000_000_000), ..CellRequest::new(&statements[1], 1, 2) }.limit_under(20_000_000_000), 20_000_000_000, "never above the runner's");
        let runner = Limits { seen: RefCell::new(vec![]) };
        time_cells(&runner, &statements, &[1], CellPlan::OneChild { calls: 2, bounds: None }, Path::new("w"), || Ok::<_, String>(()), true).unwrap();
        assert!(runner.seen.borrow().iter().all(|(_, limit)| limit.is_none()));
    }

    /// A statement's evidence directory: by name and worker count when the timing has one binding, and by binding too
    /// when it has several.
    #[test]
    fn cell_directories_name_the_binding_only_when_there_are_several() {
        let at = |binding: &str| TimedStatement { template: "Q18".into(), variant: None, binding: binding.into(), ast: vec![] };
        let one = [at("v0"), TimedStatement { template: "Q01".into(), ..at("v0") }];
        assert_eq!(cell_directory(Path::new("w"), &one, &one[0], 4), PathBuf::from("w/Q18/w4"));
        let several = [at("v0"), at("v1")];
        assert_eq!(cell_directory(Path::new("w"), &several, &several[1], 4), PathBuf::from("w/Q18/v1/w4"));
    }
}
