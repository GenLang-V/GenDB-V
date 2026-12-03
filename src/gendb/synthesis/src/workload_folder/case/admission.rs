//! `gendb case check`: a case admitted on facts only, and its baselines.
//!
//! A case at one of its scales (`case`, or `trial` before the case-size build) is admitted when all of these hold;
//! each failed fact is a named refusal that says what failed, and the record `check-<scale>.json` lists every one:
//! 1. **Built by GenDB** (`case_not_built`, `case_data_changed`): the data is the output of `gendb case build` (its
//!    `MANIFEST.json` and build record exist) and its files' footers are those recorded at the build.
//! 2. **Schema** (`data_schema`): every file has exactly the declared columns, types and nullability.
//! 3. **Size** (`case_over_size`): its data size is within the size limit.
//! 4. **Declared constraints** (`constraint_violation`): every declared key, foreign key, CHECK and NOT NULL holds,
//!    tested with DuckDB (`data::constraint_validation`).
//! 5. **Statements** (`frontend_refusal`, `case_query_changed`, `case_new_query`): the frontend accepts each statement
//!    with its parameters and the declared constraints; a statement named like a workload query is that query, byte for
//!    byte; a new statement is refused in templates mode (template synthesis gets data cases and bindings only; new
//!    queries are for engine synthesis).
//! 6. **Bindings** (`case_bindings_missing`, `case_timing_binding_missing`, `case_binding_outside_domain`,
//!    `case_statement_unsupported`): every template has bindings (engine mode: the timing binding), every argument is
//!    an exact value inside its parameter's declared domain, and (engine mode) every binding encodes as an engine call.
//! 7. **Answerable** (`case_unanswerable`, `case_empty_answer`): DuckDB answers every statement at every binding within
//!    the call limit (`call_limit_seconds`, every call: warm, hot and untimed), and at least one binding of each
//!    statement with rows (a binding may have an empty answer, so that a case can show a
//!    path where no row qualifies; its cells are timed and compared like any other, the saved answer empty). DuckDB's
//!    answers are the case's saved answers. The helper runs every answer once before any timing and stops there when one
//!    fails or a statement has no answer with rows (nothing is timed, Umbra does not run); an answer or block of earlier
//!    arguments under the same binding name is done again. DuckDB runs with the baselines' protocol (`baselines/duckdb_baselines.py`:
//!    the settings that give PostgreSQL's meaning, keys declared, 1 warm + 3 hot calls per cell; engine mode times the
//!    timing binding, templates mode every binding); its store is removed afterwards.
//!
//! Nothing judges whether a case is likely, fair or interesting. Then, for an admitted case and unless left out,
//! **Umbra** (`baselines/umbra_baselines.py`): one load into a new store under the cases' directory, the saved timing
//! protocol, the store removed. Each session of the run has its own store while the host's memory holds one per
//! session ([`UmbraStore`]), so the Umbra loads of different sessions run beside each other; the timings stay one at a
//! time on the host (each helper's timing window). Umbra gives times only; where
//! it fails, crashes, does not finish or its row count differs from DuckDB's, DuckDB's time is the cell's target (after a
//! crash the helper starts a new server on the same store for the next cells; the record lists each crash). Umbra never
//! refuses a case. The record shows both systems' times per cell, the answers' sizes, the validation and the
//! generator's measurements. Both helpers time a call as GenDB times its own (one call, until the complete answer exists
//! in the engine's memory; decoding excluded): DuckDB until its result is materialized, Umbra by its server's own time
//! of the statement (the baselines' README).
//!
//! Both helpers take the host's leases themselves (`query::host_locks`, lock protocol [`LOCK_PROTOCOL`], which they are
//! given and must implement): their loads the long-work lease, their timed blocks one timing window per helper
//! with one cell per block. Each reports its waits; they count as this job's waits for the host by lock, and the phases
//! as its work (`query::time_ledger`). While a helper runs, it writes what it does now to a status file
//! (`status-<engine>.json`: waiting for which lock and its place in that queue, loading, answering, timing block k of
//! n), which the check copies into its job's live status (`query::job_status`), as it does its wait for its Umbra store
//! (so that a long wait never shows as "preparing … no wait").
//!
//! **Kept stores** (`CheckOptions::keep_stores`, a check at the case size in a session): DuckDB's store and Umbra's
//! store stay in the case's stores directory (`super::stores_dir`) after the check, and a later check of the same data
//! loads nothing again; each helper then runs only the bindings whose answer or timed block it does not have for the
//! same statement and arguments (DuckDB) or the same statement and thread count (Umbra). Without it, each
//! store is removed after its helper.
//!
//! The record also lists every fact with its outcome (`facts_checked`: passed, failed with its refusals, or not run
//! because an earlier fact failed) and the wall time of each phase of the check (`phases`: the constraint tests,
//! DuckDB's load and timing, Umbra's load and timing, the waits for the host, the queue for Umbra, and the rest), so
//! that a slow phase and its cause are visible.
//!
//! Trust: the facts are tests of these files by DuckDB, the frontend and host code, not proofs.

use super::{BUILD_FILE, CASE_SCALE, Case, DETERMINISM_FILE, Limits, TRIAL_SCALE, built_files, disk_view};
use crate::controller::records::now_unix_ms;
use crate::file_lock::FileLock;
use crate::query::host_locks::LOCK_PROTOCOL;
use crate::query::job_status;
use crate::query::time_ledger::{self, HostWait, Work};
use crate::workload_folder::data::constraint_validation::{refusal, validate};
use crate::workload_folder::data::constraints::Declared;
use crate::workload_folder::data::duckdb::DuckdbHelper;
use crate::workload_folder::data::MANIFEST_FILE;
use crate::workload_folder::requests::{RunContext, ScaleInputs, flat_preparation_request};
use crate::workload_folder::settings::{Goal, Mode, Settings};
use crate::workload_folder::{FolderError, WorkloadFolder, write_request, write_text};
use gendb_frontend::ast::Translation;
use gendb_frontend::engine_encode::encode_binding;
use gendb_frontend::params;
use gendb_frontend::parser::SqlParser;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

/// The baselines of a case, per scale (`baselines/<scale>/`).
pub const BASELINES_DIRECTORY: &str = "baselines";
/// The share of the host's memory that the Umbra stores of a run's case checks may use together.
const UMBRA_MEMORY_SHARE: f64 = 0.5;
/// A store's memory over its case's data size, as a bound: a case's store takes about 1.4 to 2.4 times its data on
/// disk, which the load server holds in its buffers.
const UMBRA_MEMORY_PER_DATA_BYTE: u64 = 3;

/// Where a case check runs Umbra: the lock that keeps one check at a time in the store, and the store's directory
/// (module documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmbraStore {
    pub lock: PathBuf,
    pub store: PathBuf,
}

impl UmbraStore {
    /// The store named `name` in the cases' directory `root` (`umbra-<name>.lock`, `umbra-store-<name>`).
    pub fn named(root: &Path, name: &str) -> Self {
        UmbraStore { lock: root.join(format!("umbra-{name}.lock")), store: root.join(format!("umbra-store-{name}")) }
    }

    /// The store of the session `key` among the run's `sessions`, in the cases' directory `root`, for cases of at most
    /// `data_bytes`: its own (`umbra-<key>.lock`, `umbra-store-<key>`) while one store per session fits the host's memory
    /// ([`stores_within_memory`]); else one of the stores that fit (`umbra-slot-<k>`), chosen by the session's key.
    pub fn of_session(root: &Path, key: &str, sessions: u64, data_bytes: u64) -> Self {
        let fit = stores_within_memory(data_bytes, host_memory_bytes());
        let name = if sessions <= fit {
            key.to_string()
        } else {
            let slot = key.bytes().fold(0u64, |hash, b| hash.wrapping_mul(31).wrapping_add(u64::from(b))) % fit;
            format!("slot-{slot}")
        };
        Self::named(root, &name)
    }
}

/// How many Umbra stores of cases of at most `data_bytes` fit [`UMBRA_MEMORY_SHARE`] of `memory_bytes` at
/// [`UMBRA_MEMORY_PER_DATA_BYTE`] each (at least one). The servers' memory caps (180g load, 144g timing: the saved
/// protocol) are limits, not reservations; this bound is on what the stores of cases within the size limit use.
pub fn stores_within_memory(data_bytes: u64, memory_bytes: u64) -> u64 {
    let per_store = data_bytes.saturating_mul(UMBRA_MEMORY_PER_DATA_BYTE).max(1);
    ((memory_bytes as f64 * UMBRA_MEMORY_SHARE) as u64 / per_store).max(1)
}

/// The host's memory (`/proc/meminfo` MemTotal; 0 when unreadable, which leaves one store).
fn host_memory_bytes() -> u64 {
    std::fs::read_to_string("/proc/meminfo").ok().and_then(|m| m.lines().find_map(|l| l.strip_prefix("MemTotal:").and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok())))
        .map_or(0, |kib| kib * 1024)
}
pub(super) const DUCKDB_BASELINES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines/duckdb_baselines.py");
const UMBRA_BASELINES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines/umbra_baselines.py");
/// What every check record means.
const MEANING: &str = "a case checked on facts only: built by GenDB, its schema, size, declared constraints, statements, bindings in their \
     declared domains and DuckDB answers within the call limit, at least one binding of each statement with rows; nothing judges whether the case is good. Tests by DuckDB, the frontend and host code, not proofs";

/// The record of a check at `scale` (`check-<scale>.json`).
pub fn check_file(case: &Case, scale: &str) -> PathBuf {
    case.root.join(format!("check-{scale}.json"))
}

/// The case folder read as a workload folder at `scale` with the workload's settings (mode, threads, timing binding,
/// call limit, goal), its own statements and data size.
pub fn case_folder(workload: &WorkloadFolder, case: &Case, scale: &str) -> Result<WorkloadFolder, FolderError> {
    let settings = Settings {
        scale: Some(scale.to_string()),
        scales: Some(vec![scale.to_string()]),
        queries: None,
        storage_budget_bytes: None,
        baselines: None,
        capture: None,
        start_from: None,
        members: None,
        name: Some(case.name().to_ascii_lowercase().chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()),
        ..workload.settings.clone()
    };
    WorkloadFolder::read(&case.root, settings)
}

/// One check's inputs.
pub struct CheckOptions {
    /// `case` or `trial`.
    pub scale: String,
    /// Also time Umbra (an admitted case only).
    pub umbra: bool,
    /// Where Umbra runs ([`UmbraStore`]): its lock (one Umbra run of the session at a time) and, without kept stores,
    /// its store.
    pub umbra_store: UmbraStore,
    /// Keep the loaded stores in this directory (module documentation): DuckDB's in `duckdb/`, Umbra's in `umbra/`.
    pub keep_stores: Option<PathBuf>,
}

/// The kept stores' places in a stores directory (`CheckOptions::keep_stores`): DuckDB's and Umbra's.
pub fn kept_duckdb_store(stores: &Path) -> PathBuf {
    stores.join("duckdb")
}
pub fn kept_umbra_store(stores: &Path) -> PathBuf {
    stores.join("umbra")
}

/// Check `case` of `workload` (module documentation); writes `check-<scale>.json` and returns it when the case is
/// admitted, else the refusal of its first failed fact (the record lists every one).
pub fn check(workload: &WorkloadFolder, case: &Case, options: &CheckOptions, parser: &SqlParser, helper: &DuckdbHelper, ctx: &RunContext) -> Result<Value, FolderError> {
    let started = std::time::Instant::now();
    let scale = options.scale.as_str();
    if case.retired().is_some() {
        return Err(FolderError::new("case_retired", format!("{} was retired", case.root.display())));
    }
    let limits = Limits::of(workload)?;
    let work = case.root.join("check-work");
    let mut refusals: Vec<FolderError> = vec![];
    let mut facts = serde_json::Map::new();
    let mut checked = FactsChecked::default();
    let folder = case_folder(workload, case, scale)?;
    // 1. Built by GenDB, unchanged since.
    if let Some(refused) = built_by_gendb(workload, case, scale) {
        refusals.push(refused);
    }
    checked.ran(FACT_BUILT, &refusals);
    // 2-4. Schema, size, declared constraints.
    let mut constraint_seconds = 0.0;
    match folder.check_data(scale) {
        Ok(()) => {
            facts.insert("schema".into(), json!("passed"));
            checked.ran(FACT_SCHEMA, &refusals);
            let size = folder.data_size(scale)?;
            facts.insert("size".into(), json!({"data_bytes": size.original_data_bytes, "measure": size.measure, "limit_bytes": limits.data_bytes, "limit_from": limits.data_bytes_from}));
            if size.original_data_bytes > limits.data_bytes {
                refusals.push(FolderError::new("case_over_size", format!("{} data bytes, above the size limit {}", size.original_data_bytes, limits.data_bytes)));
            }
            checked.ran(FACT_SIZE, &refusals);
            let declared = Declared::read(&folder, parser, &work.join("frontend"))?;
            let tested = std::time::Instant::now();
            let (validation, waited) = time_ledger::measure(|| validate(&folder, scale, &declared, helper, &work.join("constraints")));
            let validation = validation?;
            // The tests' own time: their helper's wait for the long-work lease is a wait (`time_ledger`), not a test.
            constraint_seconds = tested.elapsed().saturating_sub(waited.waited()).as_secs_f64();
            time_ledger::add_work(Work::Tested, Duration::from_secs_f64(constraint_seconds));
            let record = case.root.join(format!("constraints-{scale}.json"));
            write_text(&record, &(serde_json::to_string_pretty(&validation).expect("JSON values serialize") + "\n"))?;
            facts.insert("constraints".into(), json!({"status": validation["status"], "tests": validation["tests"].as_array().map_or(0, Vec::len), "record": record}));
            refusals.extend(refusal(&validation));
            checked.ran(FACT_CONSTRAINTS, &refusals);
        }
        Err(error) => {
            facts.insert("schema".into(), json!(error.to_string()));
            refusals.push(error);
            checked.ran(FACT_SCHEMA, &refusals);
            checked.not_run(&[FACT_SIZE, FACT_CONSTRAINTS], FACT_SCHEMA);
        }
    }
    // 5-6. Statements and bindings.
    let statements = statement_facts(workload, &folder, scale, parser, &work.join("frontend"));
    facts.insert("statements".into(), json!(folder.queries.iter().map(|q| &q.name).collect::<Vec<_>>()));
    refusals.extend(statements);
    checked.ran(FACT_STATEMENTS, &refusals);
    // 7. DuckDB answers every statement at every binding within the call limit, each statement at least once with rows (only on a case whose earlier facts hold).
    let baselines = case.root.join(BASELINES_DIRECTORY).join(scale);
    let mut duckdb = Value::Null;
    if refusals.is_empty() {
        let (answers, failed) = duckdb_answers(&folder, scale, &baselines, helper, ctx, options.keep_stores.as_deref())?;
        duckdb = answers.clone();
        facts.insert("answers".into(), answers);
        refusals.extend(failed);
        checked.ran(FACT_ANSWERS, &refusals);
    } else {
        checked.not_run(&[FACT_ANSWERS], "an earlier fact");
    }
    let umbra = match (refusals.is_empty(), options.umbra) {
        (true, true) => umbra_times(&options.umbra_store, options.keep_stores.as_deref(), &baselines, &folder, helper)?,
        (true, false) => json!({"status": "not_requested"}),
        (false, _) => json!({"status": "not_run", "reason": "the case is refused"}),
    };
    let _ = std::fs::remove_dir_all(&work);
    let generator = match scale {
        CASE_SCALE => read(&case.root.join(BUILD_FILE)).map(|b| json!({"measured": b["measured"], "data_bytes": b["data_bytes"], "tools": b["tools"], "source": b["source"]["sha256"], "seed": b["seed"]})),
        _ => read(&case.root.join(DETERMINISM_FILE)).map(|d| json!({"runs": d["runs"].as_array().map(|r| r.iter().map(|x| x["measured"].clone()).collect::<Vec<_>>()), "status": d["status"]})),
    };
    let status = if refusals.is_empty() { "admitted" } else { "refused" };
    let seconds = started.elapsed().as_secs_f64();
    let record = json!({"format": "gendb.case_check.v1", "status": status, "meaning": MEANING, "case": case.name(), "folder": case.root, "workload": workload.root,
        "scale": scale, "mode": format!("{:?}", workload.settings.mode()).to_lowercase(), "note": case.definition.note,
        "refusals": refusals.iter().map(ToString::to_string).collect::<Vec<_>>(), "facts": facts, "facts_checked": checked.facts,
        "phases": phases(seconds, constraint_seconds, &duckdb, &umbra), "umbra": umbra,
        "cells": cells(&baselines), "generator": generator, "disk": disk_view(case, &limits), "seconds": seconds, "at_unix_ms": now_unix_ms()});
    write_text(&check_file(case, scale), &(serde_json::to_string_pretty(&record).expect("JSON values serialize") + "\n"))?;
    match refusals.into_iter().next() {
        None => Ok(record),
        Some(first) => Err(FolderError::new(first.reason, format!("{} (all refusals: {})", first.detail, check_file(case, scale).display()))),
    }
}

fn read(path: &Path) -> Option<Value> {
    std::fs::read_to_string(path).ok().and_then(|t| serde_json::from_str(&t).ok())
}

/// The facts of a check (module documentation), as `facts_checked` names them.
const FACT_BUILT: &str = "built by GenDB, unchanged";
const FACT_SCHEMA: &str = "schema";
const FACT_SIZE: &str = "size within the limit";
const FACT_CONSTRAINTS: &str = "declared constraints (DuckDB)";
const FACT_STATEMENTS: &str = "statements and bindings";
const FACT_ANSWERS: &str = "DuckDB answers every binding within the call limit, and at least one with rows";

/// Every fact of a check with its outcome, in check order: `passed`, `failed` with the refusals its test added, or
/// `not_run` with the earlier fact that stopped it.
#[derive(Default)]
struct FactsChecked {
    facts: Vec<Value>,
    /// The refusals already attributed to an earlier fact.
    seen: usize,
}

impl FactsChecked {
    /// `fact` ran; `refusals` are the check's refusals so far (those after the earlier facts' are this fact's).
    fn ran(&mut self, fact: &str, refusals: &[FolderError]) {
        let own: Vec<String> = refusals[self.seen.min(refusals.len())..].iter().map(ToString::to_string).collect();
        self.seen = refusals.len();
        self.facts.push(json!({"fact": fact, "status": if own.is_empty() { "passed" } else { "failed" }, "refusals": own}));
    }

    /// `facts` did not run because `after` failed.
    fn not_run(&mut self, facts: &[&str], after: &str) {
        for fact in facts {
            self.facts.push(json!({"fact": fact, "status": "not_run", "reason": format!("not run: {after} failed")}));
        }
    }
}

/// The wall time of each phase of a check of `total` seconds (module documentation): the constraint tests
/// (`constraint_seconds`), DuckDB's load (its own time) and the rest of its helper (the timed blocks and the untimed
/// answers), Umbra's load (the store's creation, the load server and the load) and the rest of its helper (the timing
/// server and the timed blocks), both helpers' waits for the host's leases ([`HelperWaits`]: other timings and other
/// work's long jobs), the queue for the cases' one Umbra store (another check's Umbra run), and everything else (the
/// build check, schema, size, statements and bindings).
fn phases(total: f64, constraint_seconds: f64, duckdb: &Value, umbra: &Value) -> Value {
    let number = |v: &Value| v.as_f64().unwrap_or(0.0);
    let waits = |helper: &Value| HelperWaits::read(&helper["waits"]).total();
    let (duckdb_all, duckdb_load, duckdb_waits) = (number(&duckdb["seconds"]), number(&duckdb["load_seconds"]), waits(duckdb));
    let (umbra_all, umbra_load, umbra_waits, umbra_queue) = (number(&umbra["seconds"]), number(&umbra["load_seconds"]), waits(umbra), number(&umbra["queue_seconds"]));
    // The job's work by kind (`query::time_ledger`; the helpers' waits and the Umbra queue are counted where they end).
    let seconds = |s: f64| Duration::from_secs_f64(s.max(0.0));
    time_ledger::add_work(Work::Loaded, seconds(duckdb_load + umbra_load));
    time_ledger::add_work(Work::Timed, seconds(duckdb_all - duckdb_load - duckdb_waits) + seconds(umbra_all - umbra_load - umbra_waits));
    let round = |seconds: f64| (seconds.max(0.0) * 1000.0).round() / 1000.0;
    let rows = [
        ("constraint tests", constraint_seconds),
        ("DuckDB load", duckdb_load),
        ("DuckDB timing", duckdb_all - duckdb_load - duckdb_waits),
        ("Umbra load", umbra_load),
        ("Umbra timing", umbra_all - umbra_load - umbra_waits),
        ("waits for the host (other timings, other work's long jobs)", duckdb_waits + umbra_waits),
        ("queue for Umbra (this session's other check in its store)", umbra_queue),
        ("other (build check, schema, size, statements, bindings)", total - constraint_seconds - duckdb_all - umbra_queue - umbra_all),
    ];
    json!({"phases": rows.iter().map(|(phase, seconds)| json!({"phase": phase, "seconds": round(*seconds)})).collect::<Vec<_>>(), "total_seconds": round(total),
        "meaning": "wall time of each phase of this check; the helpers' waits for the host's leases (their loads' wait for the long-work lease, their timings' wait for the timing window and its cells) and the queue for the cases' one Umbra store are rows of their own; a store or block kept from an earlier run of the same check is not loaded or timed again (0 s)"})
}

/// The waits for the host that a baselines helper reports on its last line of output (`waits`, in seconds): its load's
/// wait for the long-work lease (`activity_lease_seconds`), the timing windows it took (0 or 1) and its waits for the window
/// and its cells; and (lock protocol 6) how long it held the window and its cells (`window_held_seconds`,
/// `cells_held_seconds`: the timing slot, `query::time_ledger`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(super) struct HelperWaits {
    activity: f64,
    windows: u64,
    window: f64,
    cells: f64,
    window_held: f64,
    cells_held: f64,
}

impl HelperWaits {
    /// The `waits` object of a helper's summary (absent fields: 0).
    pub(super) fn read(waits: &Value) -> Self {
        let seconds = |key: &str| waits[key].as_f64().unwrap_or(0.0).max(0.0);
        Self { activity: seconds("activity_lease_seconds"), windows: waits["timing_windows"].as_u64().unwrap_or(0), window: seconds("timing_window_seconds"), cells: seconds("cells_seconds"),
            window_held: seconds("window_held_seconds"), cells_held: seconds("cells_held_seconds") }
    }

    /// The `waits` of the helper's last non-empty line of `stdout` (none: 0).
    pub(super) fn of_output(stdout: &[u8]) -> Value {
        let text = String::from_utf8_lossy(stdout);
        let summary: Value = text.lines().rev().find(|l| !l.trim().is_empty()).and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
        summary["waits"].clone()
    }

    pub(super) fn total(&self) -> f64 {
        self.activity + self.window + self.cells
    }

    /// Count the waits on this thread, by lock (`query::time_ledger`).
    pub(super) fn count(&self) {
        time_ledger::add_windows(self.windows);
        time_ledger::add_wait(HostWait::LongWork, Duration::from_secs_f64(self.activity));
        time_ledger::add_wait(HostWait::TimingWindow, Duration::from_secs_f64(self.window));
        time_ledger::add_wait(HostWait::Cell, Duration::from_secs_f64(self.cells));
        time_ledger::add_slot(Duration::from_secs_f64(self.window_held), Duration::from_secs_f64(self.cells_held));
    }
}

/// How often a check reads a running helper's status file (module documentation).
const HELPER_STATUS_POLL: Duration = Duration::from_millis(500);

/// Run a baselines helper `command` for `engine` (`DuckDB`, `Umbra`) whose files are in `dir`: its output and errors to
/// files there (`helper-<engine>.out`, `.err`), its status file `status-<engine>.json` (`--status`), which is read while
/// it runs and copied into the job's live status (module documentation); returns its exit status and output.
fn run_reporting(mut command: Command, dir: &Path, engine: &str) -> std::io::Result<std::process::Output> {
    let lower = engine.to_ascii_lowercase();
    let (out, err, status) = (dir.join(format!("helper-{lower}.out")), dir.join(format!("helper-{lower}.err")), dir.join(format!("status-{lower}.json")));
    let _ = std::fs::remove_file(&status);
    command.arg("--status").arg(&status).stdout(std::fs::File::create(&out)?).stderr(std::fs::File::create(&err)?);
    // Its leases name this job as their holder (`query::host_locks::HOLDER_ENV`, lock protocol 7).
    command.env(crate::query::host_locks::HOLDER_ENV, serde_json::to_string(&crate::query::host_locks::this_holder()).unwrap_or_default());
    let mut child = command.spawn()?;
    let mut shown = HelperStatus::default();
    let exit = loop {
        if let Some(exit) = child.try_wait()? {
            break exit;
        }
        shown.follow(engine, read(&status));
        std::thread::sleep(HELPER_STATUS_POLL);
    };
    shown.end();
    Ok(std::process::Output { status: exit, stdout: std::fs::read(&out).unwrap_or_default(), stderr: std::fs::read(&err).unwrap_or_default() })
}

/// What a running helper's status file (module documentation) last showed in the job's live status: its last record,
/// and the phase it entered there (dropped when the helper moves on).
#[derive(Default)]
struct HelperStatus {
    last: Option<Value>,
    phase: Option<job_status::PhaseGuard>,
}

impl HelperStatus {
    /// Show `status` (a helper's status record; none yet: nothing) for `engine` when it changed: a wait in a host lock's
    /// queue with its place and what it waits to do; the load; the untimed answers; block k of n of its timing.
    fn follow(&mut self, engine: &str, status: Option<Value>) {
        let Some(status) = status else { return };
        let same = |a: &Value| ["phase", "lock", "ahead", "holder_runs", "block", "blocks"].iter().all(|k| a[*k] == status[*k]);
        if self.last.as_ref().is_some_and(same) {
            return;
        }
        let lock = match status["lock"].as_str() {
            Some("timing_window") => Some(HostWait::TimingWindow),
            Some("cell") => Some(HostWait::Cell),
            Some("long_work") => Some(HostWait::LongWork),
            Some("shell") => Some(HostWait::Shell),
            _ => None,
        };
        let (blocks, block) = (status["blocks"].as_u64().unwrap_or(0), status["block"].as_u64().unwrap_or(0));
        let detail = match (status["phase"].as_str(), lock) {
            (Some("waiting"), Some(HostWait::LongWork)) => format!("{engine}: to load the case (long work)"),
            (Some("waiting"), Some(HostWait::TimingWindow)) => format!("{engine}: to time its baselines ({blocks} blocks)"),
            (Some("waiting"), _) => format!("{engine}: timing its baselines, block {block} of {blocks}"),
            (Some("loading"), _) => format!("loading the case into {engine}"),
            (Some("answering"), _) => format!("{engine}: one untimed run of each binding (its answers)"),
            (Some("timing"), _) => format!("timing {engine}'s baselines (its window holds the host's timing slot): block {block} of {blocks}"),
            _ => format!("{engine}: starting"),
        };
        job_status::detail(Some(detail));
        match (status["phase"].as_str(), lock) {
            (Some("waiting"), Some(lock)) => job_status::waiting(job_status::Waiting { lock, ahead: status["ahead"].as_u64().unwrap_or(0) as usize, holder_runs: status["holder_runs"] == true }),
            _ => job_status::waited(),
        }
        let phase = match status["phase"].as_str() {
            Some("loading" | "answering") => Some(job_status::Phase::Working(Work::Loaded)),
            Some("timing") => Some(job_status::Phase::Timing),
            _ => None,
        };
        let entered = self.last.as_ref().map(|l| l["phase"].clone());
        if entered.as_ref() != Some(&status["phase"]) {
            self.phase = None;
            self.phase = phase.map(job_status::enter);
        }
        self.last = Some(status);
    }

    /// The helper ended: its phase and wait leave the job's status.
    fn end(&mut self) {
        self.phase = None;
        job_status::waited();
        job_status::detail(None);
    }
}

/// Fact 1: the data at `scale` is GenDB's build output, its files' footers as recorded in its `MANIFEST.json`.
fn built_by_gendb(workload: &WorkloadFolder, case: &Case, scale: &str) -> Option<FolderError> {
    let record = match scale {
        CASE_SCALE => BUILD_FILE,
        TRIAL_SCALE => DETERMINISM_FILE,
        other => return Some(FolderError::new("case_not_built", format!("scale {other}: a case's data is at {CASE_SCALE} or {TRIAL_SCALE}"))),
    };
    let manifest = read(&case.data_dir(scale).join(MANIFEST_FILE));
    let (Some(manifest), true) = (manifest, case.root.join(record).is_file()) else {
        return Some(FolderError::new("case_not_built", format!("{}: no data from gendb case build at {scale} (build it first; GenDB checks only data it built)", case.root.display())));
    };
    match built_files(workload, &case.data_dir(scale)) {
        Ok(files) if json!(files) == manifest["files"] => None,
        Ok(files) => Some(FolderError::new("case_data_changed", format!("the files at {scale} are not those GenDB built (recorded {}, found {})", manifest["files"], json!(files)))),
        Err(error) => Some(error),
    }
}

/// Facts 5 and 6 (module documentation) for every statement of the case `folder`.
pub(super) fn statement_facts(workload: &WorkloadFolder, folder: &WorkloadFolder, scale: &str, parser: &SqlParser, scratch: &Path) -> Vec<FolderError> {
    let mode = workload.settings.mode();
    let mut out = vec![];
    for query in &folder.queries {
        match workload.queries.iter().find(|w| w.name == query.name) {
            Some(given) if std::fs::read(&given.file).ok() != std::fs::read(&query.file).ok() => out.push(FolderError::new(
                "case_query_changed",
                format!("{}: differs from the workload's {}; a statement named like a workload query is that query (engine mode: give a new statement its own name)", query.name, given.file.display()),
            )),
            None if mode == Mode::Templates => out.push(FolderError::new(
                "case_new_query",
                format!("{}: not a query of the workload; in templates mode a case has the workload's templates with its own data and bindings (new queries are for engine synthesis)", query.name),
            )),
            _ => {}
        }
    }
    let visible = match folder.visible_bindings(scale) {
        Ok(visible) => visible,
        Err(error) => return [out, vec![error]].concat(),
    };
    let translations = match folder.translate_queries(parser, scratch) {
        Ok(translations) => translations,
        Err(error) => return [out, vec![error]].concat(),
    };
    let timing = workload.settings.timing_binding();
    for (query, translation) in folder.queries.iter().zip(&translations) {
        if let Some(refusal) = folder.statement_refusal(query, translation) {
            out.push(FolderError::new("frontend_refusal", format!("{} ({}): {refusal}", query.name, query.file.display())));
            continue;
        }
        let Translation::Ok(document) = translation else { continue };
        let listed = visible["queries"][&query.name].as_array().cloned().unwrap_or_default();
        if query.is_template() && listed.is_empty() {
            out.push(FolderError::new("case_bindings_missing", format!("{}: a template needs its bindings on this case in bindings.json", query.name)));
            continue;
        }
        if mode == Mode::Engine && !listed.iter().any(|b| b["binding_id"] == json!(timing)) {
            out.push(FolderError::new("case_timing_binding_missing", format!("{}: engine mode times every statement at the binding {timing} (timing_binding): list it", query.name)));
        }
        let instance = match params::declare(document, &query.parameters).and_then(|decls| params::instantiate(document, &decls)) {
            Ok(instance) => instance,
            Err(error) => {
                out.push(FolderError::new("frontend_refusal", format!("{}: {error}", query.name)));
                continue;
            }
        };
        for binding in &listed {
            let id = binding["binding_id"].as_str().unwrap_or_default();
            let arguments: Vec<String> = binding["arguments"].as_array().into_iter().flatten().filter_map(|a| a.as_str().map(str::to_string)).collect();
            match params::parse_arguments(&instance.free, &arguments) {
                Err(error) => out.push(FolderError::new("case_binding_outside_domain", format!("{} {id}: {error}", query.name))),
                Ok(values) => {
                    for (free, value) in instance.free.iter().zip(&values).filter(|(f, v)| !f.admits(v)) {
                        out.push(FolderError::new("case_binding_outside_domain", format!("{} {id}: ${} = {} is outside its declared domain {}", query.name, free.index, free.ty.text(value), free.domain_text())));
                    }
                }
            }
            if mode == Mode::Engine {
                if let Err(error) = encode_binding(&instance.doc, &arguments) {
                    out.push(FolderError::new("case_statement_unsupported", format!("{} {id}: the engine call cannot be encoded: {error}", query.name)));
                }
            }
        }
    }
    out
}

/// The timed bindings of the case's baselines: engine mode the timing binding, templates mode every binding (`goal =
/// "fast"`) or none (`"correct"`: answers only).
fn timed_bindings(folder: &WorkloadFolder) -> String {
    match (folder.settings.mode(), folder.settings.goal()) {
        (Mode::Engine, _) => folder.settings.timing_binding(),
        (Mode::Templates, Goal::Fast) => "all".into(),
        (Mode::Templates, Goal::Correct) => "none".into(),
    }
}

/// Fact 7 with the DuckDB baselines (module documentation) into `dir`, its store kept in `kept` (`CheckOptions::
/// keep_stores`) or in `dir` and removed after; returns the answers' facts and the refusals.
fn duckdb_answers(folder: &WorkloadFolder, scale: &str, dir: &Path, helper: &DuckdbHelper, ctx: &RunContext, kept: Option<&Path>) -> Result<(Value, Vec<FolderError>), FolderError> {
    let inputs = ScaleInputs { name: scale.to_string(), locations: folder.locations(scale)?, capture: None, data_size: folder.data_size(scale)?, baselines: None };
    let request = flat_preparation_request(folder, ctx, &inputs, &dir.join("library"))?;
    let (request_file, bindings_file) = (dir.join("request.json"), dir.join("bindings.json"));
    write_request(&request_file, &request)?;
    write_text(&bindings_file, &(serde_json::to_string_pretty(&folder.visible_bindings(scale)?).expect("JSON values serialize") + "\n"))?;
    let limit = folder.settings.call_limit_seconds();
    let store = kept.map_or_else(|| dir.to_path_buf(), kept_duckdb_store);
    let store_kept = store.join("load.json").is_file() && store.join("duckdb.db").is_file();
    let started = std::time::Instant::now();
    let mut command = Command::new(helper.python());
    command
        .arg(DUCKDB_BASELINES)
        .args([request_file.as_os_str(), bindings_file.as_os_str(), dir.as_os_str()])
        .args(["--timed", &timed_bindings(folder), "--call-limit-seconds", &limit.to_string(), "--lock-protocol", &LOCK_PROTOCOL.to_string()])
        .args(["--store-dir".as_ref(), store.as_os_str()]);
    let output = run_reporting(command, dir, "DuckDB").map_err(|e| FolderError::new("duckdb_failure", format!("{}: {e}", helper.python().display())))?;
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
    let waits = HelperWaits::of_output(&output.stdout);
    HelperWaits::read(&waits).count();
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(FolderError::new(if output.status.code() == Some(2) { "duckdb_missing" } else { "duckdb_failure" }, format!("{DUCKDB_BASELINES}: {stderr}")));
    }
    // The load's own time (its record, `load.json`, written by this run unless the store was kept), then the store is
    // disposable unless kept: the answers and times stay.
    let load_seconds = if store_kept { 0.0 } else { read(&store.join("load.json")).and_then(|l| l["seconds"].as_f64()).unwrap_or(0.0) };
    if kept.is_none() {
        for store in ["duckdb.db", "duckdb.db.wal", "load.json"] {
            let _ = std::fs::remove_file(dir.join(store));
        }
    }
    let mut refusals = vec![];
    let visible = folder.visible_bindings(scale)?;
    let mut answers = vec![];
    for query in &folder.queries {
        // The statement's answered bindings and their row counts: at least one must have rows.
        let mut answered: Vec<(String, usize)> = vec![];
        for binding in visible["queries"][&query.name].as_array().into_iter().flatten() {
            let id = binding["binding_id"].as_str().unwrap_or_default();
            // Its answer and every timed block of it (the answer is a block's warm result, or one untimed call).
            let answer_file = dir.join("answers/duckdb").join(&query.name).join(format!("{id}.json"));
            let blocks = std::fs::read_dir(dir.join("blocks/duckdb").join(&query.name)).into_iter().flatten().flatten().map(|e| e.path());
            let records: Vec<(PathBuf, Value)> = std::iter::once(answer_file.clone())
                .chain(blocks.filter(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with(&format!("{id}-t")))))
                .filter_map(|p| read(&p).map(|r| (p, r)))
                .collect();
            let rows = read(&answer_file).and_then(|a| a["run"]["result"].as_array().map(Vec::len));
            let failed = records.iter().find(|(_, r)| r["ok"] != true);
            if let Some((file, record)) = failed {
                let at = record["threads"].as_u64().map(|t| format!(" at {t} threads")).unwrap_or_default();
                let why = if record.get("unfinished").is_some() { format!("DuckDB did not answer within the call limit of {limit} s") } else { format!("DuckDB refused it: {}", record["error"]) };
                refusals.push(FolderError::new("case_unanswerable", format!("{} {id}{at}: {why} ({})", query.name, file.display())));
            } else if records.is_empty() {
                refusals.push(FolderError::new("case_unanswerable", format!("{} {id}: DuckDB gave no answer ({}; the helper's errors: {stderr})", query.name, answer_file.display())));
            } else if let Some(rows) = rows {
                answered.push((id.to_string(), rows));
            }
            answers.push(json!({"query": query.name, "binding": id, "rows": rows, "ok": failed.is_none() && !records.is_empty()}));
        }
        if !answered.is_empty() && answered.iter().all(|(_, rows)| *rows == 0) {
            let bindings: Vec<&str> = answered.iter().map(|(id, _)| id.as_str()).collect();
            refusals.push(FolderError::new("case_empty_answer", format!(
                "{}: DuckDB's answer is empty at every binding ({}); a case needs at least one binding of each statement with rows (a binding may have an empty answer): give a binding arguments in bindings.json for which the statement returns rows on this case's data, or change the generator so that rows qualify; nothing was timed (the check stopped after DuckDB's first run of each binding) ({})",
                query.name, bindings.join(", "), dir.join("answers/duckdb").join(&query.name).display()
            )));
        }
    }
    Ok((json!({"engine": "duckdb", "call_limit_seconds": limit, "seconds": started.elapsed().as_secs_f64(), "load_seconds": load_seconds, "store_kept": store_kept,
        "waits": waits, "answers": answers, "stderr": stderr}), refusals))
}

/// Umbra's times on the case (module documentation): under the lock of the session's store `at` (its wait is
/// `queue_seconds`, shown in the job's status); the store kept in `kept` (the helper reuses a complete one and removes a
/// stale one), or `at`'s store, a stale one removed first and the store removed after.
fn umbra_times(at: &UmbraStore, kept: Option<&Path>, dir: &Path, folder: &WorkloadFolder, helper: &DuckdbHelper) -> Result<Value, FolderError> {
    let lock_file = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(&at.lock).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", at.lock.display())))?;
    let asked = std::time::Instant::now();
    job_status::detail(Some("Umbra: its store's queue (another case check of this session runs Umbra)".into()));
    job_status::waiting(job_status::Waiting { lock: HostWait::UmbraStore, ahead: 0, holder_runs: true });
    let locked = FileLock::acquire(lock_file, libc::LOCK_EX);
    job_status::waited();
    let _lock = locked.map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", at.lock.display())))?;
    let queue_seconds = asked.elapsed().as_secs_f64();
    time_ledger::add_wait(HostWait::UmbraStore, asked.elapsed());
    let store = kept.map_or_else(|| at.store.clone(), kept_umbra_store);
    let stale = kept.is_none() && store.exists();
    if stale {
        std::fs::remove_dir_all(&store).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", store.display())))?;
    }
    let started = std::time::Instant::now();
    let mut command = Command::new(helper.python());
    command
        .arg(UMBRA_BASELINES)
        .args([dir.join("request.json").as_os_str(), dir.join("bindings.json").as_os_str(), dir.as_os_str()])
        .args(["--store".as_ref(), store.as_os_str()])
        .args(["--timed", &timed_bindings(folder), "--call-limit-seconds", &folder.settings.call_limit_seconds().to_string(), "--lock-protocol", &LOCK_PROTOCOL.to_string()]);
    if kept.is_some() {
        command.arg("--keep-store");
    }
    let output = run_reporting(command, dir, "Umbra").map_err(|e| FolderError::new("umbra_failure", format!("{}: {e}", helper.python().display())))?;
    let removed = kept.is_some() || !store.exists() || std::fs::remove_dir_all(&store).is_ok();
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
    let waits = HelperWaits::of_output(&output.stdout);
    HelperWaits::read(&waits).count();
    let status = match output.status.code() {
        Some(0) => "timed",
        Some(1) => "timed_partly",
        Some(2) => "not_available",
        Some(3) => "load_failed",
        _ => "failed",
    };
    // Its record of this run (written when it got to load: exit 0, 1 or 3) holds the load's own time and the server's
    // crashes (each: the block, exit code, signal, memory kill, and the server that replaced it).
    let record = matches!(output.status.code(), Some(0 | 1 | 3)).then(|| read(&dir.join("umbra.json"))).flatten();
    let load_seconds = record.as_ref().and_then(|u| u["load"]["seconds"].as_f64()).unwrap_or(0.0);
    let crashes = umbra_crashes(record.as_ref());
    Ok(json!({"status": status, "stale_store_removed": stale, "store_removed": removed, "record": dir.join("umbra.json"), "seconds": started.elapsed().as_secs_f64(),
        "load_seconds": load_seconds, "queue_seconds": queue_seconds, "store": store, "waits": waits, "crashes": crashes, "stderr": stderr}))
}

/// The crashes of Umbra's server that its helper recorded (`umbra.json` `crashes`), each as the block it ran (statement,
/// binding, threads), its exit code and signal, whether the kernel killed it for memory, and the server that replaced
/// it (`null`: none could be started; the remaining cells were not run).
fn umbra_crashes(record: Option<&Value>) -> Value {
    let crashes = record.and_then(|r| r["crashes"].as_array()).into_iter().flatten();
    json!(crashes
        .map(|c| json!({"query": c["query"], "binding": c["binding"], "threads": c["threads"], "exit_code": c["exit_code"], "signal": c["signal"],
            "oom_killed": c["oom_killed"], "restarted_as": c["restarted_as"]}))
        .collect::<Vec<_>>())
}

/// Every timed cell of the case's baselines (`targets.json`): DuckDB's and Umbra's medians and the target.
fn cells(dir: &Path) -> Value {
    let Some(targets) = read(&dir.join("targets.json")) else { return json!([]) };
    let mut out = vec![];
    for (query, bindings) in targets.as_object().into_iter().flatten().filter(|(k, _)| *k != "baseline_setting") {
        for (binding, workers) in bindings.as_object().into_iter().flatten() {
            for (threads, cell) in workers.as_object().into_iter().flatten() {
                out.push(json!({"query": query, "binding": binding, "threads": threads, "duckdb_ms": cell["duckdb_ms"], "umbra_ms": cell["umbra_ms"],
                    "umbra_status": cell["umbra_status"], "target_ms": cell["target_ms"]}));
            }
        }
    }
    json!(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The phases of a check put the helpers' waits for the host and the queue for Umbra in rows of their own, out of
    /// the timing and "other" rows; a helper's summary line gives its waits, and an older helper's none.
    #[test]
    fn the_phases_show_the_waits_and_the_umbra_queue_apart() {
        let line = br#"{"out": "/o", "queries": 1, "failures": 0, "lock_protocol": 6, "waits": {"activity_lease_seconds": 30.0, "timing_windows": 1, "timing_window_seconds": 100.0, "cells_seconds": 2.0, "window_held_seconds": 170.0, "cells_held_seconds": 150.0}}"#;
        let waits = HelperWaits::of_output(&[b"noise\n".as_slice(), line.as_slice(), b"\n".as_slice()].concat());
        assert_eq!(HelperWaits::read(&waits), HelperWaits { activity: 30.0, windows: 1, window: 100.0, cells: 2.0, window_held: 170.0, cells_held: 150.0 });
        assert_eq!(HelperWaits::read(&HelperWaits::of_output(br#"{"out": "/o", "queries": 1, "failures": 0}"#)), HelperWaits::default());
        let duckdb = json!({"seconds": 1000.0, "load_seconds": 700.0, "waits": waits});
        let umbra = json!({"seconds": 500.0, "load_seconds": 400.0, "queue_seconds": 900.0, "waits": {"activity_lease_seconds": 0.0, "timing_windows": 1, "timing_window_seconds": 50.0, "cells_seconds": 0.0}});
        let record = phases(2450.0, 10.0, &duckdb, &umbra);
        let rows: Vec<(String, f64)> = record["phases"].as_array().unwrap().iter().map(|p| (p["phase"].as_str().unwrap().to_string(), p["seconds"].as_f64().unwrap())).collect();
        let seconds = |prefix: &str| rows.iter().find(|(phase, _)| phase.starts_with(prefix)).unwrap().1;
        assert_eq!((seconds("DuckDB load"), seconds("DuckDB timing"), seconds("Umbra load"), seconds("Umbra timing")), (700.0, 168.0, 400.0, 50.0));
        assert_eq!((seconds("waits for the host"), seconds("queue for Umbra"), seconds("other")), (182.0, 900.0, 40.0));
        assert_eq!(rows.iter().map(|(_, s)| s).sum::<f64>(), 2450.0);
    }
}
