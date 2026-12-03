//! The final evaluation (`gendb evaluate REQUEST.json BINDINGS.json HOME`): every named query of a workload
//! request is served from its admitted package at every binding of a named binding file (the hidden random bindings,
//! `bindings/hidden.json`) and every configured worker count, with one protocol for every cell: one child per
//! cell runs 1 warm + 3 hot library calls; the cell's time is the median of the 3 hot wall times. Every cell is served
//! under the timing lease of the request's host locks (`query::host_locks`), so no timing overlaps another measurement
//! or a build: by default each cell takes its own timing window and a cell in it (`HostLocks::timing`); with
//! `--one-window` the cells of the whole evaluation share one window (below).
//!
//! Results: `HOME/evaluation/README.md` (per query, binding and worker count: GenDB median, and the baseline target
//! when `HOME/baselines/hidden_results.json` has one) and `HOME/records/evaluation/<query>.json` (every cell: the four
//! wall times, each call's answer by the SHA-256 of its result wire, the served answer and the records it came from;
//! `timing`: the timing windows its cells took, the waits for them and the time they were held).
//! No synthesis, proof, build or reference comparison.
//!
//! Answers are stored under the record rule (`gendb_runtime::worker::AnswerStorage::CURRENT`, named in each query's
//! record as `answer_storage`): a cell's served answer carries its digest, and its rows only when no earlier cell of the
//! query's record has the same answer and its result wire is within the bound (`KEPT_WIRE_MAX_BYTES`, 4 MiB); the
//! children's result files under `work/` follow the same rule (`gendb_runtime::worker::spawn`).
//!
//! Options ([`EvaluationOptions`], for a measurement harness):
//! - **a per-call limit** (`--call-limit-seconds S`, and per cell `--call-limits FILE`: `{"queries": {"Q01": {"<binding
//!   id>": {"<workers>": <seconds>}}}}`, the file's value first): the child's watchdog stops the first call of a cell
//!   that reaches it, and the cell is `unfinished` at once (its finished calls' wall times, the stopped call, the limit);
//!   a saved v3 package runs without it (the worker limits only v4 storage queries). Without it, each child
//!   is bounded only by `CHILD_TIMEOUT_SECONDS`;
//! - **every served answer in full** (`--keep-answers`): each distinct served answer (by the SHA-256 of its result
//!   wire) is written once to `HOME/records/evaluation/answers/<sha256>.json` (its rows as PostgreSQL output text, as
//!   the record keeps an answer within the bound), whatever its size, and the cell names it (`answer_file`);
//! - **one timing window** (`--one-window`): every statement is prepared and every cell planned first; then the
//!   cells run back to back in one timing window of the request's host locks ([`in_one_window`]: taken before the
//!   first cell, released after the last), each cell's serving in a cell lease of it (the shell lock: authors' shell
//!   commands run between cells; no other timing and no long work from the first cell to the last); the answers'
//!   records and files, the query records and the READMEs are written after the window. Without it each cell queues
//!   for the host's timing slot again, first come, first served behind every window that asked meanwhile (a long
//!   wait per cell when synthesis sessions run beside it). A cell lease covers the whole of
//!   `gendb_runtime::serve::serve`, as the default lease does: the package's records and storage assets resolved, the
//!   child, its result read (serving takes no lease of the child's calls alone).
//!
//! Binding file (written by the baseline worker): `{"queries": {"Q01": [{"binding_id": "h0", "arguments":
//! ["1998-09-02"]}, ..]}}`; a query named `q01` in the request reads key `Q01`. `arguments` are the argument texts of the
//! free parameters in slot order; instead, `params` may map parameter names (the request's `parameters[].name`) to values.
//! JSON numbers are taken as their text.

use super::{OutputError, io_error, ms, read_json, write_home_readme, write_json, write_text};
use crate::controller::request::{QueryRequest, WorkloadRequest};
use crate::query::host_locks::HostLocks;
use crate::query::time_ledger::{TimeLedger, measure};
use gendb_artifacts::ObjectStore;
use gendb_frontend::params::{Instance, arguments_by_name};
use gendb_frontend::parser::SqlParser;
use gendb_runtime::serve::{AdmittedPackage, ServeError, Served, WorkerExecutor, admitted_package, serve};
use sha2::Digest;
use gendb_runtime::worker::{AnswerStorage, KeptAnswers};
use gendb_storage::import::PreparedSource;
use gendb_storage::versions::CurrentCapture;
use gendb_verification::admission::execution::{CHILD_TIMEOUT_SECONDS, RANGE_CAPACITY};
use gendb_verification::admission::prepare_statement;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

/// Calls per cell: 1 warm, then the hot ones.
const CALLS_PER_CELL: u32 = 4;

/// The options of an evaluation (module documentation). `Default`: none (every call runs to its end, answers under the
/// record rule, a timing window per cell).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct EvaluationOptions {
    /// The call limit of every cell without its own, nanoseconds.
    pub call_limit_ns: Option<u64>,
    /// Per cell call limits: `{"queries": {"<binding key>": {"<binding id>": {"<workers>": <seconds>}}}}`.
    pub call_limits: Value,
    /// Write every distinct served answer in full (module documentation).
    pub keep_answers: bool,
    /// Run every cell of the evaluation in one timing window (module documentation).
    pub one_window: bool,
}

impl EvaluationOptions {
    /// The options of the arguments `--call-limit-seconds S`, `--call-limits FILE`, `--keep-answers` and `--one-window`
    /// (any order).
    pub fn parse(arguments: &[&str]) -> Result<Self, String> {
        let mut options = EvaluationOptions::default();
        let mut words = arguments.iter();
        while let Some(word) = words.next() {
            let mut value = || words.next().ok_or_else(|| format!("{word} needs a value"));
            match *word {
                "--call-limit-seconds" => options.call_limit_ns = Some(seconds_ns(&json!(value()?.parse::<f64>().map_err(|e| format!("--call-limit-seconds: {e}"))?))?),
                "--call-limits" => {
                    let file = value()?;
                    options.call_limits = read_json(Path::new(file)).ok_or_else(|| format!("--call-limits {file}: not a JSON file"))?;
                }
                "--keep-answers" => options.keep_answers = true,
                "--one-window" => options.one_window = true,
                other => return Err(format!("unknown option {other}")),
            }
        }
        Ok(options)
    }

    /// The call limit of the cell of binding `binding` at `workers` workers of the query keyed `key`: the file's, else the
    /// one value, else none.
    fn call_limit_of(&self, key: &str, binding: &str, workers: usize) -> Result<Option<u64>, String> {
        match &self.call_limits["queries"][key][binding][workers.to_string()] {
            Value::Null => Ok(self.call_limit_ns),
            seconds => seconds_ns(seconds).map(Some).map_err(|e| format!("--call-limits {key} {binding} {workers}: {e}")),
        }
    }
}

/// A positive number of seconds as nanoseconds.
fn seconds_ns(seconds: &Value) -> Result<u64, String> {
    match seconds.as_f64() {
        Some(s) if s > 0.0 && s.is_finite() => Ok((s * 1e9).round() as u64),
        _ => Err(format!("{seconds} is not a positive number of seconds")),
    }
}

/// Evaluate every named query of the workload request at `request_path` over the bindings at `bindings_path`, writing
/// into the output `home`. `worker` is the gendb executable (run as `gendb worker`). Returns the summary record.
pub fn evaluate(request_path: &Path, bindings_path: &Path, home: &Path, worker: &Path) -> Result<Value, OutputError> {
    evaluate_with(request_path, bindings_path, home, worker, &EvaluationOptions::default())
}

/// [`evaluate`] with `options` (module documentation).
pub fn evaluate_with(request_path: &Path, bindings_path: &Path, home: &Path, worker: &Path, options: &EvaluationOptions) -> Result<Value, OutputError> {
    let request: WorkloadRequest = serde_json::from_str(&std::fs::read_to_string(request_path).map_err(|e| io_error(request_path, e))?)
        .map_err(|e| io_error(request_path, e))?;
    request.validate().map_err(|e| OutputError(format!("request: {e}")))?;
    let bindings = read_json(bindings_path).ok_or_else(|| OutputError(format!("{}: not a JSON binding file", bindings_path.display())))?;
    let prepared = request.prepared_workload.as_deref().ok_or_else(|| OutputError("evaluation needs prepared_workload (the prepared source of the synthesis run)".into()))?;
    let source = PreparedSource::open(prepared, &request.dataset).map_err(|e| OutputError(format!("prepared source: {e}")))?;
    let parser = SqlParser::from_environment().map_err(|e| OutputError(format!("frontend: {e}")))?;
    let store = ObjectStore::open_existing(&request.library).map_err(|e| io_error(&request.library, e))?;
    let current = CurrentCapture::of(&source).map_err(|e| OutputError(format!("current capture: {e}")))?;
    let baselines = read_json(&home.join("baselines/hidden_results.json")).unwrap_or(Value::Null);
    let work = home.join("records/evaluation/work");
    let cx = EvaluationContext { request: &request, parser: &parser, store: &store, source: &source, current: &current, worker, options, answers: &home.join("records/evaluation/answers") };
    let named = request.queries.iter().filter(|q| q.name.is_some());
    let mut summary = vec![];
    if options.one_window {
        let plans = named.map(|query| plan_query(&cx, query, &bindings["queries"], &work)).collect::<Result<Vec<_>, _>>()?;
        let to_serve: Vec<(&QueryPlan, &CellPlan)> = plans.iter().flat_map(|plan| plan.cells_to_serve().map(move |cell| (plan, cell))).collect();
        let started = Instant::now();
        let (served, spent) = measure(|| in_one_window(&request.host_locks, &to_serve, |(plan, cell)| serve_cell(&cx, plan, cell)));
        let served = served.map_err(|e| OutputError(format!("timing window: {e}")))?;
        let timing = timing_record(&spent, started.elapsed(), "one timing window for every cell of this evaluation (--one-window), a cell lease of it per cell");
        let mut served = served.into_iter();
        for plan in &plans {
            let mut kept = KeptAnswers::default();
            let cells = plan
                .cells
                .iter()
                .map(|cell| match cell {
                    PlannedCell::Serve(cell) => cell_record(&cx, cell, served.next().expect("one served cell per cell to serve, in order"), &mut kept),
                    PlannedCell::Unsupported(record) => Ok(record.clone()),
                })
                .collect::<Result<Vec<_>, _>>()?;
            write_query_record(home, bindings_path, options, plan, &cells, &timing)?;
            summary.push((plan.name.clone(), plan.key.clone(), cells));
        }
    } else {
        for query in named {
            let plan = plan_query(&cx, query, &bindings["queries"], &work)?;
            let mut kept = KeptAnswers::default();
            let started = Instant::now();
            let (cells, spent) = measure(|| {
                plan.cells
                    .iter()
                    .map(|cell| match cell {
                        PlannedCell::Serve(cell) => {
                            let _lease = request.host_locks.timing().map_err(|e| OutputError(format!("timing lease: {e}")))?;
                            let served = serve_cell(&cx, &plan, cell);
                            cell_record(&cx, cell, served, &mut kept)
                        }
                        PlannedCell::Unsupported(record) => Ok(record.clone()),
                    })
                    .collect::<Result<Vec<_>, _>>()
            });
            let cells = cells?;
            write_query_record(home, bindings_path, options, &plan, &cells, &timing_record(&spent, started.elapsed(), "a timing window per cell"))?;
            summary.push((plan.name, plan.key, cells));
        }
    }
    write_text(&home.join("evaluation/README.md"), &readme(&summary, &baselines, bindings_path))?;
    write_text(&home.join("records/evaluation/README.md"), "# Evaluation records\n\nOne `<query>.json` per query: every cell's four wall times (warm first), median, each call's answer SHA-256 (`answer_sha256`, warm first), served answer and package records; `timing`: the timing windows its cells took, the waits for them and the time they were held. A served answer keeps its rows only when no earlier cell of the file has the same answer and its result wire is within the bound named in `answer_storage`; otherwise only its SHA-256, size and row count. `work/` holds the worker children's evidence, stored by the same rule.\n")?;
    write_home_readme(home)?;
    Ok(json!({"queries":summary.iter().map(|(n, _, c)| json!({"query":n,"cells":c.len(),"executed":c.iter().filter(|x| x["status"] == "executed").count()})).collect::<Vec<_>>()}))
}

/// The binding-file key of a query name: `q1`/`q01` -> `Q01` (the TPC-H files), or `Q1` when `queries` (the file's
/// `queries`) has that key and not `Q01` (the SEC-EDGAR files); other names unchanged.
fn binding_key(name: &str, queries: &Value) -> String {
    match name.strip_prefix(['q', 'Q']).and_then(|n| n.parse::<u32>().ok()) {
        Some(n) if queries.get(format!("Q{n:02}")).is_none() && queries.get(format!("Q{n}")).is_some() => format!("Q{n}"),
        Some(n) => format!("Q{n:02}"),
        None => name.to_string(),
    }
}

struct EvaluationContext<'a> {
    request: &'a WorkloadRequest,
    parser: &'a SqlParser,
    store: &'a ObjectStore,
    source: &'a PreparedSource,
    current: &'a CurrentCapture,
    worker: &'a Path,
    options: &'a EvaluationOptions,
    /// Where every distinct served answer is written in full (`--keep-answers`).
    answers: &'a Path,
}

/// One named query, planned before any of its cells is timed: its statement prepared and its package checked, its
/// cells listed in record order.
struct QueryPlan {
    name: String,
    /// The query's key in the binding file (and in the call limits).
    key: String,
    /// Its children's work folder (`records/evaluation/work/<query>`).
    work: PathBuf,
    /// The statement served (`None` when the query is not served: its one cell says why).
    instance: Option<Instance>,
    cells: Vec<PlannedCell>,
}

impl QueryPlan {
    fn cells_to_serve(&self) -> impl Iterator<Item = &CellPlan> {
        self.cells.iter().filter_map(|cell| match cell {
            PlannedCell::Serve(cell) => Some(cell),
            PlannedCell::Unsupported(_) => None,
        })
    }
}

/// A cell of a planned query: served, or its record saying why not.
enum PlannedCell {
    Serve(CellPlan),
    Unsupported(Value),
}

/// A cell to serve: one binding at one worker count, with its call limit.
struct CellPlan {
    binding: String,
    texts: Vec<String>,
    workers: usize,
    call_limit_ns: Option<u64>,
}

/// What one cell's serving gave: every call's wall time and answer digest (warm first), and the served answer or why
/// there is none.
struct ServedCell {
    wall_ns: Vec<u64>,
    answer_sha256: Vec<Option<String>>,
    outcome: Result<Served, ServeError>,
}

/// The plan of `query` (module documentation): its statement prepared and its admitted package checked, then every
/// binding of `bindings` (the binding file's `queries`) at each worker count, with its call limit. Nothing is timed.
fn plan_query(cx: &EvaluationContext<'_>, query: &QueryRequest, bindings: &Value, work: &Path) -> Result<QueryPlan, OutputError> {
    let name = query.name.clone().unwrap_or_default();
    let key = binding_key(&name, bindings);
    let work = work.join(&name);
    let unsupported = |reason: String| QueryPlan { name: name.clone(), key: key.clone(), work: work.clone(), instance: None,
        cells: vec![PlannedCell::Unsupported(json!({"status":"unsupported","reason":reason}))] };
    let statement = match prepare_statement(cx.parser, cx.source.dataset(), cx.request.integrity_constraints.as_ref(), &query.sql, &query.parameters, &[], &[], &work.join("statement")) {
        Ok(s) => s,
        Err(refused) => return Ok(unsupported(refused.error.to_string())),
    };
    let admitted = admitted_package(cx.store, &statement.instance).map_err(|e| OutputError(e.to_string()))?;
    // Under fixed_flat only packages over the prepared flat storages, without static items, are measured.
    if cx.request.storage_policy.is_fixed_flat()
        && let Some(admitted) = &admitted
        && let Some(reason) = crate::storage::flat::served_package_refusal(cx.store, cx.current, admitted).map_err(|e| OutputError(e.to_string()))?
    {
        return Ok(unsupported(reason));
    }
    match admitted {
        None => return Ok(unsupported("no admitted package for this statement".into())),
        Some(AdmittedPackage::StoredDataV4 { resolved, .. }) => {
            let uses = resolved.package.storage_uses.iter().map(|u| (u.name.as_str(), u.package));
            if let Some(reason) = cx.request.storage_policy.ineligible_use(cx.store, uses).map_err(|e| OutputError(e.to_string()))? {
                return Ok(unsupported(reason));
            }
        }
        Some(AdmittedPackage::SavedV3 { .. }) => {}
    }
    let list = bindings[&key].as_array().cloned().unwrap_or_default();
    if list.is_empty() {
        return Ok(unsupported("the binding file has no bindings for this query".into()));
    }
    let mut cells = vec![];
    for binding in &list {
        let id = binding["binding_id"].as_str().unwrap_or("?").to_string();
        let text = |v: &Value| v.as_str().map(String::from).unwrap_or_else(|| v.to_string());
        let texts = match binding["arguments"].as_array() {
            Some(arguments) => Ok(arguments.iter().map(text).collect()),
            None => {
                let named: BTreeMap<String, String> = binding["params"].as_object().into_iter().flatten().map(|(k, v)| (k.clone(), text(v))).collect();
                arguments_by_name(&query.parameters, &named)
            }
        };
        let texts: Vec<String> = match texts {
            Ok(t) => t,
            Err(reason) => {
                cells.push(PlannedCell::Unsupported(json!({"binding":id,"status":"unsupported","reason":reason})));
                continue;
            }
        };
        for &workers in &cx.request.hardware.threads {
            let call_limit_ns = cx.options.call_limit_of(&key, &id, workers).map_err(OutputError)?;
            cells.push(PlannedCell::Serve(CellPlan { binding: id.clone(), texts: texts.clone(), workers, call_limit_ns }));
        }
    }
    Ok(QueryPlan { name, key, work, instance: Some(statement.instance), cells })
}

/// Run `serve` on each of `cells` in order, back to back in one timing window of `locks` (`--one-window`, module
/// documentation): the window is taken before the first cell (none when there is no cell) and released after the last;
/// each cell is served in a cell lease of it. An `Err` names a lease that could not be taken.
fn in_one_window<C, T>(locks: &HostLocks, cells: &[C], mut serve: impl FnMut(&C) -> T) -> Result<Vec<T>, String> {
    if cells.is_empty() {
        return Ok(vec![]);
    }
    let window = locks.timing_window()?;
    let mut served = Vec::with_capacity(cells.len());
    for cell in cells {
        let _cell = window.cell()?;
        served.push(serve(cell));
    }
    Ok(served)
}

/// Serve one cell of `plan` in one child: 1 warm + 3 hot calls, each stopped at the cell's call limit when it has one.
/// The caller holds the timing lease.
fn serve_cell(cx: &EvaluationContext<'_>, plan: &QueryPlan, cell: &CellPlan) -> ServedCell {
    let executor = WorkerExecutor::new(cx.worker, &plan.work.join(&cell.binding), CHILD_TIMEOUT_SECONDS, RANGE_CAPACITY, CALLS_PER_CELL);
    let executor = match cell.call_limit_ns {
        Some(limit) => executor.with_call_limit(limit),
        None => executor,
    };
    let instance = plan.instance.as_ref().expect("a query with a cell to serve has its statement");
    let outcome = serve(cx.store, instance, &cell.texts, cx.current, cx.request.part_access.unwrap_or_default(), &executor, cell.workers as u32);
    let wall_ns = executor.calls().iter().map(|c| c.usage.wall_ns).collect();
    let answer_sha256 = executor.answer_digests().into_iter().map(|d| d.map(|d| d.wire_sha256)).collect();
    ServedCell { wall_ns, answer_sha256, outcome }
}

/// The record of a served `cell`. Its served answer is stored under the record rule of the query's record (`kept`: the
/// answers stored so far), and in full beside it with `--keep-answers`.
fn cell_record(cx: &EvaluationContext<'_>, cell: &CellPlan, served: ServedCell, kept: &mut KeptAnswers) -> Result<Value, OutputError> {
    let ServedCell { wall_ns, answer_sha256, outcome } = served;
    let mut record = match outcome {
        Err(ServeError::Unfinished(unfinished)) => json!({"status":"unfinished","reason":unfinished.reason(),"wall_ns":wall_ns,"median_ns":null,"unfinished":unfinished}),
        Ok(answer) => {
            let mut hot: Vec<u64> = wall_ns.iter().skip(1).copied().collect();
            hot.sort_unstable();
            let median = (hot.len() == 3).then(|| hot[1]);
            let served_record = answer.record_kept(kept).map_err(|e| OutputError(e.to_string()))?;
            let mut record = json!({"status":"executed","wall_ns":wall_ns,"median_ns":median,"answer_sha256":answer_sha256,"answer":served_record["answer"],"package":served_record["package"],
                "claim":served_record["claim"],"storage_assets":served_record["storage_assets"],"dispatch":served_record["dispatch"]});
            if cx.options.keep_answers {
                record["answer_file"] = json!(keep_answer(cx.answers, &answer, answer_sha256.last().cloned().flatten())?);
            }
            record
        }
        Err(reason) => json!({"status":"unsupported","reason":reason.to_string()}),
    };
    record["call_limit_ns"] = json!(cell.call_limit_ns);
    record["binding"] = json!(cell.binding);
    record["arguments"] = json!(cell.texts);
    record["workers"] = json!(cell.workers);
    record["part_access"] = json!(cx.request.part_access.unwrap_or_default());
    Ok(record)
}

/// `HOME/records/evaluation/<query>.json` of `plan` with its `cells` and `timing` ([`timing_record`]).
fn write_query_record(home: &Path, bindings_path: &Path, options: &EvaluationOptions, plan: &QueryPlan, cells: &[Value], timing: &Value) -> Result<(), OutputError> {
    let lease = if options.one_window { "one timing window for every cell of the evaluation, a cell lease of it per cell" } else { "exclusive timing lease per cell" };
    let limits = if options.call_limit_ns.is_some() || options.call_limits.is_object() { "; each call stopped at the cell's call limit (call_limit_ns), the first call over it ends the cell unfinished" } else { "" };
    let record = json!({"query":plan.name,"bindings_key":plan.key,"bindings_file":bindings_path,
        "protocol":format!("1 warm + 3 hot library calls in one worker child per cell; median of the 3 hot wall times; {lease}{limits}"),
        "answer_storage":AnswerStorage::CURRENT.record(),"answers_in_full":options.keep_answers.then(|| home.join("records/evaluation/answers")),"timing":timing,"cells":cells});
    write_json(&home.join("records/evaluation").join(format!("{}.json", plan.name)), &record)
}

/// How cells took the host's timing slot (a query record's `timing`), from what their serving spent on this thread
/// (`spent`, `query::time_ledger`) in `elapsed`: `scope` (the lease rule), the windows taken, each wait by lock (for the
/// window's turn, for the long work that ran at it, for each cell's shell lock), the windows' held time and, of it, the
/// cells' held time (each cell's whole serving), in seconds.
fn timing_record(spent: &TimeLedger, elapsed: Duration, scope: &str) -> Value {
    let seconds = |d: Duration| (d.as_secs_f64() * 1000.0).round() / 1000.0;
    let waits: serde_json::Map<String, Value> =
        spent.waits.iter().map(|(kind, d)| (serde_json::to_value(kind).ok().and_then(|k| k.as_str().map(String::from)).unwrap_or_default(), json!(seconds(*d)))).collect();
    json!({"scope":scope,"timing_windows":spent.windows,"waits_s":waits,"slot_held_s":seconds(spent.slot_held),"cells_held_s":seconds(spent.cells_held),"elapsed_s":seconds(elapsed)})
}

/// The served answer of `served` in full in `dir` (`--keep-answers`), once per distinct answer: `<sha256>.json` named by the
/// SHA-256 of its result wire (`sha256`; without one, by the answer's own record), its rows as PostgreSQL output text.
fn keep_answer(dir: &Path, served: &gendb_runtime::serve::Served, sha256: Option<String>) -> Result<std::path::PathBuf, OutputError> {
    let answer = served.record().map_err(|e| OutputError(e.to_string()))?["answer"].take();
    let name = sha256.unwrap_or_else(|| format!("{:x}", sha2::Sha256::digest(answer.to_string().as_bytes())));
    let file = dir.join(format!("{name}.json"));
    if !file.is_file() {
        write_json(&file, &json!({"wire_sha256":name,"answer":answer}))?;
    }
    Ok(file)
}

/// `evaluation/README.md`: per query a table of binding x worker count with the GenDB median and, when the baselines
/// file has the cell, the target (fastest baseline) and the speedup.
fn readme(summary: &[(String, String, Vec<Value>)], baselines: &Value, bindings_path: &Path) -> String {
    let mut t = format!(
        "# Final evaluation\n\nGenDB served from the admitted packages at the hidden bindings (`{}`), 1 warm + 3 hot library calls per cell, median of the hot calls, one cell at a time under the timing lock. Targets: the fastest of DuckDB and Umbra on the same bindings (`baselines/hidden_results.json`), when present. Raw cells: `records/evaluation/<query>.json`.\n\n**Timing boundaries differ.** A GenDB cell is the wall time of one call of the admitted query library inside the worker process, over stored parts already mapped (no process start, no plan or compile step, no client transfer; the answer is returned as the result wire, not fetched by a client). A baseline cell is the engine's prepared EXECUTE until the engine holds the complete result (for Umbra the server's own time for the statement). Answers are not compared here.\n",
        bindings_path.display()
    );
    let mut speedups = vec![];
    for (name, key, cells) in summary {
        t.push_str(&format!("\n## {name}\n\n| Binding | Workers | GenDB ms | Target ms | Speedup |\n|---|---:|---:|---:|---:|\n"));
        for c in cells {
            let binding = c["binding"].as_str().unwrap_or("-");
            let workers = c["workers"].as_u64().map(|w| w.to_string()).unwrap_or_else(|| "-".into());
            let median = c["median_ns"].as_u64();
            let target_ms = baselines[key][binding][&workers]["target_ms"].as_f64();
            let speedup = match (median, target_ms) {
                (Some(m), Some(t)) if m > 0 => Some(t * 1e6 / m as f64),
                _ => None,
            };
            speedups.extend(speedup);
            let status = if c["status"] == "executed" { median.map(ms).unwrap_or_else(|| "-".into()) } else { format!("{} ({})", c["status"].as_str().unwrap_or("?"), c["reason"].as_str().unwrap_or("")) };
            t.push_str(&format!(
                "| {binding} | {workers} | {status} | {} | {} |\n",
                target_ms.map(|x| format!("{x:.3}")).unwrap_or_else(|| "-".into()),
                speedup.map(|s| format!("{s:.2}x")).unwrap_or_else(|| "-".into())
            ));
        }
    }
    if !speedups.is_empty() {
        let geomean = (speedups.iter().map(|s| s.ln()).sum::<f64>() / speedups.len() as f64).exp();
        t.push_str(&format!("\nGeometric mean speedup over {} cells with a target: {geomean:.2}x.\n", speedups.len()));
    }
    t
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The options parse in any order; a cell's call limit is the file's, else the one value,
    /// else none; seconds may be fractional; a bad value or option is refused.
    #[test]
    fn a_cells_call_limit_is_the_files_else_the_one_value() {
        let dir = crate::controller::test_support::scratch_root("evaluate-options");
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("limits.json");
        std::fs::write(&file, json!({"queries":{"Q10":{"b0":{"32":12.5},"b1":{"1":"x"}}}}).to_string()).unwrap();
        let file = file.to_str().unwrap();
        let options = EvaluationOptions::parse(&["--keep-answers", "--call-limits", file, "--call-limit-seconds", "10"]).unwrap();
        assert!(options.keep_answers);
        assert_eq!(options.call_limit_of("Q10", "b0", 32), Ok(Some(12_500_000_000)), "the file's");
        assert_eq!(options.call_limit_of("Q10", "b0", 64), Ok(Some(10_000_000_000)), "the one value");
        assert!(options.call_limit_of("Q10", "b1", 1).is_err(), "not a number of seconds");
        assert_eq!(EvaluationOptions::parse(&[]).unwrap().call_limit_of("Q10", "b0", 32), Ok(None), "no option: no limit");
        assert!(EvaluationOptions::parse(&["--call-limit-seconds", "0"]).is_err() && EvaluationOptions::parse(&["--call-limit-seconds"]).is_err() && EvaluationOptions::parse(&["--fast"]).is_err());
        assert!(!options.one_window && EvaluationOptions::parse(&["--one-window", "--keep-answers"]).unwrap().one_window, "a window per cell unless --one-window");
    }

    /// Under `--one-window` the cells run back to back in one timing window. From the first cell
    /// to the last the same window holds the slot (the activity lock) and keeps long work out (the long-work lock): long
    /// work that asks during the first cell starts after the last; each cell holds the shell lock, so a shell command
    /// that asks during the first cell runs before the second; nothing is held after the last cell; one window is
    /// counted for three cells (a window per cell by default: three); no cell, no window.
    #[test]
    fn one_window_serves_every_cell_back_to_back_in_one_timing_window() {
        use crate::query::host_locks::holders;
        use std::sync::mpsc::channel;
        let root = crate::controller::test_support::scratch_root("evaluate-one-window");
        std::fs::create_dir_all(&root).unwrap();
        let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        let (said, order) = channel::<&'static str>();
        let mut others = vec![];
        let (cells, spent) = measure(|| {
            in_one_window(&locks, &["b0", "b1", "b2"], |binding: &&'static str| {
                if *binding == "b0" {
                    let (long_work, tell) = (locks.clone(), said.clone());
                    others.push(std::thread::spawn(move || drop(long_work.long_work().map(|_| tell.send("long work").unwrap()))));
                    let (shell, tell) = (locks.clone(), said.clone());
                    others.push(std::thread::spawn(move || {
                        let lease = shell.shell().unwrap();
                        tell.send("shell").unwrap();
                        std::thread::sleep(Duration::from_millis(50));
                        drop(lease);
                    }));
                    std::thread::sleep(Duration::from_millis(300));
                }
                said.send(binding).unwrap();
                (holders(&locks.activity_lock), holders(&locks.long_work_lock()), holders(&locks.shell_lock()).len())
            })
        });
        let cells = cells.unwrap();
        let arrived: Vec<&str> = (0..5).map(|_| order.recv_timeout(Duration::from_secs(10)).unwrap()).collect();
        others.into_iter().for_each(|t| t.join().unwrap());
        assert_eq!(arrived, ["b0", "shell", "b1", "b2", "long work"], "cells in order; the shell command between two cells; long work after the window");
        assert!(cells.iter().all(|(activity, long_work, shell)| activity.len() == 1 && long_work.len() == 1 && *shell == 1), "{cells:?}");
        assert!(cells.iter().all(|c| c.0 == cells[0].0 && c.1 == cells[0].1), "the same window from the first cell to the last: {cells:?}");
        assert_eq!(spent.windows, 1, "{spent:?}");
        assert!(holders(&locks.activity_lock).is_empty() && holders(&locks.long_work_lock()).is_empty() && holders(&locks.shell_lock()).is_empty(), "nothing held after the last cell");
        let ((), per_cell) = measure(|| (0..3).for_each(|_| drop(locks.timing().unwrap())));
        assert_eq!(per_cell.windows, 3, "the default: a window per cell");
        let (none, spent) = measure(|| in_one_window(&locks, &[] as &[&str], |_| ()));
        assert!(none.unwrap().is_empty() && spent.windows == 0, "no cell, no window");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// TPC-H files key `Q01`, the SEC-EDGAR files `Q1`; a name the file lacks keeps the padded form.
    #[test]
    fn binding_keys_follow_the_file() {
        let tpch = json!({"Q01": [], "Q22": []});
        let sec = json!({"Q1": [], "Q24": []});
        assert_eq!([binding_key("q01", &tpch), binding_key("q1", &tpch), binding_key("q22", &tpch)], ["Q01", "Q01", "Q22"]);
        assert_eq!([binding_key("q1", &sec), binding_key("q24", &sec), binding_key("q3", &sec)], ["Q1", "Q24", "Q03"]);
        assert_eq!(binding_key("readings-count", &sec), "readings-count");
    }
}
