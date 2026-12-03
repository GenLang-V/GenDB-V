//! The bindings of a case on its trial data (so that a binding outside its domain, a statement that DuckDB refuses
//! on the data, or a statement with no row at any binding shows before `case_check` and before the case-size build):
//! after a reproducible trial-size build, `case_build` runs each binding of the case once, untimed, in DuckDB on the
//! trial data ([`run`]), and reports per binding its rows or its error.
//!
//! What it refuses is what `case_check` refuses for the same reason at any size (`admission`, facts 5 to 7): a statement
//! or binding that the frontend refuses or that lies outside its declared domain (the statement facts, checked first and
//! without DuckDB), and a binding that DuckDB refuses (its error) or answers with no record. What it only warns about
//! depends on the size: no answer within the call limit, and a statement whose every binding answers with no row (the
//! trial data are small; `case_check` needs a row at the case size).
//!
//! The run: the DuckDB baselines helper (`baselines/duckdb_baselines.py`) through its usual entry with `--timed none`
//! (answers only, nothing timed) at the largest thread count of the workload (as `case_check` answers a timed binding),
//! each call bounded by the call limit, into the trial's baselines folder (`baselines/trial/`, which a trial-size build
//! empties first): its answers stay there (a trial-size `case_check` reuses them), its store is removed. The helper takes
//! the long-work lease itself (`query::host_locks`): the caller runs it outside any lease of its own. Its cost per trial
//! build: the helper's start, its wait for the long-work lease (behind timed cells), the load of the trial data into a
//! DuckDB store, and one untimed call per binding (each at most the call limit). A trial build that is small work (at
//! most `host_locks::SMALL_WORK_BYTES` requested, whose wait for the long-work lease behind timed cells can take
//! minutes for seconds of its own work) runs it as small work too: the helper with `--small-work` takes no
//! lease, runs DuckDB at 1 thread and is confined to the small-work CPU, as the build's generator, statistics and data
//! profile are.
//!
//! Trust: tests of these files by DuckDB, the frontend and host code, not proofs.

use super::admission::{BASELINES_DIRECTORY, DUCKDB_BASELINES, HelperWaits, case_folder, statement_facts};
use super::{Case, TRIAL_SCALE};
use crate::query::host_locks::LOCK_PROTOCOL;
use crate::query::time_ledger::{self, Work};
use crate::workload_folder::requests::{RunContext, ScaleInputs, flat_preparation_request};
use crate::workload_folder::{FolderError, WorkloadFolder, write_request, write_text};
use gendb_frontend::parser::SqlParser;
use serde_json::{Value, json};
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

/// What each record of the run means.
const MEANING: &str = "each binding of the case run once, untimed, by DuckDB on the trial data (the baselines helper with --timed none, at the largest thread count, each call bounded by the call limit): refused when case_check refuses for the same reason at any size (a statement or binding the frontend refuses or outside its declared domain; a binding DuckDB refuses or answers with no record); a call over the call limit, or a statement with no row at every binding, is a warning (the trial data are small)";

/// One binding's outcome on the trial data.
#[derive(Clone, Debug, PartialEq)]
enum Outcome {
    /// DuckDB answered with this many rows.
    Rows(usize),
    /// DuckDB refused the statement at this binding (its error).
    Refused(String),
    /// No answer within the call limit.
    OverCallLimit,
    /// The helper wrote no answer for it (it could not bind the arguments; its errors are on its stderr).
    NoAnswer,
}

/// What [`run`] found: its record, and its refusal.
pub struct TrialBindings {
    /// `status` `answered` (with `warnings` when any) or `refused` (with `refusals`, each a named refusal's text), the
    /// bindings with their outcomes, and the run's time and waits.
    pub record: Value,
    /// The first refusal, with the other refusals' count, every binding's outcome and what to do; `None` when the run
    /// refuses nothing.
    pub refusal: Option<FolderError>,
}

/// Run the bindings of `case` (of `workload`) on its trial data (module documentation), with `python` (the
/// interpreter of the DuckDB helpers) under the machine `ctx` (its host locks; its work folder holds the frontend's
/// scratch). `Err` when the run itself failed (the helper could not start, or ended with a usage error): no fact about
/// the case.
/// `small_work`: the CPU of small work when the build is small work (module documentation).
pub fn run(workload: &WorkloadFolder, case: &Case, parser: &SqlParser, python: &Path, ctx: &RunContext, small_work: Option<usize>) -> Result<TrialBindings, FolderError> {
    let started = Instant::now();
    let folder = case_folder(workload, case, TRIAL_SCALE)?;
    // The statement facts first: they need no DuckDB and refuse at any size.
    let statements = statement_facts(workload, &folder, TRIAL_SCALE, parser, &ctx.work.join("frontend"));
    if !statements.is_empty() {
        let record = json!({"status":"refused","meaning":MEANING,"refusals":statements.iter().map(ToString::to_string).collect::<Vec<_>>(),"bindings":[],"warnings":[],
            "seconds":started.elapsed().as_secs_f64()});
        return Ok(TrialBindings { refusal: first_refusal(statements, &record), record });
    }
    let dir = case.root.join(BASELINES_DIRECTORY).join(TRIAL_SCALE);
    let threads = if small_work.is_some() { 1 } else { folder.settings.threads().into_iter().max().unwrap_or(1) };
    let limit = folder.settings.call_limit_seconds();
    let inputs = ScaleInputs { name: TRIAL_SCALE.to_string(), locations: folder.locations(TRIAL_SCALE)?, capture: None, data_size: folder.data_size(TRIAL_SCALE)?, baselines: None };
    let request = flat_preparation_request(&folder, ctx, &inputs, &dir.join("library"))?;
    let (request_file, bindings_file) = (dir.join("request.json"), dir.join("bindings.json"));
    write_request(&request_file, &request)?;
    let visible = folder.visible_bindings(TRIAL_SCALE)?;
    write_text(&bindings_file, &(serde_json::to_string_pretty(&visible).expect("JSON values serialize") + "\n"))?;
    let mut command = Command::new(python);
    command
        .arg(DUCKDB_BASELINES)
        .args([request_file.as_os_str(), bindings_file.as_os_str(), dir.as_os_str()])
        .args(["--timed", "none", "--threads", &threads.to_string(), "--call-limit-seconds", &limit.to_string(), "--lock-protocol", &LOCK_PROTOCOL.to_string()]);
    if let Some(cpu) = small_work {
        command.arg("--small-work");
        crate::workload_folder::data::duckdb::confine_to_cpu(&mut command, cpu);
    }
    let output = command.output().map_err(|e| FolderError::new("duckdb_failure", format!("{}: {e}", python.display())))?;
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
    let waits = HelperWaits::of_output(&output.stdout);
    let helper_waits = HelperWaits::read(&waits);
    helper_waits.count();
    let load_seconds = read(&dir.join("load.json")).and_then(|l| l["seconds"].as_f64()).unwrap_or(0.0);
    // The store is disposable: the answers stay.
    for store in ["duckdb.db", "duckdb.db.wal", "load.json"] {
        let _ = std::fs::remove_file(dir.join(store));
    }
    if !matches!(output.status.code(), Some(0 | 1)) {
        let reason = if output.status.code() == Some(2) { "duckdb_missing" } else { "duckdb_failure" };
        return Err(FolderError::new(reason, format!("{DUCKDB_BASELINES} ended with {}: {stderr}", output.status)));
    }
    // The helper's time less its wait: the load, then the answers.
    let helper_seconds = started.elapsed().as_secs_f64() - helper_waits.total();
    time_ledger::add_work(Work::Loaded, Duration::from_secs_f64(load_seconds.max(0.0)));
    let mut bindings = vec![];
    let (mut refusals, mut warnings) = (vec![], vec![]);
    for query in &folder.queries {
        let mut rows_seen: Vec<usize> = vec![];
        let listed = visible["queries"][&query.name].as_array().cloned().unwrap_or_default();
        for binding in &listed {
            let id = binding["binding_id"].as_str().unwrap_or_default();
            let answer_file = dir.join("answers/duckdb").join(&query.name).join(format!("{id}.json"));
            let outcome = outcome(read(&answer_file).as_ref());
            match &outcome {
                Outcome::Rows(rows) => rows_seen.push(*rows),
                Outcome::Refused(error) => refusals.push(FolderError::new("case_unanswerable", format!("{} {id}: DuckDB refused it on the trial data: {error} ({})", query.name, answer_file.display()))),
                Outcome::NoAnswer => refusals.push(FolderError::new("case_unanswerable", format!("{} {id}: DuckDB gave no answer ({}; the helper's errors: {stderr})", query.name, answer_file.display()))),
                Outcome::OverCallLimit => warnings.push(format!("{} {id}: DuckDB did not answer within the call limit of {limit} s on the trial data; case_check refuses a binding that DuckDB does not answer within the call limit, and the case is larger", query.name)),
            }
            bindings.push(json!({"query":query.name,"binding":id,"arguments":binding["arguments"],"outcome":outcome_view(&outcome),"answer":answer_file}));
        }
        if !rows_seen.is_empty() && rows_seen.len() == listed.len() && rows_seen.iter().all(|rows| *rows == 0) {
            warnings.push(format!("{}: no binding has rows on the trial data; case_check needs at least one binding with rows on the case data", query.name));
        }
    }
    let status = if refusals.is_empty() { "answered" } else { "refused" };
    let record = json!({"status":status,"meaning":MEANING,"threads":threads,"small_work":small_work.map(|cpu| json!({"cpu":cpu,"lease":"none"})),"call_limit_seconds":limit,"bindings":bindings,"refusals":refusals.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "warnings":warnings,"seconds":started.elapsed().as_secs_f64(),"helper_seconds":helper_seconds,"load_seconds":load_seconds,"waits":waits,"answers":dir.join("answers/duckdb"),"stderr":stderr});
    Ok(TrialBindings { refusal: first_refusal(refusals, &record), record })
}

/// The first of `refusals` (none: `None`), with the count of the others, every binding's outcome in `record` and what to
/// do.
fn first_refusal(refusals: Vec<FolderError>, record: &Value) -> Option<FolderError> {
    let more = if refusals.len() > 1 { format!(" ({} more: the full result)", refusals.len() - 1) } else { String::new() };
    let first = refusals.into_iter().next()?;
    let outcomes = outcomes_line(record).map(|line| format!(". {line}")).unwrap_or_default();
    Some(FolderError::new(first.reason, format!("{}{more}{outcomes}. The trial data and its record stay: fix bindings.json, the statement or the generator, then run case_build with size \"trial\" again", first.detail)))
}

/// Every binding's outcome in one line (`Bindings on the trial data: Q15 v0: 12 rows; Q15 neg: refused by DuckDB (...)`),
/// `None` when the record has no binding.
pub fn outcomes_line(record: &Value) -> Option<String> {
    let bindings = record["bindings"].as_array().filter(|b| !b.is_empty())?;
    let each: Vec<String> = bindings.iter().map(|b| {
        let outcome = &b["outcome"];
        let text = match outcome["kind"].as_str() {
            Some("rows") => format!("{} row{}", outcome["rows"], if outcome["rows"] == 1 { "" } else { "s" }),
            Some("refused") => format!("refused by DuckDB ({})", outcome["error"].as_str().unwrap_or_default()),
            Some("over_call_limit") => "no answer within the call limit".to_string(),
            _ => "no answer".to_string(),
        };
        format!("{} {}: {text}", b["query"].as_str().unwrap_or_default(), b["binding"].as_str().unwrap_or_default())
    }).collect();
    Some(format!("Bindings on the trial data: {}", each.join("; ")))
}

/// A binding's outcome from its answer record (`answers/duckdb/<query>/<binding>.json`; `None`: none written).
fn outcome(answer: Option<&Value>) -> Outcome {
    match answer {
        None => Outcome::NoAnswer,
        Some(record) if record["ok"] == true => Outcome::Rows(record["run"]["result"].as_array().map_or(0, Vec::len)),
        Some(record) if record.get("unfinished").is_some() => Outcome::OverCallLimit,
        Some(record) => Outcome::Refused(record["error"].as_str().map_or_else(|| record["error"].to_string(), str::to_string)),
    }
}

/// An outcome as records show it.
fn outcome_view(outcome: &Outcome) -> Value {
    match outcome {
        Outcome::Rows(rows) => json!({"kind":"rows","rows":rows}),
        Outcome::Refused(error) => json!({"kind":"refused","error":error}),
        Outcome::OverCallLimit => json!({"kind":"over_call_limit"}),
        Outcome::NoAnswer => json!({"kind":"no_answer"}),
    }
}

fn read(path: &Path) -> Option<Value> {
    std::fs::read_to_string(path).ok().and_then(|t| serde_json::from_str(&t).ok())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An answer record gives its rows, DuckDB's refusal or the call limit; none written is no answer. The refusal of a
    /// run is its first refusal by name, with the count of the others, every binding's outcome and what to do; a run that
    /// refuses nothing has none.
    #[test]
    fn the_bindings_on_the_trial_data_read_as_rows_errors_and_warnings() {
        assert_eq!(outcome(Some(&json!({"ok":true,"run":{"result":[[1],[2]]}}))), Outcome::Rows(2));
        assert_eq!(outcome(Some(&json!({"ok":false,"error":"Overflow in multiplication of DECIMAL(18)"}))), Outcome::Refused("Overflow in multiplication of DECIMAL(18)".into()));
        assert_eq!(outcome(Some(&json!({"ok":false,"error":"interrupted","unfinished":{"call":"untimed","limit_seconds":60}}))), Outcome::OverCallLimit);
        assert_eq!(outcome(None), Outcome::NoAnswer);
        let binding = |id: &str, outcome: &Outcome| json!({"query":"Q15","binding":id,"outcome":outcome_view(outcome)});
        let record = json!({"bindings":[binding("sum", &Outcome::Rows(1)), binding("tie", &Outcome::Rows(0)), binding("neg", &Outcome::Refused("Overflow".into())), binding("slow", &Outcome::OverCallLimit)]});
        let refusals = vec![FolderError::new("case_unanswerable", "Q15 neg: DuckDB refused it on the trial data: Overflow (a.json)"), FolderError::new("case_unanswerable", "Q15 x: no answer")];
        let refused = first_refusal(refusals, &record).unwrap();
        assert_eq!(refused.reason, "case_unanswerable");
        assert_eq!(refused.detail, "Q15 neg: DuckDB refused it on the trial data: Overflow (a.json) (1 more: the full result). Bindings on the trial data: Q15 sum: 1 row; Q15 tie: 0 rows; \
Q15 neg: refused by DuckDB (Overflow); Q15 slow: no answer within the call limit. The trial data and its record stay: fix bindings.json, the statement or the generator, then run case_build with size \"trial\" again");
        let outside = vec![FolderError::new("case_binding_outside_domain", "Q15 v0: $1 = 1990-01-01 is outside its declared domain [1992-01-01, 1998-12-31]")];
        let no_bindings = json!({"bindings":[]});
        assert_eq!((first_refusal(outside, &no_bindings).unwrap().reason, outcomes_line(&no_bindings)), ("case_binding_outside_domain", None));
        assert!(first_refusal(vec![], &json!({"bindings":[binding("v0", &Outcome::Rows(3))]})).is_none());
    }
}
