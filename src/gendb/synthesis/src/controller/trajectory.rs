//! Framework-observed trajectory of one author session: author-local job counts, unchanged resubmission detection
//! and the counters of the final summary. Everything here is read from durable records of the run; nothing is
//! measured again.

use super::layout::RunLayout;
use super::ledger::{LedgerState, Trial};
use super::records::{self, RecordError};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// Counts of the author's local diagnostic jobs (`calls/*/local-jobs`). Local jobs are diagnostics: they never count
/// as submissions and never replace official evaluation.
#[derive(Clone, Debug, Default, Serialize, PartialEq)]
pub struct LocalJobSummary {
    pub jobs: u64,
    pub by_action: BTreeMap<String, u64>,
    /// `trial` and `profile` jobs.
    pub local_trials: u64,
    pub failed_jobs: u64,
    /// The last job record (by call, then job id): status, action, error class and where the full record is.
    pub latest: Value,
}

/// Job records of one `local-jobs` directory: `<job>/result.json` directories and flat refusal records. Service
/// bookkeeping files and records without a final status are not jobs.
fn job_records(jobs: &Path) -> Result<Vec<(PathBuf, Value)>, RecordError> {
    let mut found = vec![];
    for entry in fs::read_dir(jobs).map_err(|e| RecordError::new(jobs, e))? {
        let path = entry.map_err(|e| RecordError::new(jobs, e))?.path();
        let record = if path.is_dir() { path.join("result.json") } else { path };
        let service_file = record.file_name().is_some_and(|name| name == "service.json" || name == "service-finished.json");
        if !record.is_file() || service_file {
            continue;
        }
        let value: Value = records::read_json(&record)?;
        if value["status"] == "completed" || value["status"] == "refused" {
            found.push((record, value));
        }
    }
    Ok(found)
}

/// The call directories of the session in call order, with their call numbers (`calls/NNNN`).
fn call_directories(layout: &RunLayout) -> Result<Vec<(u64, PathBuf)>, RecordError> {
    let calls = layout.calls();
    if !calls.is_dir() {
        return Ok(vec![]);
    }
    let mut found = vec![];
    for entry in fs::read_dir(&calls).map_err(|e| RecordError::new(&calls, e))? {
        let path = entry.map_err(|e| RecordError::new(&calls, e))?.path();
        if let Some(call) = path.file_name().and_then(|name| name.to_str()).and_then(|name| name.parse::<u64>().ok()) {
            found.push((call, path));
        }
    }
    found.sort();
    Ok(found)
}

/// The job records of one call directory's `local-jobs`, by job id, each (job id, action) once (one job may leave a
/// result and a service refusal record).
fn call_jobs(call_dir: &Path) -> Result<Vec<(PathBuf, Value)>, RecordError> {
    let jobs = call_dir.join("local-jobs");
    if !jobs.is_dir() {
        return Ok(vec![]);
    }
    let mut records = job_records(&jobs)?;
    records.sort_by_key(|(path, value)| (value["job_id"].as_u64().unwrap_or(0), path.clone()));
    let mut seen = std::collections::BTreeSet::new();
    records.retain(|(_, value)| seen.insert((value["job_id"].as_u64().unwrap_or(0), value["action"].as_str().unwrap_or("unknown").to_string())));
    Ok(records)
}

/// The local jobs of the call directory `call_dir` that have no result (jobs a stopped run lost, so
/// that the next call's prompt can name them): a job folder `<NNNN>-<job_name>` with its request and no final
/// `result.json` (started, never ended), and a job call the tool server recorded as sent (`tools::mcp::SENT_PREFIX`)
/// whose answer never came back and whose job has no folder (never started). Each `{job_name, action, case, started}`,
/// in the order the calls were sent.
pub fn lost_jobs(call_dir: &Path) -> Vec<Value> {
    let jobs = call_dir.join("local-jobs");
    let Ok(entries) = fs::read_dir(&jobs) else { return vec![] };
    let mut folders = vec![];
    for path in entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()) {
        let request: Value = records::read_json(&path.join("request.json")).unwrap_or(Value::Null);
        if request.is_null() {
            continue;
        }
        let ended = records::read_json::<Value>(&path.join("result.json")).is_ok_and(|r| r["status"] == "completed" || r["status"] == "refused");
        folders.push((request, ended));
    }
    let entry = |job_name: &Value, action: &Value, case: &Value, started: bool, received: &Value| {
        json!({"job_name":job_name,"action":action,"case":case,"started":started,"received_unix_ms":received})
    };
    let mut lost: Vec<Value> = folders
        .iter()
        .filter(|(_, ended)| !ended)
        .map(|(request, _)| entry(&request["arguments"]["job_name"], &request["action"], &request["arguments"]["case"], true, &request["received_unix_ms"]))
        .collect();
    for (_, sent) in crate::tools::mcp::sent_records(&jobs) {
        let started = folders.iter().any(|(request, _)| request["received_unix_ms"] == sent["received_unix_ms"] && request["arguments"]["job_name"] == sent["job_name"]);
        if sent["answered_unix_ms"].is_null() && !started {
            lost.push(entry(&sent["job_name"], &sent["tool"], &sent["arguments"]["case"], false, &sent["received_unix_ms"]));
        }
    }
    lost.sort_by_key(|job| job["received_unix_ms"].as_u64().unwrap_or(0));
    lost
}

/// Summarize the author-local job records of the calls `include` selects (by call number).
pub fn local_job_summary(layout: &RunLayout, include: impl Fn(u64) -> bool) -> Result<LocalJobSummary, RecordError> {
    let mut summary = LocalJobSummary { latest: Value::Null, ..Default::default() };
    for (call, call_dir) in call_directories(layout)?.into_iter().filter(|(call, _)| include(*call)) {
        for (record, value) in call_jobs(&call_dir)? {
            let action = value["action"].as_str().unwrap_or("unknown").to_string();
            summary.jobs += 1;
            if matches!(action.as_str(), "trial" | "profile") {
                summary.local_trials += 1;
            }
            *summary.by_action.entry(action).or_default() += 1;
            if value["status"] == "refused" {
                summary.failed_jobs += 1;
            }
            summary.latest = json!({"call":call,"status":value["status"],"action":value["action"],"job_id":value["job_id"],
                "error":value["error"],"failure_class":value["failure_class"],"result_status":value.pointer("/result/status"),
                "workers":value.pointer("/result/workers"),"result_record":record,"diagnostic_only":true});
        }
    }
    Ok(summary)
}

/// One local trial or profile as the next attempt's handoff lists it: when, which crate version (`crate_version`, a
/// short identity of the frozen author sources), verified or not, and per (binding, workers) cell its status and hot
/// median.
fn local_trial_entry(call: &str, record: &Value, path: &Path) -> Value {
    let result = &record["result"];
    let cells: Vec<Value> = result
        .pointer("/real_data/cells")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .map(|cell| json!({"binding":cell["binding"],"workers":cell["workers"],"status":cell["status"],"median_hot_ns":cell["median_hot_wall_ns"]}))
        .collect();
    let job = path.parent().and_then(|dir| dir.file_name()).and_then(|name| name.to_str()).unwrap_or_default();
    // The job's request names the workload statement of a diagnostic query (workload role only).
    let request: Value = path.parent().and_then(|dir| fs::read(dir.join("request.json")).ok()).and_then(|b| serde_json::from_slice(&b).ok()).unwrap_or_default();
    // A held case's name as its argument names it (its folder's name); an A/B trial's cells: both versions' states.
    let case = request["arguments"]["case"].as_str().and_then(|c| Path::new(c).file_name()).map(|n| n.to_string_lossy().into_owned());
    let ab: Vec<Value> = result["ab"]["cells"].as_array().into_iter().flatten()
        .map(|cell| json!({"binding":cell["binding"],"workers":cell["workers"],"this":cell["this"],"against":cell["against"]}))
        .collect();
    json!({"call":call,"job_id":record["job_id"],"job":job,"statement":request["arguments"]["statement"],"action":record["action"],"status":record["status"],
        "crate_version":result["crate_version"],"verified":record["verification"] != "verification_not_run",
        "failure_class":record["failure_class"],"cells":cells,"case":case,"ab":ab,"against_crate":result["ab"]["against"]["crate_version"],"record":path})
}

/// GenDB's facts for the fresh provider session of a new attempt (with the author's notes) that starts with call
/// `current_call`: the log of every local trial and profile of the earlier calls (crate version, cells, times, verified
/// or not), what `code_of` says about each submission's frozen code (`RolePolicy::submission_code`), the author's
/// `NOTES.md` text, and the paths where the code and records stay. The official per-submission results are added by
/// the role policy, which knows the targets. Nothing before the first provider session: the first session of the
/// first attempt has no handoff (a fresh session replacing an exhausted one of the same attempt gets it).
pub fn attempt_handoff(layout: &RunLayout, state: &LedgerState, current_call: u64, code_of: impl Fn(&Trial) -> Value) -> Result<Value, RecordError> {
    let earlier_session = state.calls.iter().any(|call| call.receipt.as_ref().is_some_and(|receipt| receipt.raw_result.is_some()));
    if state.trials.is_empty() && !earlier_session {
        return Ok(Value::Null);
    }
    let mut trials = vec![];
    for (call, call_dir) in call_directories(layout)?.into_iter().filter(|(call, _)| *call < current_call) {
        let call = format!("{call:04}");
        for (path, record) in call_jobs(&call_dir)?.iter().filter(|(_, r)| matches!(r["action"].as_str(), Some("trial" | "profile"))) {
            trials.push(local_trial_entry(&call, record, path));
        }
    }
    let submission_code: Vec<Value> = state.trials.iter().map(|trial| json!({"iteration":trial.iteration,"code":code_of(trial)})).collect();
    let workspace = layout.workspace();
    let notes_path = workspace.join(super::layout::NOTES_FILE);
    let notes = fs::read_to_string(&notes_path).ok();
    Ok(json!({"local_trials":trials,"submission_code":submission_code,
        "notes":{"file":notes_path,"text":notes},
        "paths":{"workspace":workspace,"earlier_prompts":layout.calls(),"submission_records":layout.iterations()}}))
}

/// A frozen candidate with every captured module source path replaced by the file's bytes, so two submissions
/// compare equal exactly when every non-path field and every source byte is equal.
#[derive(PartialEq)]
struct EffectiveCandidate {
    candidate: Value,
    sources: Vec<Vec<u8>>,
}

/// Convention for roles: a frozen candidate lists its captured sources as `modules[].source` paths.
fn effective_candidate(frozen_candidate: &Path) -> Result<Option<EffectiveCandidate>, RecordError> {
    if !frozen_candidate.is_file() {
        return Ok(None);
    }
    let mut candidate: Value = records::read_json(frozen_candidate)?;
    let mut sources = vec![];
    if let Some(modules) = candidate.get_mut("modules").and_then(Value::as_array_mut) {
        for (index, module) in modules.iter_mut().enumerate() {
            if let Some(source) = module.get("source").and_then(Value::as_str).map(PathBuf::from) {
                sources.push(fs::read(&source).map_err(|e| RecordError::new(&source, e))?);
                module["source"] = json!(format!("captured-source-modules-{index}"));
            }
        }
    }
    Ok(Some(EffectiveCandidate { candidate, sources }))
}

/// The earliest prior submission whose frozen candidate is effectively identical to `frozen_candidate`, with its
/// evaluation. Only candidates with captured modules are compared. A prior evaluation that failed in the framework
/// (`Trial::framework_failure`) judged nothing about the candidate and is never reused.
pub fn unchanged_prior_submission(
    layout: &RunLayout,
    frozen_candidate: &Path,
    prior_trials: &[Trial],
) -> Result<Option<(u32, Value)>, RecordError> {
    let has_modules = records::read_json::<Value>(frozen_candidate)?.get("modules").is_some_and(Value::is_array);
    let Some(current) = has_modules.then(|| effective_candidate(frozen_candidate)).transpose()?.flatten() else {
        return Ok(None);
    };
    for trial in prior_trials.iter().filter(|trial| !trial.framework_failure()) {
        if effective_candidate(&layout.frozen_candidate(trial.iteration))?.as_ref() == Some(&current) {
            return Ok(Some((trial.iteration, trial.evaluation.clone())));
        }
    }
    Ok(None)
}

/// Separate counters of author calls, submissions, distinct code versions, measured improvements and local jobs.
#[derive(Clone, Debug, Serialize)]
pub struct TrajectoryAccounting {
    pub author_calls: usize,
    /// Calls without a successful candidate output (including unsettled ones).
    pub failed_author_calls: usize,
    pub candidate_submissions: usize,
    /// Ineligible submissions that were not unchanged resubmissions.
    pub failed_submissions: usize,
    pub duplicate_submissions: usize,
    pub distinct_code_versions: usize,
    pub timed_submitted_trials: usize,
    /// New code versions with a median below the best earlier median of this run at some (binding, worker count) cell.
    pub improvements: u64,
    /// The transport's per-call tool visibility record (`tool-capabilities.json`), when it wrote one.
    pub tool_capabilities: Vec<Value>,
    pub local: LocalJobSummary,
}

pub fn trajectory_accounting(layout: &RunLayout, state: &LedgerState) -> Result<TrajectoryAccounting, RecordError> {
    let tool_capabilities = state
        .calls
        .iter()
        .map(|call| {
            let path = layout.call(call.id).join("tool-capabilities.json");
            let snapshot: Value = if path.is_file() { records::read_json(&path)? } else { Value::Null };
            Ok(json!({"call_id":call.id,"record":path,"visible_tools":snapshot["visible_tools"],
                "required_tools":snapshot["required_tools"],"missing_required_tools":snapshot["missing_required_tools"],
                "mcp_servers":snapshot["mcp_servers"]}))
        })
        .collect::<Result<Vec<_>, RecordError>>()?;
    let failed_author_calls = state
        .calls
        .iter()
        .filter(|call| call.receipt.as_ref().is_none_or(|receipt| receipt.outcome != "success" || receipt.output.is_none()))
        .count();
    let failed_submissions =
        state.trials.iter().filter(|trial| !trial.eligible() && !trial.is_unchanged_resubmission()).count();
    let timed_submitted_trials = state
        .trials
        .iter()
        .filter(|trial| trial.evaluation["measurements"].as_array().is_some_and(|cells| !cells.is_empty()))
        .count();
    let mut versions: Vec<EffectiveCandidate> = vec![];
    let mut duplicate_submissions = 0usize;
    let mut best_median_ns = BTreeMap::<(String, u64), u64>::new();
    let mut improvements = 0u64;
    for trial in &state.trials {
        // A submission without a frozen candidate (for example a failed freeze) counts as a new version.
        let new_version = match effective_candidate(&layout.frozen_candidate(trial.iteration))? {
            None => true,
            Some(version) if versions.contains(&version) => false,
            Some(version) => {
                versions.push(version);
                true
            }
        };
        if !new_version {
            duplicate_submissions += 1;
            continue;
        }
        let mut improved = false;
        for (binding, workers, median_ns) in trial.medians() {
            let best = best_median_ns.entry((binding, workers)).or_insert(median_ns);
            improved |= median_ns < *best;
            *best = (*best).min(median_ns);
        }
        improvements += u64::from(improved);
    }
    Ok(TrajectoryAccounting {
        author_calls: state.calls.len(),
        failed_author_calls,
        candidate_submissions: state.trials.len(),
        failed_submissions,
        duplicate_submissions,
        distinct_code_versions: versions.len(),
        timed_submitted_trials,
        improvements,
        tool_capabilities,
        local: local_job_summary(layout, |_| true)?,
    })
}

#[cfg(test)]
mod lost_job_tests {
    use super::*;

    /// The lost jobs of an interrupted call (for example three races and a case_add lost at a stop, and one call answered
    /// "running" without a job folder): a started job without a result, and a sent call whose answer never came back and
    /// whose job never started; not an ended job, nor a sent call that was answered.
    #[test]
    fn an_interrupted_call_names_its_jobs_without_a_result() {
        let root = crate::controller::test_support::scratch_root("trajectory-lost-jobs");
        let jobs = root.join("calls/0001/local-jobs");
        let job = |dir: &str, name: &str, action: &str, case: Value, received: u64, ended: bool| {
            fs::create_dir_all(jobs.join(dir)).unwrap();
            records::write_new_json(&jobs.join(dir).join("request.json"), &json!({"action":action,"arguments":{"job_name":name,"case":case},"received_unix_ms":received})).unwrap();
            if ended {
                records::write_new_json(&jobs.join(dir).join("result.json"), &json!({"status":"completed","action":action,"job_id":1})).unwrap();
            }
        };
        job("0015-c-corr", "c-corr", "case_check", json!("cases/corr"), 100, true);
        job("0016-t5-scatter", "t5-scatter", "trial", json!("cases/scatter"), 200, false);
        let sent = |file: &str, name: &str, tool: &str, received: u64, answered: bool| {
            let mut record = json!({"ordinal":1,"tool":tool,"job_name":name,"arguments":{"job_name":name,"case":"cases/corr"},"received_unix_ms":received});
            if answered {
                record["answered_unix_ms"] = json!(received + 5);
            }
            records::write_new_json(&jobs.join(file), &record).unwrap();
        };
        sent("sent-0001-c-corr.json", "c-corr", "case_check", 100, true);
        sent("sent-0002-t5-scatter.json", "t5-scatter", "trial", 200, false);
        sent("sent-0003-a-corr.json", "a-corr", "case_add", 300, false);
        let lost = lost_jobs(&root.join("calls/0001"));
        let names: Vec<(&str, &str, bool)> = lost.iter().map(|j| (j["job_name"].as_str().unwrap(), j["action"].as_str().unwrap(), j["started"] == true)).collect();
        assert_eq!(names, [("t5-scatter", "trial", true), ("a-corr", "case_add", false)]);
        assert_eq!(lost[1]["case"], "cases/corr");
        fs::remove_dir_all(&root).unwrap();
    }
}
