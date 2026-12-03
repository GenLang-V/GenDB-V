//! The plain-text answer of every local job, written for its reader (the author): the whole MCP answer of the job's tool
//! call (`super::mcp`). The job record keeps it as `summary_text`; the full JSON stays in the job's `result.json`, which
//! the answer names on its last line. One form for every job: a first line that names the job and its outcome, then
//! short lines and Markdown tables in CURRENT FACTS' units (`prompts::data_sections::format`) and the prompt's words: a
//! cell's **target** (the faster of DuckDB and Umbra there), its **ratio** (the time over the target), **unfinished** (no
//! answer within the call limit), the **call limit**. The answer shows no hash but a crate's short identity (the one the
//! submission lines use), and no path but the job's full record and the author's own inputs (cases, the workspace).
//!
//! Every job is answered ([`completed`], [`refused`]): the case tools (`case_build`: the generator's time, memory, size,
//! the data size against the limit and the data profile beside the given data's; `case_check`: each fact, one row per
//! cell with DuckDB's, Umbra's and the target's times, the phases with their waits; `case_add`: per cell the incumbent's
//! and the selected version's times and ratios, the noise; `case_release`, `case_retire`: what was freed), each with the
//! cases' disk (the run's use, the session's own use and its share); `trial` (one line per cell: the answer, the time, the
//! target, the ratio; or both versions of an A/B trial and their ratio), `profile` (the calls' wall and CPU times and the
//! tasks' row ranges), `check`, `verify`, `compile` (pass, or the first errors verbatim; the report's form), the storage
//! tools and `catalog`; a refusal says its message and its class. Every job says where its time went, as its second
//! line ([`with_times`]): queued in the session, each wait for the host by what held it, each kind of work, and the
//! rest; the parts sum to the job's time. An engine author's trial and profile (another result form) answer with their
//! compact record as JSON.
//!
//! Display only: every value is read from the job's result; nothing is decided here.

use super::bench::UNVERIFIED_LABEL;
use super::{CaseSize, LocalJobArguments, ToolAction};
use crate::prompts::data_sections::format::{Align, decimal, ms, number, plain, size, table};
use crate::prompts::data_sections::profile;
use crate::query::time_ledger::TimeLedger;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;

/// The most characters of a refusal's message an answer shows (the full message is in the record): the first errors of
/// a Verus run verbatim, not every one.
const MESSAGE_CHARACTERS: usize = 6000;

/// What an answer names besides the result: the job, the case its `case` argument names as the session names it
/// (`generalization::case_set::CaseNames`), the job's directory (whose frozen crate the Verus messages name: they are
/// shown relative to the crate) and its full record.
pub struct JobText<'a> {
    pub action: ToolAction,
    pub arguments: &'a LocalJobArguments,
    pub case: Option<String>,
    pub job_dir: &'a Path,
    pub result_file: &'a Path,
}

impl JobText<'_> {
    fn name(&self) -> &str {
        &self.arguments.job_name
    }

    /// The data a trial or profile ran on.
    fn data(&self) -> String {
        self.case.as_ref().map_or_else(|| "the given database".to_string(), |c| format!("case {c}"))
    }

    /// The last line: the full record.
    fn record_line(&self) -> String {
        format!("Full result: `{}`", self.result_file.display())
    }

    /// `text` with the paths of the job's frozen crate shown relative to the crate (`<crate>/src/...`): the same file
    /// of the candidate's crate in the workspace.
    fn crate_relative(&self, text: &str) -> String {
        let frozen = format!("{}/", self.job_dir.join("frozen").join("crate").display());
        text.replace(&frozen, "<crate>/")
    }
}

/// The answer of a completed job (module documentation).
pub fn completed(job: &JobText<'_>, result: &Value) -> String {
    let mut lines = match job.action {
        ToolAction::CaseBuild => case_build(job, result),
        ToolAction::CaseCheck => case_check(job, result),
        ToolAction::CaseAdd => case_add(job, result),
        ToolAction::CaseRelease | ToolAction::CaseRetire => case_upkeep(job, result),
        ToolAction::Trial if result["ab"].is_object() => ab_trial(job, result),
        ToolAction::Trial if result["real_data"]["cells"].is_array() => trial(job, result),
        ToolAction::Profile if result["real_data"]["cells"].is_array() => profile(job, result),
        ToolAction::Check | ToolAction::StorageCheck => check(job, result),
        ToolAction::Verify | ToolAction::StorageVerify => verify(job, result),
        ToolAction::Compile | ToolAction::StorageCompile => compile(job, result),
        ToolAction::StorageBuild | ToolAction::StorageRegister => storage_build(job, result),
        ToolAction::Catalog => catalog(job, result),
        _ => compact(job, result),
    };
    lines.push(job.record_line());
    lines.join("\n")
}

/// The answer of a refused job: its class, then its message (the first [`MESSAGE_CHARACTERS`] characters; paths of the
/// frozen crate relative to the crate).
pub fn refused(job: &JobText<'_>, error: &AdmissionError) -> String {
    let message = job.crate_relative(&error.message);
    let shown = match message.char_indices().nth(MESSAGE_CHARACTERS) {
        Some((end, _)) => format!("{}\n... ({} more characters: the full result)", &message[..end], message[end..].chars().count()),
        None => message,
    };
    [format!("{} {}: refused ({}).", job.action.name(), job.name(), error.class.name()), shown, job.record_line()].join("\n")
}

/// The answer of a job record without its text (a record of an older GenDB, read back by `wait`): its outcome, its
/// error and its full record.
pub fn of_record(record: &Value) -> String {
    let head = format!("{} job {}: {}", plain(&record["action"]), plain(&record["job_id"]), plain(&record["status"]));
    let error = record["error"].as_str().map(|e| format!("\n{e}")).unwrap_or_default();
    format!("{head}.{error}\nFull result: `{}`", plain(&record["result_record"]))
}

/// `text` with the job's [`time_line`] as its second line (`times`: the job record's `times`, `query::time_ledger`), and
/// for a job that held the host's timing slot its [`slot_line`] after it.
pub fn with_times(text: String, times: &Value) -> String {
    let line = match slot_line(times) {
        Some(slot) => format!("{}\n{slot}", time_line(times)),
        None => time_line(times),
    };
    match text.split_once('\n') {
        Some((first, rest)) => format!("{first}\n{line}\n{rest}"),
        None => format!("{text}\n{line}"),
    }
}

/// What a timed job cost the host's one timing slot, in one line (a trial can take the slot for minutes, which the rest
/// of its answer does not show): how long its timing windows held the slot (no other session's timing ran meanwhile)
/// and, of it, its timed calls (the cells: each child from its start to the end of its calls); `None` for a job that
/// held no window.
pub fn slot_line(times: &Value) -> Option<String> {
    let (ledger, _, _) = TimeLedger::from_view(times);
    (ledger.windows > 0 || !ledger.slot_held.is_zero()).then(|| {
        format!("Timing slot: held {:.1} s (no other timing on the host ran meanwhile); of it, its timed calls {:.1} s.", ledger.slot_held.as_secs_f64(), ledger.cells_held.as_secs_f64())
    })
}

/// Where a job's time went, in one line (module documentation): its total, then queued in the session, the waits for the
/// host by what held it (when any), each kind of work done (when any), and the rest; in seconds, each part apart, their
/// sum the total.
pub fn time_line(times: &Value) -> String {
    let (ledger, queued, elapsed) = TimeLedger::from_view(times);
    let s = |d: std::time::Duration| format!("{:.1} s", d.as_secs_f64());
    let mut parts = vec![format!("queued in this session {}", s(queued + ledger.queued))];
    if ledger.waited() > std::time::Duration::ZERO {
        let each: Vec<String> = ledger.waits.iter().filter(|(_, d)| !d.is_zero()).map(|(kind, d)| format!("{} {}", kind.words(), s(*d))).collect();
        parts.push(format!("waited for the host {} ({})", s(ledger.waited()), each.join(", ")));
    }
    parts.extend(ledger.work.iter().filter(|(_, d)| !d.is_zero()).map(|(kind, d)| format!("{} {}", kind.words(), s(*d))));
    parts.push(format!("other {}", s(elapsed.saturating_sub(ledger.waited() + ledger.worked() + ledger.queued))));
    format!("Time {}: {}.", s(queued + elapsed), parts.join("; "))
}

/// The cases' disk as every case tool shows it: the run's use against the limit, and the session's own use against its
/// share (`generalization::case_set::CaseSet::disk_view`).
fn disk_line(disk: &Value) -> String {
    let own = if disk["own_bytes"].is_null() { String::new() } else { format!("; your session's cases: {} of its share {}", size(&disk["own_bytes"]), size(&disk["share_bytes"])) };
    format!("Disk for all cases: {} used of {}{own}.", size(&disk["used_bytes"]), size(&disk["limit_bytes"]))
}

/// The case a case tool names, as the session names it (the case view's name, else the job's).
fn case_name(job: &JobText<'_>, result: &Value) -> String {
    result["case"]["name"].as_str().map(str::to_string).or_else(|| job.case.clone()).unwrap_or_else(|| "-".into())
}

/// `case_build`: the size built, the generator's measurements, the data size against the limit, per table rows and
/// bytes, the disk, and the data profile beside the given data's.
fn case_build(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let record = &result["record"];
    let name = case_name(job, result);
    let trial = job.arguments.size == Some(CaseSize::Trial);
    // A counted case's rebuild of its bindings only, staged on the same data (no generator ran); and the data of an
    // unchanged case that is built already (not generated again).
    if result["status"] == "staged" {
        return vec![format!("case_build {name}: staged a rebuild of the counted case: {}; no generator ran.", plain(&result["staged"]["what"])), plain(&result["meaning"]),
            "Next: case_check (it checks the new bindings; the counted case counts until then).".into(), disk_line(&result["case"]["disk"])];
    }
    if record["status"] == "kept" {
        return vec![format!("case_build {name} (case size): {}.", plain(&record["reason"])), disk_line(&result["case"]["disk"])];
    }
    let staged = result["staged"].is_object().then(|| format!(" (a rebuild of the counted case, staged beside it: {}; it replaces it once case_check admits it)", plain(&result["staged"]["what"])));
    let staged = staged.unwrap_or_default();
    // A trial build records both runs (`determinism.json`); a case-size build or rebuild is its run's record.
    let (headline, runs, next): (String, Vec<&Value>, &str) = if trial {
        let reproducible = if record["status"] == "reproducible" { "the two runs give the same data" } else { "the two runs differ" };
        (format!("case_build {name} (trial size){staged}: built twice; {reproducible}"), record["runs"].as_array().into_iter().flatten().collect(), "Next: case_build without size (the case size).")
    } else if record["kind"] == "rebuild" {
        let same = if record["differences"].as_array().is_some_and(Vec::is_empty) { "equal to its recorded data" } else { "NOT equal to its recorded data" };
        let source = if result["rebuilt_from_gendb_copy"] == true { " from GenDB's copy of its sources" } else { "" };
        (format!("case_build {name} (case size): rebuilt{source}; {same}"), vec![record], "")
    } else {
        (format!("case_build {name} (case size){staged}: built"), vec![record], "Next: case_check.")
    };
    let mut lines = vec![headline];
    let first = runs.first().copied().unwrap_or(&Value::Null);
    for (k, run) in runs.iter().enumerate() {
        let which = if runs.len() > 1 { format!(" (run {})", k + 1) } else { String::new() };
        let measured = &run["measured"];
        lines.push(format!("Generator{which}: {} s, peak memory {}, output {}.", decimal(&measured["wall_seconds"], 1), size(&measured["peak_group_rss_bytes"]), size(&measured["output_file_bytes"])));
    }
    // Where the job's time went: per run the wait for the host, the generator and the statistics, then the profile.
    let phases: Vec<String> = runs.iter().filter(|run| run["phases_seconds"].is_object()).map(|run| {
        let p = &run["phases_seconds"];
        format!("waited for the host {} s, generator {} s, statistics {} s", decimal(&p["waited_for_the_host"], 1), decimal(&p["generator"], 1), decimal(&p["statistics"], 1))
    }).collect();
    if !phases.is_empty() {
        let profile = if result["profile_seconds"].is_null() { String::new() } else { format!("; data profile {} s", decimal(&result["profile_seconds"], 1)) };
        lines.push(format!("Time: {}{profile}.", phases.join("; then ")));
    }
    if result["small_work"].is_object() {
        lines.push("Small work (a trial size of at most 64 MiB): the generator, its statistics, the data profile and the bindings' run in DuckDB waited for no timing and ran on one CPU.".into());
    }
    lines.push(format!("Data size: {} of at most {} (the rows as `|`-delimited text).", size(&first["data_bytes"]), size(&first["limits"]["data_bytes"])));
    let tables = first["statistics"]["tables"].as_object().cloned().unwrap_or_default();
    let rows: Vec<Vec<String>> = tables
        .iter()
        .map(|(table, stats)| {
            let files: u64 = first["files"][table].as_array().into_iter().flatten().filter_map(|f| f["bytes"].as_u64()).sum();
            vec![table.clone(), plain(&stats["rows"]), size(&stats["text_bytes"]), size(&Value::from(files))]
        })
        .collect();
    lines.extend(table(&[("Table", Align::Left), ("Rows", Align::Right), ("Data", Align::Right), ("Parquet", Align::Right)], &rows));
    lines.push(disk_line(&result["case"]["disk"]));
    lines.extend(trial_bindings_lines(&result["bindings"]));
    lines.extend(profile_lines(&result["data_profile"]));
    if !next.is_empty() {
        lines.push(next.to_string());
    }
    lines
}

/// The bindings of a trial-size build on its data (`workload_folder::case::trial_bindings`): how they ran, one row per
/// binding with its answer (rows, DuckDB's refusal, or no answer within the call limit), then each warning; or why they
/// did not run. Nothing for a case-size build.
fn trial_bindings_lines(bindings: &Value) -> Vec<String> {
    match bindings["status"].as_str() {
        None => vec![],
        Some("not_run") => vec![format!("Bindings on the trial data: not run ({}).", plain(&bindings["reason"]))],
        Some(_) => {
            let waited: f64 = ["activity_lease_seconds", "timing_window_seconds", "cells_seconds"].iter().filter_map(|k| bindings["waits"][*k].as_f64()).sum();
            let mut lines = vec![format!("Bindings on the trial data (DuckDB, each once and untimed, at {} threads, each call at most the call limit of {} s): {} s, of it waited for the host {waited:.1} s, DuckDB's load {} s.",
                plain(&bindings["threads"]), plain(&bindings["call_limit_seconds"]), decimal(&bindings["seconds"], 1), decimal(&bindings["load_seconds"], 1))];
            let rows: Vec<Vec<String>> = bindings["bindings"].as_array().into_iter().flatten().map(|b| {
                let outcome = &b["outcome"];
                let answer = match outcome["kind"].as_str() {
                    Some("rows") => format!("{} row{}", plain(&outcome["rows"]), if outcome["rows"] == 1 { "" } else { "s" }),
                    Some("refused") => format!("refused by DuckDB: {}", plain(&outcome["error"])),
                    Some("over_call_limit") => "no answer within the call limit".to_string(),
                    _ => "no answer".to_string(),
                };
                let arguments: Vec<String> = b["arguments"].as_array().into_iter().flatten().map(plain).collect();
                vec![plain(&b["query"]), plain(&b["binding"]), arguments.join(", "), answer]
            }).collect();
            lines.extend(table(&[("Statement", Align::Left), ("Binding", Align::Left), ("Arguments", Align::Left), ("Answer", Align::Left)], &rows));
            lines.extend(bindings["warnings"].as_array().into_iter().flatten().map(|w| format!("Warning: {}.", plain(w))));
            lines
        }
    }
}

/// The data profile of a build's data (`generalization::case_tools`): the tables that the session's statements read
/// (`read_tables`; every table when it names none), with the given data's values beside them, then the file with every
/// table and column; or why there is none.
fn profile_lines(built: &Value) -> Vec<String> {
    if built.is_null() {
        return vec![];
    }
    if let Some(error) = built["error"].as_str() {
        return vec![format!("Data profile: not computed ({error}).")];
    }
    let read: Vec<String> = built["read_tables"].as_array().into_iter().flatten().map(plain).collect();
    let given = Some(&built["given"]).filter(|g| g.is_object() && g["error"].is_null()).map(|g| profile::of_tables(g, &read));
    let tables = if read.is_empty() { String::new() } else { format!(" (the tables that the statements read: {})", read.join(", ")) };
    let mut lines = vec![match given {
        Some(_) => format!("Data profile of the built data{tables}, each value beside the given database's (built / given):"),
        None => format!("Data profile of the built data{tables}:"),
    }];
    lines.extend(profile::tables(&profile::of_tables(&built["case"], &read), given.as_ref()));
    lines.push(format!("Its file, with every table and column: `{}`.", plain(&built["case"]["file"])));
    lines
}

/// `case_check`: the outcome, one row per cell, each fact, Umbra's state, the phases with their waits, the disk.
fn case_check(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let check = &result["check"];
    let scale = if job.arguments.size == Some(CaseSize::Trial) { "trial size" } else { "case size" };
    let mut lines = vec![format!("case_check {} ({scale}): {} ({} s)", case_name(job, result), plain(&check["status"]), decimal(&check["phases"]["total_seconds"], 1))];
    let answer_rows: BTreeMap<(String, String), String> = check["answers"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|a| ((plain(&a["query"]), plain(&a["binding"])), plain(&a["rows"])))
        .collect();
    let rows: Vec<Vec<String>> = check["cells"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|c| {
            let umbra = match c["umbra_status"].as_str() {
                Some("timed") | None => ms(&c["umbra_ns"]),
                Some(other) => other.to_string(),
            };
            let rows = answer_rows.get(&(plain(&c["query"]), plain(&c["binding"]))).cloned().unwrap_or_else(|| "-".into());
            vec![plain(&c["binding"]), plain(&c["workers"]), ms(&c["duckdb_ns"]), umbra, ms(&c["target_ns"]), rows]
        })
        .collect();
    if !rows.is_empty() {
        let header = [("Binding", Align::Left), ("Workers", Align::Right), ("DuckDB ms", Align::Right), ("Umbra ms", Align::Right), ("Target ms", Align::Right), ("Rows", Align::Right)];
        lines.extend(table(&header, &rows));
    }
    lines.push("Facts:".into());
    lines.extend(check["facts_checked"].as_array().into_iter().flatten().map(|fact| format!("- {}: {}", plain(&fact["fact"]), fact_outcome(fact))));
    lines.push(format!("Umbra: {}.", plain(&check["umbra"])));
    lines.extend(check["umbra_crashes"].as_array().into_iter().flatten().map(umbra_crash_line));
    let phases: Vec<String> = check["phases"]["phases"].as_array().into_iter().flatten().map(|p| format!("{} {}", plain(&p["phase"]), decimal(&p["seconds"], 1))).collect();
    if !phases.is_empty() {
        lines.push(format!("Phases (s): {}.", phases.join(", ")));
    }
    // The disk the check needed, whether its stores stay, a replaced build, and
    // the case counted, prepared and timed in the same job.
    let plan = &result["disk_plan"];
    if plan.is_object() {
        lines.push(format!("Disk before the check: about {} for DuckDB's and Umbra's stores and {} for its capture; your session's room was {}.", size(&plan["stores_bytes"]),
            size(&plan["capture_bytes"]), size(&plan["room_bytes"])));
    }
    if let Some(words) = result["stores"]["words"].as_str() {
        lines.push(format!("Stores: {words}."));
    }
    let replaced = &result["replaced"];
    if replaced.is_object() {
        lines.push(format!("Replaced: {} ({}); the replaced build stays in your records as {} with its last numbers (archive {}).", case_name(job, result), plain(&replaced["what"]),
            plain(&replaced["replaced_as"]), plain(&replaced["archive"])));
    }
    let added = &result["added"];
    match added["status"].as_str() {
        Some("added") => {
            lines.push(format!("Counted: {} counts from now on in selection and success; its data is prepared and the selected version timed on it:", case_name(job, result)));
            lines.extend(case_add(job, added).into_iter().skip(1));
            return lines;
        }
        Some(_) => lines.push(format!("Counted: {} counts from now on, but its data could not be prepared: {}. It counts as not measured until case_add prepares it.", case_name(job, result), plain(&added["error"]))),
        None if check["status"] == "admitted" && job.arguments.size == Some(CaseSize::Trial) => lines.push("At the trial size nothing counts: case_check at the case size counts the case.".into()),
        None => {}
    }
    lines.push(disk_line(&result["case"]["disk"]));
    lines
}

/// One crash of Umbra's server in a check (`case_set::check_view` `umbra_crashes`): the cell it ran, how the server ended,
/// and what followed (module documentation of `baselines/umbra_baselines.py`).
fn umbra_crash_line(crash: &Value) -> String {
    let how = match (crash["signal"].as_u64(), crash["exit_code"].as_i64(), crash["oom_killed"] == true) {
        (_, _, true) => "killed by the kernel for memory".to_string(),
        (Some(signal), _, _) => format!("ended by signal {signal}"),
        (None, Some(code), _) => format!("exit code {code}"),
        (None, None, _) => "stopped taking connections".to_string(),
    };
    let after = if crash["restarted_as"].is_string() { "a new server on the same store timed the next cells" } else { "it could not be started again: the remaining cells were not run" };
    format!(
        "- Umbra's server crashed on {} {} at {} threads ({how}); that cell is `crashed` and its target is DuckDB's; {after}.",
        plain(&crash["query"]),
        plain(&crash["binding"]),
        plain(&crash["threads"])
    )
}

/// A checked fact's outcome: passed, failed with its refusals, or not run with why.
fn fact_outcome(fact: &Value) -> String {
    match fact["status"].as_str() {
        Some("failed") => format!("failed ({})", fact["refusals"].as_array().into_iter().flatten().map(plain).collect::<Vec<_>>().join("; ")),
        Some("not_run") => plain(&fact["reason"]),
        _ => plain(&fact["status"]),
    }
}

/// The facts of a check record (`check-<scale>.json`) on one line, for a refused check's message: each fact and its
/// outcome (a failed fact by its refusals' names).
pub fn check_facts_line(record: &Value) -> String {
    let facts: Vec<String> = record["facts_checked"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|fact| {
            let outcome = match fact["status"].as_str() {
                Some("failed") => {
                    let names: Vec<String> = fact["refusals"].as_array().into_iter().flatten().map(|r| plain(r).split(':').next().unwrap_or_default().to_string()).collect();
                    format!("failed ({})", names.join(", "))
                }
                _ => plain(&fact["status"]),
            };
            format!("{}: {outcome}", plain(&fact["fact"]))
        })
        .collect();
    format!("facts: {}", facts.join("; "))
}

/// A recorded cell state (`evaluation::cell::CellStatus`) as the answers show it: the median in ms, `unfinished`, or
/// above the cliff limit.
fn state_text(state: &Value) -> String {
    match state["status"].as_str() {
        Some("finished") => ms(&state["median_ns"]),
        Some("unfinished") => "unfinished".into(),
        Some("above_bound") => crate::evaluation::cell::above_cliff_text(state["bound_ns"].as_u64().unwrap_or(0)),
        Some(other) => format!("{other} {}", ms(&state["median_ns"])),
        None => "-".into(),
    }
}

/// A finished cell's time over `target_ns`, with 3 decimals; `-` otherwise.
fn state_ratio(state: &Value, target_ns: &Value) -> String {
    match (state["status"].as_str(), number(&state["median_ns"]), number(target_ns).filter(|t| *t > 0.0)) {
        (Some("finished"), Some(median), Some(target)) => format!("{:.3}", median / target),
        _ => "-".into(),
    }
}

/// `case_add`: the outcome, per cell the target and each timed version's time and ratio (or why nothing was timed;
/// `(1 hot)` where the time is one hot call), each version's calls per cell, the noise there, the disk.
fn case_add(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let held = result["held"].as_u64().map(|n| if n == 1 { "; 1 case counts".to_string() } else { format!("; {n} cases count") }).unwrap_or_default();
    let mut lines = vec![format!("case_add {}: {}{held}", case_name(job, result), plain(&result["status"]))];
    if result["status"] == "counted_not_prepared" {
        lines.push(format!("Not prepared: {}. {}", plain(&result["error"]), plain(&result["meaning"])));
    }
    let timings: Vec<&Value> = result["timings"].as_array().into_iter().flatten().collect();
    let timed: Vec<&Value> = timings.iter().copied().filter(|t| t["timing"]["status"] == "timed").collect();
    for t in &timings {
        match t["timing"]["status"].as_str() {
            Some("timed") => {}
            Some("failed") => lines.push(format!("{}: failed ({}): {}", version_name(t), plain(&t["timing"]["failure_class"]), plain(&t["timing"]["error"]))),
            _ => lines.push(format!("Not timed: {}", plain(&t["reason"]))),
        }
    }
    if let Some(first) = timed.first() {
        // A version's recorded cell (its state and its hot calls).
        let state = |timing: &Value, cell: &Value| -> Value {
            let found = timing["cells"].as_array().into_iter().flatten().find(|c| c["binding"] == cell["binding"] && c["workers"] == cell["workers"]);
            found.cloned().unwrap_or(Value::Null)
        };
        let rows: Vec<Vec<String>> = first["timing"]["cells"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|cell| {
                let mut row = vec![plain(&cell["binding"]), plain(&cell["workers"]), ms(&cell["target_ns"])];
                for t in &timed {
                    let recorded = state(&t["timing"], cell);
                    let one = if recorded["hot_calls"] == 1 && recorded["cell"]["status"] == "finished" { " (1 hot)" } else { "" };
                    row.extend([format!("{}{one}", state_text(&recorded["cell"])), state_ratio(&recorded["cell"], &cell["target_ns"])]);
                }
                row
            })
            .collect();
        let headings: Vec<(String, String)> = timed.iter().map(|t| (format!("{} ms", version_name(t)), format!("{} ratio", version_name(t)))).collect();
        let mut header = vec![("Binding", Align::Left), ("Workers", Align::Right), ("Target ms", Align::Right)];
        for (time, ratio) in &headings {
            header.extend([(time.as_str(), Align::Right), (ratio.as_str(), Align::Right)]);
        }
        lines.extend(table(&header, &rows));
        // Raced versions share a window; the selected version's cells from its race against itself and the incumbent's
        // timed alone do not.
        let window = match timed.as_slice() {
            [_] => "",
            several if several.iter().all(|t| t["timing"]["against"].is_object()) => " (timed in one window)",
            _ => " (each timed in its own window)",
        };
        let finished: Vec<String> = timed
            .iter()
            .map(|t| {
                let cells: Vec<&Value> = t["timing"]["cells"].as_array().into_iter().flatten().collect();
                format!("{} {} of {}", version_name(t), cells.iter().filter(|c| c["cell"]["status"] == "finished").count(), cells.len())
            })
            .collect();
        lines.push(format!("Finished cells{window}: {}. Unfinished: no answer within the call limit; it counts as the call limit.", finished.join(", ")));
        // The cliff cells of each timed version (`evaluation::cell::TargetedCell::is_cliff`), and the rule.
        let cliffs: Vec<String> = timed
            .iter()
            .map(|t| {
                let cells: Vec<crate::evaluation::cell::TargetedCell> = t["timing"]["cells"].as_array().into_iter().flatten().filter_map(|c| serde_json::from_value(c.clone()).ok()).collect();
                format!("{} {} of {}", version_name(t), cells.iter().filter(|c| c.is_cliff(u64::MAX)).count(), cells.len())
            })
            .collect();
        lines.push(format!("Cliff cells: {} (a cliff cell does not finish, or its time is above the larger of 1 s and 10 times its target).", cliffs.join(", ")));
        let calls: Vec<String> = timed.iter().filter(|t| t["calls"].is_string()).map(|t| format!("{}: {}", version_name(t), plain(&t["calls"]))).collect();
        if !calls.is_empty() {
            lines.push(format!("Calls per cell: {}.", calls.join("; ")));
        }
    }
    if let Some(noise) = result["noise"].as_str() {
        lines.push(format!("Noise on this case: {noise}"));
    }
    lines.push(disk_line(&result["case"]["disk"]));
    lines
}

/// How a `case_add` timing names its version: the incumbent (E0) or the selected version by its label.
fn version_name(timing: &Value) -> String {
    match timing["version"].as_str() {
        Some("incumbent") => "Incumbent".into(),
        Some(role) => format!("{} {}", if role == "head" { "Selected" } else { role }, plain(&timing["label"])),
        None => plain(&timing["label"]),
    }
}

/// `case_release` and `case_retire`: what was freed, who still holds the case, the disk.
fn case_upkeep(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let name = case_name(job, result);
    let freed = |value: &Value| value["freed_bytes"].as_u64();
    let first = match result["status"].as_str() {
        Some("released") => format!("case_release {name}: data removed, freed {}", size(&json!(freed(&result["release"]).unwrap_or(0)))),
        Some("retired") => {
            // Every byte the retirement freed (`generalization::case_tools::retire`); a result of an older GenDB counted
            // the data and the assets only.
            let older = || {
                let assets: u64 = result["retirement"]["released_assets"].as_array().into_iter().flatten().filter_map(|a| a["freed_bytes"].as_u64()).sum();
                freed(&result["retirement"]["retirement"]).unwrap_or(0) + assets
            };
            let total = freed(result).unwrap_or_else(older);
            format!("case_retire {name}: retired; no session holds it; freed {} (its data, prepared data and stores)", size(&json!(total)))
        }
        Some("hold_ended") => format!("case_retire {name}: your hold ended, freed {} (your prepared request); the case stays for {}", size(&json!(freed(result).unwrap_or(0))),
            result["held_by"].as_array().into_iter().flatten().map(plain).collect::<Vec<_>>().join(", ")),
        _ => format!("{} {name}: {}", job.action.name(), plain(&result["status"])),
    };
    let mut lines = vec![first];
    if let Some(held) = result["held"].as_u64() {
        lines.push(format!("You hold {held} case{}.", if held == 1 { "" } else { "s" }));
    }
    lines.push(disk_line(&result["case"]["disk"]));
    lines
}

/// A cell's answer as the trial reports it: `agrees` when it agreed with the saved answers or the reference, else the
/// recorded status.
fn answer(status: &Value) -> String {
    match status.as_str() {
        Some("exact" | "saved_answers_agree") => "agrees".into(),
        Some("saved_answers_agree_partly") => "agrees partly".into(),
        _ => plain(status),
    }
}

/// How a trial's or profile's crate was built.
fn build_word(result: &Value) -> &'static str {
    if result["verification"] == UNVERIFIED_LABEL { "UNVERIFIED (verification not_run: no proof checked)" } else { "verified" }
}

/// The geometric mean of `(workers, ratio)` per worker count, when every cell at that count has a ratio.
fn geometric_means(ratios: &[(u64, Option<f64>)]) -> Option<String> {
    let mut counts: Vec<u64> = ratios.iter().map(|(w, _)| *w).collect();
    counts.sort_unstable();
    counts.dedup();
    let means: Vec<String> = counts
        .iter()
        .filter_map(|w| {
            let of: Option<Vec<f64>> = ratios.iter().filter(|(c, _)| c == w).map(|(_, r)| *r).collect();
            let of = of.filter(|r| !r.is_empty())?;
            Some(format!("{:.3} at {w} worker{}", (of.iter().map(|r| r.ln()).sum::<f64>() / of.len() as f64).exp(), if *w == 1 { "" } else { "s" }))
        })
        .collect();
    (!means.is_empty()).then(|| means.join(", "))
}

/// A query `trial`: per cell the median, the spread of the hot calls, the target, the ratio and the answer.
fn trial(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let cells: Vec<&Value> = result["real_data"]["cells"].as_array().into_iter().flatten().collect();
    let hot = cells.first().and_then(|c| c["hot_wall_ns"].as_array()).map_or(0, Vec::len);
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let mut lines = vec![format!("trial {}: {} crate {}; {}; {} cell{}, 1 warm + {hot} hot call{} each", job.name(), build_word(result), plain(&result["crate_version"]), job.data(),
        cells.len(), plural(cells.len()), plural(hot))];
    // The bar of an early stop (initial synthesis, whose prompt names it), only where it is not the target itself (the
    // step has no early stop; records of an older step wrote a bar equal to the target).
    let bar = cells.iter().any(|c| !c["bar_ns"].is_null() && c["bar_ns"] != c["target_ns"]);
    let mut ratios = vec![];
    let rows: Vec<Vec<String>> = cells
        .iter()
        .map(|c| {
            let spread = if hot > 1 { format!("{} to {}", ms(&c["min_hot_ns"]), ms(&c["max_hot_ns"])) } else { "-".into() };
            let ratio = number(&c["median_hot_wall_ns"]).zip(number(&c["target_ns"]).filter(|t| *t > 0.0)).map(|(m, t)| m / t);
            ratios.push((c["workers"].as_u64().unwrap_or(0), ratio));
            let mut row = vec![plain(&c["binding"]), plain(&c["workers"]), ms(&c["median_hot_wall_ns"]), spread, ms(&c["target_ns"]), ratio.map_or_else(|| "-".into(), |r| format!("{r:.3}"))];
            if bar {
                row.push(ms(&c["bar_ns"]));
            }
            row.push(answer(&c["status"]));
            row
        })
        .collect();
    let mut header = vec![("Binding", Align::Left), ("Workers", Align::Right), ("Median ms", Align::Right), ("Min to max ms", Align::Right), ("Target ms", Align::Right), ("Ratio", Align::Right)];
    if bar {
        header.push(("Bar ms", Align::Right));
    }
    header.push(("Answer", Align::Left));
    lines.extend(table(&header, &rows));
    if let Some(means) = geometric_means(&ratios) {
        lines.push(format!("Geometric mean of the ratios: {means}."));
    }
    lines.extend(partly_line(&cells));
    if hot <= 1 {
        lines.push("One hot call per cell: no spread (`hot_calls` asks for more).".into());
    }
    lines.extend(tiny_cases(&result["boundary"]));
    lines
}

/// The tiny cases of a trial, when they ran or were reused.
fn tiny_cases(boundary: &Value) -> Option<String> {
    if boundary["reused"] == true {
        return Some("Tiny cases: passed by an earlier job of this crate content over the same storages; not run again.".into());
    }
    match boundary["status"].as_str() {
        Some("not_run") | None => None,
        Some(status) => Some(format!("Tiny cases: {status} ({} cases).", boundary["cases"].as_array().map_or(0, Vec::len))),
    }
}

/// An A/B trial (`against`): both versions raced interleaved in one window, per cell both times and their ratio.
fn ab_trial(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let ab = &result["ab"];
    let cells: Vec<&Value> = ab["cells"].as_array().into_iter().flatten().collect();
    let mut lines = vec![format!(
        "trial {}: {} crate {} against crate {} (`{}`); {}; raced interleaved in one window, {} cell{}, 1 warm + {} hot call{} per version",
        job.name(), build_word(result), plain(&result["crate_version"]), plain(&ab["against"]["crate_version"]), plain(&ab["against"]["candidate"]), job.data(),
        cells.len(), if cells.len() == 1 { "" } else { "s" }, plain(&ab["hot_calls"]), if ab["hot_calls"] == 1 { "" } else { "s" }
    )];
    let mut over = vec![];
    let rows: Vec<Vec<String>> = cells
        .iter()
        .map(|c| {
            let (this, against) = (&c["this"], &c["against"]);
            let quotient = match (this["status"].as_str(), against["status"].as_str(), number(&this["median_ns"]), number(&against["median_ns"])) {
                (Some("finished"), Some("finished"), Some(a), Some(b)) if b > 0.0 => Some(a / b),
                _ => None,
            };
            over.push((c["workers"].as_u64().unwrap_or(0), quotient));
            vec![plain(&c["binding"]), plain(&c["workers"]), state_text(this), state_text(against), quotient.map_or_else(|| "-".into(), |q| format!("{q:.3}")), ms(&c["target_ns"]),
                state_ratio(this, &c["target_ns"])]
        })
        .collect();
    let header = [("Binding", Align::Left), ("Workers", Align::Right), ("This ms", Align::Right), ("Against ms", Align::Right), ("This / against", Align::Right),
        ("Target ms", Align::Right), ("Ratio (this)", Align::Right)];
    lines.extend(table(&header, &rows));
    if let Some(means) = geometric_means(&over) {
        lines.push(format!("Geometric mean of this / against: {means}. A local trial is a diagnostic; only the evaluation of a submission decides."));
    }
    lines
}

/// A `profile`: the warm and the measured call's wall and CPU times, the calling thread's share, the tasks' row ranges.
fn profile(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let cell = &result["real_data"]["cells"][0];
    let mut lines = vec![format!("profile {}: {}; {}, binding {}, {} workers", job.name(), build_word(result), job.data(), plain(&cell["binding"]), plain(&cell["workers"]))];
    let target = &cell["target_ns"];
    let ratio = number(&cell["median_hot_wall_ns"]).zip(number(target).filter(|t| *t > 0.0)).map_or_else(|| "-".into(), |(m, t)| format!("{:.3}", m / t));
    lines.push(format!("Measured call {} ms (target {} ms, ratio {ratio}); warm call {} ms; answer {}.", ms(&cell["median_hot_wall_ns"]), ms(target), ms(&cell["warm_wall_ns"]), answer(&cell["status"])));
    lines.extend(partly_line(&[cell]));
    let calls: Vec<Vec<String>> = cell["usage"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
        .map(|(k, u)| vec![if k == 0 { "warm".into() } else { "measured".into() }, ms(&u["wall_ns"]), ms(&u["process_user_ns"]), ms(&u["process_system_ns"]), ms(&u["caller_cpu_ns"])])
        .collect();
    if !calls.is_empty() {
        lines.extend(table(&[("Call", Align::Left), ("Wall ms", Align::Right), ("User CPU ms", Align::Right), ("System CPU ms", Align::Right), ("Calling thread CPU ms", Align::Right)], &calls));
    }
    // The tasks of the measured call: those given to `fork_join` (`dispatch.spawned`) and those that ended and were
    // joined (`dispatch.joined`), and the ranges the code declared for them, of which the call record keeps at most its
    // range capacity (64).
    let dispatch = &cell["dispatch"];
    let ranges: Vec<u64> = dispatch["ranges"].as_array().into_iter().flatten().filter_map(|r| Some(r[1].as_u64()?.saturating_sub(r[0].as_u64()?))).collect();
    if let (Some(min), Some(max)) = (ranges.iter().min(), ranges.iter().max()) {
        let reported = if dispatch["ranges_reported"].is_u64() { plain(&dispatch["ranges_reported"]) } else { plain(&dispatch["joined"]) };
        lines.push(format!("Tasks: {} given to `fork_join`, {} of them ended; ranges shown: {} of {reported} (the first ones the call recorded), {min} to {max} each in the units the code declared for its tasks; parallel dispatch observed: {}.",
            plain(&dispatch["spawned"]), plain(&dispatch["joined"]), ranges.len(), if cell["parallel_dispatch_observed"] == true { "yes" } else { "no" }));
    }
    if let Some(share) = number(&cell["calling_thread_share_permille"]) {
        lines.push(format!("Calling thread CPU over the measured call's wall time: {:.1}% (its serial work, the tasks it ran as one of the workers, and its spinning while it waited for tasks; not a share of the process CPU).", share / 10.0));
    }
    lines.extend(phase_lines(cell));
    lines
}

/// The most rows of the phase table of a `profile`; more `fork_join` calls are shown in groups of consecutive ones.
const PHASE_ROWS: usize = 24;

/// The measured call's phases (one per `fork_join`, in order) from the pool's profile (`pool_profile` of the cell, a
/// profile run of a library on the pool runtime): per phase the calling thread's serial time before it, its tasks, its
/// wall time, the sum and the longest of its tasks' run times, the delay to its first task, the threads that ran its
/// tasks (the calling thread counted when it ran one) and how busy the call's workers were (task time over workers x
/// wall); more than [`PHASE_ROWS`] phases are grouped (sums; the longest, the first start and the threads at most). A
/// line with the totals follows. Nothing for a library without the profile (built before it).
fn phase_lines(cell: &Value) -> Vec<String> {
    let profile = &cell["pool_profile"];
    let Some(phases) = profile["phases"].as_array().filter(|p| !p.is_empty()) else { return vec![] };
    let workers = number(&cell["workers"]).unwrap_or(1.0).max(1.0);
    let field = |phase: &Value, name: &str| number(&phase[name]).unwrap_or(0.0);
    let (mut serial, mut previous_end) = (vec![], 0.0);
    for phase in phases {
        serial.push((field(phase, "start_ns") - previous_end).max(0.0));
        previous_end = field(phase, "start_ns") + field(phase, "wall_ns");
    }
    let group = phases.len().div_ceil(PHASE_ROWS);
    let fmt_ms = |ns: f64| ms(&json!(ns));
    let rows: Vec<Vec<String>> = (0..phases.len())
        .step_by(group)
        .map(|first| {
            let range = first..(first + group).min(phases.len());
            let members = &phases[range.clone()];
            let sum = |name: &str| members.iter().map(|p| field(p, name)).sum::<f64>();
            let most = |name: &str| members.iter().map(|p| field(p, name)).fold(0.0, f64::max);
            let threads = members.iter().map(|p| field(p, "pool_threads") + if field(p, "calling_thread_tasks") > 0.0 { 1.0 } else { 0.0 }).fold(0.0, f64::max);
            let wall = sum("wall_ns");
            let label = if range.len() == 1 { (first + 1).to_string() } else { format!("{}-{}", first + 1, range.end) };
            vec![label, fmt_ms(serial[range].iter().sum()), format!("{}", sum("tasks")), fmt_ms(wall), fmt_ms(sum("task_ns")), fmt_ms(most("task_max_ns")),
                fmt_ms(most("first_start_ns")), format!("{threads}"), if wall > 0.0 { format!("{:.2}", sum("task_ns") / (workers * wall)) } else { "-".into() }]
        })
        .collect();
    let grouped = if group > 1 { format!(", {group} consecutive `fork_join` calls per row") } else { String::new() };
    let mut lines = vec![format!("Fork_join calls of the measured call, in order{grouped} (serial: the calling thread alone before it; busy: task time over {workers} workers x wall):")];
    lines.extend(table(
        &[("Fork_join", Align::Left), ("Serial before ms", Align::Right), ("Tasks", Align::Right), ("Wall ms", Align::Right), ("Task sum ms", Align::Right),
            ("Longest task ms", Align::Right), ("First start ms", Align::Right), ("Threads", Align::Right), ("Busy", Align::Right)],
        &rows,
    ));
    let call = field(profile, "call_ns");
    let parallel: f64 = phases.iter().map(|p| field(p, "wall_ns")).sum();
    let tasks: f64 = phases.iter().map(|p| field(p, "task_ns")).sum();
    let after = (call - previous_end).max(0.0);
    let alone = serial.iter().sum::<f64>() + after;
    let mut total = format!("Call {} ms (from the pool's start of the call to its end): calling thread alone {} ms ({:.0}%, of which {} ms after the last `fork_join`), in {} `fork_join` calls {} ms (busy {}).",
        fmt_ms(call), fmt_ms(alone), if call > 0.0 { 100.0 * alone / call } else { 0.0 }, fmt_ms(after), phases.len(), fmt_ms(parallel),
        if parallel > 0.0 { format!("{:.2}", tasks / (workers * parallel)) } else { "-".into() });
    if field(profile, "phases_not_recorded") > 0.0 {
        total.push_str(&format!(" {} more `fork_join` calls were not recorded (the pool keeps at most 65,536 per call).", plain(&profile["phases_not_recorded"])));
    }
    lines.push(total);
    lines
}

/// The line under a trial's or profile's cells that says why an answer "agrees partly"
/// (`prompts::data_sections::feedback::partial_agreement`).
fn partly_line(cells: &[&Value]) -> Option<String> {
    crate::prompts::data_sections::partial_agreement(cells).map(|why| format!("Answer \"agrees partly\": {why}. GenDB's rules need one engine to agree (`validation.json`)."))
}

/// The form of the author's report (`generalization::report::form`), when the job read it.
fn report_line(report: &Value) -> Option<String> {
    Some(match report["status"].as_str()? {
        "valid" => format!("REPORT.json: valid; {}{}.", crate::generalization::report::counts_text(report),
            report["coverage"].as_object().map(|c| format!("; coverage: {} attacked, {} cannot change cost, {} not attacked", plain(&c["attacked"]), plain(&c["cannot_change_cost"]), plain(&c["not_attacked"]))).unwrap_or_default()),
        "missing" => "REPORT.json: none in the workspace yet.".into(),
        _ => format!("REPORT.json: INVALID: {}. A submission records an invalid report as invalid: fix it first.", plain(&report["error"])),
    })
}

/// `check` and `storage_check`: accepted, the framework files written, the report's form.
fn check(job: &JobText<'_>, result: &Value) -> Vec<String> {
    if result["status"] == "scaffolded" {
        return vec![format!("{} {}: scaffolded: the crate's framework files are written; {}", job.action.name(), job.name(), plain(&result["next"]))];
    }
    let rewritten = result["workspace_framework_rewritten"].as_array().map_or(0, Vec::len);
    let files = result["artifacts"]["author_files"].as_array().map(|f| format!("; agent files: {}, every one declared in the manifest", f.len())).unwrap_or_default();
    let mut lines = vec![format!("{} {}: ok. Framework files written into your crate: {rewritten}{files}.", job.action.name(), job.name())];
    if job.action == ToolAction::StorageCheck {
        let covered: Vec<String> = result["coverage"].as_array().into_iter().flatten().map(|c| format!("statement {}: {}", plain(&c["statement"]), plain(&c["coverage"]["status"]))).collect();
        if !covered.is_empty() {
            lines.push(format!("Coverage: {}.", covered.join("; ")));
        }
    }
    lines.extend(report_line(&result["report"]));
    lines
}

/// Seconds of a recorded `wall_ns`.
fn seconds(ns: &Value) -> String {
    number(ns).map_or_else(|| "-".into(), |n| format!("{:.1}", n / 1e9))
}

/// `verify` and `storage_verify`: the scope, the counts, the time; reused when identical content was verified before.
fn verify(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let v = &result["verification"];
    let scope = match result["scope"].as_array() {
        Some(modules) => format!("modules: {}", modules.iter().map(plain).collect::<Vec<_>>().join(", ")),
        None => "whole crate".into(),
    };
    let mut line = format!("{} {} ({scope}): {} verified, {} errors", job.action.name(), job.name(), plain(&v["verified"]), plain(&v["errors"]));
    if result["reused"] == true {
        line.push_str("; reused: identical crate content was verified whole before in this session");
    } else {
        line.push_str(&format!("; Verus ran {} s", seconds(&result["wall_ns"])));
    }
    let mut lines = vec![format!("{line}.")];
    if result["scope"].is_array() {
        lines.push("A run of some modules does not prove the crate; a submission is verified whole.".into());
    }
    lines
}

/// `compile` and `storage_compile`: the counts, the time, the crate content that passes the proof check; the report's form.
fn compile(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let build = if result["build"].is_object() { &result["build"]["record"] } else { result };
    let reused = result["build"]["reused"] == true;
    let v = &build["verification"];
    let time = if reused { "reused (identical crate content compiled before in this session)".to_string() } else { format!("Verus ran {} s", seconds(&build["wall_ns"])) };
    let mut lines = vec![format!("{} {}: verified {}, errors {}; library built; {time}.", job.action.name(), job.name(), plain(&v["verified"]), plain(&v["errors"]))];
    if let Some(version) = result["crate_version"].as_str() {
        lines.push(format!("Crate content {version}: a submission of this content passes the proof check."));
    }
    lines.extend(report_line(&result["report"]));
    lines
}

/// `storage_build` and `storage_register`: the stored bytes, the build time, the registration, the budget now.
fn storage_build(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let asset = &result["asset"];
    let built = if result["status"] == "registered" { "registered" } else { "built" };
    let mut lines = vec![format!("{} {}: {built}; {}", job.action.name(), job.name(), if result["verification"] == UNVERIFIED_LABEL { "UNVERIFIED (never registered)" } else { "verified" })];
    if asset.is_object() {
        lines.push(format!("Stored {} ({} of canonical column bytes); build {}.", size(&asset["storage_bytes"]), size(&asset["canonical_column_bytes"]), seconds(&asset["build_wall_ns"]) + " s"));
    }
    if let Some(use_as) = result["registration"]["use_as"].as_object() {
        lines.push(format!("Use it in a manifest as {{\"name\": \"{}\", \"admitted\": \"{}\"}}.", plain(&use_as["name"]), plain(&use_as["admitted"])));
    }
    lines.extend(budget_line(&result["storage_budget_now"]));
    lines
}

/// The storage budget as it stands now.
fn budget_line(budget: &Value) -> Option<String> {
    budget.is_object().then(|| format!("Storage budget now: {} used, {} left of {} (a snapshot).", size(&budget["used_bytes"]), size(&budget["left_bytes"]), size(&budget["budget_bytes"])))
}

/// `catalog`: the storages, the budget, the files written again.
fn catalog(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let storages = result["catalog"]["storages"].as_array().map_or(0, Vec::len);
    let budget = &result["storage_budget"];
    vec![format!("catalog {}: {storages} storages; budget {}, used {}, left {} (a snapshot). Files written again: storages.json, storage-budget.json.", job.name(),
        size(&budget["budget_bytes"]), size(&budget["used_bytes"]), size(&budget["left_bytes"]))]
}

/// Another result form (an engine author's trial or profile): its outcome and its compact record as JSON.
fn compact(job: &JobText<'_>, result: &Value) -> Vec<String> {
    let record = json!({"status":"completed","result":result});
    vec![format!("{} {}: {}.", job.action.name(), job.name(), plain(&result["status"])), super::compact_job_record(&record)["summary"].to_string()]
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::path::PathBuf;

    fn arguments(value: Value) -> LocalJobArguments {
        serde_json::from_value(value).unwrap()
    }

    fn text(action: ToolAction, arguments: &LocalJobArguments, case: Option<&str>, result: &Value) -> String {
        completed(&JobText { action, arguments, case: case.map(str::to_string), job_dir: Path::new("/s/calls/0001/local-jobs/0007-j"), result_file: Path::new("r.json") }, result)
    }

    /// Review render (not a check): the answers of real job records (`GENDB_RENDER_JOBS`: job directories separated by
    /// `:`, each with its `request.json` and `result.json`) written as `<job>.txt` into `GENDB_RENDER_OUT`. Reads only;
    /// records of an older GenDB lack fields that the current jobs write, and their answers show so.
    #[test]
    #[ignore = "review render of real job records: GENDB_RENDER_JOBS, GENDB_RENDER_OUT; -- --ignored"]
    fn render_answers_of_real_jobs() {
        let out = PathBuf::from(std::env::var("GENDB_RENDER_OUT").expect("GENDB_RENDER_OUT"));
        std::fs::create_dir_all(&out).unwrap();
        for dir in std::env::var("GENDB_RENDER_JOBS").expect("GENDB_RENDER_JOBS").split(':').filter(|d| !d.is_empty()).map(PathBuf::from) {
            let request: Value = serde_json::from_slice(&std::fs::read(dir.join("request.json")).unwrap()).unwrap();
            let mut record: Value = serde_json::from_slice(&std::fs::read(dir.join("result.json")).unwrap()).unwrap();
            // A record older than `read_tables` (`case_tools`): the tables that the session's statement reads, given
            // for the render (`GENDB_RENDER_READ_TABLES`, comma-separated).
            if let (Ok(tables), true) = (std::env::var("GENDB_RENDER_READ_TABLES"), record["result"]["data_profile"].is_object()) {
                record["result"]["data_profile"]["read_tables"] = json!(tables.split(',').collect::<Vec<_>>());
            }
            let action = ToolAction::parse(request["action"].as_str().unwrap()).unwrap();
            let arguments: LocalJobArguments = serde_json::from_value(request["arguments"].clone()).unwrap();
            let case = arguments.case.as_ref().and_then(|c| c.file_name()).map(|n| n.to_string_lossy().trim_start_matches("q02-").to_string());
            let result_file = dir.join("result.json");
            let job = JobText { action, arguments: &arguments, case, job_dir: &dir, result_file: &result_file };
            let text = match record["status"].as_str() {
                Some("completed") => completed(&job, &record["result"]),
                _ => {
                    let class = gendb_verification::admission::FailureClass::ALL.into_iter().find(|c| record["failure_class"].as_str() == Some(c.name()))
                        .unwrap_or(gendb_verification::admission::FailureClass::Refusal);
                    let error = record["error"].as_str().unwrap_or_default();
                    let message = error.split_once(": ").map_or(error, |(_, rest)| rest);
                    refused(&job, &AdmissionError::new(class, message))
                }
            };
            // A record older than `times` (`query::time_ledger`): its times as reconstructed from the job's evidence
            // (`GENDB_RENDER_TIMES`: a directory of `<job>.times.json`), else its elapsed time alone.
            let name = dir.file_name().unwrap().to_string_lossy().to_string();
            let times = match (record.get("times"), std::env::var("GENDB_RENDER_TIMES")) {
                (Some(times), _) => times.clone(),
                (None, Ok(from)) if PathBuf::from(&from).join(format!("{name}.times.json")).is_file() =>
                    serde_json::from_slice(&std::fs::read(PathBuf::from(&from).join(format!("{name}.times.json"))).unwrap()).unwrap(),
                (None, _) => TimeLedger::default().view(std::time::Duration::ZERO, std::time::Duration::from_nanos(record["elapsed_ns"].as_u64().unwrap_or(0))),
            };
            let text = with_times(text, &times);
            std::fs::write(out.join(format!("{}.txt", dir.file_name().unwrap().to_string_lossy())), text + "\n").unwrap();
        }
    }

    /// `case_build` at the case size and at the trial size: the generator, the data size against the limit, per table
    /// rows and bytes, the disk (the run's and the session's own), the next step, the full result's file.
    #[test]
    fn a_case_build_reads_as_sizes_rows_and_the_generator() {
        let run = json!({"kind":"case","data_bytes":3_974_739_816u64,"limits":{"data_bytes":11_464_161_886u64},
            "measured":{"wall_seconds":46.34,"peak_group_rss_bytes":6_269_538_304u64,"output_file_bytes":814_339_363u64},
            "statistics":{"tables":{"lineitem":{"rows":31_345_904,"text_bytes":3_100_000_000u64},"nation":{"rows":25,"text_bytes":2_100}}},
            "files":{"lineitem":[{"bytes":616_238_613}],"nation":[{"bytes":1_519}]}});
        let disk = json!({"used_bytes":821_579_776u64,"limit_bytes":45_000_000_000u64,"own_bytes":400_000_000u64,"share_bytes":11_250_000_000u64});
        let result = json!({"status":"built","rebuilt_from_gendb_copy":false,"case":{"name":"shuffled","disk":disk},"record":run});
        let built = text(ToolAction::CaseBuild, &arguments(json!({"case":"cases/shuffled","job_name":"b"})), Some("shuffled"), &result);
        assert_eq!(built, "case_build shuffled (case size): built\nGenerator: 46.3 s, peak memory 6.27 GB, output 814.34 MB.\n\
Data size: 3.97 GB of at most 11.46 GB (the rows as `|`-delimited text).\n\
| Table | Rows | Data | Parquet |\n|---|---:|---:|---:|\n| lineitem | 31345904 | 3.10 GB | 616.24 MB |\n| nation | 25 | 2100 B | 1519 B |\n\
Disk for all cases: 821.58 MB used of 45.00 GB; your session's cases: 400.00 MB of its share 11.25 GB.\nNext: case_check.\nFull result: `r.json`");
        let trial = json!({"status":"built","case":{"name":"shuffled","disk":{}},"record":{"status":"not_reproducible","runs":[run.clone(), run]}});
        let built = text(ToolAction::CaseBuild, &arguments(json!({"case":"cases/shuffled","job_name":"b","size":"trial"})), None, &trial);
        assert!(built.starts_with("case_build shuffled (trial size): built twice; the two runs differ\n") && built.contains("Generator (run 2): 46.3 s"), "{built}");
        // A trial's bindings on its data (seen without another build and check): each binding's answer,
        // the warnings, how they ran; or why they did not run.
        let mut answered = trial.clone();
        answered["bindings"] = json!({"status":"answered","threads":64,"call_limit_seconds":60,"seconds":2.34,"load_seconds":0.81,"waits":{"activity_lease_seconds":0.3,"timing_windows":0},
            "bindings":[{"query":"Q15","binding":"sum","arguments":["1996-01-01"],"outcome":{"kind":"rows","rows":1}},{"query":"Q15","binding":"tie","arguments":["1997-01-01"],"outcome":{"kind":"rows","rows":0}},
                {"query":"Q15","binding":"slow","arguments":["1998-01-01"],"outcome":{"kind":"over_call_limit"}}],
            "warnings":["Q15 slow: DuckDB did not answer within the call limit of 60 s on the trial data; case_check refuses a binding that DuckDB does not answer within the call limit, and the case is larger"]});
        let built = text(ToolAction::CaseBuild, &arguments(json!({"case":"cases/shuffled","job_name":"b","size":"trial"})), None, &answered);
        assert!(built.contains("\nBindings on the trial data (DuckDB, each once and untimed, at 64 threads, each call at most the call limit of 60 s): 2.3 s, of it waited for the host 0.3 s, DuckDB's load 0.8 s.\n\
| Statement | Binding | Arguments | Answer |\n|---|---|---|---|\n| Q15 | sum | 1996-01-01 | 1 row |\n| Q15 | tie | 1997-01-01 | 0 rows |\n| Q15 | slow | 1998-01-01 | no answer within the call limit |\n\
Warning: Q15 slow: DuckDB did not answer within the call limit of 60 s on the trial data; case_check refuses a binding that DuckDB does not answer within the call limit, and the case is larger.\n"), "{built}");
        answered["bindings"] = json!({"status":"not_run","reason":"duckdb_missing: duckdb 1.2.2 found"});
        let built = text(ToolAction::CaseBuild, &arguments(json!({"case":"cases/shuffled","job_name":"b","size":"trial"})), None, &answered);
        assert!(built.contains("\nBindings on the trial data: not run (duckdb_missing: duckdb 1.2.2 found).\n"), "{built}");
    }

    /// `case_retire` names every byte it freed (not the data alone: 532 MB of data of about 4.86 GB freed here); a
    /// result of an older GenDB counts the data and the assets; an ended hold names its own prepared request's bytes.
    #[test]
    fn a_case_retire_names_every_byte_it_freed() {
        let disk = json!({"used_bytes":146_320_896_000u64,"limit_bytes":160_000_000_000u64,"own_bytes":34_474_561_536u64,"share_bytes":40_000_000_000u64});
        let retirement = json!({"released_assets":[{"freed_bytes":286}],"prepared_freed_bytes":4_300_000_000u64,"retirement":{"freed_bytes":532_008_960u64}});
        let current = json!({"status":"retired","case":{"name":"count_spread","disk":disk},"held":6,"retirement":retirement,"freed_bytes":4_861_000_000u64});
        let retire = arguments(json!({"case":"cases/count_spread","job_name":"r","reason":"disk"}));
        assert_eq!(text(ToolAction::CaseRetire, &retire, None, &current), "case_retire count_spread: retired; no session holds it; freed 4.86 GB (its data, prepared data and stores)\n\
You hold 6 cases.\nDisk for all cases: 146.32 GB used of 160.00 GB; your session's cases: 34.47 GB of its share 40.00 GB.\nFull result: `r.json`");
        let mut older = current.clone();
        older.as_object_mut().unwrap().remove("freed_bytes");
        assert!(text(ToolAction::CaseRetire, &retire, None, &older).starts_with("case_retire count_spread: retired; no session holds it; freed 532.01 MB "));
        let ended = json!({"status":"hold_ended","case":{"name":"count_spread","disk":disk},"held_by":["query-0001"],"freed_bytes":3_000_000u64,"held":5});
        assert!(text(ToolAction::CaseRetire, &retire, None, &ended).starts_with("case_retire count_spread: your hold ended, freed 3.00 MB (your prepared request); the case stays for query-0001\n"));
    }

    /// `case_build`'s data profile shows the tables that the session's statements read (their keys, and the foreign keys
    /// between two of them), each value beside the given data's, then the file with every table and column.
    #[test]
    fn a_case_build_shows_the_profile_of_the_tables_that_the_statements_read() {
        let view = |rows: u64| json!({"file":"/r/cases/q02-x/data-profile.json","tables":[{"table":"part","rows":rows,"rows_over_largest":1.0},{"table":"lineitem","rows":0,"rows_over_largest":0.0}],
            "keys":[{"table":"part","columns":["p_partkey"],"rows":rows,"range_density":1.0,"rows_in_key_order":true,"ascending_runs":1},{"table":"lineitem","columns":["l_orderkey"],"rows":0}],
            "foreign_keys":[{"child":"lineitem","columns":["l_partkey"],"parent":"part","rows_ratio":0.0,"children_per_parent":{}}],"columns":[]});
        let profile = json!({"scale":"case","case":view(20),"given":view(30),"read_tables":["part"]});
        let built = profile_lines(&profile).join("\n");
        assert!(built.starts_with("Data profile of the built data (the tables that the statements read: part), each value beside the given database's (built / given):\nTables:")
            && built.contains("| part | 20 / 30 | 1 / 1 |") && built.contains("| part | p_partkey | 20 / 30 |") && !built.contains("lineitem") && !built.contains("Foreign keys:")
            && built.ends_with("Its file, with every table and column: `/r/cases/q02-x/data-profile.json`."), "{built}");
        let every = profile_lines(&json!({"scale":"case","case":view(20),"read_tables":[]})).join("\n");
        assert!(every.starts_with("Data profile of the built data:\nTables:") && every.contains("lineitem"), "{every}");
    }

    /// `case_check`: the outcome and its time, one row per cell, every fact, Umbra, the phases with their waits, the
    /// disk; at the case size the disk it needed first, its kept stores, a replaced build, and the case counted and
    /// timed in the same job (its `case_add` lines).
    #[test]
    fn a_case_check_reads_as_cells_facts_and_phases() {
        let check = json!({"status":"admitted","umbra":"timed","record":"/c/check-case.json",
            "facts_checked":[{"fact":"schema","status":"passed","refusals":[]},{"fact":"size within the limit","status":"failed","refusals":["case_over_size: 12 data bytes"]},
                {"fact":"DuckDB answers every binding within the call limit, and at least one with rows","status":"not_run","reason":"not run: an earlier fact failed"}],
            "answers":[{"query":"Q18","binding":"t0","rows":100,"ok":true}],
            "cells":[{"query":"Q18","binding":"t0","workers":1,"duckdb_ns":18_027_767_000u64,"umbra_ns":7_190_693_000u64,"umbra_status":"timed","target_ns":7_190_693_000u64},
                {"query":"Q18","binding":"t0","workers":32,"duckdb_ns":1_442_361_000u64,"umbra_ns":null,"umbra_status":"unfinished","target_ns":1_442_361_000u64}],
            "phases":{"phases":[{"phase":"constraint tests","seconds":2.98},{"phase":"waits for the host","seconds":332.9}],"total_seconds":750.35}});
        let result = json!({"status":"admitted","case":{"name":"shuffled","disk":{"used_bytes":1_000_000_000u64,"limit_bytes":4_000_000_000u64}},"check":check});
        let checked = text(ToolAction::CaseCheck, &arguments(json!({"case":"cases/shuffled","job_name":"c"})), Some("shuffled"), &result);
        assert_eq!(checked, "case_check shuffled (case size): admitted (750.4 s)\n\
| Binding | Workers | DuckDB ms | Umbra ms | Target ms | Rows |\n|---|---:|---:|---:|---:|---:|\n\
| t0 | 1 | 18027.767 | 7190.693 | 7190.693 | 100 |\n| t0 | 32 | 1442.361 | unfinished | 1442.361 | 100 |\n\
Facts:\n- schema: passed\n- size within the limit: failed (case_over_size: 12 data bytes)\n\
- DuckDB answers every binding within the call limit, and at least one with rows: not run: an earlier fact failed\nUmbra: timed.\n\
Phases (s): constraint tests 3.0, waits for the host 332.9.\nDisk for all cases: 1.00 GB used of 4.00 GB.\nFull result: `r.json`");
        assert_eq!(check_facts_line(&check), "facts: schema: passed; size within the limit: failed (case_over_size); DuckDB answers every binding within the call limit, and at least one with rows: not_run");
        let trial = text(ToolAction::CaseCheck, &arguments(json!({"case":"cases/shuffled","job_name":"c","size":"trial"})), Some("shuffled"), &result);
        assert!(trial.contains("\nAt the trial size nothing counts: case_check at the case size counts the case.\n"), "{trial}");
        let mut counted = result.clone();
        counted["disk_plan"] = json!({"stores_bytes":2_000_000_000u64,"capture_bytes":3_000_000_000u64,"room_bytes":40_000_000_000u64});
        counted["stores"] = json!({"kept":true,"words":"its DuckDB and Umbra stores (1.80 GB) are kept while your session lives"});
        counted["replaced"] = json!({"what":"its bindings changed (the same data)","replaced_as":"shuffled~1","archive":"/c/q18-shuffled/replaced/1"});
        counted["added"] = json!({"status":"added","timings":[{"version":"incumbent","label":"0000","calls":"c","timing":{"status":"timed","cells":[{"binding":"t0","workers":1,"target_ns":7_190_693_000u64,
            "cell":{"status":"finished","median_ns":3_595_346_500u64},"hot_calls":3}]}}]});
        let counted = text(ToolAction::CaseCheck, &arguments(json!({"case":"cases/shuffled","job_name":"c"})), Some("shuffled"), &counted);
        assert!(counted.contains("\nDisk before the check: about 2.00 GB for DuckDB's and Umbra's stores and 3.00 GB for its capture; your session's room was 40.00 GB.\n\
Stores: its DuckDB and Umbra stores (1.80 GB) are kept while your session lives.\n\
Replaced: shuffled (its bindings changed (the same data)); the replaced build stays in your records as shuffled~1 with its last numbers (archive /c/q18-shuffled/replaced/1).\n\
Counted: shuffled counts from now on in selection and success; its data is prepared and the selected version timed on it:\n") && counted.contains("| t0 | 1 | 7190.693 | 3595.347 | 0.500 |"), "{counted}");
    }

    /// `case_check` after Umbra's server crashed: the crashed cell reads `crashed`, and one line per crash says where it
    /// happened, how the server ended and what followed.
    #[test]
    fn a_case_check_names_each_crash_of_umbras_server() {
        let check = json!({"status":"admitted","umbra":"timed_partly","facts_checked":[],"answers":[{"query":"Q13","binding":"e","rows":40,"ok":true}],
            "cells":[{"query":"Q13","binding":"e","workers":1,"duckdb_ns":3_338_000_000u64,"umbra_ns":null,"umbra_status":"crashed","target_ns":3_338_000_000u64},
                {"query":"Q13","binding":"e","workers":32,"duckdb_ns":232_000_000u64,"umbra_ns":80_000_000u64,"umbra_status":"timed","target_ns":80_000_000u64}],
            "umbra_crashes":[{"query":"Q13","binding":"e","threads":1,"exit_code":139,"signal":11,"oom_killed":false,"restarted_as":"gendb-case-umbra-7-time-1"},
                {"query":"Q13","binding":"f","threads":64,"exit_code":null,"signal":null,"oom_killed":true,"restarted_as":null}],
            "phases":{"phases":[],"total_seconds":10.0}});
        let result = json!({"status":"admitted","case":{"name":"text_match","disk":{}},"check":check});
        let checked = text(ToolAction::CaseCheck, &arguments(json!({"case":"cases/text_match","job_name":"c"})), Some("text_match"), &result);
        assert!(checked.contains("| e | 1 | 3338.000 | crashed | 3338.000 | 40 |\n| e | 32 | 232.000 | 80.000 | 80.000 | 40 |\n"), "{checked}");
        assert!(checked.contains("Umbra: timed_partly.\n\
- Umbra's server crashed on Q13 e at 1 threads (ended by signal 11); that cell is `crashed` and its target is DuckDB's; a new server on the same store timed the next cells.\n\
- Umbra's server crashed on Q13 f at 64 threads (killed by the kernel for memory); that cell is `crashed` and its target is DuckDB's; it could not be started again: the remaining cells were not run.\n"), "{checked}");
    }

    /// `case_add`: per cell the target and each timed version's time and ratio (unfinished without a ratio), the finished
    /// counts (raced versions in one window, else each in its own), the noise there, the disk; a failed or untimed
    /// version says why.
    #[test]
    fn a_case_add_reads_as_targets_times_and_ratios() {
        let cell = |binding: &str, workers: u64, state: Value| json!({"template":"Q18","binding":binding,"workers":workers,"cell":state,"target_ns":1_782_994_000u64});
        let unfinished = json!({"status":"unfinished","reason":"over_time_limit"});
        let e0 = json!({"version":"incumbent","label":"0000","calls":"information (not the selected version): one pass, 1 warm + 1 hot call per cell in one child",
            "timing":{"status":"timed","cells":[cell("t312", 1, unfinished.clone()), cell("t312", 32, unfinished.clone())]}});
        let mut slow = cell("t312", 1, json!({"status":"finished","median_ns":41_103_979_139u64}));
        slow["hot_calls"] = json!(1);
        let head = json!({"version":"head","label":"0003","timing":{"status":"timed","cells":[slow, cell("t312", 32, unfinished)]}});
        let result = json!({"status":"added","held":2,"case":{"name":"shuffled","disk":{"used_bytes":821_579_776u64,"limit_bytes":45_000_000_000u64}},"timings":[e0, head],
            "noise":"not measured now."});
        let added = text(ToolAction::CaseAdd, &arguments(json!({"case":"cases/shuffled","job_name":"a"})), Some("shuffled"), &result);
        assert_eq!(added, "case_add shuffled: added; 2 cases count\n\
| Binding | Workers | Target ms | Incumbent ms | Incumbent ratio | Selected 0003 ms | Selected 0003 ratio |\n|---|---:|---:|---:|---:|---:|---:|\n\
| t312 | 1 | 1782.994 | unfinished | - | 41103.979 (1 hot) | 23.053 |\n| t312 | 32 | 1782.994 | unfinished | - | unfinished | - |\n\
Finished cells (each timed in its own window): Incumbent 0 of 2, Selected 0003 1 of 2. Unfinished: no answer within the call limit; it counts as the call limit.\n\
Cliff cells: Incumbent 2 of 2, Selected 0003 2 of 2 (a cliff cell does not finish, or its time is above the larger of 1 s and 10 times its target).\n\
Calls per cell: Incumbent: information (not the selected version): one pass, 1 warm + 1 hot call per cell in one child.\n\
Noise on this case: not measured now.\n\
Disk for all cases: 821.58 MB used of 45.00 GB.\nFull result: `r.json`");
        let failed = json!({"status":"added","case":{"name":"x","disk":{}},"timings":[{"version":"incumbent","label":"0000","timing":{"status":"failed","failure_class":"execution_failure","error":"rows differ"}}]});
        assert!(text(ToolAction::CaseAdd, &arguments(json!({"case":"cases/x","job_name":"a"})), None, &failed).contains("\nIncumbent: failed (execution_failure): rows differ\n"));
    }

    /// A job that took the timing lease says how long it waited for it and how long it ran, as the second line of its
    /// answer; a job without the lease is unchanged.
    #[test]
    fn a_job_says_where_its_time_went_and_the_parts_sum_to_its_time() {
        use crate::query::time_ledger::{HostWait, Work};
        use std::time::Duration;
        // A job of 840.6 s, of which 21.6 s were timed.
        let mut ledger = TimeLedger::default();
        ledger.waits.insert(HostWait::LongWork, Duration::from_millis(669_400));
        ledger.waits.insert(HostWait::TimingWindow, Duration::from_millis(114_600));
        ledger.work.insert(Work::Built, Duration::from_millis(35_000));
        ledger.work.insert(Work::Timed, Duration::from_millis(21_600));
        let times = ledger.view(Duration::from_millis(1_500), Duration::from_millis(840_600));
        let line = time_line(&times);
        assert_eq!(line, "Time 842.1 s: queued in this session 1.5 s; waited for the host 784.0 s (for a timing window (behind earlier timings) 114.6 s, \
for long work to start (behind timing windows) 669.4 s); built (Verus) 35.0 s; timed 21.6 s; other 0.0 s.");
        // The parts the line shows sum to its total.
        let numbers: Vec<f64> = line.split(" s").filter_map(|part| part.rsplit(' ').next()?.parse().ok()).collect();
        let (total, parts) = (numbers[0], numbers[1..].iter().enumerate().filter(|(i, _)| *i != 1).map(|(_, v)| v).sum::<f64>());
        assert!((total - parts).abs() < 0.11, "{line}: {numbers:?}");
        assert_eq!(with_times("compile c: ok".into(), &TimeLedger::default().view(Duration::ZERO, Duration::from_millis(3_200))),
            "compile c: ok\nTime 3.2 s: queued in this session 0.0 s; other 3.2 s.");
        assert_eq!(with_times("trial t: verified\n| table |\nFull result: `r.json`".into(), &times).lines().nth(1), Some(line.as_str()));
    }
    /// A timed job's answer says what it cost the host's one timing slot, one line after its time line;
    /// a job that held no window has none.
    #[test]
    fn a_timed_job_says_how_long_it_held_the_timing_slot() {
        let times = json!({"total_s":140.0,"queued_s":0.0,"elapsed_s":140.0,"queued_inside_s":0.0,"waits_s":{"timing_window":20.0},"work_s":{"timed":115.4},
            "other_s":4.6,"timing_windows":1,"slot_held_s":115.4,"cells_held_s":31.2});
        let text = with_times("trial t1: verified crate c; the given database\nrest".into(), &times);
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines[1].starts_with("Time 140.0 s: "), "{text}");
        assert_eq!(lines[2], "Timing slot: held 115.4 s (no other timing on the host ran meanwhile); of it, its timed calls 31.2 s.");
        assert_eq!(lines[3], "rest");
        let untimed = json!({"total_s":1.0,"queued_s":0.0,"elapsed_s":1.0,"queued_inside_s":0.0,"waits_s":{},"work_s":{},"other_s":1.0,"timing_windows":0});
        assert_eq!(with_times("check c: accepted".into(), &untimed).lines().count(), 2);
    }


    /// A query trial: per cell the median, the spread (several hot calls), the target, the ratio (time over target) and
    /// the answer; the geometric means per worker count; no early-stop word, no bar, no speedup.
    #[test]
    fn a_trial_reads_as_medians_targets_and_ratios() {
        let cell = |hot: Value, min: u64, max: u64| json!({"binding":"t312","workers":1,"status":"saved_answers_agree","target_ns":1_782_994_000u64,"median_hot_wall_ns":1_103_979_139u64,
            "hot_wall_ns":hot,"min_hot_ns":min,"max_hot_ns":max,"ratio":"0.619"});
        let result = json!({"status":"allowed","crate_version":"d2bf9ae33a50","real_data":{"status":"saved_answers_agree","cells":[cell(json!([1, 2, 3]), 1_100_000_000, 1_110_000_000)]},
            "boundary":{"status":"not_run"}});
        let tried = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","case":"cases/shuffled","job_name":"t"})), Some("shuffled"), &result);
        assert_eq!(tried, "trial t: verified crate d2bf9ae33a50; case shuffled; 1 cell, 1 warm + 3 hot calls each\n\
| Binding | Workers | Median ms | Min to max ms | Target ms | Ratio | Answer |\n|---|---:|---:|---:|---:|---:|---|\n\
| t312 | 1 | 1103.979 | 1100.000 to 1110.000 | 1782.994 | 0.619 | agrees |\nGeometric mean of the ratios: 0.619 at 1 worker.\nFull result: `r.json`");
        for word in ["bar", "met_bar", "speedup", "early"] {
            assert!(!tried.contains(word), "{word}: {tried}");
        }
        let one = json!({"status":"diagnostic_unverified","verification":UNVERIFIED_LABEL,"crate_version":"b2f3","real_data":{"cells":[cell(json!([1]), 1, 1)]}});
        let tried = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","job_name":"t"})), None, &one);
        assert!(tried.starts_with("trial t: UNVERIFIED (verification not_run: no proof checked) crate b2f3; the given database; 1 cell, 1 warm + 1 hot call each\n")
            && tried.contains("| - | 1782.994 | 0.619 | agrees |\nGeometric mean") && tried.contains("One hot call per cell: no spread"), "{tried}");
        // A bar equal to the target (a record of an older step) is not shown; initial synthesis's bar (the target over the
        // early-stop factor, which its prompt names) is.
        let with_bar = |bar_ns: u64| {
            let mut c = cell(json!([1]), 1, 1);
            c["bar_ns"] = json!(bar_ns);
            json!({"status":"allowed","crate_version":"b2f3","real_data":{"cells":[c]}})
        };
        let old_step = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","job_name":"t"})), None, &with_bar(1_782_994_000));
        assert!(!old_step.contains("Bar") && old_step.contains("| Target ms | Ratio | Answer |"), "{old_step}");
        let initial = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","job_name":"t"})), None, &with_bar(356_598_800));
        assert!(initial.contains("| Target ms | Ratio | Bar ms | Answer |") && initial.contains("| 1782.994 | 0.619 | 356.599 | agrees |"), "{initial}");
        let engine = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","job_name":"t"})), None, &json!({"status":"allowed","matrix":{"x":1}}));
        assert!(engine.starts_with("trial t: allowed.\n{"), "an engine trial answers its compact record: {engine}");
    }

    /// A profile counts the measured call's tasks as the pool runs them: those given to `fork_join` and those that ended
    /// (no threads spawned per task).
    #[test]
    fn a_profile_counts_the_tasks_given_to_fork_join() {
        let cell = json!({"binding":"t312","workers":32,"status":"saved_answers_agree","target_ns":20_000_000u64,"median_hot_wall_ns":10_000_000u64,"warm_wall_ns":30_000_000u64,
            "dispatch":{"spawned":96,"joined":96,"ranges":[[0, 100], [100, 250]],"ranges_reported":96},"parallel_dispatch_observed":true});
        let profiled = text(ToolAction::Profile, &arguments(json!({"candidate":"q.json","job_name":"p","workers":32})), None, &json!({"status":"allowed","real_data":{"cells":[cell]}}));
        assert!(profiled.contains("\nTasks: 96 given to `fork_join`, 96 of them ended; ranges shown: 2 of 96 (the first ones the call recorded), 100 to 150 each in the units the code declared for its tasks; parallel dispatch observed: yes.\n")
            && !profiled.contains("spawned"), "{profiled}");
    }

    /// A profile of a pool library lists the measured call's `fork_join` calls with the serial time between them, and
    /// groups consecutive ones when there are more than the table's rows.
    #[test]
    fn a_profile_shows_each_fork_join_and_the_serial_time_between() {
        let phase = |start_us: u64, wall_us: u64, tasks: u64, task_us: u64, longest_us: u64, threads: u64, by_caller: u64| {
            json!({"start_ns":start_us * 1000,"wall_ns":wall_us * 1000,"tasks":tasks,"task_ns":task_us * 1000,"task_max_ns":longest_us * 1000,"first_start_ns":20_000,
                "pool_threads":threads,"calling_thread_tasks":by_caller})
        };
        let cell = |phases: Vec<Value>, call_us: u64| json!({"binding":"t312","workers":4,"status":"saved_answers_agree","target_ns":2_000_000u64,"median_hot_wall_ns":2_000_000u64,
            "warm_wall_ns":3_000_000u64,"pool_profile":{"call_ns":call_us * 1000,"phases":phases,"phases_not_recorded":0}});
        let profiled = |cell: Value| text(ToolAction::Profile, &arguments(json!({"candidate":"q.json","job_name":"p","workers":4})), None, &json!({"status":"allowed","real_data":{"cells":[cell]}}));
        let two = profiled(cell(vec![phase(100, 400, 16, 1200, 90, 3, 2), phase(900, 200, 4, 400, 110, 3, 0)], 1500));
        assert!(two.contains("busy: task time over 4 workers x wall):\n| Fork_join | Serial before ms | Tasks | Wall ms | Task sum ms | Longest task ms | First start ms | Threads | Busy |\n")
            && two.contains("\n| 1 | 0.100 | 16 | 0.400 | 1.200 | 0.090 | 0.020 | 4 | 0.75 |\n| 2 | 0.400 | 4 | 0.200 | 0.400 | 0.110 | 0.020 | 3 | 0.50 |\n")
            && two.contains("\nCall 1.500 ms (from the pool's start of the call to its end): calling thread alone 0.900 ms (60%, of which 0.400 ms after the last `fork_join`), in 2 `fork_join` calls 0.600 ms (busy 0.67)."), "{two}");
        let many = profiled(cell((0..30).map(|k| phase(100 * k + 50, 50, 8, 160, 30, 3, 1)).collect(), 3100));
        assert!(many.contains("in order, 2 consecutive `fork_join` calls per row") && many.contains("\n| 1-2 | 0.100 | 16 | 0.100 | 0.320 | 0.030 | 0.020 | 4 | 0.80 |\n")
            && many.contains("\n| 29-30 | 0.100 | 16 |") && !many.contains("| 31-") && many.contains("in 30 `fork_join` calls 1.500 ms (busy 0.80)."), "{many}");
        assert!(!profiled(json!({"binding":"t312","workers":4,"status":"saved_answers_agree"})).contains("Fork_join"), "no profile, no table");
    }

    /// An A/B trial: per cell both versions' times, their quotient, the target and this version's ratio.
    #[test]
    fn an_ab_trial_reads_as_both_versions_in_one_window() {
        let finished = |ms: u64| json!({"status":"finished","median_ns":ms * 1_000_000});
        let result = json!({"status":"allowed","crate_version":"aaaa","ab":{"against":{"candidate":"orig/verus-query.json","crate_version":"bbbb"},"hot_calls":3,
            "cells":[{"binding":"v0","workers":1,"target_ns":200_000_000u64,"this":finished(100),"against":finished(125)},
                {"binding":"v0","workers":32,"target_ns":20_000_000u64,"this":finished(10),"against":{"status":"unfinished","reason":"over_time_limit"}}]}});
        let raced = text(ToolAction::Trial, &arguments(json!({"candidate":"q.json","against":"orig/verus-query.json","job_name":"ab"})), None, &result);
        assert_eq!(raced, "trial ab: verified crate aaaa against crate bbbb (`orig/verus-query.json`); the given database; raced interleaved in one window, 2 cells, 1 warm + 3 hot calls per version\n\
| Binding | Workers | This ms | Against ms | This / against | Target ms | Ratio (this) |\n|---|---:|---:|---:|---:|---:|---:|\n\
| v0 | 1 | 100.000 | 125.000 | 0.800 | 200.000 | 0.500 |\n| v0 | 32 | 10.000 | unfinished | - | 20.000 | 0.500 |\n\
Geometric mean of this / against: 0.800 at 1 worker. A local trial is a diagnostic; only the evaluation of a submission decides.\nFull result: `r.json`");
    }

    /// `check`, `verify`, `compile`: pass with counts and times (reused when identical content passed before), the
    /// report's form; a refusal: its class and its message with the frozen crate's paths relative to the crate.
    #[test]
    fn checks_and_refusals_read_as_one_line_and_the_first_errors() {
        let check_result = json!({"status":"accepted","workspace_framework_rewritten":["a.rs"],"artifacts":{"author_files":["agent/mod.rs","agent/x.rs"]},
            "report":{"status":"invalid","error":"weaknesses[0]: \"q02-scattered\" is no case of this session"}});
        assert_eq!(text(ToolAction::Check, &arguments(json!({"candidate":"q.json","job_name":"k"})), None, &check_result),
            "check k: ok. Framework files written into your crate: 1; agent files: 2, every one declared in the manifest.\n\
REPORT.json: INVALID: weaknesses[0]: \"q02-scattered\" is no case of this session. A submission records an invalid report as invalid: fix it first.\nFull result: `r.json`");
        let verified = json!({"status":"verified_modules","scope":["agent::common::key_index"],"verification":{"verified":19,"errors":0},"wall_ns":17_180_299_404u64});
        assert!(text(ToolAction::Verify, &arguments(json!({"candidate":"q.json","job_name":"v"})), None, &verified)
            .starts_with("verify v (modules: agent::common::key_index): 19 verified, 0 errors; Verus ran 17.2 s.\nA run of some modules does not prove the crate"));
        let compiled = json!({"status":"compiled","crate_version":"0f29e3318477","build":{"reused":false,"record":{"verification":{"verified":1444,"errors":0},"wall_ns":56_500_000_000u64}},
            "report":{"status":"valid","open":6,"fixed":10,"beyond_cases":0,"properties":4,"coverage":{"attacked":13,"cannot_change_cost":2,"not_attacked":5}}});
        assert_eq!(text(ToolAction::Compile, &arguments(json!({"candidate":"q.json","job_name":"c"})), None, &compiled),
            "compile c: verified 1444, errors 0; library built; Verus ran 56.5 s.\nCrate content 0f29e3318477: a submission of this content passes the proof check.\n\
REPORT.json: valid; 6 open, 10 fixed, 0 blocked, 0 beyond cases; 4 properties; coverage: 13 attacked, 2 cannot change cost, 5 not attacked.\nFull result: `r.json`");
        let args = arguments(json!({"candidate":"q.json","job_name":"t"}));
        let job = JobText { action: ToolAction::Trial, arguments: &args, case: None, job_dir: Path::new("/s/local-jobs/0103-t"), result_file: Path::new("r.json") };
        let error = AdmissionError::refusal("Verus \"rejected\": cannot find value `w2` (exit Some(1), --no-verify)\nerror[E0425]\n  --> /s/local-jobs/0103-t/frozen/crate/src/agent/common/key_set.rs:1077:42");
        assert_eq!(refused(&job, &error), "trial t: refused (refusal).\nVerus \"rejected\": cannot find value `w2` (exit Some(1), --no-verify)\nerror[E0425]\n  --> <crate>/src/agent/common/key_set.rs:1077:42\nFull result: `r.json`");
        let long = AdmissionError::refusal("x".repeat(MESSAGE_CHARACTERS + 10));
        assert!(refused(&job, &long).contains("\n... (10 more characters: the full result)\n"));
    }
}
