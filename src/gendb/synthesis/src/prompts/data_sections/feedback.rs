//! LATEST FEEDBACK: the latest call (in a fresh session, the previous session's last call), its local jobs and, once
//! evaluated, its submission: verdict, error, Verus result, storages, and one table row per measured run
//! ([`evaluation_detail`]). Before the first call of a session that continues from an incumbent: a pointer to the
//! incumbent's evaluation, which CURRENT FACTS shows in the same form.

use super::format::{Align, fenced, ms, plain, seconds, size, table};
use super::paths::Roots;
use super::{AuthorKind, DataViews};
use serde_json::Value;

/// An error longer than this many bytes is shown as its first and last lines (the full text is in the record).
const ERROR_SHOWN_BYTES: usize = 8 * 1024;
const ERROR_HEAD_LINES: usize = 150;
const ERROR_TAIL_LINES: usize = 50;

/// The LATEST FEEDBACK section.
pub fn latest_feedback(views: &DataViews) -> Vec<String> {
    let latest = views.latest;
    let mut lines = vec!["# LATEST FEEDBACK".to_string(), String::new()];
    if latest.is_null() || latest["incumbent"] == true {
        lines.push("No earlier author call in this session.".to_string());
        return lines;
    }
    let call = latest["call"].as_u64().map_or_else(|| "the call before this one".to_string(), |call| format!("call {call}"));
    let roots = Roots::of(views.context);
    let evaluation = &latest["evaluation"];
    let interrupted = &latest["interrupted"];
    lines.push(match (evaluation.is_object(), interrupted.is_object()) {
        (true, _) => format!("## The call before this one: ended with submission {}", plain(&latest["iteration"])),
        (false, true) => "## The call before this one: stopped with GenDB's run, without a submission".to_string(),
        (false, false) => format!("## The call before this one: ended without a submission: {}", plain(&latest["author_outcome"])),
    });
    lines.push(String::new());
    if interrupted.is_object() {
        lines.extend(interruption(interrupted, &call, &views.context["cases"]));
        lines.push(String::new());
    }
    if evaluation.is_object() {
        lines.extend(verdict(latest["iteration"].as_u64().unwrap_or_default(), evaluation, views.objective, &views.context["cases"]).into_iter().chain([String::new()]));
    }
    lines.extend(local_jobs(latest, &call));
    if evaluation.is_object() {
        lines.push(String::new());
        let step = crate::prompts::generalization::is_step(views.context);
        lines.extend(submission(latest["iteration"].as_u64().unwrap_or_default(), evaluation, views.author, step, &roots));
    }
    lines.extend([
        String::new(),
        "Older detail: each submission's records under `<session>/iterations/<NNNN>/`; each earlier call's `prompt.txt` and `local-jobs/` under `<session>/calls/<NNNN>/`.".to_string(),
    ]);
    lines
}

/// What a stopped run lost of the call before this one (`controller::role::interruption`): when GenDB's run stopped and
/// started again, then the jobs that had not ended then (lost: send them again), and a `case_add` among them whose case
/// is held now (`cases`: the step's facts): its add got as far as the hold, and GenDB timed the selected version on the
/// case when the run started again (`generalization::step_role`).
fn interruption(interrupted: &Value, call: &str, cases: &Value) -> Vec<String> {
    let at = |field: &str| interrupted[field].as_u64().map_or_else(|| "an unrecorded time".to_string(), super::format::utc_minute);
    let mut lines = vec![format!("GenDB's run stopped at {} while {call} ran, and started again at {}. The stop was GenDB's, not a result of your work; your files are as you left them.",
        at("stopped_unix_ms"), at("restarted_unix_ms"))];
    let name = |job: &Value| plain(&job["job_name"]);
    let case_of = |job: &Value| job["case"].as_str().and_then(|c| std::path::Path::new(c).file_name()).map(|n| n.to_string_lossy().into_owned());
    let held = |case: &str| cases["members"].as_array().into_iter().flatten().find(|m| m["name"] == case);
    let lost: Vec<&Value> = interrupted["lost_jobs"].as_array().into_iter().flatten().collect();
    let (added, others): (Vec<&Value>, Vec<&Value>) = lost.into_iter().partition(|job| job["action"] == "case_add" && case_of(job).is_some_and(|case| held(&case).is_some()));
    if others.is_empty() && added.is_empty() {
        lines.push(format!("No job of {call} was running then."));
    }
    if !others.is_empty() {
        let jobs: Vec<String> = others.iter().map(|job| match case_of(job) {
            Some(case) => format!("{} ({} on {case})", name(job), plain(&job["action"])),
            None => format!("{} ({})", name(job), plain(&job["action"])),
        }).collect();
        lines.push(format!("These jobs of {call} had not ended and were lost (no result; `wait` does not find them): {}. Send them again.", jobs.join(", ")));
    }
    for job in added {
        let case = case_of(job).unwrap_or_default();
        let timed = held(&case).is_some_and(|m| m["timings"].as_object().is_some_and(|t| !t.is_empty()));
        lines.push(if timed {
            format!("{} (case_add of {case}) got as far as the count: {case} counts, and GenDB timed the selected version on it when the run started again (CURRENT FACTS, Cases). Do not add it again.", name(job))
        } else {
            format!("{} (case_add of {case}) got as far as the count: {case} counts, but no timing of the selected version on it is recorded (CURRENT FACTS, Cases).", name(job))
        });
    }
    lines
}

/// The verdict of submission `iteration`, first: the gate, and in the step the cliff cells, the passed success tests, G
/// against the selected version with the noise, the selection and the step with its two parts
/// (`generalization::score::success_part_lines`, the selected version's) and the submission's own cliff cells in that
/// race by name; then both versions' success tests in that race, test by test with each test's target
/// ([`race_tests_table`]; not the selected version's standing values, which come from other timings: they are in
/// CURRENT FACTS, Step score). An unchanged resubmission has no gate of its own: in the step its line says that it
/// ended the session and which report GenDB publishes (`texts::MSG_SUBMISSION_UNCHANGED`, the selected version's
/// report: `generalization::score`), or that the session goes on because its final report breaks the form
/// ([`FINAL_REPORT_REFUSED`]; `facts`: the step's facts, with each submission's report record and the versions' names).
fn verdict(iteration: u64, evaluation: &Value, objective: &Value, facts: &Value) -> Vec<String> {
    use crate::prompts::texts::{MSG_SUBMISSION_UNCHANGED, MSG_SUBMISSION_UNCHANGED_OTHER, MSG_SUBMISSION_UNCHANGED_SELECTED};
    if let Some(earlier) = evaluation["duplicate_of_iteration"].as_u64() {
        if !objective["comparisons"].is_array() {
            return vec![format!("Submission {iteration}: an unchanged resubmission of submission {earlier}: not measured again.")];
        }
        // The step's rule (`generalization::step_role::StepPolicy`): a final report that breaks the form ends nothing.
        if let Some(error) = crate::generalization::report::final_report_error(&facts["reports"][iteration.to_string()]) {
            return vec![FINAL_REPORT_REFUSED.replace("<n>", &earlier.to_string()).replace("<error>", &error)];
        }
        let report = if objective["selected_iteration"].as_u64() == Some(earlier) { MSG_SUBMISSION_UNCHANGED_SELECTED } else { MSG_SUBMISSION_UNCHANGED_OTHER };
        let earlier = earlier.to_string();
        return vec![crate::prompts::assembly::message(MSG_SUBMISSION_UNCHANGED, &[("<report>", report), ("<n>", &earlier)])];
    }
    let gate = if evaluation["eligible"] == true { "gate passed".to_string() } else { format!("gate not passed ({})", plain(&evaluation["failure_class"])) };
    let mut line = format!("Submission {iteration}: {gate}.");
    let comparison = objective["comparisons"].as_array().into_iter().flatten().find(|c| c["iteration"].as_u64() == Some(iteration));
    let Some(comparison) = comparison.filter(|c| c["decision"]["candidate_score"].is_object()) else {
        if !evaluation["score_ns"].is_null() && objective["comparisons"].is_null() {
            line.push_str(&format!(" Score {} ms.", ms(&evaluation["score_ns"])));
        }
        return vec![line];
    };
    let d = &comparison["decision"];
    let (head, candidate) = (&d["head_score"], &d["candidate_score"]);
    let decision = if d["replaces_head"] == true { "it is the new selected version" } else { "the selected version stays" };
    // The interval this decision was judged by: the noise of the version it was compared with (measured for an earlier
    // comparison on the same datasets when reused); none where the ratio decided without it (`generalization::score::
    // without_noise_words`).
    let interval = Some(&comparison["noise_interval"]).filter(|i| i.is_object());
    let reused = if comparison["noise"]["source"] == "reused" { ", measured for an earlier comparison on the same datasets" } else { "" };
    let band = &comparison["noise"]["band"];
    let band = band["low"].as_f64().zip(band["high"].as_f64()).map(|(low, high)| crate::evaluation::noise::NoiseInterval { low, high });
    let without = (comparison["noise"]["source"] == "not_needed" && matches!(d["rule"].as_str(), Some("score" | "noise")))
        .then(|| d["ratio"].as_f64().zip(band.as_ref()).and_then(|(r, band)| crate::generalization::score::without_noise_words(r, band, false))).flatten();
    let newest = if d["rule"] == "noise" && d["replaces_head"] == true { ": inside it, the newest version wins" } else { "" };
    let noise = match (interval, without) {
        (Some(i), _) => format!(" (the noise of that version against itself{reused}: {} to {}{newest})", super::format::decimal(&i["low"], 4), super::format::decimal(&i["high"], 4)),
        (None, Some(why)) => format!(" ({why})"),
        (None, None) => " (the noise of that version is not measured: the selected version stays until GenDB measures it)".to_string(),
    };
    // The order's facts in its order (cliff cells, success tests, G), the decision at the rule that decided
    // (`generalization::score::compare`; a record before the rule was named: the finished cells when they differ,
    // else G; a record of the earlier order: the finished cells first).
    let rule = d["rule"].as_str().unwrap_or(if head["finished"] != candidate["finished"] { "finished_cells" } else { "score" });
    let ends = |own: bool| if own { format!(": {decision}.") } else { ".".to_string() };
    if rule == "finished_cells" || !d["cliff_cells"].is_object() {
        let finished_by_head = if rule == "finished_cells" { format!(", against {} of the selected version", plain(&head["finished"])) } else { String::new() };
        line.push_str(&format!(" Finished {} of {} cells{finished_by_head}{}", plain(&candidate["finished"]), plain(&candidate["cells"]), ends(rule == "finished_cells")));
    } else {
        line.push_str(&format!(" Cliff cells {} of {} cells, the selected version {}{}", plain(&d["cliff_cells"]["candidate"]), plain(&candidate["cells"]), plain(&d["cliff_cells"]["head"]), ends(rule == "cliff_cells")));
    }
    let tests = &d["success_tests"];
    if tests.is_object() {
        line.push_str(&format!(" It passes {} of {} success tests, the selected version {} of {}{}", plain(&tests["candidate"]), plain(&tests["of"]), plain(&tests["head"]), plain(&tests["of"]),
            ends(rule == "success_tests")));
    }
    line.push_str(&format!(" G {} against {} of the selected version{noise}{}", super::format::decimal(&candidate["g"], 3), super::format::decimal(&head["g"], 3),
        ends(rule == "score" || rule == "noise")));
    // The step is the selected version's: its own conditions (CURRENT FACTS, Step score) decide it, in two parts.
    line.push_str(&format!(" Step: {} (the selected version's conditions: CURRENT FACTS, Step score).", if objective["status"] == "met" { "succeeded" } else { "not succeeded" }));
    let mut lines = vec![line];
    let own = &comparison["conditions"]["no_cliff"];
    if own["cliff_cells"].as_u64().is_some_and(|n| n > 0) {
        lines.push(format!("- Its cliff cells in this race: {}.", crate::generalization::score::cliff_names(own)));
    }
    lines.extend(crate::generalization::score::success_part_lines(&objective["success"], " (the selected version)").into_iter().map(|part| format!("- {part}")));
    let head_name = version_name(facts, &comparison["head"]);
    lines.extend(race_tests_table(&comparison["tests"], &head_name, &format!("Submission {iteration}")));
    lines
}

/// The line of an unchanged resubmission in the step whose final report breaks the form (`<n>`: the submission it
/// repeats; `<error>`: `generalization::report::final_report_error`): the session went on (`step_role::StepPolicy`).
pub const FINAL_REPORT_REFUSED: &str = "This submission has the same code as submission <n>. GenDB did not measure it again. It did not end the session: GenDB ends it only with a valid final report, and <error>. Correct REPORT.json (`check` shows its form), then submit the selected version's code again.";

/// How the step's facts name the version numbered `number` (its `name`, `generalization::step_role`), else the
/// incumbent (0) or the submission of that number; capitalized, as a table heading.
fn version_name(facts: &Value, number: &Value) -> String {
    let named = facts["versions"].as_array().into_iter().flatten().find(|v| v["number"] == *number).and_then(|v| v["name"].as_str()).map(str::to_string);
    let name = named.unwrap_or_else(|| if number.as_u64() == Some(0) { "the incumbent".to_string() } else { format!("submission {}", plain(number)) });
    let mut chars = name.chars();
    chars.next().map_or(name.clone(), |first| first.to_uppercase().chain(chars).collect())
}

/// Both versions' success tests in their race (`generalization::score::race_tests`), one row per test: the part and the
/// worker count, the time that the test compares with (the target: the geometric mean of the cells' targets, or the
/// faster baseline's total), and per version its value (its times over that target) and whether the test passed (every
/// cell of the part finished and the value below 1). No rows: nothing.
fn race_tests_table(tests: &Value, head: &str, candidate: &str) -> Vec<String> {
    let rows: Vec<Vec<String>> = tests["tests"].as_array().into_iter().flatten().map(|t| {
        let part = if t["part"] == "cases" { "Cases" } else { "Given data" };
        let workers = t["workers"].as_u64().unwrap_or(0);
        let side = |side: &Value| match (side["every_cell_finished"] == true, side["passed"] == true) {
            (false, _) => "unfinished cells: not passed".to_string(),
            (true, true) => format!("{} passed", super::format::decimal(&side["value"], 3)),
            (true, false) => format!("{} not passed", super::format::decimal(&side["value"], 3)),
        };
        vec![format!("{part}, {workers} worker{}", if workers == 1 { "" } else { "s" }), format!("{} ms", super::format::ms_rounded(&t["target_ns"])), side(&t["head"]), side(&t["candidate"])]
    }).collect();
    if rows.is_empty() {
        return vec![];
    }
    let target = if tests["aggregate"] == "total" { "Target: faster baseline's total" } else { "Target: geometric mean of the targets" };
    let mut lines = vec![String::new()];
    lines.extend(table(&[("Success test in this race", Align::Left), (target, Align::Right), (head, Align::Right), (candidate, Align::Right)], &rows));
    lines
}

/// The latest call's local jobs and the session's so far, with the last job's error verbatim.
fn local_jobs(latest: &Value, call: &str) -> Vec<String> {
    let of_call = &latest["local_jobs"];
    let counts = |summary: &Value| {
        let actions: Vec<String> = summary["by_action"].as_object().into_iter().flatten().map(|(action, n)| format!("{action} {n}")).collect();
        format!("{} ({}); {} refused", plain(&summary["jobs"]), actions.join(", "), plain(&summary["failed_jobs"]))
    };
    let session = &latest["session_local_jobs"];
    if !of_call.is_object() {
        let so_far = if session.is_object() { format!(" The session so far: {}.", counts(session)) } else { String::new() };
        return vec![format!("Local jobs of {call}: none.{so_far}")];
    }
    let last = &of_call["latest"];
    let class = last["failure_class"].as_str().map(|c| format!(", {c}")).unwrap_or_default();
    let mut lines = vec![format!(
        "Local jobs of {call}: {}. Last: job {} {} {}{class}. The session so far: {}.",
        counts(of_call),
        plain(&last["job_id"]),
        plain(&last["action"]),
        plain(&last["status"]),
        counts(session)
    )];
    if let Some(error) = last["error"].as_str() {
        lines.push(String::new());
        lines.extend(fenced("text", error));
    }
    lines
}

/// The evaluation of submission `iteration`. The general line leaves out the verdict line: its evaluation section states
/// the verdict, `eligible` there means accepted (an attempt that verified and was only slower would read "exact and
/// verified: no"), and nothing is counted against a submission limit.
/// In the step (`step`) the evaluation's own timed run is its answer gate: its times come from another window than the
/// races that decide, so they are not shown (CURRENT FACTS shows the races).
fn submission(iteration: u64, evaluation: &Value, author: AuthorKind, step: bool, roots: &Roots) -> Vec<String> {
    let mut lines = vec![format!("## Submission {iteration}: {}", plain(&evaluation["status"])), String::new()];
    if let Some(note) = evaluation["framework_failure"].as_str() {
        lines.push(format!("- **Framework failure**: {note}."));
    }
    if author != AuthorKind::GeneralEngine {
        lines.push(verdict_line(evaluation, !step));
    }
    lines.extend(evaluation_detail(evaluation, true, !step, roots));
    if step && evaluation["runs"]["cells"].as_array().is_some_and(|cells| !cells.is_empty()) {
        lines.push("- Times: the races in one window that decide are in CURRENT FACTS (Targets and results; Step score; Cases). This evaluation's own run checked the answers; its times, from another window, are only in `evaluation.json`.".to_string());
    }
    lines
}

/// "Exact and verified" and "counted", with the evaluation's own score when `with_score`; an unchanged resubmission
/// (not evaluated again) names the submission it repeats instead.
fn verdict_line(evaluation: &Value, with_score: bool) -> String {
    if let Some(earlier) = evaluation["duplicate_of_iteration"].as_u64() {
        return format!("- Unchanged from submission {earlier} (not measured again); counted: {}.", if evaluation["counted"] == false { "no" } else { "yes" });
    }
    let mut verdict = format!(
        "- Exact and verified: {}; counted: {}",
        if evaluation["eligible"] == true { "yes" } else { "no" },
        if evaluation["counted"] == false { "no" } else { "yes" }
    );
    if with_score && !evaluation["score_ns"].is_null() {
        verdict.push_str(&format!("; score {} ms", ms(&evaluation["score_ns"])));
    }
    verdict + "."
}

/// The failure, the proof, the answers, the storages a submission built or added, the storage and device reads (one
/// line when they are the same in every cell), the record (`with_record`, shown relative to `roots`) and the measured
/// runs of an evaluation, with their times when `with_times`.
pub fn evaluation_detail(evaluation: &Value, with_record: bool, with_times: bool, roots: &Roots) -> Vec<String> {
    let mut lines = vec![];
    let record = roots.show(&plain(&evaluation["record"]));
    if let Some(error) = evaluation["error"].as_str() {
        lines.push(format!("- Failure: {}:", plain(&evaluation["failure_class"])));
        lines.push(String::new());
        lines.extend(fenced("text", &shown_error(error, &record)));
        lines.push(String::new());
    }
    let verus = &evaluation["verus"];
    if verus.is_object() {
        lines.push(format!("- Proof: Verus, whole crate, `--no-cheating`: {}; {}.", plain(&verus["detail"]), seconds(&verus["wall_ns"])));
    } else if !evaluation["verus_record"].is_null() {
        lines.push(format!("- Verus record: `{}`.", plain(&evaluation["verus_record"])));
    }
    if !evaluation["boundary_cases"].is_null() {
        lines.push(format!("- Tiny boundary cases run: {}.", plain(&evaluation["boundary_cases"])));
    }
    // An admitted storage that was only read is in CURRENT FACTS, Storage; a new or built one is shown here.
    let assets: Vec<&Value> = evaluation["storage"]["assets"].as_array().into_iter().flatten().collect();
    let shown: Vec<String> = assets.iter().filter(|a| a["admitted"] != true || a["asset_reused"] == false || !a["canonical_column_bytes"].is_null()).map(|a| storage_asset(a)).collect();
    if !shown.is_empty() {
        lines.push(format!("- Storages ({}): {}.", if evaluation["storage"]["assets"][0]["canonical_column_bytes"].is_null() { "read" } else { "built" }, shown.join("; ")));
    }
    if with_record {
        lines.push(format!("- Record: `{record}` (`evaluation.json` has every field)."));
    }
    let runs = &evaluation["runs"];
    if runs["cells"].as_array().is_some_and(|cells| !cells.is_empty()) {
        lines.extend(runs_table(runs, with_times));
    }
    lines
}

/// An evaluation error verbatim; one longer than [`ERROR_SHOWN_BYTES`] as its first and last lines (`record`: the
/// evaluation's folder as shown).
fn shown_error(error: &str, record: &str) -> String {
    let lines: Vec<&str> = error.lines().collect();
    if error.len() <= ERROR_SHOWN_BYTES || lines.len() <= ERROR_HEAD_LINES + ERROR_TAIL_LINES {
        return error.to_string();
    }
    let omitted = lines.len() - ERROR_HEAD_LINES - ERROR_TAIL_LINES;
    format!(
        "{}\n... ({omitted} lines omitted; the full text is `error` in {record}/evaluation.json)\n{}",
        lines[..ERROR_HEAD_LINES].join("\n"),
        lines[lines.len() - ERROR_TAIL_LINES..].join("\n")
    )
}

/// One storage an evaluation read or built: package prefix, admitted or new, size, canonical column bytes (built),
/// recorded one-time build and whether this evaluation paid it.
fn storage_asset(asset: &Value) -> String {
    let package = asset["package"].as_str().map(|p| format!("package {}", &p[..p.len().min(12)])).unwrap_or_default();
    let admitted = match asset["admitted"].as_bool() {
        Some(true) => ", admitted",
        Some(false) => ", new",
        None => "",
    };
    let canonical = if asset["canonical_column_bytes"].is_null() { String::new() } else { format!(", canonical columns {}", size(&asset["canonical_column_bytes"])) };
    let paid = match asset["asset_reused"].as_bool() {
        Some(true) => "reused",
        Some(false) => "built and paid in this evaluation",
        None => "-",
    };
    format!("{} ({package}{admitted}, {} stored{canonical}, one-time build {}, {paid})", plain(&asset["name"]), size(&asset["storage_bytes"]), seconds(&asset["build_wall_ns"]))
}

/// The measured runs (admission binding x worker count): a value that is the same in every cell (the answers' check,
/// the storage reads, the device reads) is one line above the table, else a column of it; then one row per run with
/// its hot and warm wall times, the median user CPU of its hot calls, the calling thread's share and the tasks it gave
/// to `fork_join` (`dispatch.spawned`); then one line on the columns. The rest of each cell is in the record.
fn runs_table(runs: &Value, with_times: bool) -> Vec<String> {
    let cells = runs["cells"].as_array().cloned().unwrap_or_default();
    let checks: Vec<String> = cells.iter().map(|c| check(&c["status"], &comparison(&c["comparison"]))).collect();
    let reads: Vec<String> = cells.iter().map(|c| storage_reads(&c["storage_requests"])).collect();
    let devices: Vec<String> = cells.iter().map(|c| device_reads(&c["per_call"]["device_read_bytes"])).collect();
    let same = |values: &[String]| values.first().filter(|first| values.iter().all(|v| v == *first)).cloned();
    let (check_once, reads_once, device_once) = (same(&checks), same(&reads), same(&devices));
    let mut lines = vec![];
    if let Some(check) = &check_once {
        lines.push(format!("- Answers, the same in every cell: {check} (the comparison rules: `validation.json`)."));
    }
    if let Some(reads) = reads_once.as_ref().filter(|r| *r != "-") {
        lines.push(format!("- Storage reads, the same in every cell (requests / elements / bytes): {reads}."));
    }
    if let Some(device) = device_once.as_ref().filter(|d| *d != "-") {
        lines.push(format!("- Device reads, the same in every cell: {} B per call.", device.trim_end_matches(" (all)")));
    }
    let with_reference_rows = cells.iter().any(|c| !c["reference_rows"].is_null());
    let mut header = vec![("Binding", Align::Left), ("Workers", Align::Right)];
    if check_once.is_none() {
        header.push(("Check", Align::Left));
    }
    if with_reference_rows {
        header.push(("Reference rows", Align::Right));
    }
    if with_times {
        header.extend([("Hot runs", Align::Left), ("Warm run", Align::Right), ("User CPU (median)", Align::Right), ("Calling-thread share (permille)", Align::Right), ("Tasks given to fork_join", Align::Right)]);
    }
    if reads_once.is_none() {
        header.push(("Storage reads (requests / elements / bytes)", Align::Left));
    }
    if device_once.is_none() {
        header.push(("Device reads (B per call)", Align::Left));
    }
    let rows: Vec<Vec<String>> = cells
        .iter()
        .enumerate()
        .map(|(i, cell)| {
            let per_call = &cell["per_call"];
            let walls: Vec<Value> = per_call["wall_ns"].as_array().cloned().unwrap_or_default();
            let (warm, hot) = walls.split_first().map_or((Value::Null, vec![]), |(warm, hot)| (warm.clone(), hot.to_vec()));
            let mut row = vec![plain(&cell["binding"]), plain(&cell["workers"])];
            if check_once.is_none() {
                row.push(checks[i].clone());
            }
            if with_reference_rows {
                row.push(plain(&cell["reference_rows"]));
            }
            if with_times {
                row.extend([hot.iter().map(ms).collect::<Vec<_>>().join(" "), ms(&warm), median_hot(&per_call["process_user_ns"]), plain(&cell["calling_thread_share_permille"]), plain(&cell["dispatch"]["spawned"])]);
            }
            if reads_once.is_none() {
                row.push(reads[i].clone());
            }
            if device_once.is_none() {
                row.push(devices[i].clone());
            }
            row
        })
        .collect();
    // Without times a table is shown only when a cell differs from the others (binding and workers alone say nothing).
    if !with_times && header.len() == 2 {
        return lines;
    }
    lines.push(String::new());
    lines.extend(table(&header, &rows));
    if with_times {
        lines.push(String::new());
        lines.push("Times in ms. User CPU is the user time of all threads of the call. The calling thread's CPU, the system time and the row ranges of each worker: the record.".to_string());
    }
    lines
}

/// The median of the hot calls of a per-call list (index 0 is the warm call), in ms; `-` without hot calls.
fn median_hot(values: &Value) -> String {
    let mut hot: Vec<f64> = values.as_array().into_iter().flatten().skip(1).filter_map(super::format::number).collect();
    if hot.is_empty() {
        return "-".to_string();
    }
    hot.sort_by(f64::total_cmp);
    let n = hot.len();
    let median = if n % 2 == 1 { hot[n / 2] } else { (hot[n / 2 - 1] + hot[n / 2]) / 2.0 };
    ms(&serde_json::json!(median))
}

/// A run's result comparison: the recorded JSON (a document or a JSON text), or its plain text as `{"text": ...}`.
fn comparison(recorded: &Value) -> Value {
    match recorded {
        Value::String(text) => serde_json::from_str::<Value>(text).ok().filter(Value::is_object).unwrap_or_else(|| serde_json::json!({"text":text})),
        other => other.clone(),
    }
}

/// The check column: the run's status, the agreeing engines and every other engine with its verdict.
fn check(status: &Value, comparison: &Value) -> String {
    let status = plain(status);
    if let Some(text) = comparison["text"].as_str() {
        return format!("{status} ({text})");
    }
    let engines = comparison["engines"].as_array().cloned().unwrap_or_default();
    if engines.is_empty() {
        return status;
    }
    let agreeing: Vec<String> = engines.iter().filter(|e| e["verdict"] == "agrees").map(|e| plain(&e["engine"])).collect();
    let others: Vec<String> = engines.iter().filter(|e| e["verdict"] != "agrees").map(|e| format!("{} {}", plain(&e["engine"]), plain(&e["verdict"]))).collect();
    let mut shown = agreeing.join(", ");
    if !others.is_empty() {
        shown = if shown.is_empty() { others.join(", ") } else { format!("{shown}; {}", others.join(", ")) };
    }
    format!("{status} ({shown})")
}

/// Why cells "agree partly" (`saved_answers_agree_partly`: the answer agrees with the saved answer of some engines, not
/// of every one; GenDB's rules need one): the engines whose saved answer it agrees with in each such cell, then per other
/// engine in how many of `cells` its saved answer differs and how (its recorded detail, for example "rows 0..1 (one
/// ORDER BY tie class) are not the same multiset as the saved answer's"). `None` when no cell agrees only partly.
pub fn partial_agreement(cells: &[&Value]) -> Option<String> {
    let partly: Vec<Value> = cells.iter().filter(|c| c["status"] == "saved_answers_agree_partly").map(|c| comparison(&c["comparison"])).collect();
    if partly.is_empty() {
        return None;
    }
    let name = |engine: &Value| match engine.as_str() {
        Some("duckdb") => "DuckDB".to_string(),
        Some("umbra") => "Umbra".to_string(),
        _ => plain(engine),
    };
    let mut agreeing: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut differing: std::collections::BTreeMap<(String, String), usize> = std::collections::BTreeMap::new();
    for engines in partly.iter().map(|c| c["engines"].as_array().cloned().unwrap_or_default()) {
        for engine in &engines {
            if engine["verdict"] == "agrees" {
                *agreeing.entry(name(&engine["engine"])).or_default() += 1;
            } else {
                let how = engine["detail"].as_str().map_or_else(|| plain(&engine["verdict"]), str::to_string);
                *differing.entry((name(&engine["engine"]), how)).or_default() += 1;
            }
        }
    }
    let with: Vec<String> = agreeing.iter().filter(|(_, n)| **n == partly.len()).map(|(engine, _)| format!("{engine}'s")).collect();
    let with = if with.is_empty() { "some engine's".to_string() } else { with.join(" and ") };
    let differs: Vec<String> = differing.iter().map(|((engine, how), n)| format!("{engine}'s saved answer differs in {n} of {} cells: {how}", cells.len())).collect();
    Some(format!("it agrees with {with} saved answer; {}", differs.join("; ")))
}

/// Per-call device reads; one value with `(all)` when every call read the same.
fn device_reads(values: &Value) -> String {
    let reads: Vec<String> = values.as_array().into_iter().flatten().map(plain).collect();
    match reads.first() {
        None => "-".to_string(),
        Some(first) if reads.iter().all(|r| r == first) => format!("{first} (all)"),
        Some(_) => reads.join(" "),
    }
}

/// Each storage use's requests, requested elements and requested bytes.
fn storage_reads(uses: &Value) -> String {
    let shown: Vec<String> = uses.as_array().into_iter().flatten()
        .map(|u| format!("{}: {} / {} / {}", plain(&u["name"]), plain(&u["requests"]), plain(&u["elements"]), plain(&u["bytes"])))
        .collect();
    if shown.is_empty() { "-".to_string() } else { shown.join("; ") }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn the_step_shows_no_time_of_the_evaluations_own_run() {
        let cell = |workers: u64| json!({"binding":"v0","workers":workers,"status":"exact","per_call":{"wall_ns":[90_000_000u64, 70_000_000u64, 71_000_000u64]}});
        let evaluation = json!({"status":"verified","eligible":true,"score_ns":70_500_000u64,"record":"/r/iterations/0002","runs":{"cells":[cell(1), cell(32)]}});
        let outside = submission(2, &evaluation, AuthorKind::Query, false, &Roots::default()).join("\n");
        assert!(outside.contains("; score 70.500 ms") && outside.contains("| Hot runs |") && outside.contains("Times in ms."), "{outside}");
        let step = submission(2, &evaluation, AuthorKind::Query, true, &Roots::default()).join("\n");
        assert!(!step.contains("; score") && !step.contains("Hot runs") && !step.contains("70") && !step.contains("| v0 |"), "{step}");
        assert!(step.contains("- Answers, the same in every cell:") && step.contains("- Times: the races in one window that decide are in CURRENT FACTS"), "{step}");
    }

    /// An unchanged resubmission in the step: no gate line of its own; the message says that it ended the session and
    /// which report GenDB publishes (the resubmitted version's when it is the selected one, else as later findings);
    /// one whose report breaks the form says that the session goes on, why, and what to do; its record is shown
    /// relative to `<session>`.
    #[test]
    fn an_unchanged_resubmission_says_which_report_is_published() {
        let evaluation = json!({"status":"unchanged_effective_candidate","eligible":false,"counted":true,"duplicate_of_iteration":2,"record":"/r/queries/query-0000/iterations/0003"});
        let selected = |iteration: u64| json!({"comparisons":[],"selected_iteration":iteration});
        let valid = json!({"reports":{"3":{"status":"valid","open":1}}});
        assert_eq!(verdict(3, &evaluation, &selected(2), &valid), ["This submission has the same code as submission 2. GenDB did not measure it again. It ended the session. Its report is the published report."]);
        assert_eq!(verdict(3, &evaluation, &selected(1), &valid), ["This submission has the same code as submission 2. GenDB did not measure it again. It ended the session. \
Submission 2 is not the selected version. GenDB publishes the selected version's report, and this report appears as later findings."]);
        let invalid = json!({"reports":{"3":{"status":"invalid","error":"weaknesses[23]: status blocked, but its why names no limit of this run"}}});
        assert_eq!(verdict(3, &evaluation, &selected(2), &invalid), ["This submission has the same code as submission 2. GenDB did not measure it again. It did not end the session: \
GenDB ends it only with a valid final report, and REPORT.json is invalid: weaknesses[23]: status blocked, but its why names no limit of this run. Correct REPORT.json (`check` shows its form), \
then submit the selected version's code again."]);
        let roots = Roots::of(&json!({"files":{"workspace":"/r/queries/query-0000/author"}}));
        assert_eq!(submission(3, &evaluation, AuthorKind::Query, true, &roots).join("\n"), "## Submission 3: unchanged_effective_candidate\n\n\
- Unchanged from submission 2 (not measured again); counted: yes.\n- Record: `<session>/iterations/0003` (`evaluation.json` has every field).");
    }

    /// The verdict states the order's facts and points to CURRENT FACTS for the step's conditions; below it, both
    /// versions' success tests in their race, test by test with each test's target, under each version's name, for a
    /// submission that stays behind and for one that became the selected version (the race's values, not the selected
    /// version's standing values; each value names its version).
    #[test]
    fn the_verdict_shows_both_versions_success_tests_in_their_race() {
        let score = |g: &str| json!({"finished":45,"cells":45,"g":g});
        let test = |part: &str, workers: u64, target: f64, head: (&str, bool), candidate: (&str, bool)| json!({"part":part,"workers":workers,"target_ns":target,
            "head":{"value":head.0,"every_cell_finished":true,"passed":head.1},"candidate":{"value":candidate.0,"every_cell_finished":true,"passed":candidate.1}});
        // Q15 submission 4 against submission 3: 3 of 6 against 4 of 6; the given test at 32 workers decided.
        let tests = json!({"aggregate":"geometric","tests":[test("given", 1, 1_567_600_000.0, ("1.094", false), ("1.145", false)), test("given", 32, 101_300_000.0, ("0.995", true), ("1.019", false)),
            test("given", 64, 200_100_000.0, ("0.744", true), ("0.714", true)), test("cases", 1, 300_000_000.0, ("0.905", true), ("0.894", true)),
            test("cases", 32, 7_060_000.0, ("1.456", false), ("1.054", false)), test("cases", 64, 9_000_000.0, ("0.823", true), ("0.604", true))]});
        let comparison = |replaces: bool| json!({"iteration":4,"head":3,"noise_interval":{"low":0.9697,"high":1.0312},"tests":tests,
            "decision":{"replaces_head":replaces,"rule":"success_tests","success_tests":{"head":4,"candidate":3,"of":6},"head_score":score("1.959"),"candidate_score":score("1.770")}});
        let objective = |replaces: bool, selected: u64| json!({"comparisons":[comparison(replaces)],"selected_iteration":selected,"status":"unmet"});
        let facts = json!({"versions":[{"number":3,"name":"submission 3"},{"number":4,"name":"submission 4"}]});
        let evaluation = json!({"eligible":true});
        let stays = verdict(4, &evaluation, &objective(false, 3), &facts).join("\n");
        assert_eq!(stays, "Submission 4: gate passed. Finished 45 of 45 cells. It passes 3 of 6 success tests, the selected version 4 of 6: the selected version stays. \
G 1.770 against 1.959 of the selected version (the noise of that version against itself: 0.9697 to 1.0312). Step: not succeeded (the selected version's conditions: CURRENT FACTS, Step score).

| Success test in this race | Target: geometric mean of the targets | Submission 3 | Submission 4 |
|---|---:|---:|---:|
| Given data, 1 worker | 1568 ms | 1.094 not passed | 1.145 not passed |
| Given data, 32 workers | 101 ms | 0.995 passed | 1.019 not passed |
| Given data, 64 workers | 200 ms | 0.744 passed | 0.714 passed |
| Cases, 1 worker | 300 ms | 0.905 passed | 0.894 passed |
| Cases, 32 workers | 7.06 ms | 1.456 not passed | 1.054 not passed |
| Cases, 64 workers | 9 ms | 0.823 passed | 0.604 passed |", "{stays}");
        let replaced = verdict(4, &evaluation, &objective(true, 4), &facts).join("\n");
        assert!(replaced.contains("success tests, the selected version 4 of 6: it is the new selected version.") && replaced.contains("| Given data, 32 workers | 101 ms | 0.995 passed | 1.019 not passed |"), "{replaced}");
        // More finished cells decide first: both counts are named; a part with an unfinished cell passes none of its tests.
        let mut by_cells = objective(true, 4);
        by_cells["comparisons"][0]["decision"]["rule"] = json!("finished_cells");
        by_cells["comparisons"][0]["decision"]["head_score"]["finished"] = json!(36);
        by_cells["comparisons"][0]["tests"]["tests"][4]["head"]["every_cell_finished"] = json!(false);
        by_cells["comparisons"][0]["head"] = json!(0);
        let cells_line = verdict(4, &evaluation, &by_cells, &json!({})).join("\n");
        assert!(cells_line.starts_with("Submission 4: gate passed. Finished 45 of 45 cells, against 36 of the selected version: it is the new selected version. It passes 3 of 6"), "{cells_line}");
        assert!(cells_line.contains("| Success test in this race | Target: geometric mean of the targets | The incumbent | Submission 4 |")
            && cells_line.contains("| Cases, 32 workers | 7.06 ms | unfinished cells: not passed | 1.054 not passed |"), "{cells_line}");
        // A ratio below the band decided by G without the noise says so; a reused interval says when it was measured.
        let mut banded = objective(true, 4);
        banded["comparisons"][0]["decision"]["rule"] = json!("score");
        banded["comparisons"][0]["decision"]["success_tests"] = json!({"head":0,"candidate":0,"of":6});
        banded["comparisons"][0]["decision"]["ratio"] = json!(0.6551);
        banded["comparisons"][0]["noise_interval"] = Value::Null;
        banded["comparisons"][0]["noise"] = json!({"source":"not_needed","band":{"low":0.86,"high":1.0 / 0.86}});
        let banded_line = verdict(4, &evaluation, &banded, &facts).join("\n");
        assert!(banded_line.contains("G 1.770 against 1.959 of the selected version (decided without the noise: below 0.86, beyond every noise interval recorded): it is the new selected version."), "{banded_line}");
        let mut reused = objective(false, 3);
        reused["comparisons"][0]["decision"]["rule"] = json!("noise");
        reused["comparisons"][0]["decision"]["success_tests"] = json!({"head":3,"candidate":3,"of":6});
        reused["comparisons"][0]["noise"] = json!({"source":"reused"});
        let reused_line = verdict(4, &evaluation, &reused, &facts).join("\n");
        assert!(reused_line.contains("(the noise of that version against itself, measured for an earlier comparison on the same datasets: 0.9697 to 1.0312): the selected version stays."), "{reused_line}");
        // The order: fewer cliff cells decide first, both counts named; the selected version's two parts of success
        // follow, one line each; the submission's own cliff cells in its race are named.
        let mut by_cliffs = objective(true, 4);
        by_cliffs["comparisons"][0]["decision"]["rule"] = json!("cliff_cells");
        by_cliffs["comparisons"][0]["decision"]["cliff_cells"] = json!({"head":2,"candidate":0});
        by_cliffs["comparisons"][0]["conditions"] = json!({"no_cliff":{"met":true,"measured":true,"cells":45,"cliff_cells":0,"list":[]}});
        by_cliffs["success"] = json!({"met":true,"fast":{"met":true},"no_cliff":{"met":true,"measured":true,"cells":45,"cliff_cells":0,"list":[]}});
        let cliffs_text = verdict(4, &evaluation, &by_cliffs, &facts).join("\n");
        assert!(cliffs_text.starts_with("Submission 4: gate passed. Cliff cells 0 of 45 cells, the selected version 2: it is the new selected version. It passes 3 of 6 success tests, the selected version 4 of 6.")
            && cliffs_text.contains("Step: not succeeded (the selected version's conditions: CURRENT FACTS, Step score).\n- No very bad test (the selected version): met (no cliff cell among 45 cells).\n\
- Fast (the selected version): met (the success tests: the cases condition and the given-database condition).\n\n| Success test"), "{cliffs_text}");
        // Inside the noise the newest version wins; a submission with a cliff cell sees it named.
        let mut newest = objective(true, 4);
        newest["comparisons"][0]["decision"]["rule"] = json!("noise");
        newest["comparisons"][0]["decision"]["cliff_cells"] = json!({"head":1,"candidate":1});
        newest["comparisons"][0]["conditions"] = json!({"no_cliff":{"met":false,"measured":true,"cells":45,"cliff_cells":1,"list":[{"dataset":"skew","given":false,"template":"Q15","binding":"c0","workers":32,
            "cell":{"status":"above_bound","bound_ns":10_000_000_000u64},"target_ns":7_060_000u64}]}});
        let newest_text = verdict(4, &evaluation, &newest, &facts).join("\n");
        assert!(newest_text.contains("(the noise of that version against itself: 0.9697 to 1.0312: inside it, the newest version wins): it is the new selected version.")
            && newest_text.contains("\n- Its cliff cells in this race: case skew, binding c0, 32 workers: above the cliff limit (> 10 s), target 7.1 ms.\n"), "{newest_text}");
        // A comparison without the tests (a failed race) shows the line alone.
        let mut failed = objective(false, 3);
        failed["comparisons"][0]["tests"] = Value::Null;
        assert_eq!(verdict(4, &evaluation, &failed, &facts).len(), 1);
    }

    /// After a stopped run (without these facts the resumed call's prompt would say "No earlier author call in this
    /// session"): the call's interruption with its times, the lost jobs to send again, and a lost `case_add` whose case
    /// is held and was timed at the restart.
    #[test]
    fn a_call_stopped_with_the_run_names_what_was_lost() {
        let interrupted = json!({"call":1,"stopped_unix_ms":1_794_918_987_732u64,"restarted_unix_ms":1_794_921_455_494u64,"lost_jobs":[
            {"job_name":"exp3-vs-exp1-given","action":"trial","case":null,"started":true},
            {"job_name":"exp3-vs-exp1-narrow","action":"trial","case":"cases/narrowspan","started":true},
            {"job_name":"shuffled-add","action":"case_add","case":"cases/shuffled","started":true}]});
        let cases = json!({"members":[{"name":"shuffled","timings":{"0":{"status":"timed"}}}]});
        assert_eq!(interruption(&interrupted, "call 1", &cases), [
            "GenDB's run stopped at 2026-11-17 12:36Z while call 1 ran, and started again at 2026-11-17 13:17Z. The stop was GenDB's, not a result of your work; your files are as you left them.",
            "These jobs of call 1 had not ended and were lost (no result; `wait` does not find them): exp3-vs-exp1-given (trial), exp3-vs-exp1-narrow (trial on narrowspan). Send them again.",
            "shuffled-add (case_add of shuffled) got as far as the count: shuffled counts, and GenDB timed the selected version on it when the run started again (CURRENT FACTS, Cases). Do not add it again."]);
        let none = json!({"call":2,"stopped_unix_ms":null,"restarted_unix_ms":1_794_921_455_494u64,"lost_jobs":[]});
        assert_eq!(interruption(&none, "call 2", &json!({}))[1], "No job of call 2 was running then.");
        assert!(interruption(&none, "call 2", &json!({}))[0].starts_with("GenDB's run stopped at an unrecorded time while call 2 ran"));
    }

    #[test]
    fn a_long_error_keeps_its_first_and_last_lines_and_names_the_record() {
        let error: String = (0..400).map(|i| format!("line {i} {}\n", "x".repeat(40))).collect();
        let shown = shown_error(&error, "/r/iterations/0002");
        assert!(shown.starts_with("line 0 ") && shown.trim_end().ends_with(&format!("line 399 {}", "x".repeat(40))));
        assert!(shown.contains("(200 lines omitted; the full text is `error` in /r/iterations/0002/evaluation.json)") && !shown.contains("line 150 "));
        assert_eq!(shown_error("short", "-"), "short");
    }
}
