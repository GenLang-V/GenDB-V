//! The readable records of the step of robust code synthesis:
//! two Markdown files of one subject, beside its JSON records (`<subject>/generalization/`):
//!
//! - `REPORT.md`: the agent's final weakness report as text: its weaknesses fixed, open, blocked and beyond cases, each with
//!   where, why and its cases; then the properties of the data that the code uses (`generalization::report::
//!   properties_table`; "not recorded" for a report before format 3) and its coverage record as published
//!   (`generalization::report::coverage_table`);
//! - `GENERALIZATION.md`: the step's result (its status, both conditions, the information against E0, the selected
//!   version, the report's counts, the spend); the properties table; per case its note, size, generator, data profile
//!   beside the given data's, and per worker count and per cell the times of DuckDB, Umbra, E0 and the selected
//!   version; every case together; the given data (the selected version's deciding cells and the condition, then E0
//!   against it in one window as information, with the noise interval); every submission's comparison; structure
//!   metrics where the kind records them.
//!
//! From the JSON records only ([`read`]): nothing is measured, timed, built or decided here. Written at a step
//! session's close (`generalization::step_role::StepRole::close`, after `step.json`), and again by `gendb step-report
//! RUN [SUBJECT] [--out DIR]` ([`write_run`]).
//!
//! What is read, for both layouts of a subject (a template session `queries/query-NNNN` or `workload-storage/session`;
//! the engine directory `engine/`, with its sessions under `branches/*/sessions/*`) and both record formats (format 1
//! and the current one):
//! - the step record `step.json` (the status at the latest close), the registry `cases.json`, the noise `noise.json`;
//! - the versions: a template session's iterations whose evaluation is eligible; the engine's admitted versions
//!   (`engine::tree::VersionTree`, E0's records under `generalization/incumbent/`); each version's step record (its
//!   evaluation's `step`) and its measurement on each case (`<version>/cases/<case>.json`);
//! - each case folder of the registry (`case.json`, `build.json`, `check-case.json`, `data-profile.json`) and the given
//!   data's profile (`<run>/generalization/profiles/given-*.json`);
//! - the reports read at each submission's freeze (`iterations/NNNN/weakness-report.json` of every session) and the
//!   session ledgers (the spend, counted as the ledger counts it).
//!
//! A path that a record names inside the run is read under the run directory given (a case folder by its name under
//! `<run>/generalization/cases/`, an engine session by its place under `engine/branches/`), so a copy of a run's records
//! is read without the run. The status is the step record's once every session of the subject has closed; while one
//! runs, or when an earlier rule of the step set the closed record's status, it is computed now from the records by the
//! step's current rule (`generalization::score::status`), and the file says so.
//!
//! Text: plain and short, one paragraph per line, tables where they fit. The agent's own words (notes, reports) are
//! quoted as written, their line breaks joined.

mod records;
mod text;

pub use records::{StepRecords, read};
pub use text::{generalization_markdown, report_markdown};

use super::{OutputError, read_json, write_text};
use crate::controller::workload_run::lifecycle::{query_directory, storage_session_directory};
use crate::generalization::case_set::{CASES_DIRECTORY, ENGINE_SUBJECT_DIRECTORY};
use crate::generalization::records::StepFiles;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// The two files, in the subject's step directory (`records::StepFiles::dir`).
pub const REPORT_MARKDOWN: &str = "REPORT.md";
pub const GENERALIZATION_MARKDOWN: &str = "GENERALIZATION.md";

/// Where one subject's step records are: the step run directory and the subject's directory in it.
#[derive(Clone, Debug, PartialEq)]
pub struct SubjectPlace {
    pub run: PathBuf,
    pub subject: PathBuf,
}

impl SubjectPlace {
    /// Whether the subject is the run's engine (`<run>/engine`); otherwise it is a template session.
    fn is_engine(&self) -> bool {
        self.subject.file_name().is_some_and(|n| n == ENGINE_SUBJECT_DIRECTORY)
    }

    /// Whether the subject is the workload storage session of the step (no timed score).
    fn is_storage_session(&self) -> bool {
        self.subject == storage_session_directory(&self.run)
    }

    /// Whether the subject is a query session (its cases' cells are its query's).
    fn is_query_session(&self) -> bool {
        self.subject.parent().and_then(Path::file_name).is_some_and(|n| n == "queries")
    }

    /// The subject's sessions, oldest first: a template session itself; the engine's under `branches/*/sessions/*`.
    fn sessions(&self) -> Vec<PathBuf> {
        if !self.is_engine() {
            return vec![self.subject.clone()];
        }
        let mut sessions: Vec<PathBuf> = children(&self.subject.join("branches")).iter().flat_map(|branch| children(&branch.join("sessions"))).collect();
        sessions.sort();
        sessions
    }

    /// The case folder a registry entry names, under this run's cases directory.
    fn case_folder(&self, recorded: &Path) -> PathBuf {
        self.run.join(CASES_DIRECTORY).join(recorded.file_name().unwrap_or_default())
    }

    /// An engine session a version tree node names, under this engine directory (its last four components:
    /// `branches/<branch>/sessions/<session>`).
    fn engine_session(&self, recorded: &Path) -> PathBuf {
        let parts: Vec<_> = recorded.components().collect();
        let tail: PathBuf = parts[parts.len().saturating_sub(4)..].iter().collect();
        self.subject.join(tail)
    }

    /// A path inside the run as the files show it: relative to the run directory.
    fn shown(&self, path: &Path) -> String {
        path.strip_prefix(&self.run).unwrap_or(path).display().to_string()
    }
}

/// The directories in `dir`, in name order.
fn children(dir: &Path) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
    found.sort();
    found
}

/// Every subject of the step run `run` with step records: the workload storage session, the query sessions, the
/// engine.
pub fn subjects(run: &Path) -> Vec<SubjectPlace> {
    let candidates = std::iter::once(storage_session_directory(run)).chain(children(&run.join("queries"))).chain(std::iter::once(run.join(ENGINE_SUBJECT_DIRECTORY)));
    candidates.filter(|dir| StepFiles::of(dir).dir().is_dir()).map(|subject| SubjectPlace { run: run.to_path_buf(), subject }).collect()
}

/// The subject named `name` of the step run `run`: a query of a template run by its name (`queries[].name` of the run's
/// request), `workload-storage` for its storage session; an engine run has one subject, named by nothing.
pub fn subject_named(run: &Path, name: Option<&str>) -> Result<SubjectPlace, String> {
    let request = read_json(&run.join("request.json")).ok_or_else(|| format!("{}: no request.json (a step run directory)", run.display()))?;
    let subject = match (request["engine"].is_object(), name) {
        (true, None) => run.join(ENGINE_SUBJECT_DIRECTORY),
        (true, Some(_)) => return Err("an engine run has one subject, its engine: give no SUBJECT".into()),
        (false, Some("workload-storage")) => storage_session_directory(run),
        (false, Some(query)) => {
            let index = request["queries"].as_array().into_iter().flatten().position(|q| q["name"] == query).ok_or_else(|| format!("{query} is no query of the run (queries[].name)"))?;
            query_directory(run, index)
        }
        (false, None) => return Err("a template run's subject is one of its queries or workload-storage: give SUBJECT, or none for every subject".into()),
    };
    let place = SubjectPlace { run: run.to_path_buf(), subject };
    if !StepFiles::of(&place.subject).dir().is_dir() {
        return Err(format!("{} has no step records ({})", place.shown(&place.subject), StepFiles::of(&place.subject).dir().display()));
    }
    Ok(place)
}

/// Write both files of the subject at `place`: into its step directory, or with `out_root` into `<out_root>/<subject>/`.
/// Returns what was written.
pub fn write_subject(place: &SubjectPlace, out_root: Option<&Path>) -> Result<Value, OutputError> {
    let records = read(place).map_err(OutputError)?;
    let dir = out_root.map_or_else(|| StepFiles::of(&place.subject).dir(), |root| root.join(&records.name));
    let (report, generalization) = (dir.join(REPORT_MARKDOWN), dir.join(GENERALIZATION_MARKDOWN));
    write_text(&report, &report_markdown(&records))?;
    write_text(&generalization, &generalization_markdown(&records))?;
    Ok(json!({"subject":records.name,"records":StepFiles::of(&place.subject).dir(),"report":report,"generalization":generalization,
        "status":records.status["status"],"closed":records.closed,"status_from":match (&records.closed, &records.recorded_status) {
            (Some(_), Some(_)) => "computed now from the records by the current rule (an earlier rule set the status in step.json at the close)",
            (Some(_), None) => "step.json at the close",
            (None, _) => "computed now from the records",
        },"recorded_status":records.recorded_status.as_ref().map(|s| s["status"].clone())}))
}

/// `gendb step-report RUN [SUBJECT] [--out DIR]`: both files of the named subject, or of every subject of the run with
/// step records, each into its step directory, or into `<out>/<subject>/`.
pub fn write_run(run: &Path, subject: Option<&str>, out: Option<&Path>) -> Result<Value, OutputError> {
    let engine = read_json(&run.join("request.json")).is_some_and(|r| r["engine"].is_object());
    let places = if subject.is_some() || engine { vec![subject_named(run, subject).map_err(OutputError)?] } else { subjects(run) };
    if places.is_empty() {
        return Err(OutputError(format!("{}: no subject with step records", run.display())));
    }
    let written = places.iter().map(|place| write_subject(place, out)).collect::<Result<Vec<Value>, OutputError>>()?;
    Ok(json!({"run":run,"written":written}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::records::write_json_atomic;
    use crate::workload_folder::data::data_profile::PROFILE_FILE;

    fn write(path: &Path, value: Value) {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        write_json_atomic(path, &value).unwrap();
    }

    fn targeted(binding: &str, workers: u64, median: Option<u64>, target: u64) -> Value {
        let cell = median.map_or(json!({"status":"unfinished","reason":"over_time_limit"}), |m| json!({"status":"finished","median_ns":m}));
        json!({"template":"Q18","binding":binding,"workers":workers,"cell":cell,"target_ns":target})
    }

    /// A closed template session of the current format: E0 and one submission that replaced it (raced in one window on
    /// the given data and on one case), a report v2, a check record, a case profile beside the given data's.
    fn current_format(run: &Path) -> SubjectPlace {
        let session = run.join("queries/query-0000");
        let folder = run.join("generalization/cases/q18-skew");
        write(&run.join("request.json"), json!({"queries":[{"name":"Q18"}],"cases":{"data_bytes":1000,"disk_bytes":5000,"call_limit_seconds":60}}));
        write(&session.join("generalization/cases.json"), json!({"format_version":1,"cases":[{"name":"skew","folder":"/elsewhere/q18-skew","added_unix_ms":1}]}));
        write(&session.join("generalization/noise.json"), json!({"interval":{"low":0.9,"high":1.1},"given":{"interval":{"low":0.8,"high":1.2}},"cells":4,"observed_ratio":1.01,
            "datasets":[{"name":"given","given":true,"version":"0000","pairs":[1,2]},{"name":"skew","given":false,"version":"0000","pairs":[1,2]}],"failed":[]}));
        write(&folder.join("case.json"), json!({"note":{"weakness":"lines of an order\nfar apart","where":["agent/mod.rs:9"],"why":"any order is valid"}}));
        write(&folder.join("build.json"), json!({"data_bytes":900,"measured":{"wall_seconds":1.31,"peak_group_rss_bytes":2_000_000,"output_file_bytes":300}}));
        write(&folder.join("check-case.json"), json!({"cells":[{"query":"Q18","binding":"c0","threads":"1","duckdb_ms":4.0,"umbra_ms":2.0,"target_ms":2.0,"umbra_status":"timed"},
            {"query":"Q18","binding":"c0","threads":"2","duckdb_ms":3.0,"umbra_ms":1.0,"target_ms":1.0,"umbra_status":"timed"}]}));
        let fk = |max: u64| json!({"child":"lineitem","columns":["l_orderkey"],"parent":"orders","rows_ratio":4.0,"children_per_parent":{"min":1,"median":4.0,"max":max},
            "parents_without_child_share":0.0,"top_parent_share":0.1,"value_runs_over_distinct":1.0});
        write(&folder.join(PROFILE_FILE), json!({"dataset":"q18-skew","tables":[],"keys":[],"foreign_keys":[fk(50)],"columns":[]}));
        write(&run.join("generalization/profiles/given-tpch.json"), json!({"dataset":"given","tables":[],"keys":[],"foreign_keys":[fk(7)],"columns":[]}));
        write(&session.join("iterations/0000/evaluation.json"), json!({"eligible":true}));
        write(&session.join("iterations/0000/cases/skew.json"), json!({"format_version":2,"status":"timed","cells":[targeted("c0", 1, None, 2_000_000), targeted("c0", 2, None, 1_000_000)]}));
        let given = json!({"dataset":"given","given":true,"status":"raced","cells":{"head":[targeted("v0", 1, Some(1_000_000), 2_000_000)],"candidate":[targeted("v0", 1, Some(900_000), 2_000_000)]}});
        let step = json!({"head":0,"aggregate":"geometric","call_limit_ns":60_000_000_000u64,"datasets":[given],"against_e0":null,
            "decision":{"replaces_head":true,"difference":"better","ratio":null,"reason":"finished cells 2 vs 4","head_score":{"finished":2,"g_given":0.5,"g_cases":30000.0,"g":30000.5},
                "candidate_score":{"finished":4,"g_given":0.45,"g_cases":0.7,"g":1.15}}});
        write(&session.join("iterations/0001/evaluation.json"), json!({"eligible":true,"step":step}));
        write(&session.join("iterations/0001/cases/skew.json"), json!({"format_version":2,"status":"timed","cells":[targeted("c0", 1, Some(1_500_000), 2_000_000), targeted("c0", 2, Some(900_000), 1_000_000)]}));
        write(&session.join("iterations/0001/weakness-report.json"), json!({"status":"valid","open":1,"fixed":1,"beyond_cases":0,"coverage":{"attacked":1,"cannot_change_cost":0,"not_attacked":0},
            "report":{"format":"gendb.weakness_report.v2","weaknesses":[{"weakness":"a quadratic scan","where":["agent/mod.rs:9"],"why":"order is free","cases":["skew"],"status":"fixed"},
                {"weakness":"one thread for the probe","where":["agent/mod.rs:40"],"why":"skewed groups","cases":[],"status":"open"}],
                "coverage":[{"freedom":"row order of lineitem","given":"key order","decision":"attacked","cases":["skew"],"reason":""}]}}));
        write(&session.join("generalization/step.json"), json!({"format_version":2,"subject":"Q18","scored":true,"status":{"kind":crate::generalization::score::STEP_OBJECTIVE,
            "rule":crate::generalization::score::STEP_RULE,"status":"unmet","selected_iteration":1,"heads":[0,1],
            "success":{"met":false,"cases":{"met":false,"members":1,"every_cell_finished":true,"by_workers":[{"workers":1,"ratio":0.75},{"workers":2,"ratio":0.9}]},
                "given":{"met":true,"every_cell_finished":true,"finished_cells":1,"cells":1,"by_workers":[{"workers":1,"ratio":0.45,"beats":true}],"source":"datasets","against":0,
                    "reason":"every given cell finished, and at every worker count the aggregate over the given cells is below 1"}},
            "information_against_incumbent":{"ratio_over_incumbent":0.9,"noise_interval":{"low":0.8,"high":1.2},"source":"datasets"},
            "comparisons":[{"iteration":1,"head":0,"decision":step["decision"].clone()}],"report":{"status":"valid","open":1,"fixed":1,"beyond_cases":0,"coverage":{"attacked":1,"cannot_change_cost":0,"not_attacked":0}}}}));
        write(&session.join("ledger.json"), json!({"closed":{"reason":"step_ended_by_author"}}));
        SubjectPlace { run: run.to_path_buf(), subject: session }
    }

    /// The writers on the current format: the report's weaknesses by status with where, why and cases, then the
    /// coverage table; the step's result from `step.json` (the session closed), the case's note, size, generator, its
    /// cells per worker count and per cell for E0 and the selected version (E0's unfinished at the limit), its profile
    /// beside the given data's, the given data (the selected version's deciding race, the condition, then against E0 in one
    /// window as information, with the noise). A case folder recorded
    /// elsewhere is read under the run.
    #[test]
    fn the_writers_read_a_closed_template_step() {
        let run = crate::controller::test_support::scratch_root("step-report-current");
        let place = current_format(&run);
        let written = write_run(&run, None, Some(&run.join("out"))).unwrap();
        assert_eq!(written["written"][0]["subject"], "Q18", "{written}");
        let report = std::fs::read_to_string(run.join("out/Q18").join(REPORT_MARKDOWN)).unwrap();
        assert!(report.starts_with("# Weakness report: Q18\n") && report.contains("Format gendb.weakness_report.v2: 1 open, 1 fixed, 0 blocked, 0 beyond cases; properties not recorded."), "{report}");
        assert!(report.contains("## Properties of the data that the code uses\n\nNot recorded (a report of format gendb.weakness_report.v2).\n\n## Coverage"), "{report}");
        assert!(report.contains("## Fixed (1)\n\n1. **a quadratic scan**\n   - Where: `agent/mod.rs:9`\n   - Why: order is free\n   - Cases: skew\n"), "{report}");
        assert!(report.contains("## Blocked (0)\n\nNone.\n\n## Beyond cases (0)\n\nNone.") && report.contains("| row order of lineitem | key order | attacked | skew |"), "{report}");
        let page = std::fs::read_to_string(run.join("out/Q18").join(GENERALIZATION_MARKDOWN)).unwrap();
        for expected in ["- Session: closed (`step_ended_by_author`). The status below is the step's record at the close", "- Step: not succeeded (status `unmet`).", "- Selected version: `0001`; heads in order: `0000`, `0001`.",
            "- Given data: met. Every given cell finished: yes; the selected version over the faster baseline: 0.4500 at 1 worker (every given cell finished",
            "- Against the incumbent (information; it decides nothing): G_given over the incumbent's 0.9000 in one window; the noise of G_given [0.8000, 1.2000].",
            "## Properties of the data that the code uses\n\nNot recorded (a report of format gendb.weakness_report.v2).", "### skew (`q18-skew`)", "- Weakness: lines of an order far apart",
            "- Data: 900 B (at most 1000 B); generator 1.3 s wall", "| 1 | 1 | 4.000 | 2.000 | 2.000 | 60000.000 (1 unfinished) | 1.500 | 30000.0000 | 0.7500 |",
            "| c0 | 2 | 3.000 | 1.000 | 1.000 | unfinished (over_time_limit) | 0.900 |", "| lineitem | l_orderkey | orders | 4 / 4 | 1 / 4 / 50 (given 1 / 4 / 7) |",
            "## Given data\n\nGiven dataset `given`: the selected version 0001 in its race against 0000 (raced): its cells decide the given-database condition.",
            "The given-database condition is met: every given cell finished", "### Against the incumbent (information)\n\nGiven dataset `given`: E0 and the selected version 0001 timed in one window (raced).",
            "G_given of the selected version over E0's: 0.9000 in one window; the noise of G_given [0.8000, 1.2000]. It decides nothing.", "Interval of G [0.9000, 1.1000]; of G_given [0.8000, 1.2000]",
            "| 1 | `0000` | - | 2 / 4 |"] {
            assert!(page.contains(expected), "{expected}\n{page}");
        }
        // Written into the subject's step directory by default.
        write_subject(&place, None).unwrap();
        assert!(StepFiles::of(&place.subject).dir().join(GENERALIZATION_MARKDOWN).is_file());
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// When no report describes the selected version (the incumbent stayed; the only report describes submission 1), the
    /// published report says so and the report is published once, apart, as later findings; the page says the same.
    #[test]
    fn a_report_of_another_version_is_published_only_as_later_findings() {
        let run = crate::controller::test_support::scratch_root("step-report-later");
        let place = current_format(&run);
        let step_file = StepFiles::of(&place.subject).step();
        let mut step: Value = crate::controller::records::read_json(&step_file).unwrap();
        step["status"]["selected_iteration"] = json!(0);
        step["status"]["report"] = Value::Null;
        step["status"]["later_report"] = json!({"status":"valid","iteration":1,"describes":1,"open":1,"fixed":1});
        write(&step_file, step);
        let records = read(&place).unwrap();
        let report = report_markdown(&records);
        assert!(report.starts_with("# Weakness report: Q18\n\nNo report handed in describes the selected version (`0000`).\n\n## Later findings (not the selected version)\n")
            && report.matches("Open (1)").count() == 1 && !report.contains("## Coverage"), "{report}");
        assert!(generalization_markdown(&records).contains("- Report: no report describes the selected version; the report handed in with submission 1 describes submission 1 (later findings, REPORT.md)."));
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// A running session (no step record of its close) is computed now by the step's rule; a format 1 record (the
    /// subject named `query`, measurements of a version timed alone, the incumbent timed twice) reads with its own
    /// status and the scores of every version.
    #[test]
    fn a_running_session_is_computed_now_and_format_one_is_read() {
        let run = crate::controller::test_support::scratch_root("step-report-running");
        let place = current_format(&run);
        std::fs::remove_file(StepFiles::of(&place.subject).step()).unwrap();
        write(&place.subject.join("ledger.json"), json!({"closed":null}));
        let records = read(&place).unwrap();
        assert!(records.closed.is_none());
        assert_eq!((records.status["selected_iteration"].as_u64(), records.status["heads"].clone()), (Some(1), json!([0, 1])), "{}", records.status);
        assert!(generalization_markdown(&records).contains("- Session: running (not closed). The status below is computed now"));
        // Format 1.
        write(&place.subject.join("generalization/step.json"), json!({"format_version":1,"query":"Q18","status":{"status":"unmet","report_done":false,"selected_iteration":1,
            "success":{"met":true,"cases":{"met":true,"members":1,"every_cell_finished":true,"by_workers":[{"workers":1,"ratio":0.75}]},"given":{"met":true,"score_over_incumbent":0.49,"noise_high":1.49,"reason":"not worse than the incumbent beyond the noise"}},
            "scores":[{"iteration":0,"finished":0,"cells":2,"g":3.0,"g_given":0.2,"g_cases":2.8},{"iteration":1,"finished":2,"cells":2,"g":1.0,"g_given":0.1,"g_cases":0.9}],
            "report":{"status":"valid","open":4,"fixed":9,"beyond_cases":1}}}));
        write(&place.subject.join("ledger.json"), json!({"closed":{"reason":"unchanged_after_continue_objective_unmet"}}));
        write(&place.subject.join("generalization/noise.json"), json!({"interval":{"low":0.67,"high":1.49},"cells":9,"observed_ratio":0.8}));
        write(&place.subject.join("iterations/0001/evaluation.json"), json!({"eligible":true}));
        write(&place.subject.join("iterations/0001/cases/skew.json"), json!({"format_version":1,"status":"timed","cells":[{"binding":"c0","workers":1,"median_ns":1_500_000},{"binding":"c0","workers":2,"median_ns":900_000}]}));
        write(&place.subject.join("iterations/0000/cases/skew.json"), json!({"format_version":1,"status":"failed","error":"censored"}));
        let page = generalization_markdown(&read(&place).unwrap());
        for expected in ["This record of format 1 sets its status by an earlier rule", "- Given data, by an earlier rule (against the incumbent within the noise): met. G_given over the incumbent's 0.4900, noise bound 1.4900",
            "| c0 | 1 | 4.000 | 2.000 | 2.000 | unfinished (child_failure) | 1.500 |", "the incumbent timed twice on the given data (9 cells, ratio 0.8000); interval [0.6700, 1.4900]",
            "| `0001` | 2 of 2 | 0.1000 | 0.9000 | 1.0000 |", "format 1: each version was timed in its own window", "- E0 0000 on this case: its timing failed (censored)."] {
            assert!(page.contains(expected), "{expected}\n{page}");
        }
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// A closed record whose status an earlier rule set (here: the given data against the incumbent within the noise) is
    /// judged again by the current rule, and the page says so with the recorded status; the selected version's report of
    /// format 3 publishes its properties in both files.
    #[test]
    fn an_earlier_rule_is_judged_again_and_the_properties_are_published() {
        let run = crate::controller::test_support::scratch_root("step-report-earlier-rule");
        let place = current_format(&run);
        let step_file = StepFiles::of(&place.subject).step();
        let current: Value = crate::controller::records::read_json(&step_file).unwrap();
        let mut earlier = current.clone();
        earlier["status"]["rule"] = json!("an earlier rule");
        earlier["status"]["success"]["given"] = json!({"met":true,"ratio_over_incumbent":0.9,"noise_high":1.2,"reason":"not worse than the incumbent beyond the noise, in one window"});
        write(&step_file, earlier);
        let records = read(&place).unwrap();
        // Judged again: the case cells (0.75 and 0.9) and the given cell (0.45) are below 1, so the current rule meets both.
        assert_eq!((records.recorded_status.as_ref().map(|s| s["status"].clone()), records.status["status"].as_str()), (Some(json!("unmet")), Some("met")), "{}", records.status);
        assert_eq!(records.status["success"]["given"]["source"], "datasets", "judged again from the records: {}", records.status);
        let page = generalization_markdown(&records);
        assert!(page.contains("- Session: closed (`step_ended_by_author`). The step's record at the close (`step.json`) set the status `unmet` by an earlier rule of the step; the status below is computed now from the records by the current rule."), "{page}");
        // The current rule's record, with a report of format 3: its properties in both files.
        write(&step_file, current);
        let report = StepFiles::of(&place.subject).report(1);
        let mut copy: Value = crate::controller::records::read_json(&report).unwrap();
        copy["properties"] = json!(1);
        copy["report"]["format"] = json!(crate::generalization::report::REPORT_FORMAT);
        copy["report"]["properties"] = json!([{"property":"the lines of an order lie together","where":["agent/mod.rs:9"],"found":"checked at each order","absent":"a hash join; 3 times slower","cases":["skew"]}]);
        write(&report, copy);
        let records = read(&place).unwrap();
        assert!(records.recorded_status.is_none());
        let row = "| the lines of an order lie together | `agent/mod.rs:9` | checked at each order | a hash join; 3 times slower | skew |";
        let page = generalization_markdown(&records);
        assert!(page.contains(row), "{page}");
        let text = report_markdown(&records);
        assert!(text.contains("Format gendb.weakness_report.v3: 1 open, 1 fixed, 0 blocked, 0 beyond cases; 1 property.") && text.contains("## Properties of the data that the code uses\n\nEvery property of the data") && text.contains(row), "{text}");
        std::fs::remove_dir_all(&run).unwrap();
    }
}
