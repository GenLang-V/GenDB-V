//! A step session that continues an earlier step session of the same statement.
//! The request names, per query, the earlier session (`queries[].cases_from`: `<run>/queries/query-NNNN` with its
//! `generalization/` records) and optionally a findings file of the operator's (`queries[].findings`); the incumbent is
//! the request's `continue_from`, as in every step session. No special path: the copied cases are this session's own
//! cases and go through the same counting, preparation and timing as a case it checks itself.
//!
//! - **Its cases count from the start** ([`continue_cases`]): every case that passed its check at the case size in the
//!   earlier session (its folder's `check-case.json` admitted: held at its end or not, retired or not), copied into this
//!   run's cases directory as this session's own case under its name: its definition, generator, bindings, statements,
//!   build and check records and baselines (its recorded answers and targets: no load into DuckDB or Umbra, nothing
//!   timed again; the answers and the Parquet data hard-linked, never copied; no store, no prepared data, no retirement),
//!   and its sources into the author's case folder `cases/<name>/`, so the author rebuilds it under its name like any
//!   own case. The step counts it (`case_set::CaseSet::admitted_uncounted`) and, once the incumbent is evaluated,
//!   prepares it (a case whose data is gone is rebuilt from its generator first, which must give its recorded
//!   statistics) and times the incumbent on it, before the author's first call (`case_tools::prepare_counted`). Done
//!   once, recorded in `<session>/generalization/continued.json`; a resumed session finds the cases copied.
//! - **The earlier report and the findings** ([`reference_files`]): the earlier session's final weakness report (its
//!   `generalization/REPORT.md`) and the operator's findings file are copied into the author's reference files
//!   (`contract/verus/earlier-report.md`, `findings.md`) and named in the facts (`files.earlier_report`,
//!   `files.findings`; the findings marked as found by a reader of the code, not measured).
//!
//! Trust: host code; the copied records are the earlier run's, read as they are.

use super::case_set::{CASES_DIRECTORY, CaseSet, REGISTRY_FILE};
use super::case_tools::WORKSPACE_CASES;
use super::records::SUBJECT_DIRECTORY;
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::workload_folder::case::admission::check_file;
use crate::workload_folder::case::{self, CASE_FILE, CASE_SCALE, Case, GENERATOR_DIRECTORY, PREPARED_DIRECTORY, PREPARED_RELEASED_FILE, RETIRED_FILE};
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// The record of what a session continued (module documentation), in its step directory.
pub const CONTINUED_FILE: &str = "continued.json";
/// The reference files of a continued session in its author contract (module documentation).
pub const EARLIER_REPORT_FILE: &str = "earlier-report.md";
pub const FINDINGS_FILE: &str = "findings.md";
/// The earlier session's readable final report in its step directory (`output::generalization`).
const EARLIER_REPORT_SOURCE: &str = "REPORT.md";
/// What the findings file is, written at its head.
const FINDINGS_HEADING: &str = "Findings about the incumbent's code, found by a reader of the code, not measured. Check each one; none is a fact until a case or a trial shows it.";

/// What a session continues (the request's `cases_from` and `findings` of its query).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Continued {
    pub cases_from: Option<PathBuf>,
    pub findings: Option<PathBuf>,
}

/// The parts of an earlier case folder that are not copied: prepared data, stores, release and retirement records,
/// staged and replaced builds, a check's scratch, trial data.
const NOT_COPIED: [&str; 7] = [PREPARED_DIRECTORY, PREPARED_RELEASED_FILE, RETIRED_FILE, case::STORES_DIRECTORY, case::REPLACED_DIRECTORY, "check-work", "data/trial"];

/// Copy `from` to `to` (module documentation): files under `data/` and a check's answers and blocks hard-linked, every
/// other file copied; the parts in [`NOT_COPIED`] and the stores' files of a check left out. `relative`: the path under
/// the case folder.
fn copy_case_tree(from: &Path, to: &Path, relative: &Path) -> std::io::Result<()> {
    let text = relative.to_string_lossy();
    if NOT_COPIED.iter().any(|n| text == *n) || ["duckdb.db", "duckdb.db.wal", "load.json"].iter().any(|n| relative.file_name().is_some_and(|f| f == *n)) {
        return Ok(());
    }
    let meta = std::fs::symlink_metadata(from)?;
    if meta.is_dir() {
        std::fs::create_dir_all(to)?;
        for entry in std::fs::read_dir(from)? {
            let entry = entry?;
            copy_case_tree(&entry.path(), &to.join(entry.file_name()), &relative.join(entry.file_name()))?;
        }
        return Ok(());
    }
    if !meta.is_file() {
        return Ok(());
    }
    let linked = text.starts_with("data/") || text.contains("/answers/") || text.contains("/blocks/");
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let _ = std::fs::remove_file(to);
    if linked { std::fs::hard_link(from, to) } else { std::fs::copy(from, to).map(drop) }
}

/// Every case folder of the earlier session `session` that passed its check at the case size (module documentation),
/// with the name it had there: its own case folders (`<key>-<name>` in its run's cases directory, held or not) and the
/// other sessions' cases its registry named (by their folder names).
fn earlier_cases(session: &Path, key: &str) -> Vec<(String, PathBuf)> {
    let run = session.parent().and_then(Path::parent).unwrap_or(session);
    let root = run.join(CASES_DIRECTORY);
    let mut found: Vec<(String, PathBuf)> = vec![];
    let prefix = format!("{key}-");
    for entry in std::fs::read_dir(&root).into_iter().flatten().flatten() {
        let Some(name) = entry.file_name().to_str().and_then(|n| n.strip_prefix(&prefix)).map(str::to_string) else { continue };
        if !name.ends_with(case::STAGED_SUFFIX) {
            found.push((name, entry.path()));
        }
    }
    let registry: Value = read_json(&session.join(SUBJECT_DIRECTORY).join(REGISTRY_FILE)).unwrap_or(Value::Null);
    for entry in registry["cases"].as_array().into_iter().flatten() {
        let Some(folder) = entry["folder"].as_str().map(PathBuf::from) else { continue };
        let foreign = folder.parent() == Some(root.as_path()) && !found.iter().any(|(_, f)| *f == folder);
        if let (true, Some(name)) = (foreign, folder.file_name().and_then(|n| n.to_str())) {
            found.push((name.to_string(), folder.clone()));
        }
    }
    found.retain(|(_, folder)| Case::open(folder).is_ok_and(|c| read_json::<Value>(&check_file(&c, CASE_SCALE)).is_ok_and(|r| r["status"] == "admitted")));
    found.sort();
    found
}

/// How the earlier session left the case folder `folder`: held at its end, retired, or never held.
fn earlier_state(session: &Path, folder: &Path) -> &'static str {
    let registry: Value = read_json(&session.join(SUBJECT_DIRECTORY).join(REGISTRY_FILE)).unwrap_or(Value::Null);
    let entry = registry["cases"].as_array().into_iter().flatten().find(|e| e["folder"].as_str().map(Path::new) == Some(folder));
    match entry {
        Some(e) if e["retired"].is_null() => "held at its end",
        Some(_) => "retired there",
        None => "checked, never held",
    }
}

/// Copy the earlier session's checked cases into this session (module documentation), once: each into the run's cases
/// directory as an own case and its sources into the workspace's `cases/<name>/`; recorded in `continued.json`. A case
/// folder of the same name already there (a resumed session, or the author's own) is left as it is. Returns the record.
pub fn continue_cases<D: Clone>(cases: &CaseSet<D>, workspace: &Path) -> Result<Value, AdmissionError> {
    let Some(session) = cases.continued.cases_from.clone() else { return Ok(Value::Null) };
    let record_file = cases.files.dir().join(CONTINUED_FILE);
    if let Ok(record) = read_json::<Value>(&record_file) {
        return Ok(record);
    }
    let key = cases.key().to_string();
    let tool = |e: std::io::Error, path: &Path| AdmissionError::tool(format!("{}: {e}", path.display()));
    let mut copied = vec![];
    for (name, from) in earlier_cases(&session, &key) {
        let to = cases.case_dir(&name);
        let state = earlier_state(&session, &from);
        let data = if from.join(case::RELEASED_FILE).is_file() || !from.join("data").join(CASE_SCALE).is_dir() { "gone there: rebuilt from its generator before its preparation" } else { "hard-linked" };
        let skipped = to.exists();
        if !skipped {
            copy_case_tree(&from, &to, Path::new("")).map_err(|e| tool(e, &from))?;
            write_json_atomic(&to.join(CONTINUED_FILE), &json!({"format":"gendb.case_continued.v1","from":from,"earlier_session":session,"earlier_state":state,"at_unix_ms":now_unix_ms(),
                "meaning":"a case that passed its check in an earlier step session of this statement, counted in this session from its start with its recorded answers and targets"}))
                .map_err(AdmissionError::tool)?;
            let sources = workspace.join(WORKSPACE_CASES).join(&name);
            if !sources.exists() {
                for part in [CASE_FILE, GENERATOR_DIRECTORY, "bindings.json"] {
                    copy_case_tree(&from.join(part), &sources.join(part), Path::new(part)).map_err(|e| tool(e, &sources))?;
                }
            }
        }
        copied.push(json!({"name":name,"from":from,"folder":to,"earlier_state":state,"data":data,"left_as_it_was":skipped}));
    }
    let record = json!({"format":"gendb.step_continued.v1","earlier_session":session,"findings":cases.continued.findings,"cases":copied,"at_unix_ms":now_unix_ms(),
        "meaning":"the earlier step session's checked cases, copied as this session's own cases and counted from its start; each is prepared and the incumbent timed on it before the author's first call"});
    std::fs::create_dir_all(cases.files.dir()).map_err(|e| tool(e, &cases.files.dir()))?;
    write_json_atomic(&record_file, &record).map_err(AdmissionError::tool)?;
    Ok(record)
}

/// Copy the earlier session's final report and the operator's findings into the author's reference files under
/// `contract` (module documentation); returns their paths by facts name (`earlier_report`, `findings`), each `Null`
/// when absent.
pub fn reference_files(continued: &Continued, contract: &Path) -> Result<Value, AdmissionError> {
    let tool = |e: std::io::Error, path: &Path| AdmissionError::tool(format!("{}: {e}", path.display()));
    let mut files = json!({"earlier_report":null,"findings":null});
    if let Some(session) = &continued.cases_from {
        let report = session.join(SUBJECT_DIRECTORY).join(EARLIER_REPORT_SOURCE);
        if report.is_file() {
            let to = contract.join(EARLIER_REPORT_FILE);
            let text = std::fs::read_to_string(&report).map_err(|e| tool(e, &report))?;
            let heading = format!("The final weakness report of the earlier step session of this query ({}), as published there. It describes that session's selected version, which is your incumbent or the same code on the current runtime.\n\n", session.display());
            std::fs::create_dir_all(contract).map_err(|e| tool(e, contract))?;
            std::fs::write(&to, heading + &text).map_err(|e| tool(e, &to))?;
            files["earlier_report"] = json!(to);
        }
    }
    if let Some(findings) = &continued.findings {
        let to = contract.join(FINDINGS_FILE);
        let text = std::fs::read_to_string(findings).map_err(|e| tool(e, findings))?;
        std::fs::create_dir_all(contract).map_err(|e| tool(e, contract))?;
        std::fs::write(&to, format!("{FINDINGS_HEADING}\n\n{text}")).map_err(|e| tool(e, &to))?;
        files["findings"] = json!(to);
    }
    Ok(files)
}

/// The facts' view of what the session continues (`cases.continued`): the earlier session and each copied case with
/// its earlier state; `Null` for a session that continues none.
pub fn facts_view<D: Clone>(cases: &CaseSet<D>) -> Value {
    match read_json::<Value>(&cases.files.dir().join(CONTINUED_FILE)) {
        Ok(record) => json!({"earlier_session":record["earlier_session"],"cases":record["cases"].as_array().into_iter().flatten()
            .map(|c| json!({"name":c["name"],"earlier_state":c["earlier_state"],"data":c["data"]})).collect::<Vec<_>>(),"record":cases.files.dir().join(CONTINUED_FILE)}),
        Err(_) => Value::Null,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::request::CasesRequest;
    use crate::generalization::case_set::HeldCase;
    use crate::generalization::records::StepFiles;
    use crate::workload_folder::WorkloadFolder;
    use crate::workload_folder::requests::RunContext;

    /// The earlier session's cases that passed their check there (held at its end, never held, retired there, and
    /// another session's case it held) are copied as this session's own cases with their records, their data linked, no
    /// prepared data, store or retirement, their sources in the workspace; a refused or staged one is not; done once;
    /// then they are counted. The earlier report and the findings become reference files.
    #[test]
    fn an_earlier_sessions_checked_cases_count_from_the_start() {
        use std::os::unix::fs::MetadataExt;
        let root = crate::controller::test_support::scratch_root("case-continue");
        let earlier = root.join("earlier");
        let earlier_cases = earlier.join(CASES_DIRECTORY);
        let session = earlier.join("queries/query-0000");
        let case = |name: &str, status: &str| {
            let dir = earlier_cases.join(name);
            for (file, text) in [(CASE_FILE, r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#), ("generator/main.py", "print(1)\n"),
                ("bindings.json", "{}"), ("data/case/t.parquet", "rows"), ("prepared/capture/x", "c"), ("stores/id/duckdb/duckdb.db", "s"), ("baselines/case/answers/duckdb/Q1/c0.json", "{}")] {
                std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
                std::fs::write(dir.join(file), text).unwrap();
            }
            std::fs::write(dir.join("check-case.json"), json!({"status":status}).to_string()).unwrap();
            dir
        };
        let (held, never, retired, other) = (case("q1-held", "admitted"), case("q1-never", "admitted"), case("q1-retired", "admitted"), case("q2-other", "admitted"));
        case("q1-refused", "refused");
        case("q1-held~next", "admitted");
        std::fs::write(retired.join(RETIRED_FILE), "{}").unwrap();
        let registry = StepFiles::of(&session).holdings();
        registry.update(|c| {
            c.extend([HeldCase::new("held", &held), HeldCase { retired: Some(json!({"reason":"r"})), ..HeldCase::new("retired", &retired) }, HeldCase::new("q2-other", &other)]);
            Ok(())
        }).unwrap();
        std::fs::write(session.join("generalization").join(EARLIER_REPORT_SOURCE), "# Report\nopen weakness\n").unwrap();
        // This run: one query session with the same key.
        let run = root.join("run");
        let folder_root = run.join("workload");
        std::fs::create_dir_all(folder_root.join("queries")).unwrap();
        std::fs::write(folder_root.join("schema.sql"), "CREATE TABLE t (\n    id integer NOT NULL\n);\n").unwrap();
        std::fs::write(folder_root.join("queries/Q1.sql"), "SELECT id FROM t;\n").unwrap();
        let workload = WorkloadFolder::read(&folder_root, crate::workload_folder::settings::Settings::default()).unwrap();
        let this = run.join("queries/query-0000");
        let workspace = this.join("author");
        let settings = CasesRequest { workload: folder_root.clone(), data_bytes: 10, disk_bytes: 100, call_limit_seconds: 60, generalize: true, sessions: None, workers: None };
        let machine = RunContext { work: this.clone(), host_locks: crate::query::host_locks::HostLocks { activity_lock: run.join("a"), build_lock: run.join("b"), race_lock: run.join("r") },
            author_executable: "claude".into() };
        let mut cases: CaseSet<()> = CaseSet::new(settings, workload, run.join(CASES_DIRECTORY), "q1".into(), StepFiles::of(&this), machine, 1);
        let findings = root.join("findings.md");
        std::fs::write(&findings, "1. a finding\n").unwrap();
        cases.continued = Continued { cases_from: Some(session.clone()), findings: Some(findings) };
        let record = continue_cases(&cases, &workspace).unwrap();
        let names: Vec<(&str, &str)> = record["cases"].as_array().unwrap().iter().map(|c| (c["name"].as_str().unwrap(), c["earlier_state"].as_str().unwrap())).collect();
        assert_eq!(names, [("held", "held at its end"), ("never", "checked, never held"), ("q2-other", "held at its end"), ("retired", "retired there")], "{record}");
        let copied = run.join(CASES_DIRECTORY).join("q1-held");
        let ino = |path: &Path| std::fs::metadata(path).unwrap().ino();
        assert_eq!(ino(&copied.join("data/case/t.parquet")), ino(&held.join("data/case/t.parquet")), "the data linked");
        assert!(copied.join("check-case.json").is_file() && copied.join("baselines/case/answers/duckdb/Q1/c0.json").is_file() && copied.join(CONTINUED_FILE).is_file());
        assert!(!copied.join("prepared").exists() && !copied.join(case::STORES_DIRECTORY).exists(), "no prepared data, no store");
        assert!(!run.join(CASES_DIRECTORY).join("q1-retired").join(RETIRED_FILE).exists() && run.join(CASES_DIRECTORY).join("q1-q2-other").is_dir());
        assert!(workspace.join("cases/held/generator/main.py").is_file() && workspace.join("cases/never/bindings.json").is_file(), "the sources in the workspace");
        assert_eq!(ino(&run.join(CASES_DIRECTORY).join("q1-never/data/case/t.parquet")), ino(&never.join("data/case/t.parquet")), "a case never held there is copied too");
        std::fs::write(copied.join("bindings.json"), "{\"changed\":1}").unwrap();
        assert_eq!(continue_cases(&cases, &workspace).unwrap(), record, "done once");
        assert_eq!(std::fs::read_to_string(copied.join("bindings.json")).unwrap(), "{\"changed\":1}");
        let counted = crate::generalization::case_tools::count_admitted(&cases).unwrap();
        assert_eq!(counted, ["held", "never", "q2-other", "retired"]);
        assert_eq!(facts_view(&cases)["cases"].as_array().map(Vec::len), Some(4));
        let contract = workspace.join("contract/verus");
        let files = reference_files(&cases.continued, &contract).unwrap();
        assert!(std::fs::read_to_string(contract.join(EARLIER_REPORT_FILE)).unwrap().contains("open weakness") && files["earlier_report"].is_string());
        assert!(std::fs::read_to_string(contract.join(FINDINGS_FILE)).unwrap().starts_with(FINDINGS_HEADING) && files["findings"].is_string());
        let _ = &mut cases;
        std::fs::remove_dir_all(&root).unwrap();
    }
}
