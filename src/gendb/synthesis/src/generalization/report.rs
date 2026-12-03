//! The agent's report of weaknesses and its coverage record: the author keeps `REPORT.json` in its workspace, and the
//! step reads it at every submission's freeze into that submission's record (`records::StepFiles::report`).
//! The published report is the selected version's: the latest report handed in with that version or an unchanged
//! resubmission of it; its `open` weaknesses and its coverage counts are published with the step's status
//! (`score::status`), never a condition. A later report of another version is published apart and labelled.
//!
//! Formats: `gendb.weakness_report.v3` ([`REPORT_FORMAT`]) is version 2 with the list
//! `properties`: every property of the data that the code uses, where it uses it, how the code finds it on the data, what
//! the code does when it is absent, and the cases that measure that path. Version 2 is version 1 with the list
//! `coverage`. Reports of versions 1 and 2 are read too (their later lists recorded as absent: "not recorded"). GenDB
//! checks the form only ([`capture`]): every `decision` is one of three values; an `attacked` entry names at least one
//! case, every other entry has a reason; every entry names its freedom; every property names what it is, at least one
//! `where`, how it is found and what happens when it is absent (with empty `cases`, also why no case measures that
//! path: the form cannot tell, the published report says that none does); a `blocked` weakness's `why` names a limit of
//! the run by its name ([`RUN_LIMITS`]); every case name, in the weaknesses, the coverage and the
//! properties, names a case of the session (one it built, holds or held: `case_set::CaseSet::case_names`); every `where`
//! entry, of a weakness or a property, names a file of the author code the manifest submits ([`AuthorCode`]: a query's or
//! an engine's `src/agent/`, an engine's `workloads/` and `plans/`, a storage's interface and builder roots), as a path
//! from the workspace, the crate directory or its `src/`, before an optional `:line` or a note (a scratch copy such as
//! `verus-tmp/old/scan.rs` is none). A report that breaks the form is recorded `invalid` with the reason (shown to the
//! author), and the submission goes on; but the report of an unchanged resubmission is the final report, and in the
//! step an invalid or missing one does not end the session ([`final_report_error`], `step_role::StepPolicy`): the
//! published report is the final one. GenDB never judges completeness: an empty coverage or properties list is valid,
//! and no rule counts or compares their entries.
//!
//! Publication ([`coverage_table`], [`properties_table`]): the coverage record and the properties as Markdown
//! tables of a subject's `REPORT.md` and `GENERALIZATION.md` (`output::generalization`).

use crate::controller::records::write_json_atomic;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The author's report in its workspace.
pub const REPORT_FILE: &str = "REPORT.json";
/// The report's format, and the earlier ones that are still read.
pub const REPORT_FORMAT: &str = "gendb.weakness_report.v3";
pub const REPORT_FORMAT_V2: &str = "gendb.weakness_report.v2";
pub const REPORT_FORMAT_V1: &str = "gendb.weakness_report.v1";

/// One weakness of the author's report.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Weakness {
    pub weakness: String,
    #[serde(rename = "where")]
    pub location: Vec<String>,
    pub why: String,
    #[serde(default)]
    pub cases: Vec<String>,
    pub status: WeaknessStatus,
}

/// Where a weakness stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WeaknessStatus {
    /// The submitted version handles it.
    Fixed,
    /// It remains, and the author can show it with a case (a weakness of structure: without a case).
    Open,
    /// It remains; a case could show it, but a limit of the run stopped the case (`why` names the limit).
    Blocked,
    /// It remains, and only a database larger than the size limit could show it.
    BeyondCases,
}

/// The weaknesses by status and the properties as every reader names them (`form`'s counts: `open`, `fixed`, `blocked`,
/// `beyond_cases`, `properties`): `N open, N fixed, N blocked, N beyond cases; N properties`. A record of an older GenDB
/// has no `blocked` count (none was possible) and a report of an earlier format no `properties` count: "properties not
/// recorded".
pub fn counts_text(view: &Value) -> String {
    let count = |field: &str| view[field].as_u64().unwrap_or(0);
    let properties = match view["properties"].as_u64() {
        Some(1) => "1 property".to_string(),
        Some(n) => format!("{n} properties"),
        None => "properties not recorded".to_string(),
    };
    format!("{} open, {} fixed, {} blocked, {} beyond cases; {properties}", count("open"), count("fixed"), count("blocked"), count("beyond_cases"))
}

/// One entry of the coverage record: a freedom the author judged relevant, what the given data does with it, and what
/// the author did about it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Coverage {
    pub freedom: String,
    pub given: String,
    pub decision: CoverageDecision,
    #[serde(default)]
    pub cases: Vec<String>,
    #[serde(default)]
    pub reason: String,
}

/// What the author did about a freedom.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CoverageDecision {
    /// One or more cases move it (`cases` names them).
    Attacked,
    /// It cannot change the work of the SQL or the cost of the code (`reason` says why).
    CannotChangeCost,
    /// It could matter and no case moves it (`reason` says why).
    NotAttacked,
}

/// One property of the data that the code uses (format 3): what it is in general words, where the code uses it, how
/// the code proves or checks it on the data, what the code does when it is absent or a model fits badly (and what that
/// costs), and the cases that measure that path.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Property {
    pub property: String,
    #[serde(rename = "where")]
    pub location: Vec<String>,
    pub found: String,
    pub absent: String,
    #[serde(default)]
    pub cases: Vec<String>,
}

/// The author's report (`REPORT.json`): format 3 has `coverage` and `properties`, format 2 `coverage`, format 1 neither.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WeaknessReport {
    pub format: String,
    pub weaknesses: Vec<Weakness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub coverage: Option<Vec<Coverage>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub properties: Option<Vec<Property>>,
}

/// The limits of a run that can stop a case, by the words the prompt and the facts name them with (the size limit, the
/// disk limit or a session's share of it, the call limit, the budget, the submission limit): a `blocked` weakness's
/// `why` contains one of them (module documentation).
pub const RUN_LIMITS: &[&str] = &["size limit", "disk", "call limit", "budget", "submission limit"];

impl WeaknessReport {
    /// Why the report breaks the form of its format (module documentation), `None` when it keeps it; `cases`: the names
    /// of the session's cases (`None`: not checked).
    fn form_error(&self, cases: Option<&BTreeSet<String>>) -> Option<String> {
        // The lists of each format: (coverage, properties).
        let lists = match self.format.as_str() {
            REPORT_FORMAT => (true, true),
            REPORT_FORMAT_V2 => (true, false),
            REPORT_FORMAT_V1 => (false, false),
            other => return Some(format!("format {other:?}, expected {REPORT_FORMAT:?}")),
        };
        for (name, wanted, present) in [("coverage", lists.0, self.coverage.is_some()), ("properties", lists.1, self.properties.is_some())] {
            match (wanted, present) {
                (true, false) => return Some(format!("{} has the list {name} (it may be empty)", self.format)),
                (false, true) => return Some(format!("{name} is a field of {REPORT_FORMAT}, not of {}", self.format)),
                _ => {}
            }
        }
        for (k, weakness) in self.weaknesses.iter().enumerate() {
            let why = weakness.why.to_lowercase();
            if weakness.status == WeaknessStatus::Blocked && !RUN_LIMITS.iter().any(|limit| why.contains(limit)) {
                return Some(format!("weaknesses[{k}]: status blocked, but its why names no limit of this run: name the one that stopped the case (the size limit, the disk limit or your session's share of it, the call limit, the budget, the submission limit)"));
            }
        }
        for (k, entry) in self.properties.iter().flatten().enumerate() {
            let at = format!("properties[{k}]");
            for (field, text) in [("property", &entry.property), ("found", &entry.found), ("absent", &entry.absent)] {
                if text.trim().is_empty() {
                    return Some(format!("{at}: {field} is empty"));
                }
            }
            if entry.location.is_empty() {
                return Some(format!("{at}: where names no file of the code"));
            }
        }
        for (k, entry) in self.coverage.iter().flatten().enumerate() {
            let at = format!("coverage[{k}]");
            if entry.freedom.trim().is_empty() {
                return Some(format!("{at}: freedom is empty"));
            }
            match entry.decision {
                CoverageDecision::Attacked if entry.cases.is_empty() => return Some(format!("{at}: attacked names no case (cases)")),
                CoverageDecision::CannotChangeCost | CoverageDecision::NotAttacked if entry.reason.trim().is_empty() => return Some(format!("{at}: {} has no reason", decision_name(entry.decision))),
                _ => {}
            }
        }
        let named = self.weaknesses.iter().enumerate().flat_map(|(k, w)| w.cases.iter().map(move |c| (format!("weaknesses[{k}]"), c)));
        let named = named.chain(self.coverage.iter().flatten().enumerate().flat_map(|(k, e)| e.cases.iter().map(move |c| (format!("coverage[{k}]"), c))));
        let named = named.chain(self.properties.iter().flatten().enumerate().flat_map(|(k, p)| p.cases.iter().map(move |c| (format!("properties[{k}]"), c))));
        for (at, case) in named {
            if cases.is_some_and(|known| !known.contains(case)) {
                return Some(format!("{at}: {case:?} is no case of this session (one you built, hold or held)"));
            }
        }
        None
    }

    /// The `where` entries that name no file of `code` (module documentation), with their weakness or property.
    fn outside(&self, workspace: &Path, code: &AuthorCode) -> Vec<String> {
        let weaknesses = self.weaknesses.iter().enumerate().map(|(k, w)| (format!("weaknesses[{k}]"), &w.location));
        let properties = self.properties.iter().flatten().enumerate().map(|(k, p)| (format!("properties[{k}]"), &p.location));
        weaknesses.chain(properties).flat_map(|(at, locations)| locations.iter().filter(|entry| !code.holds(workspace, entry)).map(move |entry| format!("{at}: `{entry}`"))).collect()
    }

    /// The coverage counts by decision (`Null` without a coverage list: format 1).
    fn coverage_counts(&self) -> Value {
        match &self.coverage {
            None => Value::Null,
            Some(entries) => {
                let count = |decision: CoverageDecision| entries.iter().filter(|e| e.decision == decision).count();
                json!({"attacked":count(CoverageDecision::Attacked),"cannot_change_cost":count(CoverageDecision::CannotChangeCost),"not_attacked":count(CoverageDecision::NotAttacked)})
            }
        }
    }
}

/// The author code a submission's manifest names: its crate directory and the directories of the author's files in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuthorCode {
    crate_dir: PathBuf,
    roots: Vec<PathBuf>,
}

impl AuthorCode {
    /// The author code of the manifest `manifest` (absolute or from `workspace`): a storage manifest's (it names `parts`)
    /// `src/stores/<name>/interface/` and `src/builder/`, any other manifest's `src/agent/` with an engine's `workloads/`
    /// and `plans/`, under its `crate_dir` (from the manifest's directory). `None` when the manifest cannot be read.
    pub fn of_manifest(workspace: &Path, manifest: &Path) -> Option<AuthorCode> {
        let path = workspace.join(manifest);
        let value: Value = serde_json::from_slice(&std::fs::read(&path).ok()?).ok()?;
        let crate_dir = path.parent()?.join(value["crate_dir"].as_str()?);
        let roots = match (value.get("parts"), value["name"].as_str()) {
            (Some(_), Some(name)) => vec![crate_dir.join("src/stores").join(name).join("interface"), crate_dir.join("src/builder")],
            _ => vec![crate_dir.join("src/agent"), crate_dir.join("workloads"), crate_dir.join("plans")],
        };
        Some(AuthorCode { crate_dir, roots })
    }

    /// Whether the file part of the `where` entry `entry` (before a `:`, a blank or a `(`), read from `workspace`, the
    /// crate directory or its `src/`, is a file under one of the roots.
    fn holds(&self, workspace: &Path, entry: &str) -> bool {
        let file = entry.split([':', ' ', '(']).next().unwrap_or_default();
        if file.is_empty() {
            return false;
        }
        let roots: Vec<PathBuf> = self.roots.iter().filter_map(|r| r.canonicalize().ok()).collect();
        [workspace, &self.crate_dir, &self.crate_dir.join("src")].iter().filter_map(|base| base.join(file).canonicalize().ok())
            .any(|found| found.is_file() && roots.iter().any(|root| found.starts_with(root)))
    }

    /// The roots as the refusal names them (from `workspace` when inside it).
    fn shown(&self, workspace: &Path) -> String {
        self.roots.iter().filter(|r| r.is_dir()).map(|r| format!("`{}/`", r.strip_prefix(workspace).unwrap_or(r).display())).collect::<Vec<_>>().join(", ")
    }
}

/// The sentence above the published coverage table.
pub const COVERAGE_MEANING: &str = "This list is the agent's own record of what it considered. GenDB checked its form only. It is not a claim that the list is complete.";

/// The coverage record of `report` as published: the meaning, the counts in one line, and one
/// table row per entry (`attacked`, then `not_attacked`, then `cannot_change_cost`); a report of format 1 says it has none.
pub fn coverage_table(report: &WeaknessReport) -> Vec<String> {
    let Some(entries) = &report.coverage else { return vec!["No coverage record (a report of format 1).".to_string()] };
    let count = |decision: CoverageDecision| entries.iter().filter(|e| e.decision == decision).count();
    let mut lines = vec![COVERAGE_MEANING.to_string(), String::new(), format!("{} attacked, {} not attacked, {} cannot change cost.",
        count(CoverageDecision::Attacked), count(CoverageDecision::NotAttacked), count(CoverageDecision::CannotChangeCost)), String::new()];
    let order = [CoverageDecision::Attacked, CoverageDecision::NotAttacked, CoverageDecision::CannotChangeCost];
    let rows: Vec<Vec<String>> = order.iter().flat_map(|d| entries.iter().filter(move |e| e.decision == *d))
        .map(|e| vec![e.freedom.clone(), e.given.clone(), decision_name(e.decision).to_string(), e.cases.join(", "), e.reason.clone()])
        .collect();
    use crate::prompts::data_sections::format::{Align, table};
    lines.extend(table(&[("Freedom", Align::Left), ("In the given data", Align::Left), ("Decision", Align::Left), ("Cases", Align::Left), ("Reason", Align::Left)], &rows));
    lines
}

/// The sentence above the published properties table.
pub const PROPERTIES_MEANING: &str = "Every property of the data that the code uses, as the agent recorded it: where the code uses it, how the code finds it on the data, and what the code does when it is absent. GenDB checked its form only.";

/// The properties of `report` as published: the meaning, one table row per property, and one line per property whose
/// `cases` is empty (its absent path is measured by no case); a report of an earlier format says that it has none
/// recorded.
pub fn properties_table(report: &WeaknessReport) -> Vec<String> {
    let Some(properties) = &report.properties else { return vec![format!("Not recorded (a report of format {}).", report.format)] };
    if properties.is_empty() {
        return vec![PROPERTIES_MEANING.to_string(), String::new(), "The report names none: the code uses no property of the data.".to_string()];
    }
    use crate::prompts::data_sections::format::{Align, table};
    let code = |list: &[String]| list.iter().map(|w| format!("`{w}`")).collect::<Vec<_>>().join(", ");
    let rows: Vec<Vec<String>> = properties.iter().map(|p| vec![p.property.clone(), code(&p.location), p.found.clone(), p.absent.clone(), if p.cases.is_empty() { "none".into() } else { p.cases.join(", ") }]).collect();
    let mut lines = vec![PROPERTIES_MEANING.to_string(), String::new()];
    lines.extend(table(&[("Property", Align::Left), ("Where", Align::Left), ("Found", Align::Left), ("When absent", Align::Left), ("Cases", Align::Left)], &rows));
    let unmeasured: Vec<String> = properties.iter().filter(|p| p.cases.is_empty()).map(|p| format!("- {}: {UNMEASURED_PROPERTY}.", p.property)).collect();
    if !unmeasured.is_empty() {
        lines.push(String::new());
        lines.extend(unmeasured);
    }
    lines
}

/// The line of a published property whose `cases` is empty.
pub const UNMEASURED_PROPERTY: &str = "no case measures the path when this property is absent";

/// A decision's name in the report's format.
fn decision_name(decision: CoverageDecision) -> &'static str {
    match decision {
        CoverageDecision::Attacked => "attacked",
        CoverageDecision::CannotChangeCost => "cannot_change_cost",
        CoverageDecision::NotAttacked => "not_attacked",
    }
}

/// Why the report record `record` (a submission's copy, as [`capture`] wrote it) cannot be the final report: its status
/// and its error when it is not `valid` (`invalid`, `missing`); `None` when it is valid, or when there is no record
/// (`Null`: GenDB could not read or write it, which is no fault of the report). The step ends the session at an
/// unchanged resubmission only without such a reason (`step_role::StepPolicy`).
pub fn final_report_error(record: &Value) -> Option<String> {
    match record["status"].as_str() {
        None | Some("valid") => None,
        Some(status) => Some(format!("{REPORT_FILE} is {status}: {}", record["error"].as_str().unwrap_or("no reason recorded"))),
    }
}

/// Read the author's report in `workspace` into `record` (the submission's copy) as [`form`] reads it. Returns the
/// record. A failure to write the copy never fails the freeze; no outcome refuses the submission (at an unchanged
/// resubmission in the step, an invalid report refuses the session's end instead: [`final_report_error`]).
pub fn capture(workspace: &Path, record: &Path, cases: Option<&BTreeSet<String>>, code: Option<&AuthorCode>) -> Value {
    let captured = form(workspace, cases, code);
    let _ = write_json_atomic(record, &captured);
    captured
}

/// The author's report in `workspace` as GenDB reads it, `valid` with its counts (the weaknesses by status; the coverage
/// by decision, `null` for format 1; the properties, `null` before format 3), `missing`, or `invalid` with the reason
/// (module documentation); `cases`: the names
/// of the session's cases, against which every case name is checked, and `code`: the submitted author code, in which
/// every `where` names a file (`None`: not checked). The freeze records it ([`capture`]); `check` and `compile` show it,
/// so that a fault is found before a submission.
pub fn form(workspace: &Path, cases: Option<&BTreeSet<String>>, code: Option<&AuthorCode>) -> Value {
    let file = workspace.join(REPORT_FILE);
    let where_error = |report: &WeaknessReport| {
        let code = code?;
        let outside = report.outside(workspace, code);
        (!outside.is_empty()).then(|| format!("{}: no file of the code you submit ({}); a `where` names a file of that code, as a path from the workspace", outside.join(", "), code.shown(workspace)))
    };
    match std::fs::read_to_string(&file) {
        Err(_) => json!({"status":"missing","error":format!("no {REPORT_FILE} in the workspace"),"file":file}),
        Ok(text) => match serde_json::from_str::<WeaknessReport>(&text) {
            Ok(report) => match report.form_error(cases).or_else(|| where_error(&report)) {
                Some(error) => json!({"status":"invalid","error":error,"format":report.format,"file":file}),
                None => {
                    let count = |status: WeaknessStatus| report.weaknesses.iter().filter(|w| w.status == status).count();
                    json!({"status":"valid","format":report.format,"open":count(WeaknessStatus::Open),"fixed":count(WeaknessStatus::Fixed),"blocked":count(WeaknessStatus::Blocked),
                        "beyond_cases":count(WeaknessStatus::BeyondCases),"coverage":report.coverage_counts(),"properties":report.properties.as_ref().map(Vec::len),"report":report,"file":file})
                }
            },
            Err(error) => json!({"status":"invalid","error":error.to_string(),"file":file}),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(cases: &[&str]) -> BTreeSet<String> {
        cases.iter().map(|c| c.to_string()).collect()
    }

    /// The report is read as valid with its counts, missing or invalid by name, and copied to the record.
    #[test]
    fn reports_are_read_by_their_rule() {
        let root = crate::controller::test_support::scratch_root("case-report");
        let (workspace, record) = (root.join("author"), root.join("iterations/0001/weakness-report.json"));
        std::fs::create_dir_all(&workspace).unwrap();
        std::fs::create_dir_all(record.parent().unwrap()).unwrap();
        assert_eq!(capture(&workspace, &record, None, None)["status"], "missing");
        std::fs::write(workspace.join(REPORT_FILE), r#"{"format":"gendb.weakness_report.v1","weaknesses":[
            {"weakness":"guesses where an order's lines start","where":["agent/lookup.rs:40"],"why":"keys need not be dense","cases":["sparse"],"status":"fixed"},
            {"weakness":"one thread for the probe","where":["agent/mod.rs:9"],"why":"skewed groups","cases":[],"status":"open"}]}"#).unwrap();
        let captured = capture(&workspace, &record, Some(&names(&["sparse"])), None);
        assert_eq!((captured["status"].as_str(), captured["open"].as_u64(), captured["fixed"].as_u64()), (Some("valid"), Some(1), Some(1)));
        assert!(captured["coverage"].is_null(), "a version 1 report has no coverage record: {captured}");
        assert!(record.is_file());
        // Each status is counted; a weakness of structure has no case.
        std::fs::write(workspace.join(REPORT_FILE), r#"{"format":"gendb.weakness_report.v2","coverage":[],"weaknesses":[
            {"weakness":"one module does two jobs","where":["agent/mod.rs"],"why":"structure","cases":[],"status":"open"},
            {"weakness":"skewed groups","where":["agent/mod.rs:9"],"why":"the disk limit refused the case","cases":[],"status":"blocked"},
            {"weakness":"memory","where":["agent/mod.rs:40"],"why":"only a larger database","cases":[],"status":"beyond_cases"}]}"#).unwrap();
        let captured = capture(&workspace, &record, Some(&names(&[])), None);
        assert_eq!(counts_text(&captured), "1 open, 0 fixed, 1 blocked, 1 beyond cases; properties not recorded", "{captured}");
        assert_eq!(counts_text(&json!({"open":2,"fixed":3,"beyond_cases":1})), "2 open, 3 fixed, 0 blocked, 1 beyond cases; properties not recorded", "an older record has no blocked count");
        std::fs::write(workspace.join(REPORT_FILE), r#"{"format":"gendb.weakness_report.v1","weaknesses":[{"weakness":"w","where":[],"why":"y","status":"maybe"}]}"#).unwrap();
        assert_eq!(capture(&workspace, &record, None, None)["status"], "invalid");
        // A blocked weakness names the limit that stopped its case ("about an hour of shared host time" names none).
        for (why, valid) in [("each new case costs about an hour of shared host time", false), ("this session's Disk share (50 GB, 44 GB used) stopped it", true),
            ("the case needs more than the size limit allows at this share", true), ("DuckDB needs more than the call limit on it", true)] {
            let report = json!({"format":REPORT_FORMAT_V1,"weaknesses":[{"weakness":"w","where":["agent/mod.rs"],"why":why,"status":"blocked"}]});
            std::fs::write(workspace.join(REPORT_FILE), report.to_string()).unwrap();
            let captured = capture(&workspace, &record, None, None);
            assert_eq!(captured["status"] == "valid", valid, "{why}: {captured}");
            if !valid {
                assert!(captured["error"].as_str().is_some_and(|e| e.starts_with("weaknesses[0]: status blocked, but its why names no limit of this run")), "{captured}");
            }
        }
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Every `where` names a file of the submitted author code (from the workspace, the crate or its `src/`, with an
    /// optional line or note); a scratch copy, a missing file or a framework file is named in the reason.
    #[test]
    fn a_where_names_a_file_of_the_submitted_code() {
        let root = crate::controller::test_support::scratch_root("report-where");
        let workspace = root.join("author");
        for file in ["verus/src/agent/scan.rs", "verus/src/lib.rs", "verus-tmp/old/scan.rs"] {
            std::fs::create_dir_all(workspace.join(file).parent().unwrap()).unwrap();
            std::fs::write(workspace.join(file), "").unwrap();
        }
        std::fs::write(workspace.join("verus-query.json"), r#"{"crate_dir":"verus","modules":[]}"#).unwrap();
        let code = AuthorCode::of_manifest(&workspace, Path::new("verus-query.json")).unwrap();
        let read = |locations: Value| {
            let report = json!({"format":REPORT_FORMAT,"weaknesses":[{"weakness":"w","where":locations,"why":"y","status":"open"}],"coverage":[],"properties":[]});
            std::fs::write(workspace.join(REPORT_FILE), report.to_string()).unwrap();
            form(&workspace, None, Some(&code))
        };
        let valid = read(json!(["verus/src/agent/scan.rs:420 (order_row)", "agent/scan.rs", "src/agent/scan.rs (probe)"]));
        assert_eq!(valid["status"], "valid", "{valid}");
        let invalid = read(json!(["verus/src/agent/scan.rs", "verus-tmp/old/scan.rs:420", "verus/src/lib.rs:3", "verus/src/agent/gone.rs"]));
        assert_eq!(invalid["error"].as_str(), Some("weaknesses[0]: `verus-tmp/old/scan.rs:420`, weaknesses[0]: `verus/src/lib.rs:3`, weaknesses[0]: `verus/src/agent/gone.rs`: no file of the code you submit (`verus/src/agent/`); a `where` names a file of that code, as a path from the workspace"), "{invalid}");
        std::fs::write(workspace.join("verus-storage.json"), r#"{"crate_dir":"verus","name":"s","parts":[]}"#).unwrap();
        let storage = AuthorCode::of_manifest(&workspace, &workspace.join("verus-storage.json")).unwrap();
        assert_eq!(storage.roots, [workspace.join("verus/src/stores/s/interface"), workspace.join("verus/src/builder")]);
        assert!(AuthorCode::of_manifest(&workspace, Path::new("absent.json")).is_none());
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Version 2: a valid coverage record is counted by decision (an empty list is valid; GenDB judges no completeness);
    /// `attacked` without a case, another decision without a reason, an empty freedom, an unknown decision, a case name
    /// that is no case of the session (in either list), a version 2 report without coverage and a version 1 report with
    /// it are each invalid with the reason, and the record is still written (the submission is never refused by it).
    #[test]
    fn coverage_records_are_checked_for_their_form_only() {
        let root = crate::controller::test_support::scratch_root("coverage-report");
        let (workspace, record) = (root.join("author"), root.join("iterations/0002/weakness-report.json"));
        std::fs::create_dir_all(&workspace).unwrap();
        std::fs::create_dir_all(record.parent().unwrap()).unwrap();
        let known = names(&["fanout", "shuffled"]);
        let read = |report: Value| {
            std::fs::write(workspace.join(REPORT_FILE), report.to_string()).unwrap();
            capture(&workspace, &record, Some(&known), None)
        };
        let weakness = json!({"weakness":"w","where":["agent/mod.rs:1"],"why":"y","cases":["fanout"],"status":"fixed"});
        let report = |coverage: Value| json!({"format":REPORT_FORMAT,"weaknesses":[weakness.clone()],"coverage":coverage,"properties":[]});
        let valid = read(report(json!([
            {"freedom":"child rows per parent of the foreign key","given":"at most a few","decision":"attacked","cases":["fanout"]},
            {"freedom":"order of the parent table","given":"in key order","decision":"cannot_change_cost","reason":"the code sorts by its own key"},
            {"freedom":"several load batches","given":"one load","decision":"not_attacked","reason":"budget"}])));
        assert_eq!((valid["status"].as_str(), valid["coverage"].clone()), (Some("valid"), json!({"attacked":1,"cannot_change_cost":1,"not_attacked":1})), "{valid}");
        assert_eq!(read(report(json!([])))["coverage"], json!({"attacked":0,"cannot_change_cost":0,"not_attacked":0}), "an empty list is valid");
        for (bad, why) in [
            (json!([{"freedom":"f","given":"g","decision":"attacked","cases":[]}]), "attacked names no case"),
            (json!([{"freedom":"f","given":"g","decision":"not_attacked"}]), "not_attacked has no reason"),
            (json!([{"freedom":" ","given":"g","decision":"cannot_change_cost","reason":"r"}]), "freedom is empty"),
            (json!([{"freedom":"f","given":"g","decision":"attacked","cases":["elsewhere"]}]), "\"elsewhere\" is no case of this session"),
            (json!([{"freedom":"f","given":"g","decision":"maybe","reason":"r"}]), "unknown variant"),
        ] {
            let captured = read(report(bad));
            assert!(captured["status"] == "invalid" && captured["error"].as_str().is_some_and(|e| e.contains(why)), "{why}: {captured}");
            assert!(record.is_file());
        }
        let mut unknown_case = report(json!([]));
        unknown_case["weaknesses"][0]["cases"] = json!(["gone"]);
        assert!(read(unknown_case)["error"].as_str().is_some_and(|e| e.starts_with("weaknesses[0]: \"gone\"")));
        assert!(read(json!({"format":REPORT_FORMAT,"weaknesses":[]}))["error"].as_str().is_some_and(|e| e.contains("has the list coverage")));
        assert!(read(json!({"format":REPORT_FORMAT_V1,"weaknesses":[],"coverage":[]}))["error"].as_str().is_some_and(|e| e.contains("not of gendb.weakness_report.v1")));
        // Published: attacked first, then not attacked, then cannot change cost, with the counts above.
        let published: WeaknessReport = serde_json::from_value(valid["report"].clone()).unwrap();
        let table = coverage_table(&published);
        assert_eq!((table[0].as_str(), table[2].as_str()), (COVERAGE_MEANING, "1 attacked, 1 not attacked, 1 cannot change cost."));
        let decisions: Vec<&str> = table[6..].iter().map(|row| row.split(" | ").nth(2).unwrap()).collect();
        assert_eq!(decisions, ["attacked", "not_attacked", "cannot_change_cost"], "{table:?}");
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Version 3: the properties list is checked for its form like the other lists (each
    /// names its property, at least one `where` of the submitted code, how it is found and what happens when it is absent;
    /// its case names are the session's) and counted; an empty list is valid. A report of version 2 is read too, its
    /// properties not recorded; a version 3 report without the list, and a version 2 report with it, are invalid.
    #[test]
    fn properties_are_checked_for_their_form_and_older_reports_are_read() {
        let root = crate::controller::test_support::scratch_root("properties-report");
        let workspace = root.join("author");
        std::fs::create_dir_all(workspace.join("verus/src/agent")).unwrap();
        std::fs::write(workspace.join("verus/src/agent/scan.rs"), "").unwrap();
        std::fs::write(workspace.join("verus-query.json"), r#"{"crate_dir":"verus","modules":[]}"#).unwrap();
        let code = AuthorCode::of_manifest(&workspace, Path::new("verus-query.json")).unwrap();
        let known = names(&["shuffled"]);
        let read = |report: Value| {
            std::fs::write(workspace.join(REPORT_FILE), report.to_string()).unwrap();
            form(&workspace, Some(&known), Some(&code))
        };
        let property = json!({"property":"the order keys are dense","where":["verus/src/agent/scan.rs:12"],"found":"one pass over the keys checks max - min + 1 = rows","absent":"a hash map; twice the time","cases":["shuffled"]});
        let report = |properties: Value| json!({"format":REPORT_FORMAT,"weaknesses":[],"coverage":[],"properties":properties});
        let valid = read(report(json!([property.clone()])));
        assert_eq!((valid["status"].as_str(), valid["properties"].as_u64()), (Some("valid"), Some(1)), "{valid}");
        assert_eq!(counts_text(&valid), "0 open, 0 fixed, 0 blocked, 0 beyond cases; 1 property");
        assert_eq!(counts_text(&read(report(json!([]))) ), "0 open, 0 fixed, 0 blocked, 0 beyond cases; 0 properties", "an empty list is valid");
        let with = |field: &str, value: Value| {
            let mut p = property.clone();
            p[field] = value;
            report(json!([p]))
        };
        for (bad, why) in [
            (with("found", json!(" ")), "properties[0]: found is empty"),
            (with("absent", json!("")), "properties[0]: absent is empty"),
            (with("property", json!("")), "properties[0]: property is empty"),
            (with("where", json!([])), "properties[0]: where names no file of the code"),
            (with("where", json!(["verus-tmp/old/scan.rs"])), "properties[0]: `verus-tmp/old/scan.rs`: no file of the code you submit"),
            (with("cases", json!(["gone"])), "properties[0]: \"gone\" is no case of this session"),
            (with("model", json!("linear")), "unknown field `model`"),
            (json!({"format":REPORT_FORMAT,"weaknesses":[],"coverage":[]}), "gendb.weakness_report.v3 has the list properties"),
            (json!({"format":REPORT_FORMAT_V2,"weaknesses":[],"coverage":[],"properties":[]}), "properties is a field of gendb.weakness_report.v3, not of gendb.weakness_report.v2"),
        ] {
            let captured = read(bad);
            assert!(captured["status"] == "invalid" && captured["error"].as_str().is_some_and(|e| e.contains(why)), "{why}: {captured}");
        }
        // A report of version 2 (an older run's): read, its properties not recorded, and published so.
        let older = read(json!({"format":REPORT_FORMAT_V2,"weaknesses":[],"coverage":[]}));
        assert_eq!((older["status"].as_str(), older["properties"].clone()), (Some("valid"), Value::Null), "{older}");
        assert!(counts_text(&older).ends_with("; properties not recorded"));
        let published: WeaknessReport = serde_json::from_value(older["report"].clone()).unwrap();
        assert_eq!(properties_table(&published), ["Not recorded (a report of format gendb.weakness_report.v2)."]);
        let table = properties_table(&serde_json::from_value(valid["report"].clone()).unwrap());
        assert_eq!((table[0].as_str(), table[2].as_str()), (PROPERTIES_MEANING, "| Property | Where | Found | When absent | Cases |"), "{table:?}");
        assert!(table[4].contains("| the order keys are dense | `verus/src/agent/scan.rs:12` | one pass over the keys checks max - min + 1 = rows | a hash map; twice the time | shuffled |"), "{table:?}");
        assert_eq!(table.len(), 5, "every property has a case: no line below the table");
        // A property whose absent path no case measures gets a line below the table.
        let mut uncovered = property.clone();
        uncovered["property"] = json!("keys spread over the hash slots");
        uncovered["cases"] = json!([]);
        uncovered["absent"] = json!("longer probe chains; no case: the share was full");
        let both = read(report(json!([property.clone(), uncovered])));
        let table = properties_table(&serde_json::from_value(both["report"].clone()).unwrap());
        assert_eq!(&table[table.len() - 2..], ["", "- keys spread over the hash slots: no case measures the path when this property is absent."], "{table:?}");
        std::fs::remove_dir_all(root).unwrap();
    }
}
