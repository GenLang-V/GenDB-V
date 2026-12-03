//! The reader of one subject's step records (module documentation of `output::generalization`): its versions, its
//! cases with their baselines, profiles and each version's measurement, its reports, its noise, its spend and the
//! step's status (the step record's once every session closed; else, or when that record was set by an earlier rule of
//! the step than the current `generalization::score::STEP_RULE`, computed now by `generalization::score::status` from
//! the facts rebuilt here, the recorded status kept beside it). Records only: nothing is measured, and nothing is
//! written.

use super::SubjectPlace;
use crate::controller::layout::{INCUMBENT_ITERATION, RunLayout};
use crate::controller::{LedgerState, Money, Trial};
use crate::engine::tree::{ROOT_VERSION, VersionTree, version_number};
use crate::evaluation::cell::{CellStatus, TargetedCell};
use crate::evaluation::score::Aggregate;
use crate::generalization::case_set::{CASES_DIRECTORY, HeldCase, check_view};
use crate::generalization::measurements::{RecordedAt, STEP_FIELD, case_timing};
use crate::generalization::profiles::view_of;
use crate::generalization::records::StepFiles;
use crate::generalization::score;
use crate::output::{iteration_evaluation, read_json};
use crate::prompts::data_sections::format::plain;
use crate::workload_folder::data::data_profile::PROFILE_FILE;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// One version of the subject as its records name it.
#[derive(Clone, Debug)]
pub(super) struct RecordedVersion {
    pub(super) number: u32,
    pub(super) label: String,
    /// Where its measurements on cases are (`records::StepFiles::measurement`).
    pub(super) records: PathBuf,
    /// The session iteration it was submitted as (`None`: the engine's E0).
    pub(super) iteration: Option<u32>,
    /// Its step record (its evaluation's `step`; `Null` for E0 and for format 1).
    pub(super) step: Value,
    /// Its measurements on the given datasets (E0's: its race against itself there; none in older records).
    pub(super) given: Vec<Value>,
}

/// One cell's baselines on a case (its check record), and a version's time there.
#[derive(Clone, Debug)]
pub(super) struct Baseline {
    pub(super) template: String,
    pub(super) binding: String,
    pub(super) workers: usize,
    pub(super) duckdb_ns: Option<u64>,
    pub(super) umbra_ns: Option<u64>,
    /// Umbra's state at the cell where it gave no time (`crashed`, `failed`, `unfinished`, `not_run`, `rows_differ
    /// (...)`; the target is then DuckDB's); `None` where it timed the cell or where the record names none.
    pub(super) umbra_untimed: Option<String>,
    pub(super) target_ns: u64,
}

impl Baseline {
    /// The cell of a version here: its state and the hot calls its time was taken from, where recorded.
    pub(super) fn with(&self, cell: CellStatus, hot_calls: Option<u32>) -> TargetedCell {
        TargetedCell { template: self.template.clone(), binding: self.binding.clone(), workers: self.workers, cell, target_ns: self.target_ns, duckdb_ns: self.duckdb_ns, umbra_ns: self.umbra_ns,
            hot_calls }
    }
}

/// One case of the subject's registry as its folder and the versions' measurements record it.
#[derive(Clone, Debug)]
pub(super) struct CaseRecord {
    pub(super) entry: HeldCase,
    pub(super) folder: PathBuf,
    pub(super) definition: Value,
    pub(super) build: Value,
    pub(super) baselines: Vec<Baseline>,
    /// Its data profile's view (`profiles::view_of`), when recorded.
    pub(super) profile: Option<Value>,
    pub(super) released: bool,
    /// Each version's measurement record on it, by version number.
    pub(super) measurements: BTreeMap<u32, Value>,
}

/// A report as GenDB read it at a submission's freeze.
#[derive(Clone, Debug)]
pub(super) struct ReportCopy {
    pub(super) iteration: u32,
    pub(super) file: PathBuf,
    pub(super) record: Value,
}

/// The provider-reported spend of the subject's sessions, counted as each ledger counts it.
#[derive(Clone, Debug, Default)]
pub(super) struct Spend {
    pub(super) spent: Money,
    pub(super) calls: usize,
    /// Calls whose usage is not settled yet (in flight).
    pub(super) unsettled: usize,
    pub(super) budget: Option<Money>,
    /// Whose budget it is: a session's or the run's.
    pub(super) budget_of: &'static str,
}

/// One subject's step as its records hold it ([`read`]).
#[derive(Clone, Debug)]
pub struct StepRecords {
    pub(super) place: SubjectPlace,
    pub(super) name: String,
    pub(super) scored: bool,
    pub(super) aggregate: Aggregate,
    pub(super) limits: Value,
    pub(super) call_limit_ns: u64,
    pub(super) versions: Vec<RecordedVersion>,
    pub(super) status: Value,
    /// Every session has closed (the status is the step record's), with the last session's close reason.
    pub(super) closed: Option<String>,
    /// The step record's status at the close when an earlier rule set it: `status` is then computed now by the current
    /// rule.
    pub(super) recorded_status: Option<Value>,
    pub(super) noise: Value,
    pub(super) cases: Vec<CaseRecord>,
    pub(super) reports: Vec<ReportCopy>,
    pub(super) given_profile: Option<Value>,
    pub(super) spend: Spend,
}

/// The step record of `subject`, its format 1 subject key read as `subject`.
fn step_record(subject: &Path) -> Option<Value> {
    let mut step = read_json(&StepFiles::of(subject).step())?;
    if step.get("subject").is_none() && step.get("query").is_some() {
        step["subject"] = step["query"].clone();
    }
    Some(step)
}

/// The versions of the subject (module documentation).
fn versions(place: &SubjectPlace) -> Vec<RecordedVersion> {
    let step_of = |dir: &Path| iteration_evaluation(dir).get(STEP_FIELD).cloned().unwrap_or(Value::Null);
    if !place.is_engine() {
        let files = StepFiles::of(&place.subject);
        return files
            .iterations()
            .into_iter()
            .filter(|&n| n == INCUMBENT_ITERATION || iteration_evaluation(&files.iteration(n))["eligible"] == true)
            .map(|n| RecordedVersion { number: n, label: format!("{n:04}"), records: files.iteration(n), iteration: Some(n), step: step_of(&files.iteration(n)),
                given: StepFiles::given_measurements(&files.iteration(n)).into_values().collect() })
            .collect();
    }
    let tree = VersionTree::read(&place.subject).unwrap_or_default();
    tree.versions()
        .filter_map(|node| {
            let number = u32::try_from(version_number(&node.id)?).ok()?;
            if node.id == ROOT_VERSION {
                let records = StepFiles::of(&place.subject).incumbent_records();
                return Some(RecordedVersion { number, label: node.id.clone(), given: StepFiles::given_measurements(&records).into_values().collect(), records, iteration: None, step: Value::Null });
            }
            let records = RunLayout::new(&place.engine_session(node.session.as_ref()?)).iteration(node.iteration?);
            Some(RecordedVersion { number, label: node.id.clone(), step: step_of(&records), given: vec![], records, iteration: node.iteration })
        })
        .collect()
}

/// A check record's cells as baselines, of the statements `only` (`None`: every statement).
fn baselines(check: &Value, only: Option<&str>) -> Vec<Baseline> {
    check_view(check)["cells"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|c| only.is_none_or(|q| c["query"] == q))
        .filter_map(|c| {
            Some(Baseline { template: plain(&c["query"]), binding: c["binding"].as_str()?.to_string(), workers: usize::try_from(c["workers"].as_u64()?).ok()?,
                duckdb_ns: c["duckdb_ns"].as_u64(), umbra_ns: c["umbra_ns"].as_u64().filter(|_| c["umbra_status"] == "timed"),
                umbra_untimed: c["umbra_status"].as_str().filter(|s| *s != "timed").map(str::to_string), target_ns: c["target_ns"].as_u64()? })
        })
        .collect()
}

/// The subject's cases (its registry, retired ones included), each read from its folder under the run.
fn cases(place: &SubjectPlace, name: &str, versions: &[RecordedVersion]) -> Result<Vec<CaseRecord>, String> {
    let only = place.is_query_session().then_some(name);
    let entries = StepFiles::of(&place.subject).holdings().all()?;
    Ok(entries
        .into_iter()
        .map(|entry| {
            let folder = place.case_folder(&entry.folder);
            let check = read_json(&folder.join("check-case.json")).unwrap_or(Value::Null);
            let profile = Some(folder.join(PROFILE_FILE)).filter(|f| f.is_file()).map(|f| view_of(&f, &[]));
            // Each version's timing there: its own measurement, else its side of a race in which it was the head
            // (`measurements::case_timing`).
            let recorded: Vec<RecordedAt<'_>> = versions.iter().map(|v| (v.number, v.label.as_str(), v.records.as_path())).collect();
            let measurements = versions.iter().filter_map(|v| case_timing(&recorded, &entry.name, v.number).map(|m| (v.number, m))).collect();
            CaseRecord {
                definition: read_json(&folder.join("case.json")).unwrap_or(Value::Null),
                build: read_json(&folder.join("build.json")).unwrap_or(Value::Null),
                baselines: baselines(&check, only),
                released: folder.join("released.json").is_file(),
                profile,
                measurements,
                folder,
                entry,
            }
        })
        .collect())
}

/// Every report read at a submission's freeze, in session order then iteration order.
fn reports(place: &SubjectPlace) -> Vec<ReportCopy> {
    place
        .sessions()
        .iter()
        .flat_map(|session| {
            let files = StepFiles::of(session);
            files.iterations().into_iter().filter_map(move |n| files.report_record(n).map(|record| ReportCopy { iteration: n, file: files.report(n), record }))
        })
        .collect()
}

/// The spend of the subject's sessions (counted per ledger as `controller::ledger::LedgerState::counted_usage` counts
/// it), and the budget: a template session's own, the engine run's.
fn spend(place: &SubjectPlace, request: &Value) -> Spend {
    let mut spend = Spend { budget_of: if place.is_engine() { "run" } else { "session" }, ..Spend::default() };
    for session in place.sessions() {
        let file = RunLayout::new(&session).ledger();
        let Some(ledger) = read_json(&file).and_then(|v| serde_json::from_value::<LedgerState>(v).ok()) else { continue };
        for (call, counted) in ledger.calls.iter().zip(ledger.counted_usage()) {
            spend.calls += 1;
            match counted.cost {
                Some(cost) => spend.spent = spend.spent.checked_sum(cost).unwrap_or(Money::UNSET),
                None if !call.usage_in_resumed_session => spend.unsettled += 1,
                None => {}
            }
        }
        if !place.is_engine() {
            spend.budget = Some(ledger.limits.max_cost_usd).filter(|b| !b.is_unset());
        }
    }
    if place.is_engine() {
        spend.budget = request["engine"]["limits"]["max_cost_usd"].as_str().and_then(|b| Money::parse(b).ok()).filter(|b| !b.is_unset());
    }
    spend
}

/// Every session's close reason when all have closed (the last session's), else `None`.
fn closed(place: &SubjectPlace) -> Option<String> {
    let reasons: Vec<Option<String>> = place
        .sessions()
        .iter()
        .map(|s| read_json(&RunLayout::new(s).ledger()).and_then(|l| l["closed"].is_object().then(|| plain(&l["closed"]["reason"]))))
        .collect();
    if reasons.is_empty() || reasons.iter().any(Option::is_none) { None } else { reasons.last().cloned().flatten() }
}

/// The step's facts rebuilt from the records, as `step_role` gives them to `score::status`: the versions with their step
/// records, every held case with its baselines and each version's measurement, the noise, the limits, the aggregate and
/// the reports of the latest session.
fn rebuilt_facts(records: &StepRecords, latest_session: &Path) -> Value {
    let versions: Vec<Value> = records.versions.iter().map(|v| {
        let mut view = json!({"number":v.number,"label":v.label,"iteration":v.iteration.filter(|_| v.records.starts_with(latest_session)),"step":v.step});
        // Its races against E0 at the session's close (`measurements::information_at_close`).
        if let Some(information) = read_json(&StepFiles::information(&v.records)) {
            view["information"] = information;
        }
        if v.number == INCUMBENT_ITERATION {
            view["given"] = json!(v.given);
        }
        view
    }).collect();
    let members: Vec<Value> = records
        .cases
        .iter()
        .filter(|c| c.entry.retired.is_none())
        .map(|c| {
            let cells: Vec<Value> = c.baselines.iter().map(|b| json!({"query":b.template,"binding":b.binding,"workers":b.workers,"target_ns":b.target_ns,"duckdb_ns":b.duckdb_ns,"umbra_ns":b.umbra_ns})).collect();
            json!({"name":c.entry.name,"cells":cells,"timings":c.measurements.iter().map(|(n, m)| (n.to_string(), m.clone())).collect::<serde_json::Map<_, _>>()})
        })
        .collect();
    let reports: serde_json::Map<String, Value> = records
        .reports
        .iter()
        .filter(|r| r.file.starts_with(latest_session))
        .map(|r| (r.iteration.to_string(), json!({"status":r.record["status"],"open":r.record["open"],"fixed":r.record["fixed"],"blocked":r.record["blocked"],"beyond_cases":r.record["beyond_cases"],
            "properties":r.record["properties"],"coverage":r.record["coverage"],"error":r.record["error"],"file":r.file})))
        .collect();
    json!({"cases":{"step":true,"scored":true,"aggregate":records.aggregate,"limits":records.limits,"versions":versions,"members":members,"reports":reports,
        "noise":{"interval":records.noise["interval"],"given_interval":records.noise["given"]["interval"],"observed_ratio":records.noise["observed_ratio"],"cells":records.noise["cells"]}}})
}

#[cfg(test)]
impl StepRecords {
    /// Empty records of a subject under `aggregate` and the call limit `call_limit_ns` (tests of the pages' tables).
    pub(super) fn for_tests(aggregate: Aggregate, call_limit_ns: u64) -> StepRecords {
        StepRecords { place: SubjectPlace { run: PathBuf::new(), subject: PathBuf::new() }, name: "Q".into(), scored: true, aggregate, limits: Value::Null, call_limit_ns, versions: vec![],
            status: Value::Null, closed: None, recorded_status: None, noise: Value::Null, cases: vec![], reports: vec![], given_profile: None, spend: Spend::default() }
    }
}

/// Read one subject's step records (module documentation); `Err` only when its registry cannot be read.
pub fn read(place: &SubjectPlace) -> Result<StepRecords, String> {
    let request = read_json(&place.run.join("request.json")).unwrap_or(Value::Null);
    let step = step_record(&place.subject);
    let name = step.as_ref().and_then(|s| s["subject"].as_str().map(str::to_string)).unwrap_or_else(|| default_name(place, &request));
    let versions = versions(place);
    let aggregate = versions.iter().find_map(|v| serde_json::from_value::<Aggregate>(v.step["aggregate"].clone()).ok())
        .unwrap_or(if place.is_engine() { Aggregate::Total } else { Aggregate::Geometric });
    let limits = json!({"data_bytes":request["cases"]["data_bytes"],"disk_bytes":request["cases"]["disk_bytes"],"call_limit_seconds":request["cases"]["call_limit_seconds"]});
    let call_limit_ns = request["cases"]["call_limit_seconds"].as_u64().unwrap_or(0).saturating_mul(1_000_000_000);
    let scored = step.as_ref().and_then(|s| s["scored"].as_bool()).unwrap_or(!place.is_storage_session());
    let cases = cases(place, &name, &versions)?;
    let mut records = StepRecords {
        name,
        scored,
        aggregate,
        limits,
        call_limit_ns,
        status: Value::Null,
        recorded_status: None,
        closed: closed(place),
        noise: read_json(&StepFiles::of(&place.subject).noise()).unwrap_or(Value::Null),
        cases,
        reports: reports(place),
        given_profile: given_profile(&place.run),
        spend: spend(place, &request),
        versions,
        place: place.clone(),
    };
    let computed = |records: &StepRecords| {
        let latest = place.sessions().last().cloned().unwrap_or_else(|| place.subject.clone());
        let trials: Vec<Trial> = read_json(&RunLayout::new(&latest).ledger()).and_then(|l| serde_json::from_value::<LedgerState>(l).ok()).map(|l| l.competing_trials()).unwrap_or_default();
        score::status(&rebuilt_facts(records, &latest), &trials)
    };
    records.status = match (&step, &records.closed) {
        (Some(step), Some(_)) if records.scored && by_an_earlier_rule(&step["status"]) => {
            records.recorded_status = Some(step["status"].clone());
            computed(&records)
        }
        (Some(step), Some(_)) => step["status"].clone(),
        _ if records.scored => computed(&records),
        (Some(step), None) => step["status"].clone(),
        (None, _) => Value::Null,
    };
    Ok(records)
}

/// Whether a step record's status of the current format (its comparisons in one window; format 1 has none) was set by
/// an earlier rule than the current one (`score::STEP_RULE`): its records are then judged again by the current rule.
fn by_an_earlier_rule(status: &Value) -> bool {
    status["kind"] == score::STEP_OBJECTIVE && status["comparisons"].is_array() && status["rule"] != score::STEP_RULE
}

/// The subject's name when no step record names it: a query session's query (`queries[].name`), else its directory.
fn default_name(place: &SubjectPlace, request: &Value) -> String {
    let index = place.subject.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_prefix("query-")).and_then(|n| n.parse::<usize>().ok());
    match index.and_then(|i| request["queries"][i]["name"].as_str()) {
        Some(name) => name.to_string(),
        None => place.shown(&place.subject),
    }
}

/// The view of the run's given data profile (the first `given-*.json` under `<run>/generalization/profiles/`).
fn given_profile(run: &Path) -> Option<Value> {
    let dir = run.join(CASES_DIRECTORY).parent().map(|g| g.join("profiles"))?;
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir).into_iter().flatten().flatten().map(|e| e.path())
        .filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("given-") && n.ends_with(".json"))).collect();
    files.sort();
    files.first().map(|f| view_of(f, &[]))
}

/// The offline re-judge of recorded sessions under the current order and success (no timing, files
/// read only): `GENDB_REJUDGE_RUNS` names a file with one step run directory per line. Per query session, one line per
/// recorded comparison (the recorded decision and rule beside the current order's, the cliff cells of both sides, the
/// ratio, whether the noise was measured then and whether the current rule needs it, and the race windows in seconds:
/// what an A/A race of the head on the same datasets costs about) and one summary line: the selected version recorded
/// (by the recorded decisions) and by the current order (every comparison judged again under its recorded interval; a
/// ratio that needs the noise where the record has none keeps the head, as GenDB does until it measures it), each with
/// its two-part success computed now and its cliff cells named.
#[cfg(test)]
mod rejudge {
    use super::*;
    use crate::evaluation::noise::NoiseInterval;

    /// The cliff cells of a success record as one line: `case binding wN state (target ms)`.
    fn named(success: &Value) -> String {
        let cells: Vec<String> = success["no_cliff"]["list"].as_array().into_iter().flatten().map(|c| {
            let state = match c["cell"]["status"].as_str() {
                Some("finished") => format!("{:.1} ms", c["cell"]["median_ns"].as_f64().unwrap_or(0.0) / 1e6),
                Some("above_bound") => format!("above {} s", c["cell"]["bound_ns"].as_f64().unwrap_or(0.0) / 1e9),
                other => other.unwrap_or("?").to_string(),
            };
            format!("{} {} w{} {state} (target {:.1} ms)", plain(&c["dataset"]), plain(&c["binding"]), plain(&c["workers"]), c["target_ns"].as_f64().unwrap_or(0.0) / 1e6)
        }).collect();
        if cells.is_empty() { "none".to_string() } else { cells.join("; ") }
    }

    fn parts(success: &Value) -> String {
        let yes = |v: &Value| if *v == true { "yes" } else { "no" };
        let measured = if success["no_cliff"]["measured"] == false { " (not measured)" } else { "" };
        format!("success {} = no very bad test {}{measured} ({} cliff cells) + fast {}", yes(&success["met"]), yes(&success["no_cliff"]["met"]), plain(&success["no_cliff"]["cliff_cells"]), yes(&success["fast"]["met"]))
    }

    #[test]
    #[ignore = "re-judges recorded sessions under the current cliff order: GENDB_REJUDGE_RUNS=<file of run directories>; -- --ignored --nocapture"]
    fn rejudge_recorded_sessions_under_the_cliff_order() {
        let list = std::fs::read_to_string(std::env::var("GENDB_REJUDGE_RUNS").expect("GENDB_REJUDGE_RUNS")).unwrap();
        for run in list.lines().map(str::trim).filter(|l| !l.is_empty()) {
            for place in super::super::subjects(Path::new(run)).into_iter().filter(|p| p.is_query_session()) {
                let records = read(&place).unwrap();
                let latest = place.sessions().last().cloned().unwrap_or_else(|| place.subject.clone());
                let trials: Vec<Trial> = read_json(&RunLayout::new(&latest).ledger()).and_then(|l| serde_json::from_value::<LedgerState>(l).ok()).map(|l| l.competing_trials()).unwrap_or_default();
                let recorded = records.recorded_status.clone().unwrap_or_else(|| records.status.clone());
                let mut judged = records.clone();
                for version in judged.versions.iter_mut().filter(|v| v.step["datasets"].is_array()) {
                    let step = &version.step;
                    let interval: Option<NoiseInterval> = serde_json::from_value(step["noise_interval"].clone()).ok();
                    let Ok(now) = score::compare(step, interval.as_ref()) else {
                        println!("{run}\t{}\tcomparison {}\tunreadable", records.name, version.number);
                        continue;
                    };
                    let windows: f64 = step["datasets"].as_array().into_iter().flatten().filter_map(|d| Some(d["window"]["end_unix_ms"].as_f64()? - d["window"]["start_unix_ms"].as_f64()?)).sum::<f64>() / 1e3;
                    // The earlier band rule needed the noise for as many finished cells and passed tests with a ratio in [edge, 1).
                    let old_needed = now.scores.as_ref().zip(now.tests).zip(now.ratio).is_some_and(|(((h, c), (ht, ct)), r)| {
                        let edge = score::noise_band(step["datasets"].as_array().map_or(0, |d| d.iter().filter(|d| !score::is_given(d)).count())).low;
                        h.total.finished == c.total.finished && ht.passed == ct.passed && (edge..1.0).contains(&r)
                    });
                    let cliffs = now.scores.as_ref().map_or("-".to_string(), |(h, c)| format!("{} / {}", h.cliff_cells, c.cliff_cells));
                    // The current rule needs the noise where, without an interval, the ratio lies from 1 to the band's upper edge.
                    let needed_now = score::compare(step, None).is_ok_and(|d| d.needs_noise);
                    println!("{run}\t{}\tcomparison {} against {}\trecorded {} by {}\tnow {} by {}{}\tcliff cells {cliffs}\tratio {}\tnoise then {}\tnoise needed by the earlier band rule {old_needed}, by the current rule {}\trace windows {windows:.0} s",
                        records.name, version.number, step["head"], step["decision"]["replaces_head"], plain(&step["decision"]["rule"]), now.replaces_head, now.rule,
                        if now.needs_noise { " (the noise is needed and was not measured then: the head stays)" } else { "" }, now.ratio.map_or("-".to_string(), |r| format!("{r:.4}")),
                        step["noise"]["source"].as_str().unwrap_or(if interval.is_some() { "measured" } else { "-" }), needed_now);
                    version.step["decision"] = now.view();
                }
                let now = score::status(&rebuilt_facts(&judged, &latest), &trials);
                let selected = |status: &Value| status["selected_iteration"].as_u64().map_or("none".to_string(), |n| format!("{n}"));
                println!("{run}\t{}\tSUMMARY\trecorded selected {} (recorded status {})\tnow selected {}{}\trecorded selected judged now: {}; cliff cells: {}\tnow selected: {}; cliff cells: {}",
                    records.name, selected(&recorded), plain(&recorded["status"]), selected(&now), if selected(&now) == selected(&recorded) { " (same)" } else { " (DIFFERS)" },
                    parts(&records.status["success"]), named(&records.status["success"]), parts(&now["success"]), named(&now["success"]));
            }
        }
    }
}
