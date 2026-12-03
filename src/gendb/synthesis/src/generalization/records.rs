//! Where the step's records are, the step record at a session's close, and the reader of a subject's records.
//!
//! The places are the same for every record format, so records of the first format are read by the same code:
//!
//! ```text
//! <subject>/generalization/            (template kind: the query session; engine kind: the run's engine directory)
//!   cases.json                         the registry (case_set::Holdings)
//!   noise.json, noise-timing*/         the noise interval and the A/A races it was measured from (race.json, evidence)
//!   step.json                          the step's record at the latest close
//!   incumbent/                         E0's records when E0 is no iteration of a session (engine kind)
//! <session>/iterations/NNNN/           (a submission's records; the template kind's 0000 is E0)
//!   cases/<case>.json, cases/<case>/   the version's measurement on a held case, and its evidence (its race.json)
//!   given-data/<dataset>.json          E0's measurement on a given dataset: its own evaluation's cells (template kind), or
//!                                      side A of its first race against itself there
//!   given/, given-e0/                  a submission's race on the given data against the head, and against E0 (the
//!                                      selected version's at the session's close; in older records at each
//!                                      replacement)
//!   given-<name>/, given-e0-<name>/    the same on another given dataset (engine kind: another counted workload)
//!   information-against-incumbent.json the selected version's races against E0 at the session's close (`measurements::
//!                                      information_at_close`)
//!   weakness-report.json               the report read at the submission's freeze
//! ```
//!
//! A version's records are where its `subject::Version::records` names them (template kind: its iteration; engine
//! kind: the iteration of the submission that became it, or E0's `incumbent/`). A submission's comparison with the head
//! is in its evaluation (`measurements::STEP_FIELD`). Records of format 1 are read too: a measurement of
//! format 1 holds a version timed alone (`cells` with `median_ns`), its noise record the two timings of E0, its
//! `step.json` names the subject `query`. Other places (for example `generalization/measurements/<version>/
//! <dataset>.json`, `generalization/reports/`) would be a change of [`StepFiles`] alone. The reader ([`read`]) opens
//! files read-only.

use super::case_set::{HeldCase, Holdings};
#[cfg(test)]
use super::score;
use super::score::GIVEN;
use crate::controller::layout::{INCUMBENT_ITERATION, RunLayout};
use crate::controller::records::{read_json, write_json_atomic};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A subject's step directory under its own directory.
pub const SUBJECT_DIRECTORY: &str = "generalization";
pub const NOISE_FILE: &str = "noise.json";
const NOISE_TIMING_DIRECTORY: &str = "noise-timing";
/// A submission's races on the given data: against the head, and against E0.
const GIVEN_RACE: &str = "given";
const GIVEN_RACE_AGAINST_E0: &str = "given-e0";
pub const STEP_FILE: &str = "step.json";
/// A version's measurements on the held cases (`<version>/cases/`), and its copy of the report.
const VERSION_CASES: &str = "cases";
/// E0's measurements on the given datasets (`<version>/given-data/`).
const VERSION_GIVEN: &str = "given-data";
/// The selected version's information against E0 at the session's close (`<version>/information-against-incumbent.json`).
const VERSION_INFORMATION: &str = "information-against-incumbent.json";
/// E0's records when it is no iteration of a session (engine kind).
const INCUMBENT_DIRECTORY: &str = "incumbent";
pub const VERSION_REPORT: &str = "weakness-report.json";

/// The step's files of one subject and its current session (module documentation).
#[derive(Clone, Debug)]
pub struct StepFiles {
    subject: PathBuf,
    session: RunLayout,
}

impl StepFiles {
    /// The files of the subject whose records are under `subject` and whose session is itself (template kind).
    pub fn of(subject: &Path) -> StepFiles {
        StepFiles::of_session(subject, subject)
    }

    /// The files of the subject under `subject` in its session `session` (engine kind: the run's engine directory and
    /// one of its sessions).
    pub fn of_session(subject: &Path, session: &Path) -> StepFiles {
        StepFiles { subject: subject.to_path_buf(), session: RunLayout::new(session) }
    }

    /// The subject's own directory (template kind: its session directory; engine kind: the run's engine directory).
    pub fn subject_dir(&self) -> PathBuf {
        self.subject.clone()
    }

    pub fn dir(&self) -> PathBuf {
        self.subject.join(SUBJECT_DIRECTORY)
    }

    /// The subject's registry.
    pub fn holdings(&self) -> Holdings {
        Holdings::at(&self.dir())
    }

    pub fn noise(&self) -> PathBuf {
        self.dir().join(NOISE_FILE)
    }

    /// The evidence of E0's A/A race on the given data (its record `race.json` inside).
    pub fn noise_timing(&self) -> PathBuf {
        self.dir().join(NOISE_TIMING_DIRECTORY)
    }

    pub fn step(&self) -> PathBuf {
        self.dir().join(STEP_FILE)
    }

    /// E0's records when it is no iteration of a session (engine kind).
    pub fn incumbent_records(&self) -> PathBuf {
        self.dir().join(INCUMBENT_DIRECTORY)
    }

    /// The session's iterations with a record directory, ascending.
    pub fn iterations(&self) -> Vec<u32> {
        let mut found: Vec<u32> = std::fs::read_dir(self.session.iterations()).into_iter().flatten().flatten().filter_map(|e| e.file_name().to_str().and_then(|n| n.parse().ok())).collect();
        found.sort_unstable();
        found
    }

    /// The records directory of the session's iteration `iteration`.
    pub fn iteration(&self, iteration: u32) -> PathBuf {
        self.session.iteration(iteration)
    }

    /// The evidence directory of the measurement on the case `case` of the version whose records are `records`; its
    /// record is the same path with `.json`.
    pub fn measurement(records: &Path, case: &str) -> PathBuf {
        records.join(VERSION_CASES).join(case)
    }

    pub fn measurement_record(records: &Path, case: &str) -> Option<Value> {
        read_json(&Self::measurement(records, case).with_extension("json")).ok()
    }

    /// The record of the measurement on the given dataset `dataset` of the version whose records are `records` (E0's:
    /// its own evaluation's cells, or side A of its first race against itself there, `measurements`).
    pub fn given_measurement(records: &Path, dataset: &str) -> PathBuf {
        records.join(VERSION_GIVEN).join(format!("{dataset}.json"))
    }

    /// Every measurement on a given dataset recorded under `records`, by dataset name.
    pub fn given_measurements(records: &Path) -> BTreeMap<String, Value> {
        let mut found = BTreeMap::new();
        for entry in std::fs::read_dir(records.join(VERSION_GIVEN)).into_iter().flatten().flatten() {
            let path = entry.path();
            let Some(name) = path.extension().filter(|e| *e == "json").and(path.file_stem()).and_then(|n| n.to_str()) else { continue };
            if let Ok(record) = read_json::<Value>(&path) {
                found.insert(name.to_string(), record);
            }
        }
        found
    }

    /// The evidence directory of a submission's race on the given dataset `dataset` (its record `race.json` inside),
    /// the submission's records being `records`: against the head, or against E0 (`against_e0`).
    pub fn given_race(records: &Path, dataset: &str, against_e0: bool) -> PathBuf {
        let base = if against_e0 { GIVEN_RACE_AGAINST_E0 } else { GIVEN_RACE };
        if dataset == GIVEN { records.join(base) } else { records.join(format!("{base}-{dataset}")) }
    }

    /// The record of the information against E0 at the session's close of the version whose records are `records`
    /// (`measurements::information_at_close`).
    pub fn information(records: &Path) -> PathBuf {
        records.join(VERSION_INFORMATION)
    }

    /// The session's copy of the report of iteration `iteration`.
    pub fn report(&self, iteration: u32) -> PathBuf {
        self.session.iteration(iteration).join(VERSION_REPORT)
    }

    pub fn report_record(&self, iteration: u32) -> Option<Value> {
        read_json(&self.report(iteration)).ok()
    }
}

/// The version of a frozen directory of the session's author loop (`<subject>/iterations/NNNN/frozen`).
pub fn frozen_version(frozen_dir: &Path) -> Option<u32> {
    frozen_dir.parent()?.file_name()?.to_str()?.parse().ok()
}

/// The step's record at the session's close (`step.json`): the session's `status` (the step's where its
/// score decides: the head and its chain, every submission's comparison, both conditions, the information against the
/// incumbent, the report and its coverage counts; else the kind's
/// objective, with the latest report beside it), the noise interval, and per held case its note, size and generator
/// measurements with the totals per worker count (sums of the cells' medians, ns) of DuckDB, Umbra, the faster
/// baseline, E0 and the selected version (each version's own measurement on the case); the retired cases. `context`
/// holds the step's facts now (`context["cases"]`), `subject` the subject's name. Returns its digest; a write failure
/// is in the digest, never failing the close.
pub fn write_step(files: &StepFiles, subject: &str, context: &Value, status: &Value, retired: &[HeldCase]) -> Value {
    let facts = &context["cases"];
    let selected = status["selected_iteration"].as_u64();
    let latest_report = facts["reports"].as_object().and_then(|r| r.iter().max_by_key(|(v, _)| v.parse::<u64>().unwrap_or(0)).map(|(_, r)| r.clone()));
    let total = |cells: &Value, field: &str, workers: u64| -> Option<u64> {
        cells.as_array()?.iter().filter(|c| c["workers"].as_u64() == Some(workers)).map(|c| c[field].as_u64()).sum::<Option<u64>>()
    };
    // A version's cells hold their states (`evaluation::cell::TargetedCell`): the median of a finished cell.
    let medians = |cells: &Value, workers: u64| -> Option<u64> {
        cells.as_array()?.iter().filter(|c| c["workers"].as_u64() == Some(workers)).map(|c| (c["cell"]["status"] == "finished").then(|| c["cell"]["median_ns"].as_u64()).flatten()).sum::<Option<u64>>()
    };
    let cases: Vec<Value> = facts["members"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|m| {
            let mut workers: Vec<u64> = m["cells"].as_array().into_iter().flatten().filter_map(|c| c["workers"].as_u64()).collect();
            workers.sort_unstable();
            workers.dedup();
            let version = |number: Option<u64>, w: u64| number.and_then(|i| {
                let timing = &m["timings"][i.to_string()];
                (timing["status"] == "timed").then(|| medians(&timing["cells"], w)).flatten()
            });
            let totals: Vec<Value> = workers
                .iter()
                .map(|&w| json!({"workers":w,"duckdb_ns":total(&m["cells"], "duckdb_ns", w),"umbra_ns":total(&m["cells"], "umbra_ns", w),
                    "faster_baseline_ns":total(&m["cells"], "target_ns", w),"incumbent_ns":version(Some(u64::from(INCUMBENT_ITERATION)), w),"selected_ns":version(selected, w)}))
                .collect();
            json!({"name":m["name"],"folder":m["folder"],"note":m["note"],"data_bytes":m["data_bytes"],"generator":m["generator"],"totals":totals})
        })
        .collect();
    let record = json!({"format_version":2,"subject":subject,"scored":facts["scored"],"status":status,"report":latest_report,"cases":cases,"retired":retired.iter().map(|c| json!({"name":c.name,"retired":c.retired})).collect::<Vec<_>>(),
        "limits":facts["limits"],"disk":facts["disk"],
        "meaning":"the step of robust code synthesis at the session's close: the selected version (the head: every submission was timed against the head of its time in one window, and replaced it by more finished cells, else by more passed success tests in that race, else by a G lower beyond the noise) and both conditions (one test, on the cases and on the given data: every cell finished, and at every worker count the kind's aggregate over the cells below 1, so it beats both systems there), the selected version against the incumbent on the given data in one window as information (it decides nothing), the selected version's report (a later report of another version apart), and per case the totals of DuckDB, Umbra, the incumbent and the selected version on the same case data. Cases are a sample chosen by the agent; robustness is measured, not proved"});
    let file = files.step();
    match std::fs::create_dir_all(files.dir()).map_err(|e| e.to_string()).and_then(|()| write_json_atomic(&file, &record).map_err(|e| e.to_string())) {
        Ok(()) => json!({"record":file,"status":status["status"],"selected_iteration":selected,"success":status["success"]["met"],"open_weaknesses":status["open_weaknesses"],
            "coverage":status["coverage"]["counts"]}),
        Err(error) => json!({"record":file,"error":error.to_string()}),
    }
}

/// A subject's step records as read from its directory.
#[derive(Clone, Debug, Default)]
pub struct StepRecords {
    /// The registry: every entry, retired ones included.
    pub cases: Vec<HeldCase>,
    pub noise: Option<Value>,
    pub step: Option<Value>,
    /// The reports read at each submission's freeze, by version.
    pub reports: BTreeMap<u32, Value>,
    /// Each version's measurement on each registered case, by (version, case).
    pub measurements: BTreeMap<(u32, String), Value>,
}

/// Read the step records of the subject under `subject` (module documentation), read-only; an unreadable registry is
/// an error, every other missing record is absent. A step record of format 1 names its subject `query`: it is read as
/// `subject` too.
pub fn read(subject: &Path) -> Result<StepRecords, String> {
    let files = StepFiles::of(subject);
    let cases = files.holdings().all()?;
    let step = read_json::<Value>(&files.step()).ok().map(|mut step| {
        if step.get("subject").is_none() && step.get("query").is_some() {
            step["subject"] = step["query"].clone();
        }
        step
    });
    let mut records = StepRecords { noise: read_json(&files.noise()).ok(), step, ..StepRecords::default() };
    for version in files.iterations() {
        if let Some(report) = files.report_record(version) {
            records.reports.insert(version, report);
        }
        for case in &cases {
            if let Some(measurement) = StepFiles::measurement_record(&files.iteration(version), &case.name) {
                records.measurements.insert((version, case.name.clone()), measurement);
            }
        }
    }
    records.cases = cases;
    Ok(records)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The record folder of a run of the step fixture (`GENDB_STEP_RECORDS`: a folder holding `cases.json`,
    /// `noise.json`, `step.json` and `weakness-report.json` as that run wrote them, for example a copy of its
    /// evidence) placed as a session's records into scratch, then read by [`read`]: the held case,
    /// the noise interval, the step's selection and the report are the run's, and nothing is written.
    #[test]
    #[ignore = "reads a copy of a step's record folder: GENDB_STEP_RECORDS=<dir>; -- --ignored"]
    fn the_reader_reads_the_records_of_a_step_run() {
        let source = PathBuf::from(std::env::var("GENDB_STEP_RECORDS").expect("GENDB_STEP_RECORDS"));
        let session = crate::controller::test_support::scratch_root("step-records").join("queries/query-0000");
        let files = StepFiles::of(&session);
        std::fs::create_dir_all(files.dir()).unwrap();
        std::fs::create_dir_all(files.iteration(1)).unwrap();
        for (name, to) in [("cases.json", files.holdings().file()), ("noise.json", files.noise()), ("step.json", files.step()), ("weakness-report.json", files.report(1))] {
            std::fs::copy(source.join(name), &to).unwrap();
        }
        let before: Vec<(PathBuf, Vec<u8>)> = [files.holdings().file(), files.noise(), files.step(), files.report(1)].into_iter().map(|f| (f.clone(), std::fs::read(&f).unwrap())).collect();
        let records = read(&session).unwrap();
        assert_eq!(records.cases.iter().map(|c| (c.name.as_str(), c.retired.is_none())).collect::<Vec<_>>(), [("bursts", true)]);
        let noise = records.noise.as_ref().unwrap();
        assert!(noise["interval"]["low"].as_f64().unwrap() <= 1.0 && noise["interval"]["high"].as_f64().unwrap() >= 1.0, "{noise}");
        let step = records.step.as_ref().unwrap();
        assert_eq!((step["format_version"].as_u64(), step["subject"].as_str(), step["cases"][0]["name"].as_str()), (Some(1), Some("Q18"), Some("bursts")), "format 1 names the subject `query`");
        assert_eq!(step["status"]["kind"], score::STEP_OBJECTIVE);
        assert!(step["cases"][0]["totals"].as_array().is_some_and(|t| !t.is_empty() && t.iter().all(|w| w["incumbent_ns"].as_u64().is_some() && w["duckdb_ns"].as_u64().is_some())), "{step}");
        assert_eq!((records.reports[&1]["status"].as_str(), records.reports[&1]["open"].as_u64()), (Some("valid"), Some(0)));
        assert!(records.measurements.is_empty(), "the folder holds no measurement record");
        for (file, bytes) in before {
            assert_eq!(std::fs::read(&file).unwrap(), bytes, "{} unchanged", file.display());
        }
        eprintln!("read {}: {} case(s), noise {}, selected {}", source.display(), records.cases.len(), noise["interval"], step["status"]["selected_iteration"]);
        std::fs::remove_dir_all(session.parent().unwrap().parent().unwrap()).unwrap();
    }
}
