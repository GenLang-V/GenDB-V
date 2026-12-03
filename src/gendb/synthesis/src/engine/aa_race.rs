//! `gendb engine aa-race REQUEST RUN_DIR VERSION [SCALE [WORKLOAD]]` (run by the operator,
//! never automatically): the noise of identical code at one scale. The accepted version VERSION is timed against itself
//! in one interleaved race (`evaluation::race`: every official cell for both sides back to back, ABBA, the quiet-moment
//! gate, one timing lease per pair) under the development plan without a parent record (every pair runs; nothing is
//! skipped or re-timed), every answer checked against the saved answers; then the noise interval of its cells
//! (`evaluation::noise::noise_of_race`: the cells resampled from the recorded seed, the central 95%). The workload and the
//! scale are resolved as the final evaluation resolves them (`engine::final_evaluation::TimedWorkload`: default the
//! run's current scale; in a run of several workloads the primary, or `WORKLOAD` of any role, a check workload too, at
//! its last scale; `-` names the default scale), and refused the same way when the scale's baselines miss an official
//! cell (both sides are scored against them).
//!
//! Records: `RUN_DIR/engine/noise/aa-races/<version>-<scale>[-N]/` (in a run of several workloads
//! `<version>-<workload>-<scale>[-N]/`; a fresh directory per race): `race.json` (the race report), `noise.json` (the
//! noise record, `evaluation::noise::Noise`) and `aa-race.json` (the plan, the window, the noise, incidents). A failed
//! cell of the admitted version is an incident: the record names it and the command ends with an error naming the
//! record. The run's other records are only read, and the user's stop is not installed (the run directory's process
//! records stay the run controller's). Measurements on one host, no performance claim.
//!
//! A run's race of identical code is recorded as an A/A race too ([`identical_code_race`]: a race of two
//! identical submissions that happens anyway is also recorded as A/A), a report that never gates.

use super::acceptance::{Runnable, fresh_directory};
use super::branches::{framework_error, framework_role};
use super::final_evaluation::TimedWorkload;
use crate::controller::records::{next_free_record, now_unix_ms, read_json, write_json_atomic};
use crate::evaluation::noise::{DEFAULT_SEED, NOISE_FILE, noise_of_race};
use crate::evaluation::race::{RaceError, RaceReport};
use crate::controller::request::WorkloadRequest;
use crate::controller::workload_run::WorkloadError;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::path::Path;

/// The record of one A/A race in its directory.
pub const AA_RACE_FILE: &str = "aa-race.json";
/// The run's records of the noise of identical code (`<run>/engine/noise/`).
pub const NOISE_DIRECTORY: &str = "noise";
/// The A/A races of `gendb engine aa-race` (`engine/noise/aa-races/`).
pub const AA_RACES_DIRECTORY: &str = "aa-races";
/// The pointers to the identical-code races of a run (`engine/noise/identical-code-races/`).
pub const IDENTICAL_CODE_DIRECTORY: &str = "identical-code-races";

/// The A/A race of `version` at `scale` on `workload` (module documentation). Returns its record; an incident is an
/// error after the record is written.
pub async fn aa_race(request: &WorkloadRequest, run_dir: &Path, version: &str, scale: Option<&str>, workload: Option<&str>, framework_executable: &Path) -> Result<Value, WorkloadError> {
    let subject = TimedWorkload::prepare(request, run_dir, version, scale, workload, "aa-race", framework_executable).await?;
    let dir = fresh_directory(&subject.engine_dir.join(NOISE_DIRECTORY).join(AA_RACES_DIRECTORY), &subject.label(version)).map_err(framework_error)?;
    let started_unix_ms = now_unix_ms();
    let mut record = race_against_itself(&subject, version, &dir).map_err(framework_error)?;
    record["version"] = json!(version);
    record["scale"] = json!(subject.scale);
    record["workload"] = json!(subject.workload);
    record["library"] = json!(subject.request.library);
    record["directory"] = json!(dir);
    record["window"] = json!({"start_unix_ms":started_unix_ms,"end_unix_ms":now_unix_ms()});
    let file = dir.join(AA_RACE_FILE);
    write_json_atomic(&file, &record)?;
    match record["incidents"].as_array().filter(|incidents| !incidents.is_empty()) {
        Some(incidents) => Err(framework_error(AdmissionError::execution(format!(
            "incident: admitted version {version} failed its A/A race at {} ({}); record {}",
            subject.scale,
            incidents.iter().filter_map(Value::as_str).collect::<Vec<_>>().join("; "),
            file.display()
        )))),
        None => Ok(record),
    }
}

/// `version` against itself on `subject` under `dir` (module documentation): the record without its identity fields.
/// A failed cell is recorded under `incidents`; any other failure is an `Err`.
fn race_against_itself(subject: &TimedWorkload, version: &str, dir: &Path) -> Result<Value, AdmissionError> {
    let mut role = framework_role(&subject.request, &subject.prepared, &subject.engine_dir, dir)?;
    let mut bench = role.view();
    let run = bench.admitted_runnable(version, &dir.join("storages"))?;
    let side = |name: &str| Runnable { label: format!("{version} (side {name})"), library: run.library.clone(), inputs: run.inputs.clone() };
    let plan = bench.submission_plan();
    let meaning = "the noise of identical code: one admitted version on both sides of the interleaved race; a comparison whose ratio lies inside the interval is equal within noise (evaluation::noise::classify); a report, never a decision of acceptance";
    match bench.race_runnables(&side("A"), &side("B"), None, plan.cell_calls, &dir.join("race")) {
        Ok(report) => {
            let race = dir.join("race.json");
            write_json_atomic(&race, &json!(report)).map_err(AdmissionError::tool)?;
            let noise = match noise_of_race(&report, &race, DEFAULT_SEED) {
                Ok(noise) => {
                    write_json_atomic(&dir.join(NOISE_FILE), &noise).map_err(AdmissionError::tool)?;
                    json!(noise)
                }
                Err(error) => json!({"status":"no_interval","error":error.to_string()}),
            };
            Ok(json!({"format_version":1,"plan":plan.record(),"race":race,"noise":noise,"incidents":[],"meaning":meaning}))
        }
        Err(error @ RaceError::Cell { .. }) => {
            Ok(json!({"format_version":1,"plan":plan.record(),"race":Value::Null,"noise":{"status":"no_interval","error":"the race failed"},"incidents":[error.to_string()],"meaning":meaning}))
        }
        Err(error) => Err(AdmissionError::tool(error.to_string())),
    }
}

/// A run's race whose two sides run identical code (module documentation): the candidate's frozen crate has the
/// parent's crate version (`versions/<parent>/version.json` `proof.crate_version`; the crate's sources include its
/// storages' interfaces) and reads the same storage assets (`same_storages`). Then its noise record is written beside
/// the race (`noise.json`) and a pointer under `engine/noise/identical-code-races/`. Returns the record's view, `Null`
/// when the code differs or the parent recorded no crate version; a failure is returned as a record (never gating).
pub fn identical_code_race(engine_dir: &Path, parent: &str, candidate_crate_version: &str, same_storages: bool, report: &RaceReport, race: &Path) -> Value {
    let parent_version: Option<String> = read_json::<Value>(&super::tree::node_directory(engine_dir, parent, true).join("version.json"))
        .ok()
        .and_then(|v| v["proof"]["crate_version"].as_str().map(String::from));
    if !same_storages || parent_version.as_deref() != Some(candidate_crate_version) {
        return Value::Null;
    }
    let written = (|| -> Result<Value, String> {
        let noise = noise_of_race(report, race, DEFAULT_SEED).map_err(|e| e.to_string())?;
        let file = race.with_file_name(NOISE_FILE);
        write_json_atomic(&file, &noise).map_err(|e| e.to_string())?;
        let pointers = engine_dir.join(NOISE_DIRECTORY).join(IDENTICAL_CODE_DIRECTORY);
        crate::controller::records::create_dir(&pointers).map_err(|e| e.to_string())?;
        let pointer = json!({"format_version":1,"parent":parent,"crate_version":candidate_crate_version,"race":race,"noise":file,"interval":noise.interval,
            "observed_ratio":noise.observed_ratio,"at_unix_ms":now_unix_ms(),"meaning":"a race whose two sides ran identical code: recorded as an A/A race"});
        write_json_atomic(&next_free_record(&pointers, "race.json", "race"), &pointer).map_err(|e| e.to_string())?;
        Ok(json!({"status":"recorded","noise":file,"interval":noise.interval,"observed_ratio":noise.observed_ratio}))
    })();
    written.unwrap_or_else(|error| json!({"status":"failed","error":error,"meaning":"the noise record of an identical-code race is a report: never gating"}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::evaluation::noise::Noise;
    use crate::evaluation::noise::tests::{SIDE_A, SIDE_B, aa_report};

    /// A race whose candidate has the parent's crate version and storages is recorded as an A/A race (its noise beside
    /// the race, a pointer under engine/noise/); other code, other storages or no recorded crate version is not.
    #[test]
    fn an_identical_code_race_is_recorded_as_an_aa_race() {
        let root = crate::controller::test_support::scratch_root("identical-code-race");
        let engine_dir = root.join("engine");
        let version_dir = super::super::tree::node_directory(&engine_dir, "v003", true);
        std::fs::create_dir_all(&version_dir).unwrap();
        write_json_atomic(&version_dir.join("version.json"), &json!({"proof":{"crate_version":"crate-abc"}})).unwrap();
        let race_dir = root.join("evaluation");
        std::fs::create_dir_all(&race_dir).unwrap();
        let race = race_dir.join("race.json");
        let report = aa_report(&SIDE_A, &SIDE_B);
        assert_eq!(identical_code_race(&engine_dir, "v003", "crate-other", true, &report, &race), Value::Null, "other code");
        assert_eq!(identical_code_race(&engine_dir, "v003", "crate-abc", false, &report, &race), Value::Null, "other storages");
        assert_eq!(identical_code_race(&engine_dir, "v009", "crate-abc", true, &report, &race), Value::Null, "no recorded crate version");
        let recorded = identical_code_race(&engine_dir, "v003", "crate-abc", true, &report, &race);
        assert_eq!(recorded["status"], "recorded", "{recorded}");
        let noise: Noise = read_json(&race_dir.join(NOISE_FILE)).unwrap();
        assert_eq!(noise.race, race);
        let pointer: Value = read_json(&engine_dir.join(NOISE_DIRECTORY).join(IDENTICAL_CODE_DIRECTORY).join("race.json")).unwrap();
        assert_eq!((pointer["parent"].as_str(), pointer["crate_version"].as_str()), (Some("v003"), Some("crate-abc")));
        identical_code_race(&engine_dir, "v003", "crate-abc", true, &report, &race);
        assert!(engine_dir.join(NOISE_DIRECTORY).join(IDENTICAL_CODE_DIRECTORY).join("race-1.json").is_file(), "a second race adds a pointer");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
