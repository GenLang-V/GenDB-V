//! `gendb engine final-evaluation REQUEST RUN_DIR VERSION [SCALE [WORKLOAD]] [--official-only]` (run
//! by the operator, never automatically): the full protocol (`evaluation::protocol::FINAL`) of one admitted version of a
//! general-line run at one scale of its ladder (default: the run's current scale; `-` names the default), for reporting
//! the final numbers. In a run of several workloads (`engine::stage`: a stage run, or `engine.workloads`) `WORKLOAD`
//! names the workload (default: the goal, the primary): the version is evaluated in that workload's library over its
//! request's scales (default: its last scale, where the run times it), with its inputs prepared under the run's records
//! of that workload (`engine/kept/<name>/scales/<scale>/` for a stage run's kept one,
//! `engine/workloads/<name>/scales/<scale>/` for a member of `engine.workloads`; [`TimedWorkload`], which `gendb engine
//! aa-race` shares).
//!
//! Which workload may be timed: any workload of the run whose scale names baselines (`targets`) with a cell for every
//! official cell (every training template at the timing binding at every worker count); otherwise the command is
//! refused, naming the missing cells, before anything is prepared or timed, since the score is against those baselines.
//! A check workload is no exception: the run itself never times it (its answers are checked with every submission),
//! but its request is a whole workload request (templates, bindings, saved answers, variants, call limit), so this operator
//! command times it like a counted one when its scale has the baselines (a check member's scales may omit `targets`,
//! `WorkloadRequest::validate_member`; then it is refused). The version must be admitted in that workload's library
//! (`EngineBench::admitted_runnable` refuses it otherwise; a run of several workloads admits every version in every
//! member's library, in lockstep).
//!
//! The run's own timings are the development plan's (interleaved with a parent, 1 warm + `engine.timed_calls` hot calls
//! per cell); this one:
//! 1. resolves the version's admitted storages at the scale (`EngineBench::admitted_runnable`: a derived storage's asset
//!    built by its verified builder when missing; a flat storage's must exist, `gendb prepare-flat-storage`);
//! 2. times it alone over every official cell, 1 warm + 3 hot calls at every worker count, every answer checked against
//!    the saved answers, the cell's time the median hot call (`EngineBench::official_matrix`), and scores it
//!    (`evaluation::score`);
//! 3. checks the templates not unfinished there (`EngineBench::finished_checks` under the final plan): one call at every
//!    visible binding at 64 workers, and the variants of the templates finished at every worker count timed at the
//!    scale (1 warm + 1 hot), with the variant/template ratio report (`engine::timing::variant_ratios`, no threshold);
//! 4. profiles it (`EngineBench::profile_runnable`): every template at the worker count of its largest gap.
//!
//! With `--official-only` (the last word, [`FinalSteps::OfficialOnly`]) only steps 1 and 2 run, for a comparison of
//! official matrices and scores: the record's `scope` is `official_only` and its checks, variant ratios and profile are
//! `not_run`.
//!
//! It reuses the run's functions and adds no protocol of its own. Records go under
//! `RUN_DIR/engine/final/<version>-<scale>[-N]/` (in a run of several workloads `<version>-<workload>-<scale>[-N]/`; a
//! fresh directory per evaluation): `official-matrix.json`, `score.json`,
//! `qualification/`, `variant-matrix.json`, `variant-ratios.json`, `PROFILE.md`, `profile/` and `final-evaluation.json`
//! (the plan, the scope, the score, the checks, the profile, each step's wall time; every cell's load average is in its
//! matrix). A failed cell or a refused answer of the admitted version is an incident: the record names it under
//! `incidents` and the command ends with an error naming the record.
//!
//! The run's other records are only read (the version tree, its cells and the main line stay as the run timed them).
//! The scale's inputs are prepared as the run prepares them (`engine::rounds::prepare_engine_scale`, reusing its records
//! under `engine/scales/<scale>/`, or the workload's directory above, and adding its own there): the data preparation is
//! reopened, while under `formal_proofs` the statement check of every template runs again (`QuerySession::open`, always
//! fresh), before the first timed cell. Every cell holds the host's timing lease, so it never overlaps another timing on the host. The
//! user's stop (`process_stop`) is not installed: the run directory's process records stay the run controller's.

use super::acceptance::{CheckedEngine, StepTimes, fresh_directory};
use super::branches::{LadderState, framework_error, framework_role, open_run};
use super::facts::TrainingSet;
use crate::evaluation::protocol::FINAL;
use super::role::write_matrix;
use super::rounds::{PreparedEngine, engine_directory, member_directory, prepare_scale_in};
use super::timing::{EngineMatrix, variant_ratios};
use crate::evaluation::baselines::Baselines;
use super::tree::VersionTree;
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::controller::request::{EngineScale, WorkloadForm, WorkloadRequest};
use crate::controller::workload_run::WorkloadError;
use gendb_frontend::parser::SqlParser;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// The record file of one final evaluation in its directory.
pub const FINAL_EVALUATION_FILE: &str = "final-evaluation.json";

/// The command-line word of [`FinalSteps::OfficialOnly`].
pub const OFFICIAL_ONLY: &str = "--official-only";

/// The steps a final evaluation runs (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinalSteps {
    /// Steps 1-4, the full protocol.
    All,
    /// Steps 1 and 2 (`--official-only`): the storages, the official matrix and its score.
    OfficialOnly,
}

impl FinalSteps {
    /// The steps that `words`, the command's words after `RUN_DIR`, name (`--official-only` as the last word), and the
    /// other words.
    pub fn of_words(words: &[OsString]) -> (Self, &[OsString]) {
        match words.split_last() {
            Some((last, rest)) if last == OFFICIAL_ONLY => (FinalSteps::OfficialOnly, rest),
            _ => (FinalSteps::All, words),
        }
    }

    /// The record's `scope`.
    pub fn name(self) -> &'static str {
        match self {
            FinalSteps::All => "full",
            FinalSteps::OfficialOnly => "official_only",
        }
    }
}

/// The final evaluation of `version` at `scale` on `workload` (module documentation), its `steps`. Returns its record;
/// an incident is an error after the record is written.
pub async fn final_evaluation(request: &WorkloadRequest, run_dir: &Path, version: &str, scale: Option<&str>, workload: Option<&str>, steps: FinalSteps, framework_executable: &Path) -> Result<Value, WorkloadError> {
    let subject = TimedWorkload::prepare(request, run_dir, version, scale, workload, "final-evaluation", framework_executable).await?;
    let engine_dir = &subject.engine_dir;
    let scale_name = &subject.scale;
    let dir = fresh_directory(&engine_dir.join("final"), &subject.label(version)).map_err(framework_error)?;
    let started_unix_ms = now_unix_ms();
    let mut record = evaluate(&subject.request, &subject.prepared, engine_dir, version, steps, &dir).map_err(framework_error)?;
    record["version"] = json!(version);
    record["scale"] = json!(scale_name);
    if let Some(name) = &subject.workload {
        record["workload"] = json!(name);
        record["library"] = json!(subject.request.library);
    }
    record["directory"] = json!(dir);
    record["window"] = json!({"start_unix_ms":started_unix_ms,"end_unix_ms":now_unix_ms()});
    let file = dir.join(FINAL_EVALUATION_FILE);
    write_json_atomic(&file, &record)?;
    match record["incidents"].as_array().filter(|incidents| !incidents.is_empty()) {
        Some(incidents) => Err(framework_error(AdmissionError::execution(format!(
            "incident: admitted version {version} failed its final evaluation at {scale_name} ({}); record {}",
            incidents.iter().filter_map(Value::as_str).collect::<Vec<_>>().join("; "),
            file.display()
        )))),
        None => Ok(record),
    }
}

/// The workload and scale an operator command times one accepted version on (`gendb engine final-evaluation`, `gendb engine
/// aa-race`): in a run of one workload the run's own at `scale` (default: the ladder's current scale); in a run of
/// several workloads the workload `workload` of any role (default the goal or primary) at `scale` (default: its last
/// scale, where the run times it), with its inputs prepared under the run's records of that workload
/// (`engine::rounds::member_directory`). The scale's baselines must cover every official cell (module documentation).
pub(super) struct TimedWorkload {
    /// `<run>/engine`.
    pub engine_dir: PathBuf,
    /// The workload's request: the run's own, or another workload's request file.
    pub request: WorkloadRequest,
    pub prepared: PreparedEngine,
    /// The workload's name in a run of several workloads (`None`: a run of one workload).
    pub workload: Option<String>,
    pub scale: String,
}

impl TimedWorkload {
    /// Open the run `run_dir` of `request` (refused: `version` is not one of its accepted versions, or the scale's
    /// baselines miss an official cell) and prepare the workload (refusals name `command`).
    pub async fn prepare(request: &WorkloadRequest, run_dir: &Path, version: &str, scale: Option<&str>, workload: Option<&str>, command: &str, framework_executable: &Path) -> Result<Self, WorkloadError> {
        let (root, _) = open_run(request, run_dir)?;
        let engine_dir = engine_directory(&root);
        if VersionTree::read(&engine_dir)?.version(version).is_none() {
            return Err(WorkloadError::invalid(format!("{version} is not an accepted version of the run {}", root.display())));
        }
        // The workload's request and the directory of its preparation records: the run's own, or another workload's.
        let set = request.workload_set()?;
        let (subject, records, workload) = match set.form {
            WorkloadForm::One => match workload {
                None => (request.clone(), engine_dir.clone(), None),
                Some(name) => return Err(WorkloadError::invalid(format!("workload {name}: {command} takes WORKLOAD in a run of several workloads only (engine.stage, engine.workloads)"))),
            },
            form => {
                let primary = &set.members[0];
                match workload.filter(|name| *name != primary.name) {
                    None => (request.clone(), engine_dir.clone(), Some(primary.name.clone())),
                    // Any role: a check workload is timed here too (module documentation).
                    Some(name) => {
                        let member = set.member(name).ok_or_else(|| WorkloadError::invalid(format!("workload {name} is not a workload of the run ({})", set.names().join(", "))))?;
                        (member.request.clone(), member_directory(&root, form, name), Some(name.to_string()))
                    }
                }
            }
        };
        let engine = subject.engine()?;
        let scales = &engine.scales;
        let index = match scale {
            Some(name) => scales.iter().position(|s| s.name == name).ok_or_else(|| {
                WorkloadError::invalid(format!("{name} is not a scale of the ladder ({})", scales.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(", ")))
            })?,
            // A run of several workloads times every workload at its last scale; a run with one workload is at its
            // ladder's current one.
            None if workload.is_some() => scales.len() - 1,
            None => LadderState::read(&engine_dir)?.current,
        };
        // The score is against the scale's baselines: checked before anything is prepared or timed.
        baselines_cover_official_cells(&engine.templates, &engine.variants, &engine.timing_binding, &scales[index], &subject.hardware.threads).map_err(|reason| {
            let of = workload.as_deref().map_or_else(|| "the run's workload".to_string(), |name| format!("workload {name}"));
            WorkloadError::invalid(format!("{of}: {reason}; {command} scores every official cell against the saved baselines"))
        })?;
        let scale = scales[index].name.clone();
        let parser = SqlParser::from_environment().map_err(WorkloadError::Frontend)?;
        let prepared = prepare_scale_in(&subject, index, &records, &parser, framework_executable).await?;
        Ok(Self { engine_dir, request: subject, prepared, workload, scale })
    }

    /// The label of `version`'s records here: `<version>-<scale>`, in a run of several workloads
    /// `<version>-<workload>-<scale>`.
    pub fn label(&self, version: &str) -> String {
        match &self.workload {
            Some(name) => format!("{version}-{name}-{}", self.scale),
            None => format!("{version}-{}", self.scale),
        }
    }
}

/// Whether the baselines of `scale` cover every official cell (module documentation): the scale names `targets`, with a
/// cell for every training template (`templates` with the scale's bindings and `variants`) at `timing_binding` and every
/// worker count of `workers`. `Err` names what is missing. Reads the small input files only.
fn baselines_cover_official_cells(templates: &Path, variants: &Path, timing_binding: &str, scale: &EngineScale, workers: &[usize]) -> Result<(), String> {
    if scale.targets.as_os_str().is_empty() {
        return Err(format!("scale {} names no targets (the saved baselines)", scale.name));
    }
    let training = TrainingSet::read(templates, &scale.bindings, variants, timing_binding).map_err(|e| format!("scale {}: the training set: {e}", scale.name))?;
    let baselines = Baselines::read(&scale.targets).map_err(|e| format!("scale {}: the baselines: {e}", scale.name))?;
    match baselines.missing_cells(training.templates.iter().map(|t| t.name.as_str()), timing_binding, workers).as_slice() {
        [] => Ok(()),
        missing => Err(format!("scale {}: no baseline of {}", scale.name, missing.iter().map(|(t, w)| format!("{t} at {w} workers")).collect::<Vec<_>>().join(", "))),
    }
}

/// Steps 1-4 of the module documentation under `dir` (steps 1 and 2 for [`FinalSteps::OfficialOnly`]): the record
/// without its identity fields. A framework failure is an `Err`; a failed cell or a refused answer of the version is
/// recorded under `incidents`.
fn evaluate(request: &WorkloadRequest, prepared: &PreparedEngine, engine_dir: &Path, version: &str, scope: FinalSteps, dir: &Path) -> Result<Value, AdmissionError> {
    let plan = &FINAL;
    let mut role = framework_role(request, prepared, engine_dir, dir)?;
    let mut bench = role.view();
    let mut steps = StepTimes::default();
    let mut incidents: Vec<String> = vec![];
    let run = steps.time("storages", || bench.admitted_runnable(version, &dir.join("storages")))?;
    let matrix = steps.time("timing", || bench.official_matrix(&run, plan.cell_calls, &dir.join("timing")))?;
    let official = write_matrix(&matrix, &dir.join("official-matrix.json"))?;
    let scored = match bench.score_matrix(&matrix) {
        Ok(scored) => Some(scored),
        Err(error) => {
            incidents.push(format!("the official cells have no score: {error}"));
            None
        }
    };
    if let Some(scored) = &scored {
        write_json_atomic(&dir.join("score.json"), &json!(scored)).map_err(AdmissionError::tool)?;
    }
    let (score, checks, ratios, profile) = match &scored {
        Some(scored) if scope == FinalSteps::OfficialOnly => {
            let reason = json!({"status":"not_run","reason":format!("{OFFICIAL_ONLY}: the storages, the official cells and their score only")});
            (json!(scored), reason.clone(), reason.clone(), reason)
        }
        Some(scored) => {
            let subject = CheckedEngine { library: &run.library, inputs: &run.inputs, frozen: None };
            let checks = steps.time("checks", || bench.finished_checks(plan, &subject, scored, dir)).unwrap_or_else(|reason| {
                incidents.push(format!("the finished templates' checks: {reason}"));
                json!({"status":"failed","error":reason})
            });
            let ratios = variant_ratio_report(&matrix, &checks, dir)?;
            let profile = steps.time("profile", || bench.profile_runnable(version, &run.library, &run.inputs, scored, dir));
            (json!(scored), checks, ratios, profile)
        }
        None => {
            let reason = json!({"status":"not_run","reason":"the official cells have no score (an incident above)"});
            (Value::Null, reason.clone(), reason.clone(), reason)
        }
    };
    Ok(json!({"format_version":1,"plan":plan.record(),"scope":scope.name(),"official":official,"score":score,"finished_checks":checks,"variant_ratios":ratios,"profile":profile,
        "storages":run.inputs.iter().map(|u| json!({"name":u.name,"parts":u.parts_directory})).collect::<Vec<_>>(),
        "steps":steps.record(),"incidents":incidents,
        "meaning":"the final evaluation of an admitted version for reporting (the full protocol, or its official cells and score only: scope); the run's development evaluations decide acceptance and the main line, never this record"}))
}

/// The variant/template ratio report of the timed variants of `checks` against the official medians of `official`,
/// written as `variant-ratios.json` (no threshold; `Null` when no variant matrix was written).
fn variant_ratio_report(official: &EngineMatrix, checks: &Value, dir: &Path) -> Result<Value, AdmissionError> {
    let Some(file) = checks["variants"]["file"].as_str().map(Path::new).filter(|f| f.is_file()) else { return Ok(Value::Null) };
    let variants: EngineMatrix = read_json(file).map_err(AdmissionError::tool)?;
    let report = variant_ratios(official, &variants);
    let out = dir.join("variant-ratios.json");
    write_json_atomic(&out, &json!(report)).map_err(AdmissionError::tool)?;
    Ok(json!({"summary":report.summary,"without_template":report.without_template,"note":report.note,"file":out}))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// `--official-only` is the last word; anywhere else it is an ordinary word (a scale or workload name, refused there).
    #[test]
    fn official_only_is_the_last_word() {
        let words = |list: &[&str]| list.iter().map(OsString::from).collect::<Vec<_>>();
        let all = words(&["v003", "sf100", "tpch"]);
        assert_eq!(FinalSteps::of_words(&all), (FinalSteps::All, &all[..]));
        let flagged = words(&["v003", "sf100", "tpch", OFFICIAL_ONLY]);
        assert_eq!(FinalSteps::of_words(&flagged), (FinalSteps::OfficialOnly, &flagged[..3]));
        let short = words(&["v003", OFFICIAL_ONLY]);
        assert_eq!(FinalSteps::of_words(&short), (FinalSteps::OfficialOnly, &short[..1]));
        let inside = words(&["v003", OFFICIAL_ONLY, "sf100"]);
        assert_eq!(FinalSteps::of_words(&inside), (FinalSteps::All, &inside[..]));
        assert_eq!(FinalSteps::of_words(&[]), (FinalSteps::All, &[][..]));
        assert_eq!((FinalSteps::All.name(), FinalSteps::OfficialOnly.name()), ("full", "official_only"));
    }

    /// A workload is timed only at a scale whose baselines cover every official cell (each training template at the
    /// timing binding at every worker count): a scale without `targets` (as a check member's may be) and one missing a
    /// cell are refused by name; a complete one passes, whatever other cells it has.
    #[test]
    fn a_workload_is_timed_only_where_its_baselines_cover_every_official_cell() {
        let scratch = crate::controller::test_support::scratch_root("final-evaluation-baselines");
        std::fs::create_dir_all(&scratch).unwrap();
        let free = json!([{"index":1,"type":"integer","binding":{"free":{}}}]);
        std::fs::write(scratch.join("templates.json"), json!({"templates":{"Q1":{"sql":"q1.sql","parameters":[]},"Q2":{"sql":"q2.sql","parameters":free}}}).to_string()).unwrap();
        std::fs::write(scratch.join("q1.sql"), "SELECT COUNT(*) FROM t").unwrap();
        std::fs::write(scratch.join("q2.sql"), "SELECT a FROM t WHERE a = $1").unwrap();
        std::fs::write(scratch.join("manifest.json"), json!({"variants":[]}).to_string()).unwrap();
        let visible = json!({"queries":{"Q1":[{"binding_id":"v0","arguments":[]}],"Q2":[{"binding_id":"v0","arguments":["1"]},{"binding_id":"v1","arguments":["2"]}]}});
        std::fs::write(scratch.join("visible.json"), visible.to_string()).unwrap();
        let cell = json!({"duckdb_ms":1,"umbra_ms":2,"target_ms":1,"agreement":"exact-order"});
        let complete = json!({"Q1":{"v0":{"1":cell,"64":cell}},"Q2":{"v0":{"1":cell,"64":cell},"v1":{"1":cell}}});
        std::fs::write(scratch.join("complete.json"), complete.to_string()).unwrap();
        let partial = json!({"Q1":{"v0":{"1":cell,"64":cell}},"Q2":{"v0":{"1":cell},"v1":{"64":cell}}});
        std::fs::write(scratch.join("partial.json"), partial.to_string()).unwrap();
        let scale = |targets: &str| EngineScale {
            name: "sf1".into(),
            locations: BTreeMap::new(),
            prepared_workload: scratch.join("capture"),
            bindings: scratch.join("visible.json"),
            targets: if targets.is_empty() { PathBuf::new() } else { scratch.join(targets) },
            saved_answers: vec![],
            original_data_bytes: 0,
            original_data_record: scratch.join("data.json"),
        };
        let covers = |targets: &str| baselines_cover_official_cells(&scratch.join("templates.json"), &scratch.join("manifest.json"), "v0", &scale(targets), &[1, 64]);
        assert_eq!(covers("complete.json"), Ok(()));
        assert_eq!(covers(""), Err("scale sf1 names no targets (the saved baselines)".to_string()));
        assert_eq!(covers("partial.json"), Err("scale sf1: no baseline of Q2 at 64 workers".to_string()));
        let error = covers("absent.json").unwrap_err();
        assert!(error.starts_with("scale sf1: the baselines: ") && error.contains("absent.json"), "{error}");
        std::fs::remove_dir_all(&scratch).ok();
    }
}
