//! The engine kind: the engine of a general-line run with one branch, whose root `v000` is E0
//! (`start_from = "RUN:VERSION"`), as one subject over every session of the run.
//!
//! - **The subject** ([`EngineSubject`], [`open`]): its role is the session's engine role
//!   (`engine::role::EngineAuthorRole`, every workload's crate in a run of several workloads); its records are the run's
//!   (`<run>/engine/generalization/`, E0's under `incumbent/`, a submission's under its session iteration); its versions
//!   are the run's admitted versions (`v000` is E0; each later one was admitted because it replaced the head); its
//!   aggregate is the total time over the faster baseline's total per worker count (`evaluation::score::Aggregate::
//!   Total`, as the published engine results); a case may hold statements of its own (`CaseStatements::Any`).
//! - **Its given datasets**: the primary workload's given data (`score::GIVEN`: the session's own inputs and capture)
//!   and every other counted workload's (its inputs, the session's bench viewing its library, capture and statements:
//!   `engine::stage::WorkloadBench`), each at its scale. Check and kept workloads are the evaluation's own steps.
//! - **A case** is a dataset of the primary workload's schema ([`EngineSubject::prepare_dataset`], under
//!   `<case>/prepared/`): the case's capture (`case_assets::capture`) and GenDB's flat storages over it
//!   (`case_assets::flat_storages`), then its engine request (`prepared/engine/request.json`: the case folder at its size
//!   with its statements, bindings, DuckDB's answers as saved answers and the faster of DuckDB and Umbra as targets; the
//!   primary's library, storage policy, run fields and limits) prepared like a scale of the run
//!   (`engine::rounds::prepare_scale_in`: statement checks and encoded statements) under the run's rule set. Its cells
//!   are its statements at the timing binding at every configured worker count.
//! - **A version on a dataset**: an admitted version's storages resolved at the dataset's capture (an admitted derived
//!   storage's asset found, or built there by its verified builder: `engine::role::admitted_runnable_at`), a submission's
//!   from its frozen crate of the dataset's workload; its runner (`engine::role::DatasetRunner`) runs one cell per child
//!   with the saved-answer comparison, under the step's call limit and the run's memory limit. The assets built at a
//!   case's capture count in the cases' disk (`Workbench::at_case`).
//! - **A submission** is decided by the step at its evaluation (`engine::acceptance::Decider::Step`): once its crates
//!   are frozen and verified whole and their storages checked (boundary A), the step races it against the head on every
//!   given dataset and every held case and decides by its order; one that replaces the head is admitted as the next
//!   version (boundary B), any other is an attempt. Its record is kept beside the frozen submission
//!   ([`STEP_RECORD_FILE`]), so a resumed evaluation records the same.
//! - **`trial` / `profile` on a held case**: the engine tools over the case's inputs and capture with the primary's crate
//!   (`engine::role::EngineAuthorRole::case_job`).
//! - **Release** of a retired case: every storage package's asset at its capture in the primary's library.
//! - **The operator's commands** ([`open_for_operator`], `gendb case add|retire RUN ..`): the same subject over a role of
//!   framework work, no agent and no session.
//!
//! Trust: host code, nothing proved. A case's answers are DuckDB's (saved answers, agreement only); its capture is the
//! labelled import of its data (`case_assets`).

use crate::controller::layout::RunLayout;
use crate::controller::session::JobTicket;
use crate::controller::records::{read_json, write_json_atomic};
use crate::controller::request::{MemberRole, WorkloadRequest};
use crate::controller::{PromptInput, RolePolicy, RunRequest, Trial};
use crate::engine::acceptance::{Decider, VerifiedCrate};
use crate::engine::branches::framework_session_role;
use crate::engine::role::{CaseJobView, DatasetRunner, EngineAuthorRole, EngineInputs, EngineRoleConfig, EngineRoleMode, EngineRolePolicy, admitted_runnable_at, storage_inputs};
use crate::engine::rounds::{prepare_scale_in, set_rules};
use crate::engine::stage::{StageRole, WorkloadBench};
use crate::engine::submission::FrozenEngine;
use crate::engine::tree::{ROOT_VERSION, VersionTree, version_number};
use crate::evaluation::score::Aggregate;
use crate::generalization::case_assets::{self, CAPTURE_DIRECTORY, CaseDisk};
use crate::generalization::case_set::{CASES_DIRECTORY, CaseSet, PREPARED_REQUEST, refused};
use crate::generalization::case_tools::WORKSPACE_CASES;
use crate::generalization::measurements::STEP_FIELD;
use crate::generalization::records::{StepFiles, frozen_version};
use crate::generalization::report::REPORT_FILE;
use crate::generalization::score::GIVEN;
use crate::generalization::subject::{CaseStatements, CellTarget, DatasetCells, GivenData, StepTiming, Subject, SubjectFacts, SubjectPolicy, Version};
use crate::prompts::generalization::StepSections;
use crate::query::PreparedCase;
use crate::tools::bench::Workbench;
use crate::tools::{AuthorRole, TrialVerification};
use crate::workload_folder::case::admission::{BASELINES_DIRECTORY, case_folder};
use crate::workload_folder::case::{BUILD_FILE, CASE_SCALE, Case};
use crate::workload_folder::data::DataSize;
use crate::workload_folder::requests::{Baselines, RunContext, ScaleInputs, engine_request, write_inputs};
use crate::workload_folder::settings::{DecimalText, Mode, Settings};
use crate::workload_folder::{WorkloadFolder, write_request};
use gendb_runtime::worker::{CallLimits, StorageUseInput};
use gendb_storage::import::PreparedRecord;
use gendb_verification::admission::{AdmissionError, ValidationPolicy};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The engine subject's key: its case folders' prefix (`engine-<name>`) and its prepared directory in a case.
const ENGINE_KEY: &str = "engine";
/// The step's record of a submission, beside its frozen directory (module documentation).
pub const STEP_RECORD_FILE: &str = "step-record.json";

/// A dataset of the engine subject (module documentation): another counted workload's given data, or a held case.
#[derive(Clone)]
pub struct EngineDataset {
    /// The workload whose crate runs on it.
    workload: String,
    /// Its inputs (statements, checks, baselines, workers and limits) under the run's rule set.
    inputs: Arc<EngineInputs>,
    /// The session's bench viewing another workload's library, capture and statements (`None`: the primary's).
    view: Option<WorkloadBench>,
    /// A case's capture, statements and asset home (`None`: a workload's given data).
    case: Option<PreparedCase>,
}

/// A version's storages over a dataset: the library they run with and the worker's storage inputs.
pub struct EngineStorages {
    library: PathBuf,
    uses: Vec<StorageUseInput>,
}

/// The engine kind's subject (module documentation).
pub struct EngineSubject {
    facts: SubjectFacts,
    /// The run's request (the primary workload's): its library, host locks, cases and run fields.
    run: WorkloadRequest,
    engine_dir: PathBuf,
    /// The session's directory (its iterations are this session's trials).
    session: PathBuf,
    /// The primary workload's inputs as framework work runs them.
    primary: EngineRoleConfig,
    /// The role's stage (a run of several workloads: the primary's crate among every workload's), else `None`.
    stage: Option<StageRole>,
    /// Every other counted workload's given data.
    counted: Vec<(String, EngineDataset)>,
}

/// The engine subject of `role`'s session in `session` (`request.cases` given) and its view of the run's cases
/// (module documentation).
pub fn open(request: &WorkloadRequest, role: &EngineAuthorRole, session: &Path) -> Result<(EngineSubject, CaseSet<EngineDataset>), String> {
    let settings = request.cases.clone().ok_or("the request has no cases")?;
    let config = role.config();
    let engine_dir = config.engine_dir.clone();
    let stage = role.stage().cloned();
    let primary = EngineRoleConfig { engine_dir: engine_dir.clone(), inputs: config.inputs.clone(), mode: EngineRoleMode::Framework };
    let counted = stage.iter().flat_map(|s| s.sides_of(MemberRole::Counted)).map(|side| {
        (side.name.clone(), EngineDataset { workload: side.name.clone(), inputs: side.config.inputs.clone(), view: Some(side.view.clone()), case: None })
    }).collect();
    let name = stage.as_ref().map_or_else(|| request.engine.as_ref().and_then(|e| e.workloads.as_ref()).map_or_else(|| "engine".to_string(), |w| w.name.clone()), |s| s.workload.clone());
    // The primary workload's given data has a profile; the other counted workloads' have none yet.
    let facts = SubjectFacts { name, tools_role: AuthorRole::Engine, aggregate: Aggregate::Total, scored: true, case_statements: CaseStatements::Any,
        given_data: Some(GivenData::of_request(request)), profile_columns: false };
    let workload = case_workload(request)?;
    let run_root = engine_dir.parent().ok_or("the engine directory lies under its run")?;
    let machine = RunContext { work: session.to_path_buf(), host_locks: request.host_locks.clone(), author_executable: request.author_executable.clone() };
    // One subject holds the run's cases, the engine (its sessions follow one another): its share is the whole limit.
    let cases = CaseSet::new(settings, workload, run_root.join(CASES_DIRECTORY), ENGINE_KEY.to_string(), StepFiles::of_session(&engine_dir, session), machine, 1);
    Ok((EngineSubject { facts, run: request.clone(), engine_dir, session: session.to_path_buf(), primary, stage, counted }, cases))
}

/// The engine subject of the operator's commands on the step run in `run_dir` (`gendb case add|retire`: no agent, no
/// session): the run's recorded request, a role of framework work over its inputs
/// (`engine::branches::framework_session_role`), and the subject over the run's engine directory.
pub async fn open_for_operator(run_dir: &Path, framework_executable: &Path) -> Result<(EngineSubject, CaseSet<EngineDataset>, EngineAuthorRole), String> {
    let request = WorkloadRequest::read(&run_dir.join("request.json")).map_err(|e| e.to_string())?;
    let mut role = framework_session_role(&request, run_dir, framework_executable).await.map_err(|e| e.to_string())?;
    let engine_dir = role.config().engine_dir.clone();
    let (subject, cases) = open(&request, &role, &engine_dir)?;
    role.bench_mut().offer_cases(cases.names(), cases.is_step(), None);
    Ok((subject, cases, role))
}

/// The workload folder of the engine's cases: the request's `cases.workload` read in engine mode with the run's fields
/// (worker counts, timing binding, call and memory limits, timed calls, numeric tolerance, budget) and the cases'
/// limits, checked to be the request's tables and declared constraints (`case_schema_differs`).
fn case_workload(request: &WorkloadRequest) -> Result<WorkloadFolder, String> {
    let cases = request.cases.clone().ok_or("the request has no cases")?;
    let engine = request.engine.as_ref().ok_or("the engine kind's cases need an engine request")?;
    let settings = Settings {
        mode: Some(Mode::Engine),
        threads: Some(request.hardware.threads.clone()),
        budget_usd: Some(DecimalText::Text(engine.limits.max_cost_usd.decimal())),
        timing_binding: Some(engine.timing_binding.clone()),
        call_limit_seconds: Some(cases.call_limit_seconds),
        memory_limit_bytes: engine.anon_memory_limit_bytes,
        timed_calls: engine.timed_calls,
        case_data_bytes: Some(cases.data_bytes),
        case_disk_bytes: Some(cases.disk_bytes),
        numeric_tolerance: match &request.validation {
            ValidationPolicy::FormalProofs { numeric_relative_tolerance, .. } => Some(DecimalText::Text(numeric_relative_tolerance.clone())),
            ValidationPolicy::TestsAndReferences => None,
        },
        ..Settings::default()
    };
    let workload = WorkloadFolder::read(&cases.workload, settings).map_err(|e| format!("cases.workload: {e}"))?;
    let dataset = workload.schema.dataset(&BTreeMap::new());
    let same_tables = dataset.tables.len() == request.dataset.tables.len() && dataset.tables.iter().zip(&request.dataset.tables).all(|(a, b)| a.name == b.name && a.fields == b.fields);
    if !same_tables || workload.schema.constraints != request.integrity_constraints {
        return Err(format!("case_schema_differs: {}/schema.sql is not the request's tables and declared constraints", cases.workload.display()));
    }
    Ok(workload)
}

impl EngineSubject {
    /// The inputs a dataset's cells run with (`None`: the primary's given data).
    fn inputs<'a>(&'a self, dataset: Option<&'a EngineDataset>) -> &'a Arc<EngineInputs> {
        dataset.map_or(&self.primary.inputs, |d| &d.inputs)
    }

    /// Run `work` with `bench` viewing `dataset` (its workload's library, capture and statements; a case's capture with
    /// its asset home); `None`: the bench as it is (the primary's given data).
    fn on_dataset<T>(bench: &mut Workbench, dataset: Option<&EngineDataset>, work: impl FnOnce(&mut Workbench) -> T) -> T {
        let Some(dataset) = dataset else { return work(bench) };
        let at_case = |bench: &mut Workbench| match &dataset.case {
            Some(case) => bench.at_case(case, work),
            None => work(bench),
        };
        match &dataset.view {
            Some(view) => view.enter(bench, at_case),
            None => at_case(bench),
        }
    }

    /// The submission frozen in `frozen_dir` with its verified `crates`, as the step times it: numbered as the version
    /// it becomes when it replaces the head, its records its session iteration's directory.
    fn candidate_version(&self, frozen_dir: &Path, crates: &[VerifiedCrate]) -> Version {
        let tree = VersionTree::read(&self.engine_dir).unwrap_or_default();
        let next = tree.versions().filter_map(|n| version_number(&n.id)).max().map_or(0, |n| n + 1);
        let iteration = frozen_version(frozen_dir);
        let session = self.session.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        let by_workload: Map<String, Value> = crates.iter().map(|c| (c.workload.clone(), json!({"frozen":c.frozen,"library":c.library,"primary":c.primary}))).collect();
        Version {
            number: u32::try_from(next).unwrap_or(u32::MAX),
            label: format!("{session} iteration {}", iteration.unwrap_or_default()),
            records: frozen_dir.parent().unwrap_or(frozen_dir).to_path_buf(),
            iteration,
            frozen_dir: frozen_dir.to_path_buf(),
            candidate: json!({"crates":by_workload}),
            library: crates.iter().find(|c| c.primary).map(|c| c.library.clone()).unwrap_or_default(),
            evaluation: Value::Null,
        }
    }

    /// The frozen crate and verified library of `version` (a submission) on `dataset`: the primary's crate on the
    /// primary's given data and on a case, the workload's own crate on another workload's given data.
    fn candidate_crate(version: &Version, dataset: Option<&EngineDataset>) -> Result<(PathBuf, PathBuf), AdmissionError> {
        let crates = version.candidate["crates"].as_object().ok_or_else(|| AdmissionError::tool(format!("{}: no verified crates", version.label)))?;
        let workload = dataset.filter(|d| d.view.is_some()).map(|d| d.workload.as_str());
        let entry = match workload {
            Some(workload) => crates.get(workload),
            None => crates.values().find(|c| c["primary"] == true),
        };
        let workload = workload.unwrap_or("the primary");
        let entry = entry.ok_or_else(|| AdmissionError::tool(format!("{}: no verified crate of workload {workload}", version.label)))?;
        let path = |field: &str| entry[field].as_str().map(PathBuf::from).ok_or_else(|| AdmissionError::tool(format!("{}: the crate of {workload} names no {field}", version.label)));
        Ok((path("frozen")?, path("library")?))
    }

    /// Prepare the case's engine request `request` under `own` on a thread of its own with its own runtime (the role's
    /// jobs run on the owner thread's runtime), under the run's rule set, with the case's asset home `disk`.
    fn prepare_case(&self, bench: &Workbench, request: &WorkloadRequest, own: &Path, disk: CaseDisk) -> Result<EngineDataset, AdmissionError> {
        let parser = &bench.config.parser;
        let worker = &bench.runner().worker;
        let prepared = std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| e.to_string())?;
                    runtime.block_on(prepare_scale_in(request, 0, own, parser, worker)).map_err(|e| e.to_string())
                })
                .join()
                .unwrap_or_else(|_| Err("the case's preparation panicked".to_string()))
        })
        .map_err(|e| AdmissionError::tool(format!("the case's preparation: {e}")))?;
        let mut prepared = prepared;
        set_rules(&mut prepared, &self.primary.inputs.rules).map_err(|e| AdmissionError::tool(e.to_string()))?;
        let statements = prepared.inputs.sessions.iter().map(|(_, s)| s.clone()).collect();
        let case = PreparedCase { capture: prepared.data.capture.clone(), statements, home: disk.home() };
        Ok(EngineDataset { workload: self.facts.name.clone(), inputs: prepared.inputs, view: None, case: Some(case) })
    }

    fn disk(&self, prepared: &Path) -> CaseDisk {
        CaseDisk::of_prepared(prepared, self.run.cases.as_ref().map_or(0, |c| c.disk_bytes), ENGINE_KEY, 1)
    }
}

impl Subject for EngineSubject {
    type Role = EngineAuthorRole;
    type Dataset = EngineDataset;
    type Storages = EngineStorages;
    type Runner = DatasetRunner;

    fn facts(&self) -> &SubjectFacts {
        &self.facts
    }

    fn bench(role: &mut EngineAuthorRole) -> &mut Workbench {
        role.bench_mut()
    }

    fn prepare(role: &mut EngineAuthorRole, request: &RunRequest, workspace: &Path, facts: &dyn Fn(&Path) -> Value) -> Result<Value, String> {
        role.prepare_with_cases(request, workspace, facts, WORKSPACE_CASES, REPORT_FILE).map_err(|e| e.to_string())
    }

    /// The session's evaluation decided by the step between its two boundaries (module documentation): the verified
    /// crates timed as the candidate version; the given races named by their workloads for the admission; the record
    /// kept beside the frozen submission and added to the evaluation. Outside the step (initial synthesis with the case
    /// tools) the role decides as always (`Decider::Parent`).
    fn evaluate(&self, role: &mut EngineAuthorRole, frozen_dir: &Path, candidate: &Value, step: impl FnOnce(&mut Workbench, Version) -> StepTiming) -> Result<Value, String> {
        if !self.run.cases.as_ref().is_some_and(|c| c.generalize) {
            return role.evaluate_with(frozen_dir, candidate, Decider::Parent, Map::new);
        }
        let record_file = frozen_dir.join(STEP_RECORD_FILE);
        let mut step = Some(step);
        let mut decide = |bench: &mut Workbench, crates: &[VerifiedCrate]| -> StepTiming {
            let Some(step) = step.take() else {
                return StepTiming { reason: "the step decides a submission once".into(), ..StepTiming::default() };
            };
            let mut timing = step(bench, self.candidate_version(frozen_dir, crates));
            let primary = crates.iter().find(|c| c.primary).map(|c| c.workload.clone()).unwrap_or_default();
            for (name, _, _) in &mut timing.given {
                if name == GIVEN {
                    *name = primary.clone();
                }
            }
            if let Err(error) = write_json_atomic(&record_file, &timing.record) {
                timing.replaces_head = false;
                timing.reason = format!("the step's record could not be kept ({}): {error}", record_file.display());
            }
            timing
        };
        role.evaluate_with(frozen_dir, candidate, Decider::Step(&mut decide), || Map::from_iter([(STEP_FIELD.to_string(), read_json(&record_file).unwrap_or(Value::Null))]))
    }

    /// E0 (`v000`) and every admitted version after it, each with the evaluation that admitted it.
    fn versions(&self) -> Vec<Version> {
        let tree = VersionTree::read(&self.engine_dir).unwrap_or_default();
        let files = StepFiles::of_session(&self.engine_dir, &self.session);
        let mut versions: Vec<Version> = tree
            .versions()
            .filter_map(|node| {
                let number = u32::try_from(version_number(&node.id)?).ok()?;
                let admitted = json!({"admitted":node.id});
                if node.id == ROOT_VERSION {
                    return Some(Version { number, label: node.id.clone(), records: files.incumbent_records(), iteration: None, frozen_dir: node.directory(&self.engine_dir),
                        candidate: admitted, library: PathBuf::new(), evaluation: Value::Null });
                }
                let (session, iteration) = (node.session.clone()?, node.iteration?);
                let layout = RunLayout::new(&session);
                Some(Version { number, label: node.id.clone(), records: layout.iteration(iteration), iteration: (session == self.session).then_some(iteration),
                    frozen_dir: layout.frozen(iteration), candidate: admitted, library: PathBuf::new(), evaluation: read_json(&layout.evaluation(iteration)).unwrap_or(Value::Null) })
            })
            .collect();
        versions.sort_by_key(|v| v.number);
        versions
    }

    fn given_datasets(&self) -> Vec<(String, Option<EngineDataset>)> {
        std::iter::once((GIVEN.to_string(), None)).chain(self.counted.iter().map(|(name, dataset)| (name.clone(), Some(dataset.clone())))).collect()
    }

    /// The dataset's statements at its timing binding at every configured worker count, each cell's baselines its saved
    /// DuckDB and Umbra times; a cell without baselines is refused (the step scores every cell against them).
    fn cells(&self, _bench: &Workbench, dataset: Option<&EngineDataset>) -> Result<DatasetCells, AdmissionError> {
        let inputs = self.inputs(dataset);
        let binding = &inputs.training.timing_binding;
        let statements: Vec<_> = inputs.statements.official.iter().map(|s| s.statement.clone()).collect();
        let mut targets = BTreeMap::new();
        for statement in &statements {
            for &w in &inputs.workers {
                let cell = inputs.baselines.cell(&statement.template, binding, w).ok_or_else(|| {
                    AdmissionError::missing_input(format!("the cell {} at {binding} with {w} workers has no baselines: the step scores every cell against them", statement.template))
                })?;
                targets.insert((statement.template.clone(), binding.clone(), w), CellTarget { target_ns: cell.faster_ns(), duckdb_ns: Some(cell.duckdb_ns), umbra_ns: cell.umbra_ns });
            }
        }
        Ok(DatasetCells { statements, workers: inputs.workers.clone(), targets })
    }

    /// The case's engine request over its capture and flat storages, prepared like a scale of the run (module
    /// documentation).
    fn prepare_dataset(&self, bench: &mut Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<EngineDataset, AdmissionError> {
        let (capture, dataset) = case_assets::capture(workload, case, prepared, &self.run.host_locks)?;
        let folder = case_folder(workload, case, CASE_SCALE).map_err(refused)?;
        let own = prepared.join(ENGINE_KEY);
        let ctx = RunContext { work: own.clone(), host_locks: self.run.host_locks.clone(), author_executable: self.run.author_executable.clone() };
        let build: Value = read_json(&case.root.join(BUILD_FILE)).map_err(AdmissionError::tool)?;
        let data_size = DataSize { original_data_bytes: build["data_bytes"].as_u64().unwrap_or(1).max(1), measure: "manifest_original_data_bytes", source: case.root.join(BUILD_FILE) };
        let locations: BTreeMap<String, Vec<PathBuf>> = dataset.tables.iter().map(|t| (t.name.clone(), t.locations.clone())).collect();
        let base = ScaleInputs { name: CASE_SCALE.into(), locations, capture: None, data_size, baselines: None };
        let flat = case_assets::flat_storages(bench, &self.run.library, &folder, &ctx, &base, &capture, prepared)?;
        let baselines = Baselines::read(&case.root.join(BASELINES_DIRECTORY).join(CASE_SCALE)).map_err(refused)?;
        let full = ScaleInputs { capture: Some(capture), baselines: Some(baselines), ..base };
        let name = folder.settings.name_or(&case.root);
        write_inputs(&folder, &ctx.paths(Some(&name)), std::slice::from_ref(&full)).map_err(refused)?;
        let mut request = engine_request(&folder, &ctx, &[full], &flat, Some(&name), vec![]).map_err(refused)?;
        // The run's library, storage policy, run fields and limits (every dataset of one engine shares them).
        let run = &self.run;
        request.library = run.library.clone();
        request.storage_policy = run.storage_policy.clone();
        request.host_locks = run.host_locks.clone();
        request.author_executable = run.author_executable.clone();
        request.author_model = run.author_model.clone();
        request.hardware = run.hardware.clone();
        request.part_access = run.part_access.clone();
        let given = run.engine.as_ref().ok_or_else(|| AdmissionError::tool("the engine kind's run has no engine request"))?;
        let own_engine = request.engine.as_mut().ok_or_else(|| AdmissionError::tool("the case's request has no engine section"))?;
        own_engine.storage_seed = given.storage_seed.clone();
        own_engine.limits = given.limits.clone();
        own_engine.branches = given.branches;
        own_engine.anon_memory_limit_bytes = given.anon_memory_limit_bytes;
        own_engine.timed_calls = given.timed_calls;
        own_engine.reuse_libraries = given.reuse_libraries.clone();
        write_request(&own.join(PREPARED_REQUEST), &request).map_err(refused)?;
        self.prepare_case(bench, &request, &own, self.disk(prepared))
    }

    fn reopen_dataset(&self, bench: &mut Workbench, prepared: &Path) -> Result<EngineDataset, AdmissionError> {
        let own = prepared.join(ENGINE_KEY);
        let request = WorkloadRequest::read(&own.join(PREPARED_REQUEST)).map_err(|e| AdmissionError::tool(e.to_string()))?;
        self.prepare_case(bench, &request, &own, self.disk(prepared))
    }

    /// An admitted version's storages resolved at the dataset's capture, or a submission's from its frozen crate of the
    /// dataset's workload (module documentation).
    fn build_storages(&self, bench: &mut Workbench, version: &Version, dataset: Option<&EngineDataset>, out: &Path) -> Result<EngineStorages, AdmissionError> {
        let config = EngineRoleConfig { inputs: self.inputs(dataset).clone(), ..self.primary.clone() };
        if let Some(admitted) = version.candidate["admitted"].as_str() {
            let run = Self::on_dataset(bench, dataset, |bench| admitted_runnable_at(bench, &config, admitted, out))?;
            return Ok(EngineStorages { library: run.library, uses: run.inputs });
        }
        let (frozen, library) = Self::candidate_crate(version, dataset)?;
        let engine: FrozenEngine = read_json(&frozen.join("candidate.json")).map_err(AdmissionError::tool)?;
        let resolved = Self::on_dataset(bench, dataset, |bench| bench.resolve_uses_as(&engine.storage_uses, &frozen, out, TrialVerification::WholeCrate))?;
        Ok(EngineStorages { library, uses: storage_inputs(&resolved) })
    }

    fn runner(&self, _bench: &Workbench, _version: &Version, dataset: Option<&EngineDataset>, storages: EngineStorages, call_limit_seconds: u64) -> Result<DatasetRunner, AdmissionError> {
        let inputs = self.inputs(dataset).clone();
        let general = inputs.general.as_ref().ok_or_else(|| AdmissionError::tool("a general-line dataset without its general inputs"))?;
        let limits = CallLimits { call_limit_ns: call_limit_seconds.saturating_mul(1_000_000_000), ..general.call_limits };
        Ok(DatasetRunner { inputs, library: storages.library, uses: storages.uses, limits })
    }

    /// The engine tools on the held case: its inputs and capture, the primary's crate (module documentation).
    fn trial(&self, role: &mut EngineAuthorRole, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<EngineDataset, AdmissionError>) -> Result<Value, AdmissionError> {
        role.case_job(evidence_root, action, arguments, ticket, |bench, workspace| {
            let held = dataset(bench, workspace)?;
            let case = held.case.clone().ok_or_else(|| AdmissionError::tool("a held case without its prepared data"))?;
            Ok(CaseJobView { config: EngineRoleConfig { inputs: held.inputs.clone(), ..self.primary.clone() }, view: held.view.clone(), case, stage: self.stage.clone() })
        })
    }

    fn release(&self, prepared: &Path, reason: &str) -> Result<Value, AdmissionError> {
        let capture = prepared.join(CAPTURE_DIRECTORY);
        match PreparedRecord::read(&capture) {
            Ok(record) => case_assets::release_capture_assets(&self.run.library, &capture, &record.dataset, reason),
            Err(_) => Ok(json!([])),
        }
    }
}

impl SubjectPolicy for EngineRolePolicy {
    fn author_prompt_with(&self, _decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String {
        crate::prompts::engine_policy::general_author_prompt_with(input, step)
    }

    /// The engine's facts show every timing per workload (`prompts::engine_facts::general`): no matrix of its own here.
    fn given_matrix(&self, _context: &Value, _selected: Option<&Trial>) -> Value {
        Value::Null
    }
}
