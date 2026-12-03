//! The template kind: one adapter for both storage settings of a template run, plain arrays
//! (storage policy `fixed_flat`) and agent-designed storage. Its subjects are the sessions of the run, as in synthesis:
//!
//! - [`TemplateSubject`]: one query session, continued from its admitted package (E0). Its role is the query role
//!   (`query::QueryAuthorRole`), its versions are the session's iterations (`0000` is E0), its datasets are the given
//!   data and the cases it holds, its aggregate is the geometric mean over cells (`evaluation::score::Aggregate::
//!   Geometric`, as the published template results).
//! - [`StorageSubject`] (designed storage only): the workload storage session of the step, the storage role
//!   (`workload::StorageAuthorRole`) with the step's goal, the case tools and the report. It reads the admitted storages
//!   and packages, makes cases and registers storage versions next to the admitted ones. It has no timed score of its
//!   own, as in synthesis (`SubjectFacts::scored` false): its submissions are decided by the storage role's rule, and
//!   no version of it is timed.
//!
//! What both share ([`CaseInputs`]):
//! - **Opening** ([`open`], [`open_storage`]): the request's `cases` and the workload folder read with the subject's
//!   statements (named by their files, `queries[].name`), checked to be the request's tables, declared constraints and
//!   statements (`case_schema_differs`, `case_query_changed`), with the run's storage setting. A subject's case folders
//!   are `<run>/generalization/cases/<key>-<name>/` (key: the query's name in lower case, or `workload-storage`).
//! - **A case prepared for a subject** (`prepare_dataset`, under `<case>/prepared/`): the case's capture, made once and
//!   shared by every subject that holds the case (`generalization::case_assets::capture`); with plain arrays GenDB's flat
//!   storages over it (`generalization::case_assets::flat_storages`: the run's own flat packages); and the subject's own
//!   request (`prepared/<key>/request.json`:
//!   the case's statements of the subject in the subject's order, its bindings, DuckDB's answers as saved answers, the
//!   faster of DuckDB and Umbra as targets, the run's storage policy, no storage session, no early stop) prepared like a
//!   run's (`prepared/<key>/run`: statement check). A case without one of the subject's statements is refused
//!   (`case_statement_missing`). Every asset built at the capture is counted in the cases' disk
//!   (`generalization::case_assets::CaseDisk`).
//! - **Release** at retirement: every admitted storage package's asset at the case's capture, flat and designed alike
//!   (`generalization::case_assets::release_capture_assets`).
//!
//! The query subject on a dataset: its given data is one dataset (`score::GIVEN`), whose cells the query role's own
//! evaluation timed alone (E0's given cells are taken from there, `TemplateSubject::evaluated_given_cells`); its cells are the statement's
//! benchmark bindings at every configured worker count, each target the session's runtime target there (the given
//! data: the run's; a case: from its prepared request); its versions are named by their iterations (`0003`); a
//! version's storages are the uses its manifest names, resolved at the dataset's capture
//! ([`TemplateSubject::build_storages`]: with designed storage an admitted storage's asset there is built by its verified
//! builder, a workspace storage's by the version's); its runner (`query::evaluation::LibraryCellRunner`) times one cell per child, as
//! the `trial` tool does (`QuerySession::measure_cell`): the recorded verified build at the cell's binding and worker
//! count, every answer compared with the saved answers, each call stopped at the call limit by the child's watchdog (a
//! call that does not finish is the cell's last: the cell is unfinished, `evaluation::runner`), the child bounded by
//! the cell's calls times the call limit. A child that reaches that bound is an unfinished cell (a child failure: its
//! calls are unknown).
//!
//! Trust: host code, nothing proved. A case's answers are DuckDB's (saved answers, agreement only); its capture is the
//! labelled import of its data (`case_assets`).

use crate::controller::layout::RunLayout;
use crate::controller::session::{JobStart, JobTicket};
use crate::controller::records::read_json;
use crate::controller::request::{QueryObjective, WorkloadRequest};
use crate::controller::workload_run::preparation::{PreparedQuery, prepare_workload};
use crate::controller::{PromptInput, RolePolicy, RunRequest, Trial};
use crate::evaluation::cell::CellStatus;
use crate::evaluation::runner::{COLD_READ_FLOOR_BYTES, TimedStatement};
use crate::evaluation::score::Aggregate;
use crate::generalization::case_assets::{self, CAPTURE_DIRECTORY, CaseDisk};
use crate::generalization::case_set::{CASES_DIRECTORY, CaseSet, PREPARED_REQUEST, refused};
use crate::generalization::measurements::STEP_FIELD;
use crate::generalization::records::{StepFiles, frozen_version};
use crate::generalization::score::GIVEN;
use crate::generalization::subject::{CaseStatements, CellTarget, DatasetCells, EvaluatedCell, GivenData, StepTiming, Subject, SubjectFacts, SubjectPolicy, Version};
use crate::prompts::generalization::StepSections;
use crate::prompts::{StoragePolicy, VerifiedQueryPolicy, policy};
use crate::query::candidate::FrozenCandidate;
use crate::query::evaluation::{LibraryCellRunner, ResolvedStorage};
use crate::query::{PreparedCase, QueryAuthorRole, QuerySession};
use crate::tools::bench::{FrozenQuery, Workbench};
use crate::tools::AuthorRole;
use crate::workload::StorageAuthorRole;
use crate::workload_folder::case::admission::{BASELINES_DIRECTORY, case_folder};
use crate::workload_folder::case::{BUILD_FILE, CASE_SCALE, Case};
use crate::workload_folder::data::DataSize;
use crate::workload_folder::requests::{Baselines, RunContext, ScaleInputs, templates_request};
use crate::workload_folder::settings::{Goal, Mode, Settings, Storage};
use crate::workload_folder::{WorkloadFolder, write_request};
use gendb_frontend::parser::SqlParser;
use gendb_storage::import::PreparedRecord;
use gendb_runtime::worker::UnfinishedReason;
use gendb_verification::admission::AdmissionError;
use gendb_verification::admission::validation::checked_cell_status;
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The key of the workload storage session's case folders and prepared data.
const STORAGE_KEY: &str = "workload-storage";

/// What both subjects of the template kind need to prepare a case for their statements (module documentation).
struct CaseInputs {
    /// The run's request: its library, storage policy, host locks, author executable and model, cases' limits.
    run: WorkloadRequest,
    /// The subject's statements by name, in its bench's statement order.
    statements: Vec<String>,
    /// The subject's key (its case folders' prefix and its prepared directory under a case's `prepared/`).
    key: String,
}

impl CaseInputs {
    /// The subject's own prepared directory of a case whose prepared directory is `prepared`.
    fn own(&self, prepared: &Path) -> PathBuf {
        prepared.join(&self.key)
    }

    /// The case's asset home: the cases' disk of its capture under `prepared`.
    fn disk(&self, prepared: &Path) -> CaseDisk {
        CaseDisk::of_prepared(prepared, self.run.cases.as_ref().map_or(0, |c| c.disk_bytes), &self.key, case_sessions(&self.run, &self.key))
    }

    /// The subject's request over the case (module documentation), with the case's capture made first.
    fn request(&self, bench: &Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<WorkloadRequest, AdmissionError> {
        let (capture, dataset) = case_assets::capture(workload, case, prepared, &self.run.host_locks)?;
        let mut folder = case_folder(workload, case, CASE_SCALE).map_err(refused)?;
        let mut ordered = vec![];
        for name in &self.statements {
            let position = folder.queries.iter().position(|q| q.name == *name).ok_or_else(|| {
                AdmissionError::refusal(format!("case_statement_missing: case {} has no statement {name} (it was made for other statements; make a case with this one)", case.name()))
            })?;
            ordered.push(folder.queries.swap_remove(position));
        }
        folder.queries = ordered;
        let own = self.own(prepared);
        let ctx = RunContext { work: own.clone(), host_locks: self.run.host_locks.clone(), author_executable: self.run.author_executable.clone() };
        let build: Value = read_json(&case.root.join(BUILD_FILE)).map_err(AdmissionError::tool)?;
        let data_size = DataSize { original_data_bytes: build["data_bytes"].as_u64().unwrap_or(1).max(1), measure: "manifest_original_data_bytes", source: case.root.join(BUILD_FILE) };
        let locations: BTreeMap<String, Vec<PathBuf>> = dataset.tables.iter().map(|t| (t.name.clone(), t.locations.clone())).collect();
        let base = ScaleInputs { name: CASE_SCALE.into(), locations, capture: None, data_size, baselines: None };
        if self.run.storage_policy.is_fixed_flat() {
            case_assets::flat_storages(bench, &self.run.library, &folder, &ctx, &base, &capture, prepared)?;
        }
        let baselines = Baselines::read(&case.root.join(BASELINES_DIRECTORY).join(CASE_SCALE)).map_err(refused)?;
        let full = ScaleInputs { capture: Some(capture.clone()), baselines: Some(baselines), ..base };
        let mut request = templates_request(&folder, &ctx, &full).map_err(refused)?;
        request.library = self.run.library.clone();
        request.storage_policy = self.run.storage_policy.clone();
        request.workload_storage = None;
        request.data_allowance = None;
        request.output_home = None;
        request.cases = None;
        request.max_concurrent_queries = 1;
        request.max_concurrent_preparations = None;
        request.author_model = self.run.author_model.clone();
        for query in &mut request.queries {
            if let QueryObjective::ExecutionTime { early_stop, .. } = &mut query.objective {
                *early_stop = None;
            }
        }
        Ok(request)
    }

    /// Prepare the admitted case `case` for the subject under `prepared` (module documentation).
    fn prepare(&self, bench: &mut Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        let request = self.request(bench, workload, case, prepared)?;
        let own = self.own(prepared);
        write_request(&own.join(PREPARED_REQUEST), &request).map_err(refused)?;
        prepare_case(&request, &own.join("run"), self.disk(prepared), &bench.config.parser, &bench.runner().worker)
    }

    /// A held case prepared again from the subject's recorded request under `prepared` (a resumed controller).
    fn reopen(&self, bench: &mut Workbench, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        let own = self.own(prepared);
        let request = WorkloadRequest::read(&own.join(PREPARED_REQUEST)).map_err(|e| AdmissionError::tool(e.to_string()))?;
        prepare_case(&request, &own.join("run"), self.disk(prepared), &bench.config.parser, &bench.runner().worker)
    }

    /// Release every package's asset at the case's capture under `prepared` (module documentation).
    fn release(&self, prepared: &Path, reason: &str) -> Result<Value, AdmissionError> {
        let capture = prepared.join(CAPTURE_DIRECTORY);
        match PreparedRecord::read(&capture) {
            Ok(record) => case_assets::release_capture_assets(&self.run.library, &capture, &record.dataset, reason),
            Err(_) => Ok(json!([])),
        }
    }
}

/// The workload folder of a subject's cases (module documentation): read with `names` (the request's queries by
/// name) under the run's storage setting and the cases' limits, checked against the request.
fn case_workload(request: &WorkloadRequest, names: &[String]) -> Result<WorkloadFolder, String> {
    let settings = request.cases.clone().ok_or("the request has no cases")?;
    let folder_settings = Settings {
        mode: Some(Mode::Templates),
        goal: Some(Goal::Fast),
        storage: Some(if request.storage_policy.is_fixed_flat() { Storage::Plain } else { Storage::Designed }),
        queries: Some(names.to_vec()),
        // The case cells' worker counts (`CasesRequest::workers`): the cases' checks, requests and timings read them.
        threads: Some(settings.case_workers(&request.hardware.threads)),
        case_data_bytes: Some(settings.data_bytes),
        case_disk_bytes: Some(settings.disk_bytes),
        call_limit_seconds: Some(settings.call_limit_seconds),
        numeric_tolerance: match &request.validation {
            gendb_verification::admission::ValidationPolicy::FormalProofs { numeric_relative_tolerance, .. } => {
                Some(crate::workload_folder::settings::DecimalText::Text(numeric_relative_tolerance.clone()))
            }
            _ => None,
        },
        ..Settings::default()
    };
    let workload = WorkloadFolder::read(&settings.workload, folder_settings).map_err(|e| format!("cases.workload: {e}"))?;
    let dataset = workload.schema.dataset(&BTreeMap::new());
    let same_tables = dataset.tables.len() == request.dataset.tables.len()
        && dataset.tables.iter().zip(&request.dataset.tables).all(|(a, b)| a.name == b.name && a.fields == b.fields);
    if !same_tables || workload.schema.constraints != request.integrity_constraints {
        return Err(format!("case_schema_differs: {}/schema.sql is not the request's tables and declared constraints", settings.workload.display()));
    }
    for name in names {
        let requested = request.queries.iter().find(|q| q.name.as_deref() == Some(name.as_str()));
        let folder_query = workload.queries.iter().find(|q| q.name == *name);
        if requested.zip(folder_query).is_none_or(|(r, f)| r.sql.trim() != f.sql.trim()) {
            return Err(format!("case_query_changed: the workload folder's {name} is not the request's statement of that name"));
        }
    }
    Ok(workload)
}

/// The run's root of a session directory `<run>/queries/query-NNNN` or `<run>/workload-storage/session`.
fn run_root(session: &Path) -> Result<&Path, String> {
    session.parent().and_then(Path::parent).ok_or_else(|| "a session lies two levels below its run".to_string())
}

/// The run's sessions that hold cases at the same time, among which the cases' disk limit is shared
/// (`workload_folder::case::disk`), for the subject whose case folders are named `key`: the workload storage session
/// runs alone, before every query session (1); the query sessions run `max_concurrent_queries` at a time, so a query
/// session shares the limit with at most that many, and never with more than the run's sessions that can hold cases
/// (`CasesRequest::sessions`, counted when the run's request was made, so a request made for one session keeps it; an
/// older request without it: its own sessions). A session's close gives back the prepared data of the cases no open
/// session holds (`case_set`, release at close), so the sessions that run later find that room again.
fn case_sessions(request: &WorkloadRequest, key: &str) -> u64 {
    if key == STORAGE_KEY {
        return 1;
    }
    let own = request.queries.len() as u64 + u64::from(request.workload_storage.is_some());
    let run = request.cases.as_ref().and_then(|c| c.sessions).unwrap_or(own);
    run.min(request.max_concurrent_queries as u64).max(1)
}

/// The subject's view of the run's cases.
fn case_set(request: &WorkloadRequest, workload: WorkloadFolder, key: &str, session: &Path) -> Result<CaseSet<PreparedCase>, String> {
    let settings = request.cases.clone().ok_or("the request has no cases")?;
    let machine = RunContext { work: session.to_path_buf(), host_locks: request.host_locks.clone(), author_executable: request.author_executable.clone() };
    Ok(CaseSet::new(settings, workload, run_root(session)?.join(CASES_DIRECTORY), key.to_string(), StepFiles::of(session), machine, case_sessions(request, key)))
}

/// The template kind's subject of one query session (module documentation).
pub struct TemplateSubject {
    facts: SubjectFacts,
    inputs: CaseInputs,
    /// The query session's directory (its iterations are the versions).
    session: PathBuf,
}

/// The template subject of query `index` of `request` (`request.cases` given) in the session directory `session`, and
/// its view of the run's cases (module documentation).
pub fn open(request: &WorkloadRequest, index: usize, session: &Path) -> Result<(TemplateSubject, CaseSet<PreparedCase>), String> {
    let name = request.queries[index].name.clone().ok_or("cases: a query of a run with cases is named by its file in the workload folder (queries[].name)")?;
    let workload = case_workload(request, std::slice::from_ref(&name))?;
    let key = name.to_ascii_lowercase();
    let mut cases = case_set(request, workload, &key, session)?;
    // What the session continues (an earlier step session's cases and report, the operator's findings:
    // `case_continue`).
    let query = &request.queries[index];
    cases.continued = crate::generalization::case_continue::Continued { cases_from: query.cases_from.clone(), findings: query.findings.clone() };
    let inputs = CaseInputs { run: request.clone(), statements: vec![name.clone()], key };
    let facts = SubjectFacts { name, tools_role: AuthorRole::Query, aggregate: Aggregate::Geometric, scored: true, case_statements: CaseStatements::Templates,
        given_data: Some(GivenData::of_request(request)), profile_columns: true };
    Ok((TemplateSubject { facts, inputs, session: session.to_path_buf() }, cases))
}

/// The template subject of query `query` of the step run in `run_dir` for the operator's commands (`gendb case
/// add|retire`: no agent, no session run): the run's recorded request, that query prepared alone (its statement check,
/// the run's capture reopened; records under `<run>/generalization/root/<query>/`), its query role over the prepared
/// data, and the subject over its session `<run>/queries/query-NNNN`.
pub async fn open_for_operator(run_dir: &Path, query: &str, worker: &Path) -> Result<(TemplateSubject, CaseSet<PreparedCase>, QueryAuthorRole), String> {
    let request = WorkloadRequest::read(&run_dir.join("request.json")).map_err(|e| e.to_string())?;
    let index = request.queries.iter().position(|q| q.name.as_deref() == Some(query)).ok_or_else(|| format!("{query} is no query of the run (queries[].name)"))?;
    let alone = WorkloadRequest { queries: vec![request.queries[index].clone()], ..request.clone() };
    let parser = SqlParser::from_environment().map_err(|e| e.to_string())?;
    let records = run_dir.join("generalization/root").join(query);
    let prepared = prepare_workload(&alone, &records, &parser, worker).await.map_err(|e| e.to_string())?;
    let data = prepared.data.ok_or_else(|| format!("{query}: its statement was refused before the data was prepared"))?;
    let session = match prepared.queries.into_iter().next() {
        Some(PreparedQuery::Ready(session)) => session,
        _ => return Err(format!("{query}: its statement was refused")),
    };
    let (mut role, _) = crate::controller::workload_run::sessions::query_session(&alone, 0, session, &data, &parser);
    let session_dir = crate::controller::workload_run::lifecycle::query_directory(run_dir, index);
    let (subject, cases) = open(&request, index, &session_dir)?;
    role.bench().offer_cases(cases.names(), cases.is_step(), cases.is_step().then_some(cases.settings.call_limit_seconds));
    // The bench builds the storages that a timing at a case needs into its trial and diagnostic records, which live in an
    // author workspace's session directory: the operator's commands open one of their own (no author writes there;
    // without it, the head's timing at a case of a designed-storage run fails `missing_input`, "the author workspace is
    // not prepared").
    role.bench().open_workspace(&records.join(ROOT_WORKSPACE)).map_err(|e| e.to_string())?;
    Ok((subject, cases, role))
}

/// The author workspace that the operator's commands open for the bench (`open_for_operator`), under the subject's records
/// of those commands (`generalization/root/<query>/`).
const ROOT_WORKSPACE: &str = "root-workspace";

impl TemplateSubject {
    /// The frozen query of `version`.
    fn frozen(version: &Version) -> Result<FrozenQuery, AdmissionError> {
        let candidate: FrozenCandidate = serde_json::from_value(version.candidate.clone()).map_err(AdmissionError::tool)?;
        Ok(FrozenQuery { statement: 0, candidate, frozen_dir: version.frozen_dir.clone(), manifest: crate::query::candidate::MANIFEST_FILE.to_string() })
    }
}

/// The query session of `dataset` on `bench` (the given data's: the bench's own statement).
fn session_of(bench: &Workbench, dataset: Option<&PreparedCase>) -> Arc<QuerySession> {
    dataset.map_or_else(|| bench.statements[0].clone(), |case| case.statements[0].clone())
}

impl Subject for TemplateSubject {
    type Role = QueryAuthorRole;
    type Dataset = PreparedCase;
    type Storages = Vec<ResolvedStorage>;
    type Runner = LibraryCellRunner;

    fn facts(&self) -> &SubjectFacts {
        &self.facts
    }

    fn bench(role: &mut QueryAuthorRole) -> &mut Workbench {
        role.bench()
    }

    fn prepare(role: &mut QueryAuthorRole, request: &RunRequest, workspace: &Path, facts: &dyn Fn(&Path) -> Value) -> Result<Value, String> {
        role.prepare_author(request, workspace, Some(facts)).map_err(|e| e.to_string())
    }

    /// The query role's evaluation; on a verified build the step times it as iteration `NNNN` of the session, and its
    /// record joins the evaluation (the selection is the session's, at its close).
    fn evaluate(&self, role: &mut QueryAuthorRole, frozen_dir: &Path, candidate: &Value, step: impl FnOnce(&mut Workbench, Version) -> StepTiming) -> Result<Value, String> {
        role.evaluate_with(frozen_dir, candidate, |bench, library| {
            let record = match frozen_version(frozen_dir) {
                Some(number) => {
                    let records = frozen_dir.parent().unwrap_or(frozen_dir).to_path_buf();
                    let version = Version { number, label: format!("{number:04}"), records, iteration: Some(number), frozen_dir: frozen_dir.to_path_buf(), candidate: candidate.clone(),
                        library: library.to_path_buf(), evaluation: Value::Null };
                    step(bench, version).record
                }
                None => json!({"status":"not_timed","error":"the frozen directory is not an iteration's"}),
            };
            Map::from_iter([(STEP_FIELD.to_string(), record)])
        })
    }

    /// Every iteration of the session whose evaluation is eligible, with its frozen candidate, its verified build and
    /// its evaluation.
    fn versions(&self) -> Vec<Version> {
        let layout = RunLayout::new(&self.session);
        StepFiles::of(&self.session)
            .iterations()
            .into_iter()
            .filter_map(|number| {
                let evaluation: Value = read_json(&layout.evaluation(number)).ok()?;
                let library = evaluation["library"].as_str().map(PathBuf::from).filter(|_| evaluation["eligible"] == true)?;
                let candidate: Value = read_json(&layout.frozen_candidate(number)).ok()?;
                Some(Version { number, label: format!("{number:04}"), records: layout.iteration(number), iteration: Some(number), frozen_dir: layout.frozen(number), candidate, library, evaluation })
            })
            .collect()
    }

    fn given_datasets(&self) -> Vec<(String, Option<PreparedCase>)> {
        vec![(GIVEN.to_string(), None)]
    }

    /// The statement's benchmark bindings at every configured worker count, each cell's target the session's runtime
    /// target there; a cell without a target is refused (the step's cells are scored against their targets).
    fn cells(&self, bench: &Workbench, dataset: Option<&PreparedCase>) -> Result<DatasetCells, AdmissionError> {
        let session = session_of(bench, dataset);
        let statement = session.statement();
        let name = &self.facts.name;
        let statements: Vec<TimedStatement> = statement.benchmark_names().into_iter().map(|binding| TimedStatement { template: name.clone(), variant: None, binding: binding.to_string(), ast: vec![] }).collect();
        let targets: BTreeMap<(String, String, usize), CellTarget> = session
            .runtime_targets
            .iter()
            .map(|t| ((name.clone(), t.binding_name().to_string(), t.workers), CellTarget { target_ns: t.median_ns, duckdb_ns: None, umbra_ns: None }))
            .collect();
        let workers = session.worker_counts.clone();
        if let Some((binding, w)) = statements.iter().flat_map(|s| workers.iter().map(move |&w| (s.binding.as_str(), w))).find(|(b, w)| !targets.contains_key(&(name.clone(), b.to_string(), *w))) {
            return Err(AdmissionError::missing_input(format!("the cell {binding} at {w} workers has no runtime target: the step scores every cell against the faster baseline")));
        }
        Ok(DatasetCells { statements, workers, targets })
    }

    /// The query role's evaluation timed every benchmark cell of the given data alone, in its own child, 1 warm + 3 hot
    /// calls (`QuerySession::evaluate_submission`, its `measurements`): each cell's state under the call limit (a call
    /// past it: unfinished; an answer not compared: unchecked) and its median hot call. `None` without measurements.
    fn evaluated_given_cells(&self, evaluation: &Value, call_limit_ns: u64) -> Option<Vec<(String, Vec<EvaluatedCell>)>> {
        let measured = evaluation["measurements"].as_array()?;
        let cells = measured.iter().map(|m| evaluated_cell(&self.facts.name, m, call_limit_ns)).collect::<Option<Vec<_>>>()?;
        Some(vec![(GIVEN.to_string(), cells)])
    }

    fn prepare_dataset(&self, bench: &mut Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        self.inputs.prepare(bench, workload, case, prepared)
    }

    fn reopen_dataset(&self, bench: &mut Workbench, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        self.inputs.reopen(bench, prepared)
    }

    /// The uses the version's manifest names, resolved at the dataset's capture (the given data: the bench's own; a
    /// case: its assets counted in the cases' disk, `Workbench::at_case`).
    fn build_storages(&self, bench: &mut Workbench, version: &Version, dataset: Option<&PreparedCase>, out: &Path) -> Result<Vec<ResolvedStorage>, AdmissionError> {
        let frozen = Self::frozen(version)?;
        match dataset {
            None => bench.resolve_storages(&frozen, out),
            Some(case) => bench.at_case(case, |bench| bench.resolve_storages(&frozen, out)),
        }
    }

    fn runner(&self, bench: &Workbench, version: &Version, dataset: Option<&PreparedCase>, storages: Vec<ResolvedStorage>, call_limit_seconds: u64) -> Result<LibraryCellRunner, AdmissionError> {
        Ok(LibraryCellRunner { session: session_of(bench, dataset), library: version.library.clone(), storages, call_limit_seconds })
    }

    fn trial(&self, role: &mut QueryAuthorRole, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<PreparedCase, AdmissionError>) -> Result<Value, AdmissionError> {
        role.bench().job(AuthorRole::Query, evidence_root, action, arguments, ticket, |bench, workspace, job, action, arguments| {
            if arguments.statement.is_some() || arguments.engine_arguments_given() {
                return Err(AdmissionError::missing_input("a query author's trial on a case takes candidate, case and the trial arguments; statement, templates, binding and sql are other roles' arguments"));
            }
            let at = dataset(bench, workspace)?;
            bench.query_job(workspace, job, 0, action, arguments, Some(&at))
        })
    }

    /// The trial with its build and timing on a thread of their own (`tools::bench::Workbench::query_job_part`).
    fn start_trial(&self, role: &mut QueryAuthorRole, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<PreparedCase, AdmissionError>) -> JobStart {
        role.bench().start_job(AuthorRole::Query, evidence_root, action, arguments, ticket, |bench, workspace, job, action, arguments| {
            if arguments.statement.is_some() || arguments.engine_arguments_given() {
                return Err(AdmissionError::missing_input("a query author's trial on a case takes candidate, case and the trial arguments; statement, templates, binding and sql are other roles' arguments"));
            }
            let at = dataset(bench, workspace)?;
            bench.query_job_part(workspace, job, 0, action, arguments, Some(&at))
        })
    }

    fn release(&self, prepared: &Path, reason: &str) -> Result<Value, AdmissionError> {
        self.inputs.release(prepared, reason)
    }
}

/// One benchmark cell of the query role's evaluation (`measurements[]`: `binding`, `workers`, `status`, `median_ns`,
/// `samples_ns`, `warm_ns`, `process_io.read_bytes_per_call`) of the statement `template`, as the step reads it
/// ([`TemplateSubject::evaluated_given_cells`]): under the cold-call rule (`evaluation::runner::cold_call`; the
/// evaluation's calls run to their end) a call past the limit that read at least
/// `evaluation::runner::COLD_READ_FLOOR_BYTES` from the device is left out: the warm call is in no cell time, and a cold
/// hot call leaves the median of the others (for example a warm call of 74.8 s that read 4.52 GB, hot calls 2.4–2.6 s).
/// `None` when the record lacks its binding, worker count or median, or every hot call was cold (no time to judge).
fn evaluated_cell(template: &str, measured: &Value, call_limit_ns: u64) -> Option<EvaluatedCell> {
    let recorded_median = measured["median_ns"].as_u64()?;
    let samples: Vec<u64> = measured["samples_ns"].as_array().into_iter().flatten().filter_map(Value::as_u64).collect();
    let reads: Vec<Option<u64>> = measured["process_io"]["read_bytes_per_call"].as_array().into_iter().flatten().map(Value::as_u64).collect();
    let cold = |call: usize, ns: u64| ns > call_limit_ns && reads.get(call).copied().flatten().is_some_and(|bytes| bytes >= COLD_READ_FLOOR_BYTES);
    let warm = measured["warm_ns"].as_u64();
    let calls = warm.into_iter().map(|ns| (0, ns)).chain(samples.iter().enumerate().map(|(i, &ns)| (i + 1, ns)));
    let cold_calls: Vec<Value> = calls.filter(|&(call, ns)| cold(call, ns)).map(|(call, ns)| json!({"call":call,"wall_ns":ns,"read_bytes":reads[call]})).collect();
    let hot: Vec<u64> = samples.iter().enumerate().filter(|&(i, &ns)| !cold(i + 1, ns)).map(|(_, &ns)| ns).collect();
    if hot.is_empty() {
        return None;
    }
    let median_ns = if hot.len() == samples.len() { recorded_median } else {
        let mut ordered = hot.clone();
        ordered.sort_unstable();
        ordered[ordered.len() / 2]
    };
    let within = warm.is_none_or(|ns| ns <= call_limit_ns || cold(0, ns)) && hot.iter().all(|&ns| ns <= call_limit_ns);
    let cell = match (within, checked_cell_status(&measured["status"])) {
        (false, _) => CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit },
        (true, true) => CellStatus::Finished { median_ns },
        (true, false) => CellStatus::Unchecked { median_ns },
    };
    Some(EvaluatedCell { template: template.to_string(), binding: measured["binding"].as_str()?.to_string(), workers: usize::try_from(measured["workers"].as_u64()?).ok()?, cell,
        hot_calls: u32::try_from(hot.len()).ok()?, cold_calls })
}

impl SubjectPolicy for VerifiedQueryPolicy {
    fn author_prompt_with(&self, decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String {
        policy::author_prompt_with(decisions, input, step)
    }

    fn given_matrix(&self, context: &Value, selected: Option<&Trial>) -> Value {
        policy::selected_matrix(context, selected)
    }
}

/// The template kind's subject of the workload storage session of the step (module documentation): no version of it
/// is timed, so it has no cells, storages or runner of its own.
pub struct StorageSubject {
    facts: SubjectFacts,
    inputs: CaseInputs,
}

/// The storage subject of `request` (`request.cases` given) over the ready `statements` of the storage session in the
/// session directory `session`, and its view of the run's cases (module documentation).
pub fn open_storage(request: &WorkloadRequest, statements: &[Arc<QuerySession>], session: &Path) -> Result<(StorageSubject, CaseSet<PreparedCase>), String> {
    let names = statements
        .iter()
        .map(|s| {
            request.queries.iter().find(|q| q.sql.trim() == s.statement().sql.trim()).and_then(|q| q.name.clone())
                .ok_or_else(|| "cases: every statement of a run with cases is named by its file in the workload folder (queries[].name)".to_string())
        })
        .collect::<Result<Vec<String>, String>>()?;
    let workload = case_workload(request, &names)?;
    let cases = case_set(request, workload, STORAGE_KEY, session)?;
    let facts = SubjectFacts { name: "workload storage".into(), tools_role: AuthorRole::WorkloadStorage, aggregate: Aggregate::Geometric, scored: false,
        case_statements: CaseStatements::Templates, given_data: Some(GivenData::of_request(request)), profile_columns: false };
    Ok((StorageSubject { facts, inputs: CaseInputs { run: request.clone(), statements: names, key: STORAGE_KEY.into() } }, cases))
}

/// The refusal of a timing of the storage subject (it has none).
fn untimed() -> AdmissionError {
    AdmissionError::tool("the workload storage session of the step has no timed version (its submissions are decided by the storage role's rule)")
}

impl Subject for StorageSubject {
    type Role = StorageAuthorRole;
    type Dataset = PreparedCase;
    type Storages = ();
    type Runner = LibraryCellRunner;

    fn facts(&self) -> &SubjectFacts {
        &self.facts
    }

    fn bench(role: &mut StorageAuthorRole) -> &mut Workbench {
        role.bench()
    }

    fn prepare(role: &mut StorageAuthorRole, request: &RunRequest, workspace: &Path, facts: &dyn Fn(&Path) -> Value) -> Result<Value, String> {
        role.prepare_author(request, workspace, Some(facts)).map_err(|e| e.to_string())
    }

    /// The storage role's own evaluation: no field of the step is added (no version of it is timed).
    fn evaluate(&self, role: &mut StorageAuthorRole, frozen_dir: &Path, candidate: &Value, _step: impl FnOnce(&mut Workbench, Version) -> StepTiming) -> Result<Value, String> {
        role.evaluate_submission(frozen_dir, candidate)
    }

    fn versions(&self) -> Vec<Version> {
        vec![]
    }

    fn given_datasets(&self) -> Vec<(String, Option<PreparedCase>)> {
        vec![]
    }

    fn cells(&self, _bench: &Workbench, _dataset: Option<&PreparedCase>) -> Result<DatasetCells, AdmissionError> {
        Err(untimed())
    }

    fn prepare_dataset(&self, bench: &mut Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        self.inputs.prepare(bench, workload, case, prepared)
    }

    fn reopen_dataset(&self, bench: &mut Workbench, prepared: &Path) -> Result<PreparedCase, AdmissionError> {
        self.inputs.reopen(bench, prepared)
    }

    fn build_storages(&self, _bench: &mut Workbench, _version: &Version, _dataset: Option<&PreparedCase>, _out: &Path) -> Result<(), AdmissionError> {
        Err(untimed())
    }

    fn runner(&self, _bench: &Workbench, _version: &Version, _dataset: Option<&PreparedCase>, _storages: (), _call_limit_seconds: u64) -> Result<LibraryCellRunner, AdmissionError> {
        Err(untimed())
    }

    /// A diagnostic query crate of the named statement over the author's storages on the held case.
    fn trial(&self, role: &mut StorageAuthorRole, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<PreparedCase, AdmissionError>) -> Result<Value, AdmissionError> {
        role.bench().job(AuthorRole::WorkloadStorage, evidence_root, action, arguments, ticket, |bench, workspace, job, action, arguments| {
            if arguments.engine_arguments_given() {
                return Err(AdmissionError::missing_input("templates, binding and sql are engine-tool arguments"));
            }
            let statement = arguments.statement.ok_or_else(|| AdmissionError::missing_input(format!("statement must name a workload statement (0..{})", bench.statements.len())))?;
            let at = dataset(bench, workspace)?;
            bench.query_job(workspace, job, statement, action, arguments, Some(&at))
        })
    }

    fn release(&self, prepared: &Path, reason: &str) -> Result<Value, AdmissionError> {
        self.inputs.release(prepared, reason)
    }
}

impl SubjectPolicy for StoragePolicy {
    fn author_prompt_with(&self, decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String {
        policy::storage_author_prompt_with(decisions, input, step)
    }

    /// The storage session has no matrix of its own.
    fn given_matrix(&self, _context: &Value, _selected: Option<&Trial>) -> Value {
        Value::Null
    }
}

/// Prepare a case's request (`prepare_workload`, on a thread of its own with its own runtime: the role's jobs run on the
/// owner thread's runtime): every statement's session (in request order) over the case's capture, with the case's asset
/// home `disk`.
fn prepare_case(request: &WorkloadRequest, root: &Path, disk: CaseDisk, parser: &SqlParser, worker: &Path) -> Result<PreparedCase, AdmissionError> {
    let prepared = std::thread::scope(|scope| {
        scope
            .spawn(|| {
                let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| e.to_string())?;
                runtime.block_on(prepare_workload(request, root, parser, worker)).map_err(|e| e.to_string())
            })
            .join()
            .unwrap_or_else(|_| Err("the case's preparation panicked".to_string()))
    })
    .map_err(|e| AdmissionError::tool(format!("the case's preparation: {e}")))?;
    let data = prepared.data.ok_or_else(|| AdmissionError::refusal("case_statement_refused: the case's statements were refused before its data was prepared"))?;
    let statements = prepared
        .queries
        .into_iter()
        .map(|query| match query {
            PreparedQuery::Ready(session) => Ok(session),
            PreparedQuery::Refused(record) => Err(AdmissionError::refusal(format!("case_statement_refused: {}", record["error"]))),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if statements.is_empty() {
        return Err(AdmissionError::tool("the case's request has no query"));
    }
    Ok(PreparedCase { capture: data.capture, statements, home: disk.home() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::limits::tests::limits;
    use serde_json::json;

    /// E0's given cells are its evaluation's (a recorded incumbent's cell, binding v0 at 1 worker: warm 24.9 s, hot
    /// calls 2.65, 2.31 and 2.26 s): finished with its median and 3 hot calls under the 60 s call limit; a call past
    /// the limit makes the cell unfinished; an answer not compared, unchecked; a record without its median is no cell.
    #[test]
    fn the_incumbents_given_cells_are_its_evaluations() {
        let measured = json!({"binding":"v0","workers":1,"status":"saved_answers_agree","median_ns":2_310_604_652u64,"samples_ns":[2_653_297_568u64, 2_310_604_652u64, 2_261_242_503u64],
            "warm_ns":24_861_556_855u64});
        let cell = evaluated_cell("Q21", &measured, 60_000_000_000).unwrap();
        assert_eq!((cell.binding.as_str(), cell.workers, cell.cell, cell.hot_calls), ("v0", 1, CellStatus::Finished { median_ns: 2_310_604_652 }, 3));
        assert_eq!(evaluated_cell("Q21", &measured, 20_000_000_000).unwrap().cell, CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }, "the warm call past a 20 s limit");
        let mut unchecked = measured.clone();
        unchecked["status"] = json!("not_compared");
        assert_eq!(evaluated_cell("Q21", &unchecked, 60_000_000_000).unwrap().cell, CellStatus::Unchecked { median_ns: 2_310_604_652 });
        unchecked["median_ns"] = Value::Null;
        assert!(evaluated_cell("Q21", &unchecked, 60_000_000_000).is_none());
    }

    /// The cold-call rule on E0's evaluation (a recorded `iterations/0000/evaluation.json`, v0 at 1 worker: warm
    /// 74.78 s with 4.52 GB read from the device, hot calls 2.61, 2.44 and 2.44 s from memory): the cold warm call
    /// does not decide the cell, which finished with its recorded median; the record keeps the cold call. A warm call
    /// past the limit from memory still makes the cell unfinished; a cold hot call is left out of the median; a cell
    /// whose hot calls were all cold has no state.
    #[test]
    fn a_cold_call_of_the_evaluation_does_not_decide_the_incumbents_cell() {
        let measured = json!({"binding":"v0","workers":1,"status":"saved_answers_agree","median_ns":2_444_919_241u64,"samples_ns":[2_614_903_871u64, 2_444_919_241u64, 2_435_749_246u64],
            "warm_ns":74_781_100_128u64,"process_io":{"read_bytes":0,"read_bytes_per_call":[4_520_591_360u64, 0, 0, 0]}});
        let cell = evaluated_cell("Q06", &measured, 60_000_000_000).unwrap();
        assert_eq!((cell.cell, cell.hot_calls), (CellStatus::Finished { median_ns: 2_444_919_241 }, 3));
        assert_eq!(cell.cold_calls, [json!({"call":0,"wall_ns":74_781_100_128u64,"read_bytes":4_520_591_360u64})]);
        let mut from_memory = measured.clone();
        from_memory["process_io"]["read_bytes_per_call"] = json!([0, 0, 0, 0]);
        assert_eq!(evaluated_cell("Q06", &from_memory, 60_000_000_000).unwrap().cell, CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit });
        let mut cold_hot = measured.clone();
        cold_hot["samples_ns"] = json!([2_614_903_871u64, 61_000_000_000u64, 2_435_749_246u64]);
        cold_hot["process_io"]["read_bytes_per_call"] = json!([4_520_591_360u64, 0, 900_000_000u64, 0]);
        let cell = evaluated_cell("Q06", &cold_hot, 60_000_000_000).unwrap();
        assert_eq!((cell.cell, cell.hot_calls), (CellStatus::Finished { median_ns: 2_614_903_871 }, 2), "the median of the two hot calls from memory (the upper one)");
        cold_hot["samples_ns"] = json!([61_000_000_000u64]);
        cold_hot["process_io"]["read_bytes_per_call"] = json!([4_520_591_360u64, 900_000_000u64]);
        assert!(evaluated_cell("Q06", &cold_hot, 60_000_000_000).is_none());
    }

    /// The sessions that hold cases at the same time: a query session shares the limit with at most
    /// `max_concurrent_queries` sessions and never with more than the run's count (`cases.sessions`, recorded when the
    /// run's request is made: a request made for one of four query sessions, a render, keeps 4; an older request
    /// without it counts its own); the workload storage session runs alone.
    #[test]
    fn the_disk_share_is_over_the_sessions_that_run_at_once() {
        let query = json!({"name":"Q02","sql":"SELECT 1","limits":limits(),"parameters":[],"objective":{"kind":"execution_time","bindings":[],"targets":[]}});
        let request = |cases: Value, at_once: usize| -> WorkloadRequest {
            serde_json::from_value(json!({"format_version":2,"dataset":{"tables":[]},"queries":[query.clone()],"hardware":{"threads":[1]},"max_concurrent_queries":at_once,
                "author_executable":"claude","library":"/l","barriers":{"activity_lock":"/a","build_lock":"/b","race_lock":"/r"},"storage_policy":{"kind":"fixed_flat"},
                "validation":{"kind":"formal_proofs","numeric_relative_tolerance":"1e-9","required_engines":[],"saved_answers":[]},"cases":cases})).unwrap()
        };
        let cases = json!({"workload":"/w","data_bytes":10,"disk_bytes":200,"call_limit_seconds":60,"generalize":true});
        assert_eq!(case_sessions(&request(cases.clone(), 1), "q02"), 1, "an older request: its own sessions");
        let mut four = cases;
        four["sessions"] = json!(4);
        assert_eq!(case_sessions(&request(four.clone(), 4), "q02"), 4, "a request made for one of the run's four sessions keeps the run's count");
        assert_eq!(case_sessions(&request(four.clone(), 8), "q02"), 4, "never more than the run's sessions");
        assert_eq!(case_sessions(&request(four.clone(), 2), "q02"), 2, "two query sessions at a time");
        assert_eq!(case_sessions(&request(four, 2), STORAGE_KEY), 1, "the workload storage session runs alone");
    }
}
