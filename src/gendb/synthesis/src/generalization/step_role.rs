//! [`StepRole`]: the step attached to the kind's role, in every session of a run with cases; [`StepPolicy`]: the step's
//! decisions and prompt around the kind's policy.
//!
//! The kind's role runs its stages unchanged (prepare, seed and freeze E0, freeze, whole-crate verification,
//! evaluation, qualification, close); the step adds, by stage:
//! - `prepare`: in the step, the given data's profile (`profiles::given`, once per run); the step's facts in the author's
//!   inputs, GenDB's copies of the workload's schema and declared columns beside the author's case folders
//!   (`case_tools::write_schema_inputs`), and the case tools offered (`Subject::prepare`); a session that continues an
//!   earlier one copies its checked cases in (`case_continue::continue_cases`, before the facts) and gets the earlier
//!   final report and the operator's findings as reference files (`case_continue::reference_files`); the subject's own
//!   admitted cases that it does not count yet are counted (`case_tools::count_admitted`); in a resumed session (E0
//!   recorded), every counted case without prepared data is prepared and a counted case on which the selected version
//!   has no measurement (an interrupted timing) is timed (`case_tools::prepare_counted`); `refresh_shared_facts`: the
//!   step's facts again (before every author call and stop decision);
//! - `freeze` (the step): the author's report read into the submission's record, its case names checked against the
//!   subject's cases (`report::capture`);
//! - `evaluate`: a verified build raced against the head on every given dataset and on every held case
//!   (`measurements::on_submission`, the step only; the head's noise measured there when the decision needs it), its
//!   record added to the evaluation before the evaluation's record is written (`Subject::evaluate`; a kind that admits
//!   at its evaluation decides by it);
//! - `incumbent_evaluated` (the step): E0's cells on the given data from its own evaluation
//!   (`measurements::record_incumbent_given`; nothing is timed); then every counted case is prepared and E0 timed on it
//!   (`case_tools::prepare_counted`: a continued session's cases, before the author's first call);
//! - `close` (the step): the selected version raced against E0 on the given data, once (information,
//!   `measurements::information_at_close`), then the step's record `step.json` (`records::write_step`);
//!   `session_closed` (the step, once the session's summary is final): its readable records `REPORT.md` and
//!   `GENERALIZATION.md` (`output::generalization`); the baselines' stores kept for its own cases are removed
//!   (`workload_folder::case::remove_stores`), and every case it made or held that no other open session holds gives
//!   back its prepared data (`CaseSet::release_at_close`, recorded in `released-at-close.json`);
//! - local jobs: the case tools and `trial` / `profile` on a held case (`case_tools`); every other job is the role's. A
//!   case check at the case size is a phased job: its check on a thread of its own, its count and preparation here
//!   ([`LocalJobs::resume_local_job`], `case_tools::after_check`), its timing on a thread of its own.
//!
//! The step's facts (`context["cases"]`): whether the session is the step and whether its score decides it
//! (`scored`), the subject's name, statements, which statements a case may hold (`case_statements`) and the kind's
//! aggregate, the limits and disk use, the noise record (of the head whose comparison last needed it; `null` before),
//! the subject's recorded versions (`versions`: number, label,
//! the session's iteration it is, how the prompt names it, and its step record, E0 with its measurement on each given
//! dataset; the step's order and success read them), every
//! held case with its baselines and every version's measurement on it, every other case of the run with its state and
//! who holds it (`other_cases`), the reports by iteration, the latest report of every other session of the run
//! (`run_reports`), the given data's profile in the step (`data_profile`: its tables, keys and foreign keys, and the
//! columns the subject's statements read where the kind shows them, `profiles::facts_view`), and the paths of the
//! author's case folders, of the schema and declared columns beside them, of the report and of the registry.
//!
//! [`StepPolicy`] decides by the step's rule in a step whose score decides (`score`: selection order and objective
//! status with the given data's matrix of the selected version; the session ends at the author's first unchanged
//! resubmission whose report keeps the form, `StopReason::StepEndedByAuthor` (one with an invalid or missing report
//! counts and does not end it: `report::final_report_error`), and otherwise by the kind's own stops such as the engine
//! run's budget; it does not stop on success) and as the kind's policy otherwise (initial synthesis with cases, and the storage
//! session of the step, which has no timed score); its prompt is the kind's with the step's sections
//! (`prompts::generalization::sections`).

use super::case_continue;
use super::case_set::CaseSet;
use super::case_tools::{self, BusyFolders, WORKSPACE_CASES, WORKSPACE_SCHEMA, WORKSPACE_TABLES};
use super::measurements::{self, STEP_FIELD};
use super::profiles;
use super::records::{self, StepFiles, frozen_version};
use super::report::{self, REPORT_FILE};
use super::score;
use super::subject::{E0, Subject, SubjectPolicy, Version};
use crate::controller::author::CandidateSubmission;
use crate::controller::records::read_json;
use crate::controller::session::{JobStart, JobTicket, LocalJobs, LocalSessionEndpoint};
use crate::controller::{PromptInput, QualificationAttempt, RolePolicy, RunRequest, SeededIncumbent, StopReason, SynthesisRole, Trial, UnchangedResubmission};
use crate::output::generalization::{SubjectPlace, write_subject};
use crate::prompts::generalization::{sections, step_decides};
use crate::tools::ToolAction;
use serde_json::{Map, Value, json};
use std::path::{Path, PathBuf};

/// The record of what a session's close released (`session_closed`), in its step directory.
pub const RELEASED_AT_CLOSE_FILE: &str = "released-at-close.json";

/// The kind's role `S::Role` with the step attached (module documentation).
pub struct StepRole<S: Subject> {
    role: S::Role,
    subject: S,
    cases: CaseSet<S::Dataset>,
    profile: ProfileFacts,
    /// The case folders on which a case job runs on a thread of its own (`case_tools::part`).
    busy: BusyFolders,
}

/// What the step's facts show of the given data's profile: its file (or why there is none) once this session prepared
/// it, and the columns shown (those the subject's statements read, where the kind shows columns).
#[derive(Clone, Debug, Default)]
struct ProfileFacts {
    given: Option<Result<PathBuf, String>>,
    columns: Vec<(String, String)>,
}

impl<S: Subject> StepRole<S> {
    /// The step around `role`, for `subject` and its view of the run's cases; the role's bench offers the case tools.
    pub fn new(mut role: S::Role, subject: S, cases: CaseSet<S::Dataset>) -> Self {
        let bench = S::bench(&mut role);
        bench.offer_cases(cases.names(), cases.is_step(), cases.is_step().then_some(cases.settings.call_limit_seconds));
        // The columns the subject's statements read (their demand, row counts left out), when the kind shows them.
        let columns = if subject.facts().profile_columns { profiles::read_columns(bench) } else { vec![] };
        StepRole { role, subject, cases, profile: ProfileFacts { given: None, columns }, busy: BusyFolders::default() }
    }

    /// The canonical author workspace once the role has opened it.
    fn workspace(&mut self) -> Option<PathBuf> {
        S::bench(&mut self.role).workspace().ok().map(Path::to_path_buf)
    }
}

/// How the facts name a version: E0 is the incumbent, a submission of this session by its iteration, any other (an
/// earlier session's) by its label; `column` is the short form a table heading uses. E0 also has its measurement on each
/// of the given datasets `given` (its own evaluation's cells, or its first race against itself there; `Null` where none
/// is recorded, `measurements`): success's given
/// condition judges E0 by them (`score::success`).
fn version_view(version: &Version, given: &[String]) -> Value {
    let (name, column) = match version.iteration {
        _ if version.number == E0 => ("the incumbent".to_string(), "Incumbent".to_string()),
        Some(iteration) => (format!("submission {iteration}"), format!("Sub {iteration}")),
        None => (version.label.clone(), version.label.clone()),
    };
    let mut view = json!({"number":version.number,"label":version.label,"iteration":version.iteration,"name":name,"column":column,"step":version.evaluation[STEP_FIELD],"frozen":version.frozen_dir});
    // Its races against E0 at the session's close, once it was the selected version then (`measurements::
    // information_at_close`).
    if let Ok(information) = read_json::<Value>(&StepFiles::information(&version.records)) {
        view["information"] = information;
    }
    if version.number == E0 {
        view["given"] = json!(given.iter().map(|name| read_json::<Value>(&StepFiles::given_measurement(&version.records, name)).unwrap_or(Value::Null)).collect::<Vec<_>>());
    }
    view
}

/// The step's facts now (module documentation); `workspace`: the canonical author workspace, when open.
fn step_facts<S: Subject>(subject: &S, cases: &CaseSet<S::Dataset>, profile: &ProfileFacts, workspace: Option<&Path>) -> Value {
    let files = &cases.files;
    let versions = subject.versions();
    let held_cases = cases.held().unwrap_or_default();
    let held: Vec<Value> = held_cases
        .iter()
        .map(|c| {
            // Each version's timing there: its own measurement, else its side of a race in which it was the head
            // (`measurements::case_timing`); none: not timed yet.
            let timings: Map<String, Value> = versions.iter().filter_map(|v| measurements::version_case_timing(&versions, &c.name, v.number).map(|t| (v.number.to_string(), t))).collect();
            cases.held_view(c, timings)
        })
        .collect();
    let held_folders: Vec<PathBuf> = held_cases.into_iter().map(|c| c.folder).collect();
    let report_view = |r: &Value| json!({"status":r["status"],"open":r["open"],"fixed":r["fixed"],"blocked":r["blocked"],"beyond_cases":r["beyond_cases"],"properties":r["properties"],"coverage":r["coverage"],"error":r["error"]});
    // Each report as read at its submission's freeze, named by the session's copy of it.
    let reports: Map<String, Value> = files
        .iterations()
        .into_iter()
        .filter_map(|v| files.report_record(v).map(|r| {
            let mut view = report_view(&r);
            view["file"] = json!(files.report(v));
            (v.to_string(), view)
        }))
        .collect();
    let run_reports: Vec<Value> = cases
        .session_dirs()
        .into_iter()
        .filter(|session| *session != files.subject_dir())
        .filter_map(|session| {
            let other = StepFiles::of(&session);
            let latest = other.iterations().into_iter().rev().find(|&v| other.report_record(v).is_some())?;
            let mut view = report_view(&other.report_record(latest)?);
            view["session"] = json!(cases.session_name(&session));
            view["iteration"] = json!(latest);
            view["file"] = json!(other.report(latest));
            Some(view)
        })
        .collect();
    let noise: Value = read_json(&files.noise()).unwrap_or(Value::Null);
    let given_names: Vec<String> = subject.given_datasets().into_iter().map(|(name, _)| name).collect();
    let facts = subject.facts();
    // GenDB's copies of the schema and the declared columns beside the case folders, when written (`StepRole::prepare`).
    let input = |name: &str| workspace.map(|w| w.join(WORKSPACE_CASES).join(name)).filter(|file| file.is_file());
    json!({"step":cases.is_step(),"scored":facts.scored,"subject":facts.name,"statements":cases.workload.queries.iter().map(|q| &q.name).collect::<Vec<_>>(),
        "case_statements":facts.case_statements,"aggregate":facts.aggregate,"limits":cases.limits_view(),"disk":cases.disk_view(),
        "noise":if noise.is_null() { Value::Null } else {
            let datasets: Vec<Value> = noise["datasets"].as_array().into_iter().flatten()
                .map(|d| json!({"name":d["name"],"given":d["given"],"version":d["version"],"cells":d["pairs"].as_array().map_or(0, Vec::len),"left_out":d["left_out"]})).collect();
            json!({"interval":noise["interval"],"observed_ratio":noise["observed_ratio"],"cells":noise["cells"],"race":noise["race"],"record":files.noise(),
                "given_interval":noise["given"]["interval"],"given_cells":noise["given"]["cells"],"datasets":datasets,"failed":noise["failed"],"unmeasured":noise["unmeasured"],
                "version":noise["version"]})
        },
        "versions":versions.iter().map(|v| version_view(v, &given_names)).collect::<Vec<_>>(),
        "members":held,"other_cases":cases.run_cases(&held_folders),"reports":reports,"run_reports":run_reports,"continued":case_continue::facts_view(cases),
        "data_profile":if cases.is_step() { profiles::facts_view(cases, profile.given.as_ref(), &profile.columns) } else { Value::Null },
        "paths":{"workspace_cases":workspace.map(|w| w.join(WORKSPACE_CASES)),"schema":input(WORKSPACE_SCHEMA),"tables":input(WORKSPACE_TABLES),
            "report":workspace.map(|w| w.join(REPORT_FILE)),"registry":files.holdings().file()}})
}

impl<S: Subject> SynthesisRole for StepRole<S> {
    type Policy = StepPolicy<<S::Role as SynthesisRole>::Policy>;

    fn policy(&self) -> Self::Policy {
        StepPolicy::new(self.role.policy())
    }

    /// In the step, the given data's profile first (`profiles::given`: computed once per run, here before the incumbent's
    /// timings; a failure is a fact, not a refusal); then the kind's preparation with the step's facts, and GenDB's copies
    /// of the schema and the declared columns beside the author's case folders (`case_tools::write_schema_inputs`; the
    /// facts name them once written).
    async fn prepare(&mut self, request: &RunRequest, workspace: &Path) -> Result<Value, String> {
        let StepRole { role, subject, cases, profile, .. } = self;
        if let Some(given) = subject.facts().given_data.as_ref().filter(|_| cases.is_step()) {
            let parser = S::bench(role).config.parser.clone();
            profile.given = Some(profiles::given(cases, given, &parser));
        }
        let (subject, cases, profile) = (&*subject, &*cases, &*profile);
        let written = std::cell::RefCell::new(Ok(()));
        let continued = std::cell::RefCell::new(Ok(Value::Null));
        let mut facts = S::prepare(role, request, workspace, &|workspace| {
            *written.borrow_mut() = case_tools::write_schema_inputs(&cases.workload, workspace);
            // An earlier session's checked cases, copied in once before the facts name them (`case_continue`), and counted.
            *continued.borrow_mut() = case_continue::continue_cases(cases, workspace).and_then(|record| case_tools::count_admitted(cases).map(|_| record));
            step_facts(subject, cases, profile, Some(workspace))
        })?;
        written.into_inner().map_err(|e| format!("the schema beside the case folders: {e}"))?;
        continued.into_inner().map_err(|e| format!("the cases continued from {:?}: {e}", cases.continued.cases_from))?;
        // The earlier final report and the operator's findings among the reference files
        // (`case_continue::reference_files`).
        if let Some(contract) = facts["files"]["author_contract"].as_str().and_then(|index| Path::new(index).parent().map(Path::to_path_buf)) {
            let files = case_continue::reference_files(&cases.continued, &contract).map_err(|e| e.to_string())?;
            for name in ["earlier_report", "findings"] {
                if !files[name].is_null() {
                    facts["files"][name] = files[name].clone();
                }
            }
        }
        // In a resumed session (E0 recorded): a counted case without prepared data is prepared, and one without the
        // selected version's timing (an interrupted timing after the count, as in a stopped run) is
        // timed, as `case_check` and `case_add` do; the facts before the next author call show it (`refresh_shared_facts`).
        let StepRole { role, subject, cases, .. } = self;
        if subject.versions().iter().any(|v| v.number == E0) && cases.is_step() && subject.facts().scored {
            case_tools::prepare_counted(&*subject, cases, S::bench(role));
        }
        // The given data's profile among the paths.
        if let Some(file) = facts["cases"]["data_profile"]["given"]["file"].as_str().map(str::to_string) {
            facts["files"]["data_profile"] = json!(file);
        }
        // The reference files of the session's kind in its contract folder (`prompts::assembly`): the engine's contract
        // writer does not know the phase; a query's or a storage's brief wrote the same files already.
        let subject = crate::prompts::assembly::Subject::of(&facts);
        if subject == crate::prompts::assembly::Subject::Engine {
            let kind = crate::prompts::assembly::Kind::of(&facts, subject);
            crate::prompts::assembly::refresh_guides(&facts, &kind).map_err(|e| format!("the reference files of the step: {e}"))?;
        }
        Ok(facts)
    }

    async fn freeze(&mut self, workspace: &Path, frozen_dir: &Path, submission: &CandidateSubmission) -> Result<Value, String> {
        // E0 is no submission of the author's: it has no report. An unreadable registry checks no case name.
        if let Some(version) = frozen_version(frozen_dir).filter(|&v| v != E0 && self.cases.is_step()) {
            let names = self.cases.case_names().ok();
            let code = report::AuthorCode::of_manifest(workspace, &submission.candidate_manifest);
            report::capture(workspace, &self.cases.files.report(version), names.as_ref(), code.as_ref());
        }
        self.role.freeze(workspace, frozen_dir, submission).await
    }

    async fn evaluate(&mut self, frozen_dir: &Path, candidate: &Value) -> Result<Value, String> {
        let StepRole { role, subject, cases, .. } = self;
        let subject = &*subject;
        subject.evaluate(role, frozen_dir, candidate, |bench, version| measurements::on_submission(subject, bench, cases, &version))
    }

    async fn qualify(&mut self, frozen_dir: &Path, evaluation: &Value) -> Result<Value, String> {
        self.role.qualify(frozen_dir, evaluation).await
    }

    async fn refresh_shared_facts(&mut self) -> Result<Value, String> {
        let mut facts = self.role.refresh_shared_facts().await?;
        let workspace = self.workspace();
        facts["cases"] = step_facts(&self.subject, &self.cases, &self.profile, workspace.as_deref());
        Ok(facts)
    }

    async fn close(&mut self, trials: &[Trial], qualification: &[QualificationAttempt]) -> Result<Value, String> {
        let mut closed = self.role.close(trials, qualification).await?;
        if self.cases.is_step() {
            // The selected version against E0 in one window, once (information, published with the status).
            let StepRole { role, subject, cases, .. } = self;
            measurements::information_at_close(&*subject, S::bench(role), cases);
            let workspace = self.workspace();
            let context = json!({"cases":step_facts(&self.subject, &self.cases, &self.profile, workspace.as_deref())});
            let retired: Vec<_> = self.cases.files.holdings().all().unwrap_or_default().into_iter().filter(|c| c.retired.is_some()).collect();
            // The step's status where its score decides; the kind's objective otherwise (the storage session).
            let status = if step_decides(&context) { score::status(&context, trials) } else { self.role.policy().objective_status(&context, trials) };
            closed["step"] = records::write_step(&self.cases.files, &self.subject.facts().name, &context, &status, &retired);
        }
        Ok(closed)
    }

    /// In the step, the readable records of the closed session (`output::generalization`: `REPORT.md` and
    /// `GENERALIZATION.md` beside the step's JSON records, written from them).
    async fn session_closed(&mut self, summary: &Value) -> Result<Value, String> {
        let kind = self.role.session_closed(summary).await?;
        if !self.cases.is_step() {
            return Ok(kind);
        }
        let place = SubjectPlace { run: self.cases.run_dir(), subject: self.cases.files.subject_dir() };
        let written = write_subject(&place, None).map_err(|e| e.to_string())?;
        // The baselines' stores kept for the session's own cases go with the session (`workload_folder::case`).
        for entry in std::fs::read_dir(self.cases.cases_root()).into_iter().flatten().flatten() {
            if self.cases.own_folder_name(&entry.path()).is_some() {
                crate::workload_folder::case::remove_stores(&entry.path());
            }
        }
        // Every case it made or held that no open session holds gives back its prepared data (`case_set`, release at
        // close); the record beside the step's.
        let released = self.cases.release_at_close(&self.subject, "the last session that held the case closed");
        let record = self.cases.files.dir().join(RELEASED_AT_CLOSE_FILE);
        crate::controller::records::write_json_atomic(&record, &json!({"format_version":1,"at_unix_ms":crate::controller::records::now_unix_ms(),"cases":released,
            "meaning":"at the session's close, each case folder of the run that it made or held and that no other open session held: its prepared data released (storage assets at its capture, prepared tree, kept stores, staged rebuild); its data, generator and records kept"}))
            .map_err(|e| e.to_string())?;
        Ok(if kind.is_null() { written } else { json!({"kind":kind,"step":written,"released_at_close":record}) })
    }

    async fn policy_exclusion(&mut self, evaluation: &Value) -> Result<Option<String>, String> {
        self.role.policy_exclusion(evaluation).await
    }

    async fn import_frozen(&mut self, source: &Path, frozen_dir: &Path) -> Result<Value, String> {
        self.role.import_frozen(source, frozen_dir).await
    }

    async fn seed_incumbent(&mut self, source: &Path, workspace: &Path) -> Result<SeededIncumbent, String> {
        self.role.seed_incumbent(source, workspace).await
    }

    /// The role's own work on E0, then E0's cells on the given data from its own evaluation (no timing: its noise is
    /// measured when a comparison first needs it, `measurements`), then the counted cases prepared and E0 timed on them
    /// (`case_tools::prepare_counted`).
    async fn incumbent_evaluated(&mut self, frozen_dir: &Path, candidate: &Value, evaluation: &Value) -> Result<(), String> {
        self.role.incumbent_evaluated(frozen_dir, candidate, evaluation).await?;
        let StepRole { role, subject, cases, .. } = self;
        measurements::record_incumbent_given(subject, S::bench(role), cases, evaluation).map_err(|e| e.to_string())?;
        // Every counted case prepared and E0 timed on it before the author's first call (a continued session's cases).
        if cases.is_step() && subject.facts().scored {
            case_tools::prepare_counted(&*subject, cases, S::bench(role));
        }
        Ok(())
    }
}

impl<S: Subject> LocalJobs for StepRole<S> {
    fn attach_local_session(&mut self, endpoint: &LocalSessionEndpoint) {
        self.role.attach_local_session(endpoint);
    }

    /// The case tools run on the subject's cases, and a trial or profile naming `case` runs on that held case
    /// (`case_tools`); every other job is the role's.
    async fn run_local_job(&mut self, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket) -> Result<Value, String> {
        let parsed = ToolAction::parse(action).map_err(|e| e.to_string())?;
        let case = arguments.get("case").and_then(Value::as_str).map(PathBuf::from);
        let StepRole { role, subject, cases, .. } = self;
        let tools_role = subject.facts().tools_role;
        match (parsed.is_case(), case) {
            (true, _) => S::bench(role).job(tools_role, evidence_root, action, arguments, ticket, |bench, workspace, job, action, arguments| {
                case_tools::run(subject, cases, bench, workspace, job, action, arguments)
            }),
            (false, Some(case)) if parsed.is_timed() => case_tools::trial(subject, cases, role, evidence_root, action, arguments, ticket, &case),
            _ => return role.run_local_job(evidence_root, action, arguments, ticket).await,
        }
        .map_err(|e| e.to_string())
    }

    /// The part of a case check on the owner thread after its check (`case_tools::after_check`): the case counted,
    /// prepared and its timing set up, which runs on a thread of its own.
    fn resume_local_job(&mut self, _runtime: &tokio::runtime::Runtime, resume: Box<dyn std::any::Any + Send>) -> JobStart {
        let StepRole { role, subject, cases, busy, .. } = self;
        S::bench(role).resume_job(resume, |bench, made| {
            let checked = made.downcast::<case_tools::CheckedCase>().map_err(|_| gendb_verification::admission::AdmissionError::tool("a job handed back that is not a case check (GenDB's fault)"))?;
            case_tools::after_check(&*subject, cases, bench, *checked, busy)
        })
    }

    /// As [`StepRole::run_local_job`], with the long parts of `case_check`, `case_build`, `case_add` (its timing) and of a
    /// trial or profile on a held case on a thread of their own (`case_tools::part`, `case_tools::add_part`,
    /// `case_tools::start_trial`) and the role's too (a verify, compile, trial or profile); a job that names a case folder
    /// waits while a job that changes that case runs, or (to change it) while any job on it runs, or while an earlier job
    /// on it waits (`case_tools::BusyFolders`, `JobStart::Busy`): trials and profiles on one case run beside each other.
    fn start_local_job(&mut self, runtime: &tokio::runtime::Runtime, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket) -> JobStart {
        let Ok(parsed) = ToolAction::parse(action) else { return JobStart::Done(runtime.block_on(self.run_local_job(evidence_root, action, arguments, ticket))) };
        let case = arguments.get("case").and_then(Value::as_str).map(PathBuf::from);
        if let (Some(case), Some(workspace)) = (&case, self.workspace())
            && let Ok((named, _)) = self.cases.named(&workspace, Some(case))
            && self.busy.must_wait(&named.folder, ticket.id, case_tools::CaseUse::of(parsed))
        {
            return JobStart::Busy;
        }
        let StepRole { role, subject, cases, busy, .. } = self;
        let tools_role = subject.facts().tools_role;
        match (parsed, &case) {
            (ToolAction::CaseCheck | ToolAction::CaseBuild, _) => S::bench(role).start_job(tools_role, evidence_root, action, arguments, ticket, |bench, workspace, job, action, arguments| {
                case_tools::part(subject, cases, bench, workspace, job, action, arguments, busy)
            }),
            (ToolAction::CaseAdd, _) => S::bench(role).start_job(tools_role, evidence_root, action, arguments, ticket, |bench, workspace, _job, _action, arguments| {
                case_tools::add_part(subject, cases, bench, workspace, arguments, busy)
            }),
            (_, Some(case)) if !parsed.is_case() && parsed.is_timed() => case_tools::start_trial(subject, cases, role, evidence_root, action, arguments, ticket, case, busy),
            (_, None) if !parsed.is_case() => role.start_local_job(runtime, evidence_root, action, arguments, ticket),
            _ => JobStart::Done(runtime.block_on(self.run_local_job(evidence_root, action, arguments, ticket))),
        }
    }
}

/// The step's decisions and prompt around the kind's policy `P` (module documentation).
#[derive(Clone, Copy, Debug, Default)]
pub struct StepPolicy<P> {
    kind: P,
}

impl<P> StepPolicy<P> {
    pub fn new(kind: P) -> Self {
        StepPolicy { kind }
    }
}

impl<P: SubjectPolicy> RolePolicy for StepPolicy<P> {
    fn author_prompt(&self, input: &PromptInput) -> String {
        self.kind.author_prompt_with(self, input, &sections(input.context))
    }

    /// The step's status with the given data's matrix of the version it selects; the kind's objective otherwise.
    fn objective_status(&self, context: &Value, trials: &[Trial]) -> Value {
        if !step_decides(context) {
            return self.kind.objective_status(context, trials);
        }
        let selected = score::selection_order(context, trials).first().copied();
        let mut status = score::status(context, trials);
        status["matrix"] = self.kind.given_matrix(context, selected);
        status
    }

    /// The kind's own stops before the next author call (the engine run's budget, a fresh session; the template kind's
    /// early stop is off in the step): the step does not stop on success, its author ends it
    /// ([`Self::unchanged_resubmission`]).
    fn search_stop(&self, context: &Value, trials: &[Trial]) -> Option<StopReason> {
        self.kind.search_stop(context, trials)
    }

    /// Where the step's score decides, the author's first unchanged resubmission whose report keeps the form ends the
    /// session: that report is the final report, published with the selected version (`score::status`). One whose report
    /// is invalid or missing, as the freeze read it with `check`'s form (`report::form`), counts and does not end the
    /// session (else an invalid final report would end it, and an older report would be published); the next call's
    /// feedback says why. The kind's rule otherwise.
    fn unchanged_resubmission(&self, context: &Value, trial: &Trial) -> UnchangedResubmission {
        if !step_decides(context) {
            return self.kind.unchanged_resubmission(context, trial);
        }
        match report::final_report_error(&context["cases"]["reports"][trial.iteration.to_string()]) {
            Some(error) => UnchangedResubmission::EndRefused(error),
            None => UnchangedResubmission::Ends(StopReason::StepEndedByAuthor),
        }
    }

    fn submission_code(&self, frozen_dir: &Path, candidate: &Value, workspace: Option<&Path>) -> Value {
        self.kind.submission_code(frozen_dir, candidate, workspace)
    }

    fn repair_revision(&self, evaluation: &Value) -> Option<&'static str> {
        self.kind.repair_revision(evaluation)
    }

    /// The step orders by its two-part score where it decides (`score::selection_order`); the kind's order otherwise.
    fn selection_order<'a>(&self, context: &Value, trials: &'a [Trial]) -> Vec<&'a Trial> {
        if step_decides(context) { score::selection_order(context, trials) } else { self.kind.selection_order(context, trials) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompts::VerifiedQueryPolicy;

    /// Review render (not a check): the prompt of a step session's next author call rendered from its records by the
    /// current code: the run's request (`GENDB_STEP_REQUEST`), the session (`GENDB_STEP_SESSION`, a template session
    /// `<run>/queries/query-NNNN`, its query `GENDB_STEP_QUERY` of the request), its prepared context with the step's facts
    /// computed now from its records, and its ledger's submissions; written to `GENDB_RENDER_OUT`. Reads only (the facts
    /// walk the run's case folders for their disk use); the handoff of a fresh next call; LATEST FEEDBACK of the last
    /// submission; no ledger section. With `GENDB_RENDER_UNTIL=N` the call after submission N: the ledger's submissions
    /// and calls up to it and the versions numbered up to N (the noise record and the cases' disk stay as at the end).
    #[test]
    #[ignore = "review render of a step session's records: GENDB_STEP_REQUEST, GENDB_STEP_SESSION, GENDB_STEP_QUERY, GENDB_RENDER_OUT; -- --ignored"]
    fn render_step_facts_of_a_session() {
        let env = |name: &str| std::env::var(name).unwrap_or_else(|_| panic!("{name}"));
        let request = crate::controller::request::WorkloadRequest::read(Path::new(&env("GENDB_STEP_REQUEST"))).unwrap();
        let session = PathBuf::from(env("GENDB_STEP_SESSION"));
        let index = request.queries.iter().position(|q| q.name.as_deref() == Some(env("GENDB_STEP_QUERY").as_str())).expect("the query");
        let (subject, cases) = super::super::subjects::template::open(&request, index, &session).unwrap();
        let workspace = session.join("author");
        let mut context: Value = read_json(&session.join("context.json")).unwrap();
        context["cases"] = step_facts(&subject, &cases, &ProfileFacts::default(), Some(&workspace));
        if let Some(file) = context["cases"]["data_profile"]["given"]["file"].as_str().map(str::to_string) {
            context["files"]["data_profile"] = json!(file);
        }
        let mut state: crate::controller::ledger::LedgerState = read_json(&session.join("ledger.json")).unwrap();
        if let Some(until) = std::env::var("GENDB_RENDER_UNTIL").ok().and_then(|n| n.parse::<u32>().ok()) {
            state.trials.retain(|t| t.iteration <= until);
            let last_call = state.trials.last().map_or(0, |t| t.call_id);
            state.calls.retain(|c| c.id <= last_call);
            state.iterations = until;
            if let Some(versions) = context["cases"]["versions"].as_array_mut() {
                versions.retain(|v| v["number"].as_u64().is_some_and(|n| n <= u64::from(until)));
            }
        }
        // The evaluated submissions as feedback (the incumbent first), from which the prompt computes the objective.
        let feedback: Vec<Value> = state.incumbent.iter().map(|incumbent| json!(incumbent)).chain(state.trials.iter().map(|trial| json!(trial))).collect();
        // The handoff of a fresh next call: the local trials of every earlier call, the notes, the submissions' code.
        let layout = crate::controller::layout::RunLayout::new(&session);
        let next_call = state.calls.len() as u64 + 1;
        let handoff = crate::controller::trajectory::attempt_handoff(&layout, &state, next_call, |trial| VerifiedQueryPolicy.submission_code(&layout.frozen(trial.iteration), &trial.candidate, None)).unwrap();
        let input = PromptInput { context: &context, feedback: &feedback, iteration: state.iterations + 1, submission: state.iterations + 1, limits: &state.limits,
            ledger: &json!({}), prompt_file: &session.join("render.md"), handoff: &handoff };
        let prompt = StepPolicy::new(VerifiedQueryPolicy).author_prompt(&input);
        let out = PathBuf::from(env("GENDB_RENDER_OUT"));
        std::fs::create_dir_all(out.parent().unwrap()).unwrap();
        std::fs::write(&out, prompt).unwrap();
    }

    /// Where the step's score decides, the author ends the session by its first unchanged resubmission whose report
    /// keeps the form, and success stops nothing by itself; an invalid or missing final report refuses the end with its
    /// error, and a report GenDB has no record of refuses nothing; the storage session of the step and initial
    /// synthesis with cases keep the kind's rule.
    #[test]
    fn the_author_ends_the_step_with_a_valid_final_report_and_success_does_not_stop_it() {
        let policy = StepPolicy::new(VerifiedQueryPolicy);
        let trial: Trial = serde_json::from_value(json!({"iteration":8,"call_id":8,"candidate":{},"status":crate::controller::ledger::TrialStatus::Evaluated,
            "evaluation":{"eligible":false,"duplicate_effective_candidate":true,"duplicate_of_iteration":7}})).unwrap();
        let step = |report: Value| json!({"cases":{"step":true,"scored":true,"versions":[],"members":[],"reports":{"8":report}}});
        assert_eq!(policy.unchanged_resubmission(&step(json!({"status":"valid","open":8})), &trial), UnchangedResubmission::Ends(StopReason::StepEndedByAuthor));
        let invalid = json!({"status":"invalid","error":"weaknesses[23]: status blocked, but its why names no limit of this run"});
        assert_eq!(policy.unchanged_resubmission(&step(invalid), &trial),
            UnchangedResubmission::EndRefused("REPORT.json is invalid: weaknesses[23]: status blocked, but its why names no limit of this run".into()));
        assert!(matches!(policy.unchanged_resubmission(&step(json!({"status":"missing","error":"no REPORT.json in the workspace"})), &trial), UnchangedResubmission::EndRefused(_)));
        assert_eq!(policy.unchanged_resubmission(&step(Value::Null), &trial), UnchangedResubmission::Ends(StopReason::StepEndedByAuthor), "no record: GenDB's failure, not the report's");
        assert_eq!(policy.search_stop(&step(Value::Null), &[]), None, "the step itself never stops before a call");
        for kind_rule in [json!({"cases":{"step":true,"scored":false}}), json!({"cases":{"step":false}})] {
            assert_eq!(policy.unchanged_resubmission(&kind_rule, &trial), UnchangedResubmission::ByObjective, "the kind's rule: {kind_rule}");
        }
    }
}
