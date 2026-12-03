//! The kind interface of the step: what a kind of code under test gives the step.
//!
//! A [`Subject`] is the code that one session's agent may edit and that is admitted together (template kind: one query
//! package, or with designed storage the workload's storages in the storage session of the step; engine kind: the
//! engine crate of a run, every workload's crate of it). It is attached to the kind's own role (`Subject::Role`), whose
//! author loop, freeze, whole-crate verification, evaluation and admission run unchanged; the subject adds what the step
//! needs beside them: the step's facts in the author's inputs, the step's timing of a verified submission inside the
//! role's evaluation (the template kind records it, the engine kind also decides its admission by it), its recorded
//! versions, its given datasets, the given cells its own evaluation timed (E0's are not timed again), a case prepared as
//! a dataset for its code, a dataset's cells with their baselines, a
//! version's storages over a dataset and its cell runner there, a diagnostic trial on a dataset, and the release of what
//! it holds at a case. The step owns the timing order (a version alone, the race of two, the A/A race: `evaluation`);
//! the kind owns one call of one cell. The kind's facts are data ([`SubjectFacts`]); no shared code asks which kind it
//! serves.
//!
//! Seeding E0, freezing and verifying, and admitting are the kind's role's own stages, which the step wraps
//! (`step_role::StepRole`) instead of calling.

use crate::controller::{PromptInput, RolePolicy, RunRequest, SynthesisRole, Trial};
use crate::evaluation::cell::CellStatus;
use crate::controller::session::{JobStart, JobTicket, LocalJobs};
use crate::evaluation::race::RaceTiming;
use crate::evaluation::runner::{CellRunner, TimedStatement};
use crate::evaluation::score::Aggregate;
use crate::prompts::generalization::StepSections;
use crate::tools::bench::Workbench;
use crate::tools::AuthorRole;
use crate::workload_folder::WorkloadFolder;
use crate::workload_folder::case::Case;
use gendb_storage::import::{DATA_FACTS_FILE, DatasetSpec};
use gendb_verification::admission::AdmissionError;
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The kind's facts as data: what the records, the tools, the score, the prompt and the facts of the step read.
#[derive(Clone, Debug, PartialEq)]
pub struct SubjectFacts {
    /// The subject's name in records and facts (template kind: the query's file name, `Q18`; engine kind: the run's
    /// primary workload).
    pub name: String,
    /// The tools role of the kind's author (`tools::AuthorRole`): its local jobs are recorded as that role's.
    pub tools_role: AuthorRole,
    /// How the kind combines its cells' times into `G` (template kind: geometric; engine kind: total;
    /// `evaluation::score::Aggregate`).
    pub aggregate: Aggregate,
    /// Whether the step times this subject's versions and its score decides the session (selection, success, stop).
    /// A subject without a timed score (the template kind's storage session: as in synthesis, its first verified and
    /// built submission is admitted) keeps its role's decisions; its cases and report serve the run's other sessions.
    pub scored: bool,
    /// Which statements a case may hold (the prompt's Cases section and the case's admission read it).
    pub case_statements: CaseStatements,
    /// The subject's own given data, whose data profile the step's agent reads (`profiles`; `None`: no profile).
    pub given_data: Option<GivenData>,
    /// Whether the prompt shows the given data's profile per column, for the columns the subject's statements read (the
    /// template kind's query session); otherwise the column part stays in the profile's file.
    pub profile_columns: bool,
}

/// What the given data's profile is computed from (`profiles::given`): the given data's files by table, and its
/// capture's column facts (`data-facts.json`) when the run has a capture.
#[derive(Clone, Debug, PartialEq)]
pub struct GivenData {
    pub dataset: DatasetSpec,
    pub column_facts: Option<PathBuf>,
}

impl GivenData {
    /// The given data of `request`: its dataset and its capture's column facts.
    pub fn of_request(request: &crate::controller::request::WorkloadRequest) -> GivenData {
        GivenData { dataset: request.dataset.clone(), column_facts: request.prepared_workload.as_ref().map(|capture| capture.join(DATA_FACTS_FILE)) }
    }
}

/// Which statements a case of a subject may hold (`case_statements`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseStatements {
    /// The subject's templates only (template kind: a case adds data and bindings, never a query).
    Templates,
    /// Any statement the code supports (engine kind: a case may add queries of its own).
    Any,
}

/// A version of the subject: E0 (number 0), or a submission that passed freeze and whole-crate verification. A kind
/// numbers and names its versions itself (template kind: the session's iteration, `0003`; engine kind: the run's
/// version, `v003`, a submission timed before its admission is numbered as the version it becomes).
#[derive(Clone, Debug, PartialEq)]
pub struct Version {
    pub number: u32,
    /// Its name in the step's races and records.
    pub label: String,
    /// Where its step records are (its measurements on held cases and its races; `records::StepFiles`).
    pub records: PathBuf,
    /// The trial of the current session it is (`None`: a version of an earlier session, or the engine kind's E0).
    pub iteration: Option<u32>,
    /// Where the kind froze it.
    pub frozen_dir: PathBuf,
    /// Its frozen candidate as the kind's freeze recorded it, or what the kind needs to run it.
    pub candidate: Value,
    /// Its verified build (the compiled library of its whole-crate verification), where one library is the version.
    pub library: PathBuf,
    /// Its recorded evaluation (with the step's record: `measurements::STEP_FIELD`); `Null` while it is evaluated.
    pub evaluation: Value,
}

/// E0's version number in every kind.
pub const E0: u32 = 0;

/// The baselines of one cell on its dataset: the faster baseline's time, and DuckDB's and Umbra's where the dataset's
/// baselines give them (`evaluation::cell::TargetedCell`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CellTarget {
    pub target_ns: u64,
    pub duckdb_ns: Option<u64>,
    pub umbra_ns: Option<u64>,
}

/// The cells of one dataset as the kind gives them: its statements (no variant), worker counts, and each cell's
/// baselines.
#[derive(Clone, Debug, PartialEq)]
pub struct DatasetCells {
    pub statements: Vec<TimedStatement>,
    pub workers: Vec<usize>,
    /// `(statement, binding, workers)` -> its baselines.
    pub targets: BTreeMap<(String, String, usize), CellTarget>,
}

/// One cell as a kind's own evaluation timed it ([`Subject::evaluated_given_cells`]): its statement, binding and worker
/// count, its state under the step's call limit, and the hot calls its time is the median of.
#[derive(Clone, Debug, PartialEq)]
pub struct EvaluatedCell {
    pub template: String,
    pub binding: String,
    pub workers: usize,
    pub cell: CellStatus,
    pub hot_calls: u32,
    /// The calls past the call limit that read their pages from the storage device, left out under the cold-call rule
    /// (`evaluation::runner::cold_call`): each its index (0 the warm call), wall time and device reads.
    pub cold_calls: Vec<Value>,
}

/// The step's timing of a verified submission (`measurements::on_submission`): its record (the evaluation's field
/// `measurements::STEP_FIELD`, `Null` outside the step), the decision of the order, and the race against the head on each
/// given dataset (name, timing, record), which a kind that admits by the decision keeps with its admission.
#[derive(Clone, Debug, Default)]
pub struct StepTiming {
    pub record: Value,
    pub replaces_head: bool,
    pub reason: String,
    pub given: Vec<(String, RaceTiming, PathBuf)>,
}

/// The kind interface (module documentation). Every method that times or prepares runs on the session's bench
/// (`Subject::bench`), whose caches and host leases the kind's role uses too. `dataset` `None` is the subject's own
/// given data (the bench's); another given dataset or a case is the kind's `Dataset`.
pub trait Subject {
    /// The kind's role whose sessions the step wraps.
    type Role: SynthesisRole<Policy: SubjectPolicy> + LocalJobs;
    /// A dataset prepared for this subject's code: a case (template kind: the case's capture and the statement over
    /// it), or (engine kind) another workload's given data.
    type Dataset: Clone;
    /// A version's storages over a dataset, built by the version's verified builders.
    type Storages;
    /// The kind's runner of one version's cells over its storages on a dataset; it owns what it runs, so `case_add`'s
    /// timing may run on a thread of its own (`measurements::NewCaseTiming`).
    type Runner: CellRunner + Send + 'static;

    fn facts(&self) -> &SubjectFacts;

    /// The bench of the kind's role (the case tools and the step's timings run there).
    fn bench(role: &mut Self::Role) -> &mut Workbench;

    /// The role's `prepare` with the step's facts in the author's inputs: `facts` gives them once the workspace is open
    /// (its canonical path), and the case tools are offered.
    fn prepare(role: &mut Self::Role, request: &RunRequest, workspace: &Path, facts: &dyn Fn(&Path) -> Value) -> Result<Value, String>;

    /// The role's `evaluate` of a frozen submission; on a verified build `step` times it as the kind's candidate
    /// [`Version`] (it gets the bench), and its record joins the evaluation before the evaluation's record is written. A
    /// kind that admits each submission at its evaluation (engine kind) admits it only when it replaces the head.
    fn evaluate(&self, role: &mut Self::Role, frozen_dir: &Path, candidate: &Value, step: impl FnOnce(&mut Workbench, Version) -> StepTiming) -> Result<Value, String>;

    /// The versions recorded so far, in order: E0 and every version the step may compare (template kind: every
    /// submission of the session whose evaluation is eligible; engine kind: every admitted version of the run).
    fn versions(&self) -> Vec<Version>;

    /// The given datasets, by name, in order (template kind: the given data, `score::GIVEN`; engine kind: the primary
    /// workload's given data, `score::GIVEN`, then every other counted workload's by its name).
    fn given_datasets(&self) -> Vec<(String, Option<Self::Dataset>)>;

    /// The cells of `dataset` with their baselines, as the step times and scores them.
    fn cells(&self, bench: &Workbench, dataset: Option<&Self::Dataset>) -> Result<DatasetCells, AdmissionError>;

    /// A version's cells on each given dataset, by its name, as the kind's own evaluation `evaluation` timed them alone,
    /// with their states under the step's call limit `call_limit_ns` (`measurements::record_incumbent_given`: E0 is not
    /// timed again on them); `None` when the kind's evaluation times no given cell or the record has none. By default
    /// none (the engine kind: its E0 is admitted by the run's preparation, not evaluated in the session).
    fn evaluated_given_cells(&self, _evaluation: &Value, _call_limit_ns: u64) -> Option<Vec<(String, Vec<EvaluatedCell>)>> {
        None
    }

    /// Prepare an admitted case (its folder read with `workload`) for this subject's code under the case's prepared
    /// directory `prepared` (`case_set::PREPARED_DIRECTORY`; what every subject holding the case shares, such as its
    /// capture, and each subject's own request, `case_set::PREPARED_REQUEST`): the statement checks, saved answers and
    /// targets.
    fn prepare_dataset(&self, bench: &mut Workbench, workload: &WorkloadFolder, case: &Case, prepared: &Path) -> Result<Self::Dataset, AdmissionError>;

    /// A held case prepared again from the subject's recorded request under `prepared` (a resumed controller).
    fn reopen_dataset(&self, bench: &mut Workbench, prepared: &Path) -> Result<Self::Dataset, AdmissionError>;

    /// `version`'s storages over `dataset`, resolved (and built where missing) by its verified builders; evidence of new
    /// builds under `out`.
    fn build_storages(&self, bench: &mut Workbench, version: &Version, dataset: Option<&Self::Dataset>, out: &Path) -> Result<Self::Storages, AdmissionError>;

    /// The runner of `version`'s cells over `storages` on `dataset`: one cell per child, every answer compared with the
    /// dataset's saved answers, every call bounded by `call_limit_seconds`.
    fn runner(&self, bench: &Workbench, version: &Version, dataset: Option<&Self::Dataset>, storages: Self::Storages, call_limit_seconds: u64) -> Result<Self::Runner, AdmissionError>;

    /// The local job `action` (`trial` or `profile`) of a workspace candidate on a held case, recorded as the role's job
    /// (`Workbench::job`): `dataset` gives the case's dataset (on the job's bench and workspace) once the kind has checked
    /// the arguments.
    fn trial(&self, role: &mut Self::Role, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<Self::Dataset, AdmissionError>) -> Result<Value, AdmissionError>;

    /// [`Subject::trial`] started (`controller::session::JobStart`): a kind whose trial has a long part that touches no
    /// state of the role detaches it; by default the trial runs here.
    fn start_trial(&self, role: &mut Self::Role, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket,
        dataset: impl FnOnce(&mut Workbench, &Path) -> Result<Self::Dataset, AdmissionError>) -> JobStart {
        JobStart::Done(self.trial(role, evidence_root, action, arguments, ticket, dataset).map_err(|e| e.to_string()))
    }

    /// Release what is built at a case prepared under `prepared` once no subject holds it (every storage package's
    /// asset at its capture); returns what was released.
    fn release(&self, prepared: &Path, reason: &str) -> Result<Value, AdmissionError>;
}

/// What the step asks of the kind's policy (the policy of `Subject::Role`).
pub trait SubjectPolicy: RolePolicy {
    /// The kind's author prompt with the step's sections in their places; `decisions` gives the objective status the
    /// prompt shows (the step's, through `step_role::StepPolicy`).
    fn author_prompt_with(&self, decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String;

    /// The given data's matrix of the version `selected`, as the kind's objective shows it (`Null`: none).
    fn given_matrix(&self, context: &Value, selected: Option<&Trial>) -> Value;
}
