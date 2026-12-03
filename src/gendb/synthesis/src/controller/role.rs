//! Hooks through which a synthesis role plugs into the generic author-session loop.
//!
//! A role is what one author session produces and how GenDB judges it: the verified query role (a Verus/Rust
//! implementation of one SQL statement, `synthesis::query`), and the workload storage role (verified builders and
//! readers of shared storage, `synthesis::workload`). The controller is the same for every role: it owns the ledger,
//! the author calls, submission counting, feedback order, unchanged-resubmission reuse, qualification order and
//! closure. A role supplies two things:
//!
//! - [`SynthesisRole`]: the stateful stages. `prepare` writes the author's inputs and returns the context;
//!   `freeze` snapshots a submission; `evaluate` judges a frozen candidate; `qualify` re-checks the best eligible
//!   candidate before it can be selected; `close` records the role's resolution. A stage error of `freeze`,
//!   `evaluate` or `qualify` is recorded as that submission's outcome; a `prepare` or `close` error stops the run as a
//!   resumable framework error. Two optional stages serve a no-author reselection (`controller::reselect`):
//!   `policy_exclusion` judges a recorded evaluation against the run's policy, `import_frozen` copies another
//!   session's frozen candidate. One optional stage serves a session that continues from an earlier session's
//!   admitted candidate (`RunRequest::continue_from`): `seed_incumbent` writes that candidate into the workspace.
//! - [`RolePolicy`]: pure decisions over the prepared context and the ledger's trials: the author prompt, the
//!   objective, an early search stop, the selection order and framework repair revisions, plus what a retained submission's frozen code is
//!   (read from its records only). A policy value is cheap to clone and sendable,
//!   so a retained role service can answer it without its owner thread.

use super::layout::RunLayout;
use super::ledger::{Call, Receipt, Trial, qualification_framework_failure};
use super::limits::Limits;
use super::records::RecordError;
use super::trajectory::local_job_summary;
use super::author::CandidateSubmission;
use super::run::{RunRequest, StopReason};
use serde_json::{Value, json};
use std::path::Path;

/// The feedback event of a settled author call (`PromptInput::feedback`): its call, iteration and attempt, the
/// outcome, the provider-reported cost and the tokens.
pub fn call_event(call: &Call, receipt: &Receipt) -> Value {
    json!({"call":call.id,"iteration":call.iteration,"attempt":call.attempt,"author_outcome":receipt.outcome,
        "provider_reported_cost_usd":receipt.provider_cost(),"tokens":receipt.tokens})
}

/// What an interruption of `call` lost, when its directory records one
/// (`interruption-<ms>.json`: the controller found the call dispatched without a settled receipt when it started again,
/// `controller::run`): when the run stopped (the call's end as its recovered receipt or last heartbeat says), when it
/// started again, and the jobs of the call that have no result (`trajectory::lost_jobs`). `None` for a call that ended
/// normally.
pub fn interruption(layout: &RunLayout, call: &Call) -> Option<Value> {
    let call_dir = layout.call(call.id);
    let restarted = std::fs::read_dir(&call_dir).ok()?.flatten().filter_map(|entry| {
        let name = entry.file_name().into_string().ok()?;
        name.strip_prefix("interruption-")?.strip_suffix(".json")?.parse::<u64>().ok()
    }).min()?;
    let read = |file: &str| super::records::read_json::<Value>(&call_dir.join(file)).unwrap_or(Value::Null);
    let stopped = read("controller-loss-recovery.json")["ended_unix_ms"].as_u64()
        .or_else(|| call.receipt.as_ref().map(|r| r.ended_unix_ms))
        .or_else(|| read("heartbeat.json")["unix_ms"].as_u64());
    Some(json!({"call":call.id,"stopped_unix_ms":stopped,"restarted_unix_ms":restarted,"lost_jobs":super::trajectory::lost_jobs(&call_dir)}))
}

/// The local-jobs feedback event of a settled author call: the jobs that call ran (`local_jobs`) and the session's jobs
/// up to and including it (`session_local_jobs`); `None` when the call ran none.
pub fn local_jobs_event(layout: &RunLayout, call: &Call) -> Result<Option<Value>, RecordError> {
    let of_call = local_job_summary(layout, |id| id == call.id)?;
    if of_call.jobs == 0 {
        return Ok(None);
    }
    let session = local_job_summary(layout, |id| id <= call.id)?;
    Ok(Some(json!({"call":call.id,"iteration":call.iteration,"local_jobs":of_call,"session_local_jobs":session})))
}

/// Inputs of one author prompt.
pub struct PromptInput<'a> {
    /// The context returned by `SynthesisRole::prepare`.
    pub context: &'a Value,
    /// Feedback events in order: every trial (as serialized), then per call its [`call_event`], its
    /// [`local_jobs_event`] when the call ran local jobs, and each newly evaluated trial.
    pub feedback: &'a [Value],
    /// The iteration this call works towards (the submission's record number, framework failures included).
    pub iteration: u32,
    /// The submission this call works towards as the guard counts it (counted submissions + 1; framework failures are
    /// not counted).
    pub submission: u32,
    pub limits: &'a Limits,
    /// `Ledger::author_view` of this call.
    pub ledger: &'a Value,
    /// Where this call's complete prompt is saved before the call starts (`RunLayout::prompt`): the prompt names it so
    /// the author can reread it.
    pub prompt_file: &'a Path,
    /// The handoff from earlier attempts when this call starts a fresh provider session after one or more submissions
    /// or after an earlier provider session (`controller::trajectory::attempt_handoff`: GenDB's facts and the author's
    /// `NOTES.md`); null when the call continues a session or is the first session's first call.
    pub handoff: &'a Value,
}

/// What an unchanged resubmission does to the session ([`RolePolicy::unchanged_resubmission`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnchangedResubmission {
    /// The controller's rule by the objective's status (`run::unchanged_resubmission_stop`).
    ByObjective,
    /// The session ends with this stop.
    Ends(StopReason),
    /// The role refuses the end, for this reason: the session goes on, and the next author call's feedback says why
    /// from the role's facts (the step: a final report that breaks the form).
    EndRefused(String),
}

pub trait RolePolicy: Clone + Send + 'static {
    /// The complete prompt of one author call.
    fn author_prompt(&self, input: &PromptInput) -> String;

    /// The role's objective over the trials so far. The controller reads only `"status"`: `"unmet"` keeps the search
    /// open after one unchanged resubmission (see `run::unchanged_resubmission_stop`, unless
    /// [`Self::unchanged_resubmission`] decides); any other status closes it.
    fn objective_status(&self, _context: &Value, _trials: &[Trial]) -> Value {
        json!({"status":"not_configured","reason":"this role declares no objective"})
    }

    /// Stop the search before the next author call (for example `StopReason::FirstEligibleCandidate` for a
    /// correctness objective). Ledger guards apply independently.
    fn search_stop(&self, _context: &Value, _trials: &[Trial]) -> Option<StopReason> {
        None
    }

    /// What the unchanged resubmission `trial` does when the role's author ends its session by one (the step of robust
    /// code synthesis: it ends the session, `StopReason::StepEndedByAuthor`, when the final report handed in with it
    /// keeps the form, and else the session goes on). The controller refreshes the role's shared facts first, so
    /// `context` holds this submission's facts. Default: the controller's rule by the objective's status
    /// (`run::unchanged_resubmission_stop`).
    fn unchanged_resubmission(&self, _context: &Value, _trial: &Trial) -> UnchangedResubmission {
        UnchangedResubmission::ByObjective
    }

    /// What the next attempt should know about the code of a retained submission (frozen under `frozen_dir`, submitted
    /// as `candidate`): for example a short identity of its frozen code and, given the author `workspace`, whether it
    /// still holds the same code. Read from the frozen records and the workspace only; nothing is evaluated. Default:
    /// nothing (`Null`).
    fn submission_code(&self, _frozen_dir: &Path, _candidate: &Value, _workspace: Option<&Path>) -> Value {
        Value::Null
    }

    /// A narrowly identified framework repair that may reevaluate a retained frozen submission with this recorded
    /// evaluation when an unfinished run resumes. Revisions are `[A-Za-z0-9_-]+`; each is applied once per trial and
    /// never dispatches an author.
    fn repair_revision(&self, _evaluation: &Value) -> Option<&'static str> {
        None
    }

    /// The eligible trials in the order the session selects and qualifies them: the first is the candidate it selects
    /// unless its qualification fails. Default: ascending `score_ns` (`run::qualification_order`); the step of robust
    /// code synthesis orders by its own score (`generalization::score`).
    fn selection_order<'a>(&self, _context: &Value, trials: &'a [Trial]) -> Vec<&'a Trial> {
        super::run::qualification_order(trials)
    }
}

#[allow(async_fn_in_trait)]
pub trait SynthesisRole {
    type Policy: RolePolicy;

    fn policy(&self) -> Self::Policy;

    /// Prepare the author's inputs in `workspace`; the returned context is recorded and drives the policy.
    async fn prepare(&mut self, request: &RunRequest, workspace: &Path) -> Result<Value, String>;

    /// Snapshot a submission into `frozen_dir` (a fresh directory); `Ok` is the frozen candidate value.
    async fn freeze(&mut self, workspace: &Path, frozen_dir: &Path, submission: &CandidateSubmission) -> Result<Value, String>;

    /// Judge a frozen candidate; the evaluation contract is documented on `Trial`.
    async fn evaluate(&mut self, frozen_dir: &Path, candidate: &Value) -> Result<Value, String>;

    /// Re-check an eligible candidate before selection; `"qualified": true` selects it.
    async fn qualify(&mut self, frozen_dir: &Path, evaluation: &Value) -> Result<Value, String>;

    /// The prepared-context facts other sessions change meanwhile, recomputed now (for example the shared storage
    /// budget), merged into the context before every author call; `Null`: none. Never touches author code or prepared
    /// proof and data artifacts.
    async fn refresh_shared_facts(&mut self) -> Result<Value, String> {
        Ok(Value::Null)
    }

    /// Record the role's resolution of the session (for example admission and publication of the selection).
    async fn close(&mut self, trials: &[Trial], qualification: &[QualificationAttempt]) -> Result<Value, String>;

    /// The session has closed: its summary `summary` is final and its ledger closed (when its accounting is complete).
    /// The role writes what it derives from the closed session's records (the step of robust code synthesis: its
    /// readable records, `output::generalization`). Returns what was written (`Null`: nothing). Default: nothing.
    async fn session_closed(&mut self, _summary: &Value) -> Result<Value, String> {
        Ok(Value::Null)
    }

    /// Why the run's policy no longer admits a candidate with this recorded evaluation, judged on the record alone
    /// (`None`: admitted). A reselection (`controller::reselect`) asks before any copy or evaluation; the fresh
    /// evaluation and qualification still apply every policy check. Default: nothing is excluded.
    async fn policy_exclusion(&mut self, _evaluation: &Value) -> Result<Option<String>, String> {
        Ok(None)
    }

    /// Copy the frozen candidate retained in `source` (another session's frozen directory) into the fresh directory
    /// `frozen_dir` for a fresh evaluation: its frozen sources and metadata only, location metadata rebased onto the
    /// copy, never the source's evaluation outputs; `source` is only read. `Ok` is the frozen candidate value as
    /// `freeze` would return it for the copy. Default: the role cannot import (a reselection refuses).
    async fn import_frozen(&mut self, _source: &Path, _frozen_dir: &Path) -> Result<Value, String> {
        Err("this role cannot import a frozen candidate of another session".into())
    }

    /// Write the admitted candidate of the closed session `source` into the author `workspace` as the incumbent of a
    /// continuing session (`RunRequest::continue_from`): its author files, in the layout a submission of this role
    /// names, so that `freeze` with the returned submission freezes it with the current framework. `source` is only
    /// read. Default: the role cannot continue from an incumbent (the session stops before any author call).
    async fn seed_incumbent(&mut self, _source: &Path, _workspace: &Path) -> Result<SeededIncumbent, String> {
        Err("this role cannot continue from an earlier session's admitted candidate".into())
    }

    /// The incumbent of a continuing session was frozen under `frozen_dir` as `candidate` and evaluated (`evaluation`,
    /// recorded): the role's own work on it before the first author call (the step of robust code synthesis times it
    /// against itself on the given data, for the noise of identical code: `generalization::measurements`). Called at every
    /// establishment, so it repeats nothing it recorded. Not called for a render-only author. Default: nothing.
    async fn incumbent_evaluated(&mut self, _frozen_dir: &Path, _candidate: &Value, _evaluation: &Value) -> Result<(), String> {
        Ok(())
    }
}

/// The incumbent a role wrote into the author workspace (`SynthesisRole::seed_incumbent`).
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, PartialEq)]
pub struct SeededIncumbent {
    /// The submission that freezes the seeded workspace: the source submission's manifest path, rationale and data
    /// access analysis.
    pub submission: CandidateSubmission,
    /// The source session's recorded evaluation of that candidate: shown, marked, by a render-only author instead of a
    /// fresh evaluation (`AuthorTransport::render_only`); never used otherwise.
    pub source_evaluation: std::path::PathBuf,
    /// Where it came from and what was written (recorded in the incumbent's `incumbent.json`).
    pub provenance: Value,
}

/// One qualification of an eligible trial, in the order tried.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize, PartialEq)]
pub struct QualificationAttempt {
    pub iteration: u32,
    /// The role's qualification record plus `framework_elapsed_ms`.
    pub result: Value,
}

impl QualificationAttempt {
    pub fn qualified(&self) -> bool {
        self.result["qualified"] == true
    }

    /// The framework failed, not the candidate ([`qualification_framework_failure`]).
    pub fn framework_failure(&self) -> bool {
        qualification_framework_failure(&self.result)
    }
}
