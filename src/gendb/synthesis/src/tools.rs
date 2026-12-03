//! The authors' local tools (`gendb_local` MCP server), one tool set for both roles:
//!
//! - storage tools over a `verus-storage.json`: `storage_check`, `storage_verify`, `storage_compile`, `storage_build`,
//!   `storage_register`;
//! - query tools over a `verus-query.json`: `check`, `verify`, `compile`, `trial`, `profile`;
//! - for the schema-engine author ([`AuthorRole::Engine`]) the same five names are the engine tools over a
//!   `verus-engine.json` (`engine::role`): `trial` and `profile` run training templates (`templates`, `binding`) or the
//!   author's own statements (`sql`) instead of one statement's bindings. In a run of several workloads
//!   (`engine::stage`: a stage run, or `engine.workloads`) every tool also takes `workload` (default: the goal, the
//!   primary workload): which workload's crate, data, library and saved answers the job uses
//!   ([`LocalToolContext::workloads`]; a check workload's too, whose trials compare answers and have no baselines).
//!
//! A workload storage author uses the query tools for diagnostic query crates of any workload statement (named by
//! `statement`); a query author uses the storage tools to create and register storages in its own session. Both run
//! the same code on their retained owner thread (`tools::bench`).
//!
//! Protocol, end to end:
//! 1. The provider starts `gendb <mcp words> <workspace>/local-tool.json <call>/local-jobs` per author call
//!    (`providers::LocalToolServer`); [`mcp::serve`] answers JSON-RPC on stdio and does no compute.
//! 2. `tools/call` arguments are parsed as [`LocalJobArguments`] (unknown fields refused on the client, recorded as
//!    `refused-NNNN.json`) and forwarded over the session socket to the retained role
//!    (`controller::session::forward_job`).
//! 3. The role runs the job on its owner thread, writing `<call>/local-jobs/<NNNN>-<job_name>/{request.json, frozen/,
//!    verus/, ..., result.json}` and returning the full job record; the client answers with the record's plain text
//!    alone ([`summary`]: no structured content, which Claude Code would show instead of the text); the JSON stays in
//!    `result.json`.
//!
//! Trial and profile build the query crate with the whole-crate verify-and-compile run by default; with
//! `verification: "not_run"` they build it with `rust_verify --no-verify` and label the result `diagnostic_unverified`
//! (same freeze, storages, assets, binding, workers, reference and tiny cases; storages stay verified whole).
//!
//! Every job is a diagnostic: never a submission, never an official measurement (a storage registered by
//! `storage_register` is an admitted library record, not a measurement). A session's jobs run as `controller::session`
//! starts them (some beside each other); a job's call answers with the job's answer, or with its status when the job
//! has not ended soon after the call (`mcp::ANSWER_WITHIN`; `wait` then returns its answer). Verus runs hold the host's
//! long-work lease only for their own job's long part (`query::host_locks`), so the author's own Bash commands are
//! never refused.
//!
//! One more tool, [`WAIT_TOOL`], runs no job: the thin client answers it from the job calls it received and the call's
//! job records ([`mcp`]), so an author (or a sub-agent) waits for a job's answer without a Bash command, which would
//! hold the shared shell lease that every timed cell needs alone (`query::host_locks`).

pub mod bench;
pub mod builds;
pub mod mcp;
pub mod summary;

use crate::controller::session::LocalSessionEndpoint;
use crate::query::evaluation::DEFAULT_TRIAL_HOT_CALLS;
use gendb_verification::admission::AdmissionError;
use gendb_verification::admission::execution::CHILD_TIMEOUT_SECONDS;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::path::PathBuf;

/// MCP server name; the provider exposes tools as `mcp__gendb_local__<tool>`.
pub const SERVER_NAME: &str = "gendb_local";
/// Format of `local-tool.json` (3: storage and query tools of both roles; 2 was the v3 query tools only).
pub const CONTEXT_FORMAT: u32 = 3;
/// File name of the tool context in the author workspace.
pub const CONTEXT_FILE: &str = "local-tool.json";
/// What a trial/profile child timeout covers (tool schema and `tools.json`).
pub const CHILD_TIMEOUT_MEANING: &str = "The bound runs from the child's start: it covers the warm call (whose first touches may fault storage pages in from the device) and every hot call of the child, not the compile or the wait for the host timing lease, which come before it. Reaching it returns a censored execution_failure with no result or timing; it does not by itself show that hot calls are slow";

/// The tool that waits for a local job of the author call (answered by the thin client, `mcp`; it runs no job).
pub const WAIT_TOOL: &str = "wait";
/// The longest one `wait` call waits, in seconds, and its default: below Claude Code's 1800 s silence limit for a stdio
/// MCP call, so a wait answers in time even if the client asked for no progress notifications.
pub const MAX_WAIT_SECONDS: u64 = 1500;
/// What `wait` does (its MCP description and its `tools.json` entry).
pub const WAIT_SUMMARY: &str = "Wait for a local job of this author call, named by its job_name (the latest job of that name), or for several named by job_names, holding no host lock: returns the job's answer, as its own tool call returns it, as soon as a job ends (of several: the answer of each ended job and a status line for each other); or, after wait_seconds, each job's status: not started yet, or running, with what it does now and where it waits. A job keeps running when its own tool call returned early (a job that waits behind another timing for the host's timing slot answers at once that it runs, another job when it has not ended 15 s after its call); wait still reports it. Use it instead of sleeping or polling in Bash: a Bash call holds the host's shell lock until it ends, and each timed cell of a job needs that lock alone";

/// The arguments of one `wait` call.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WaitArguments {
    /// The `job_name` of a job of this author call; the latest job of that name is meant.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub job_name: Option<String>,
    /// Several jobs instead of one: the call returns when the first of them ends, with the answer of every job that has
    /// ended then and the status of the others.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub job_names: Option<Vec<String>>,
    /// The most this call waits, `0..=MAX_WAIT_SECONDS` (0: the status at once); absent: [`MAX_WAIT_SECONDS`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub wait_seconds: Option<u64>,
}

impl WaitArguments {
    /// The jobs waited for: `job_name`, or each of `job_names` (one of the two, each name once).
    pub fn names(&self) -> Result<Vec<String>, AdmissionError> {
        let names = match (&self.job_name, &self.job_names) {
            (Some(name), None) => vec![name.clone()],
            (None, Some(names)) if !names.is_empty() => names.clone(),
            _ => return Err(AdmissionError::missing_input("wait takes job_name (one job) or job_names (several jobs), not both")),
        };
        for name in &names {
            validate_job_name(name)?;
        }
        if names.iter().collect::<std::collections::BTreeSet<_>>().len() != names.len() {
            return Err(AdmissionError::missing_input("job_names names a job twice"));
        }
        Ok(names)
    }

    /// The checked wait bound; every violation is `missing_input` (fix the request).
    pub fn bound(&self) -> Result<std::time::Duration, AdmissionError> {
        self.names()?;
        match self.wait_seconds.unwrap_or(MAX_WAIT_SECONDS) {
            seconds @ 0..=MAX_WAIT_SECONDS => Ok(std::time::Duration::from_secs(seconds)),
            _ => Err(AdmissionError::missing_input(format!("wait_seconds is in 0..={MAX_WAIT_SECONDS}"))),
        }
    }
}

/// One local tool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolAction {
    /// Freeze a storage snapshot: manifest, author file set, source rules, framework files; statement coverage; no Verus.
    StorageCheck,
    /// `storage_check` + one whole-crate verification of the storage crate (or a module-scoped diagnostic run).
    StorageVerify,
    /// `storage_check` + the one whole-crate verify-and-compile run of the storage crate.
    StorageCompile,
    /// `storage_compile` (cached) + the checked build recorded and its asset built once over the current capture by the
    /// stored library (cached) + builds over the workload's tiny inputs when the validation policy runs them; sizes and
    /// build time.
    StorageBuild,
    /// `storage_build` (cached) + admission of the storage package (no second build); the asset is reopened from the
    /// library.
    StorageRegister,
    /// Freeze a query snapshot over its declared storage uses: manifest, coverage, composition, source rules; no Verus.
    Check,
    /// `check` + one whole-crate verification (or a module-scoped diagnostic run).
    Verify,
    /// `check` + the one whole-crate verify-and-compile run used for submissions.
    Compile,
    /// `compile` (cached) + query over the storage assets (the benchmark matrix by default): 1 warm + `hot_calls` hot
    /// calls per cell (default 1), tiny cases when the validation policy runs them.
    Trial,
    /// `trial` with 1 warm + 1 measured call and per-call CPU/dispatch detail.
    Profile,
    /// Re-read the library now: the admitted storage catalog (newly admitted versions included) and the storage budget.
    Catalog,
    /// A case's generator in the sandbox (`workload_folder::case::build`): twice at its trial size, compared, or once at
    /// the case size; the sources copied from the workspace first (`generalization::case_tools`).
    CaseBuild,
    /// A built case admitted on facts, with DuckDB's answers and DuckDB's and Umbra's times (`workload_folder::case::
    /// admission`).
    CaseCheck,
    /// An admitted case joins the session's cases: its data prepared (capture, flat storages, statement check) and the
    /// incumbent and the head timed on it once; the step races every later submission against the head on it.
    CaseAdd,
    /// A case's data removed (rebuildable from its generator); refused for a case the session holds.
    CaseRelease,
    /// A case's use ended: its data and stores removed (also those of a case the session holds), its records kept.
    CaseRetire,
}

impl ToolAction {
    /// The tools of every author role (the case tools are [`ToolAction::CASE_TOOLS`]).
    pub const ALL: [ToolAction; 11] = [
        ToolAction::StorageCheck,
        ToolAction::StorageVerify,
        ToolAction::StorageCompile,
        ToolAction::StorageBuild,
        ToolAction::StorageRegister,
        ToolAction::Check,
        ToolAction::Verify,
        ToolAction::Compile,
        ToolAction::Trial,
        ToolAction::Profile,
        ToolAction::Catalog,
    ];

    /// The case tools, offered to a query author of a run with cases (`generalization::case_tools`).
    pub const CASE_TOOLS: [ToolAction; 5] = [ToolAction::CaseBuild, ToolAction::CaseCheck, ToolAction::CaseAdd, ToolAction::CaseRelease, ToolAction::CaseRetire];

    pub fn name(self) -> &'static str {
        match self {
            ToolAction::StorageCheck => "storage_check",
            ToolAction::StorageVerify => "storage_verify",
            ToolAction::StorageCompile => "storage_compile",
            ToolAction::StorageBuild => "storage_build",
            ToolAction::StorageRegister => "storage_register",
            ToolAction::Check => "check",
            ToolAction::Verify => "verify",
            ToolAction::Compile => "compile",
            ToolAction::Trial => "trial",
            ToolAction::Profile => "profile",
            ToolAction::Catalog => "catalog",
            ToolAction::CaseBuild => "case_build",
            ToolAction::CaseCheck => "case_check",
            ToolAction::CaseAdd => "case_add",
            ToolAction::CaseRelease => "case_release",
            ToolAction::CaseRetire => "case_retire",
        }
    }

    pub fn parse(name: &str) -> Result<ToolAction, AdmissionError> {
        Self::ALL.into_iter().chain(Self::CASE_TOOLS).find(|a| a.name() == name).ok_or_else(|| {
            AdmissionError::missing_input(format!("unsupported local job action {name}; the tools are {:?} and, in a run with cases, {:?}", Self::ALL.map(ToolAction::name), Self::CASE_TOOLS.map(ToolAction::name)))
        })
    }

    /// The case tools take a `case` (a case folder in the workspace), not a manifest.
    pub fn is_case(self) -> bool {
        Self::CASE_TOOLS.contains(&self)
    }

    /// Storage tools take a `storage` manifest; query tools a `candidate` manifest.
    pub fn is_storage(self) -> bool {
        matches!(self, ToolAction::StorageCheck | ToolAction::StorageVerify | ToolAction::StorageCompile | ToolAction::StorageBuild | ToolAction::StorageRegister)
    }

    /// Trial and profile run a compiled query library on data at one worker count.
    pub fn is_timed(self) -> bool {
        matches!(self, ToolAction::Trial | ToolAction::Profile)
    }

    /// The actions that run query children with an author-bounded timeout (asset builds run under the framework's
    /// own bound: an asset is built once and reused).
    fn takes_timeout(self) -> bool {
        self.is_timed()
    }

    /// Trial, profile and storage_build take `verification` (`not_run`: an unverified diagnostic build).
    pub fn takes_verification(self) -> bool {
        self.is_timed() || self == ToolAction::StorageBuild
    }

    fn takes_modules(self) -> bool {
        matches!(self, ToolAction::Verify | ToolAction::StorageVerify)
    }

    /// `check` and `compile` (of a query or a storage) read the form of the author's report in the step
    /// (`generalization::report::form`), so that a fault is found before a submission.
    pub fn reads_report(self) -> bool {
        matches!(self, ToolAction::Check | ToolAction::Compile | ToolAction::StorageCheck | ToolAction::StorageCompile)
    }
}

/// The MCP tool names the provider must offer (`context.local_tools.required_tools`).
pub fn required_tools() -> Vec<String> {
    required_tools_of(false, false)
}

/// The tools an author session is offered: every tool, or under `storage_policy` `fixed_flat` (`fixed_flat`) every tool
/// but the storage tools (no storage is designed, built or registered by an author there); with `cases` (a run with
/// cases, `generalization::case_tools`) also the case tools.
pub fn offered_actions(fixed_flat: bool, cases: bool) -> Vec<ToolAction> {
    // Over plain arrays the storage is fixed: no storage tool, and no `catalog` (it reads the admitted storages and the budget).
    let base = ToolAction::ALL.into_iter().filter(|a| !(fixed_flat && (a.is_storage() || *a == ToolAction::Catalog)));
    base.chain(ToolAction::CASE_TOOLS.into_iter().filter(|_| cases)).collect()
}

/// The MCP tool names of [`offered_actions`], then [`WAIT_TOOL`] (offered to every role).
pub fn required_tools_of(fixed_flat: bool, cases: bool) -> Vec<String> {
    offered_actions(fixed_flat, cases).iter().map(|a| a.name()).chain([WAIT_TOOL]).map(|name| format!("mcp__{SERVER_NAME}__{name}")).collect()
}

/// Which role's session a tool context serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AuthorRole {
    /// The workload storage author: query tools name any workload statement (diagnostic query crates).
    WorkloadStorage,
    /// A query author: query tools run the session's one statement.
    Query,
    /// The schema-engine author: the query tool names run the engine crate (`engine::role`) over the training templates
    /// or ad hoc statements.
    Engine,
}

/// How trial and profile build the query crate they run. The default is the whole-crate verify-and-compile run;
/// `NotRun` compiles the same frozen crate with `rust_verify --no-verify` (every other step unchanged) and labels the
/// result `diagnostic_unverified`: never a submission, proof, official measurement or early-stop input.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TrialVerification {
    #[default]
    WholeCrate,
    NotRun,
}

impl TrialVerification {
    pub const ALL: [TrialVerification; 2] = [TrialVerification::WholeCrate, TrialVerification::NotRun];

    pub fn name(self) -> &'static str {
        match self {
            TrialVerification::WholeCrate => "whole_crate",
            TrialVerification::NotRun => "not_run",
        }
    }
}

/// A statement the query tools can run.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolStatement {
    /// The `statement` argument value.
    pub index: usize,
    pub statement_key: String,
    pub sql: String,
    /// The statement's request name (an engine role's training template, its `templates` argument value).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
}

/// `local-tool.json`: what the MCP thin client needs to list the tools and reach the retained role.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LocalToolContext {
    pub format_version: u32,
    pub role: AuthorRole,
    /// The canonical author workspace (manifest paths are resolved inside it).
    pub author_workspace: PathBuf,
    pub session_service: LocalSessionEndpoint,
    /// The configured worker counts (trial/profile `workers`).
    pub worker_counts: Vec<usize>,
    /// The statements the query tools run (one for a query author).
    pub statements: Vec<ToolStatement>,
    /// The author contract index, named in tool descriptions.
    pub author_contract: PathBuf,
    /// `storage_policy` `fixed_flat`: the storage tools are not listed (and the role refuses them). Absent: false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub fixed_flat: bool,
    /// The engine role's visible binding names (its `binding` argument; the first is the timing binding). Absent: none.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub engine_bindings: Vec<String>,
    /// A run of several workloads' workloads, the goal (primary) first (the tools' `workload` argument; `templates` and
    /// `binding` are the named workload's). Absent: a run with one workload, whose tools take no `workload`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub workloads: Vec<ToolWorkload>,
    /// A run with cases (`generalization::case_tools`): the case tools are listed, and trial/profile take `case`. Absent: false.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub cases: bool,
}

/// Which data of a case a case tool means: the trial size or the case size.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CaseSize {
    Trial,
    Case,
}

/// One workload of a stage run as its tools offer it: its name, training templates and visible bindings (the timing
/// binding first); in a run of several workloads also its role (`counted`, `check` or `kept`).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolWorkload {
    pub name: String,
    pub templates: Vec<String>,
    pub bindings: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub role: Option<String>,
}

/// The arguments of one tool call.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LocalJobArguments {
    /// Query tools: `verus-query.json` inside the workspace (relative or absolute).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub candidate: Option<PathBuf>,
    /// Storage tools: `verus-storage.json` inside the workspace (relative or absolute).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub storage: Option<PathBuf>,
    /// 1..64 portable identifier bytes; names the job directory.
    pub job_name: String,
    /// Query tools of the workload role: the statement index (`ToolStatement::index`); default the only statement.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement: Option<usize>,
    /// Trial/profile only: one of the configured worker counts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workers: Option<usize>,
    /// Verify/storage_verify only: crate module paths of a module-scoped diagnostic run.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub modules: Vec<String>,
    /// Trial/profile only: bound (seconds) of each query child process of the job ([`CHILD_TIMEOUT_MEANING`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_seconds: Option<u64>,
    /// Trial only: hot calls per cell after the warm call; absent = `DEFAULT_TRIAL_HOT_CALLS` (1).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub hot_calls: Option<u32>,
    /// Trial/profile only: argument texts of the free statement parameters (slot order), one of the admission
    /// bindings; default the first.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arguments: Option<Vec<String>>,
    /// Trial/profile only: how the query crate is built; absent = [`TrialVerification::WholeCrate`].
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub verification: Option<TrialVerification>,
    /// Engine trial/profile only: the training templates to run (names); absent: every template (trial).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub templates: Vec<String>,
    /// Engine trial/profile only: the visible binding the templates run at; absent: the timing binding.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub binding: Option<String>,
    /// Engine trial/profile only: the author's own SQL statements over the schema, `;`-free, one per entry, instead of
    /// templates (no saved answers: only status and rows are reported).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sql: Vec<String>,
    /// A run of several workloads' tools only: the workload whose crate, data, library and saved answers the job uses;
    /// absent: the goal (primary) workload. The engine role checks the name (`engine::role::job_workload`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workload: Option<String>,
    /// Case tools: the case folder in the workspace (relative or absolute inside it; its name is the folder's name).
    /// Trial/profile of a run with cases: a case the session holds (`case_add`), whose data, bindings and saved answers
    /// the job uses instead of the given data's.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub case: Option<PathBuf>,
    /// `case_build` and `case_check` only: the trial size or the case size; absent: the case size.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub size: Option<CaseSize>,
    /// `case_release` and `case_retire` only (required): why, in the author's words.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// A query author's `trial` only: a second manifest in the workspace; the two versions are raced interleaved in one
    /// timing window with a lease per child's calls, as the official evaluation races them (`evaluation::race`), and
    /// each cell reports both times and their quotient.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub against: Option<PathBuf>,
}

impl LocalJobArguments {
    /// The build mode of this job (the default whole-crate run unless the author asked for `not_run`).
    pub fn verification(&self) -> TrialVerification {
        self.verification.unwrap_or_default()
    }

    /// Whether an engine-tool argument (`templates`, `binding`, `sql`) is given.
    pub fn engine_arguments_given(&self) -> bool {
        !self.templates.is_empty() || self.binding.is_some() || !self.sql.is_empty()
    }
}

impl LocalJobArguments {
    /// Which arguments the action accepts; every violation is `missing_input` (fix the request).
    pub fn check(&self, action: ToolAction) -> Result<(), AdmissionError> {
        validate_job_name(&self.job_name)?;
        let refuse = |detail: &str| Err(AdmissionError::missing_input(detail));
        let only_name = LocalJobArguments { job_name: self.job_name.clone(), candidate: None, storage: None, statement: None, workers: None,
            modules: vec![], timeout_seconds: None, hot_calls: None, arguments: None, verification: None, templates: vec![], binding: None, sql: vec![],
            workload: self.workload.clone(), case: None, size: None, reason: None, against: None };
        if action == ToolAction::Catalog {
            return if *self == only_name { Ok(()) } else { refuse("catalog takes only job_name (and workload in a stage run)") };
        }
        if action.is_case() {
            let takes_size = matches!(action, ToolAction::CaseBuild | ToolAction::CaseCheck);
            let takes_reason = matches!(action, ToolAction::CaseRelease | ToolAction::CaseRetire);
            let own = LocalJobArguments { case: self.case.clone(), size: self.size.filter(|_| takes_size), reason: self.reason.clone().filter(|_| takes_reason), ..only_name };
            if self.case.is_none() || *self != own {
                return refuse("case tools take case (the case folder in your workspace, or a case of the run by its GenDB folder) and job_name; case_build and case_check also size (trial or case), case_release and case_retire a reason");
            }
            if takes_reason && self.reason.as_deref().is_none_or(|r| r.trim().is_empty()) {
                return refuse("case_release and case_retire take a reason");
            }
            return Ok(());
        }
        if self.size.is_some() || self.reason.is_some() {
            return refuse("size and reason are case-tool arguments");
        }
        if self.case.is_some() && !action.is_timed() {
            return refuse("case is a trial/profile argument of the query tools (a case that counts in the session)");
        }
        if self.against.is_some() && (action != ToolAction::Trial || self.engine_arguments_given()) {
            return refuse("against is a query trial's argument: a second manifest, raced against candidate in one window");
        }
        if action.is_storage() {
            if self.storage.is_none() || self.candidate.is_some() || self.statement.is_some() {
                return refuse("storage tools take a storage manifest (storage), not candidate or statement");
            }
        } else if self.candidate.is_none() || self.storage.is_some() {
            return refuse("query tools take a query manifest (candidate), not storage");
        }
        let timed = action.is_timed();
        // A trial without workers times every configured worker count; a profile times one cell.
        if (action == ToolAction::Profile && self.workers.is_none()) || (!timed && self.workers.is_some()) {
            return refuse("workers is required for profile and optional for trial (absent: every configured worker count)");
        }
        if !self.modules.is_empty() && !action.takes_modules() {
            return refuse("modules is a verify/storage_verify argument");
        }
        if self.arguments.is_some() && !timed {
            return refuse("arguments is a trial/profile argument");
        }
        if self.engine_arguments_given() && !timed {
            return refuse("templates, binding and sql are trial/profile arguments of the engine tools");
        }
        if self.verification.is_some() && !action.takes_verification() {
            return refuse("verification is a trial/profile/storage_build argument");
        }
        if self.hot_calls.is_some_and(|n| action != ToolAction::Trial || n == 0) {
            return refuse("hot_calls is a trial argument of at least 1");
        }
        if self.timeout_seconds.is_some_and(|t| !action.takes_timeout() || t == 0 || t > CHILD_TIMEOUT_SECONDS) {
            return Err(AdmissionError::missing_input(format!("timeout_seconds is a trial/profile argument in 1..={CHILD_TIMEOUT_SECONDS}")));
        }
        Ok(())
    }
}

fn validate_job_name(name: &str) -> Result<(), AdmissionError> {
    let portable = name.bytes().enumerate().all(|(i, b)| b.is_ascii_alphanumeric() || (i > 0 && matches!(b, b'.' | b'_' | b'-')));
    if name.is_empty() || name.len() > 64 || !portable {
        return Err(AdmissionError::missing_input("job_name must be 1..64 portable identifier bytes"));
    }
    Ok(())
}

/// JSON input schema of one tool.
fn input_schema(action: ToolAction, context: &LocalToolContext) -> Value {
    let mut required = vec![json!("job_name")];
    let mut properties = json!({"job_name":{"type":"string","pattern":"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$"}});
    let staged = context.role == AuthorRole::Engine && !context.workloads.is_empty();
    if staged {
        properties["workload"] = workload_property(context);
    }
    if action == ToolAction::Catalog {
        return json!({"type":"object","additionalProperties":false,"required":required,"properties":properties});
    }
    if action.is_case() {
        required.insert(0, json!("case"));
        properties["case"] = json!({"type":"string","minLength":1,"description":"the case folder in your workspace (case.json, generator/, bindings.json); its folder name is the case's name. A case of the run that another session made: its GenDB folder (CURRENT FACTS, Cases)"});
        if matches!(action, ToolAction::CaseBuild | ToolAction::CaseCheck) {
            properties["size"] = json!({"type":"string","enum":["trial","case"],"description":"trial: the trial size (case_build runs the generator twice there and compares); case: the case size (default)"});
        }
        if matches!(action, ToolAction::CaseRelease | ToolAction::CaseRetire) {
            required.push(json!("reason"));
            properties["reason"] = json!({"type":"string","minLength":1,"description":"why, in your words (recorded)"});
        }
        return json!({"type":"object","additionalProperties":false,"required":required,"properties":properties});
    }
    let manifest = if action.is_storage() { "storage" } else { "candidate" };
    required.insert(0, json!(manifest));
    properties[manifest] = json!({"type":"string","minLength":1});
    let engine = context.role == AuthorRole::Engine;
    if engine && !action.is_storage() {
        properties[manifest]["description"] = json!("your verus-engine.json inside the workspace");
    }
    let timed = action.is_timed();
    if action == ToolAction::Profile {
        required.push(json!("workers"));
    }
    if timed {
        properties["workers"] = json!({"type":"integer","enum":context.worker_counts,
            "description":"profile: required, the one worker count. trial: optional; absent times every configured worker count"});
        if engine {
            // A stage run: every workload's templates and bindings (each job's are its workload's).
            let (names, bindings): (Vec<&str>, Vec<&str>) = if staged {
                (union(context.workloads.iter().flat_map(|w| w.templates.iter().map(String::as_str))), union(context.workloads.iter().flat_map(|w| w.bindings.iter().map(String::as_str))))
            } else {
                (context.statements.iter().filter_map(|s| s.name.as_deref()).collect(), context.engine_bindings.iter().map(String::as_str).collect())
            };
            let of_workload = if staged { " (of the job's workload)" } else { "" };
            properties["templates"] = json!({"type":"array","items":{"type":"string","enum":names},
                "description":format!("optional: the training templates to run{of_workload}. trial: absent runs every template (the training matrix); profile: exactly one template or one sql statement")});
            properties["binding"] = json!({"type":"string","enum":bindings,
                "description":format!("optional: the visible binding the templates run at{of_workload}; absent: the timing binding (the first)")});
            properties["sql"] = json!({"type":"array","items":{"type":"string","minLength":1},
                "description":"optional, instead of templates: your own SQL statements over the schema (no parameters), each translated by the frontend and encoded like the templates; no saved answer exists, so only the status, rows and times are reported"});
        } else {
            properties["arguments"] = json!({"type":"array","items":{"type":"string"},
                "description":"optional: argument texts of the free parameters in slot order, equal to one admission binding (contract parameters.json; the user's benchmark bindings come first). trial: absent times every benchmark binding; profile: absent uses the first admission binding"});
        }
        properties["verification"] = json!({"type":"string","enum":TrialVerification::ALL.map(TrialVerification::name),
            "description":"optional, default whole_crate (the verify-and-compile run submissions use). not_run: compile this frozen query crate AND its workspace storages with rust_verify --no-verify (no proof obligation checked; their diagnostic storage builds are reused; admitted storages are used as admitted; freeze, source rules, binding, workers, result comparisons and tiny cases as the validation policy runs them unchanged); the result is labelled diagnostic_unverified / verification_not_run and is never a submission, proof or official measurement"});
        if context.cases && !engine {
            properties["case"] = json!({"type":"string","minLength":1,
                "description":"optional: a case this session counts (checked by case_check, or added with case_add; its folder in your workspace, or its GenDB folder): the job runs on that case's data at its bindings, compared with DuckDB's answers there, against the faster of DuckDB and Umbra on it; arguments then name one of the case's bindings. Absent: the given data"});
        }
        if context.cases && engine {
            properties["case"] = json!({"type":"string","minLength":1,
                "description":"optional: a case this session counts (checked by case_check, or added with case_add; its folder in your workspace, or its GenDB folder): the job runs on that case's data with the case's statements (templates and binding then name the case's), compared with DuckDB's answers there, against the faster of DuckDB and Umbra on it. Absent: the given data"});
        }
    }
    if action == ToolAction::StorageBuild {
        properties["verification"] = json!({"type":"string","enum":TrialVerification::ALL.map(TrialVerification::name),
            "description":"optional, default whole_crate. not_run: an UNVERIFIED diagnostic build: compile the storage crate with rust_verify --no-verify and build its parts once over the current data, apart from every admitted and trial asset (one per storage name in this session; a newer one replaces it); reports stored bytes per part and build time; labelled diagnostic_unverified, never registrable, admissible or submittable, and not counted in the storage budget. Trials with verification not_run read it"});
    }
    if action.takes_modules() {
        properties["modules"] = json!({"type":"array","items":{"type":"string","pattern":"^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$"},
            "description":"optional: verify only these crate modules and their descendants (diagnostic; not valid evidence)"});
    }
    if action == ToolAction::Trial && context.role != AuthorRole::Engine {
        properties["against"] = json!({"type":"string","minLength":1,
            "description":"optional: a second manifest in the workspace (another version of your crate): the two are raced cell by cell, interleaved in one timing window with a lease per child's calls, as the evaluation of a submission races two versions; each cell reports both times and this version's time over the other's"});
    }
    if action == ToolAction::Trial {
        properties["hot_calls"] = json!({"type":"integer","minimum":1,
            "description":format!("optional: hot calls per cell after the warm call; default {DEFAULT_TRIAL_HOT_CALLS} (fast feedback, no spread estimate); ask for more when you need the spread or less noise")});
    }
    if action.takes_timeout() {
        properties["timeout_seconds"] = json!({"type":"integer","minimum":1,"maximum":CHILD_TIMEOUT_SECONDS,
            "description":format!("optional bound of each child process of this job; default {CHILD_TIMEOUT_SECONDS}. {CHILD_TIMEOUT_MEANING}")});
    }
    if !action.is_storage() && context.role == AuthorRole::WorkloadStorage {
        required.push(json!("statement"));
        properties["statement"] = json!({"type":"integer","enum":context.statements.iter().map(|s| s.index).collect::<Vec<_>>(),
            "description":"the workload statement this diagnostic query crate implements (contract workload.json)"});
    }
    json!({"type":"object","additionalProperties":false,"required":required,"properties":properties})
}

/// The `workload` argument of a run of several workloads' tools (every tool; default the goal or primary, the first
/// workload).
fn workload_property(context: &LocalToolContext) -> Value {
    let names: Vec<&str> = context.workloads.iter().map(|w| w.name.as_str()).collect();
    let first = names.first().copied().unwrap_or("-");
    // A run of several workloads names each workload's role; a stage run's description stays as it was.
    let description = if context.workloads.iter().any(|w| w.role.is_some()) {
        let roles: Vec<String> = context.workloads.iter().map(|w| format!("{} ({})", w.name, w.role.as_deref().unwrap_or("-"))).collect();
        format!("optional: the workload whose crate (src/agent/** with its own module workloads/<name>/** or the default module workloads/default/**, and its family instances), data, library and saved answers this job uses: {}; absent: the primary workload {first} (catalog lists the primary's library only; a check workload has no baselines, so its trials report answers and times only)", roles.join(", "))
    } else {
        format!("optional: the workload whose crate (src/agent/** with workloads/<name>/**), data, library and saved answers this job uses; absent: the goal workload {first} (catalog lists the goal's library only)")
    };
    json!({"type":"string","enum":names,"description":description})
}

/// The distinct values of `values`, in first-seen order.
fn union<'a>(values: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let mut seen = vec![];
    for value in values {
        if !seen.contains(&value) {
            seen.push(value);
        }
    }
    seen
}

/// The MCP `tools/list` entries.
pub fn tool_list(context: &LocalToolContext) -> Value {
    let contract = context.author_contract.display();
    let description = |action: ToolAction| -> String {
        if context.role == AuthorRole::Engine
            && let Some(text) = engine_tool_description(action)
        {
            return text.to_string();
        }
        if context.role != AuthorRole::Engine
            && let Some(text) = crate::prompts::assembly::tool_description(action.name())
        {
            return text.to_string();
        }
        match action {
            ToolAction::StorageCheck => format!("Every storage tool result carries storage_budget_now (the budget as it stands, a snapshot, not a reservation). Freeze a snapshot of a storage crate from a verus-storage.json: manifest schema, author file set, source rules over stores/<name>/interface and builder, framework-file comparison; reports which workload statements it covers; no Verus. Refusals carry failure_class; contract: {contract}"),
            ToolAction::StorageVerify => "storage_check + one Verus verification (--no-cheating) of the whole storage crate; diagnostics verbatim. Optional modules verifies only those modules (diagnostic only).".into(),
            ToolAction::StorageCompile => "storage_check + the single whole-crate verify-and-compile run of the storage crate; returns the build identity (argv, verified count, library).".into(),
            ToolAction::StorageBuild => "storage_compile (cached for identical sources) + the checked build recorded in the library and its asset built ONCE over the current prepared data by that stored library (cached; later uses and admission reuse it) + builds over the workload's tiny inputs when the run's validation policy runs them (validation.json); returns parts, stored bytes, canonical bytes of the stored columns, build wall time and whether the capture had to be extended by new columns. verification \"not_run\": an unverified diagnostic build instead (no Verus proof, no library record, never admissible).".into(),
            ToolAction::StorageRegister => "storage_build (cached) + admission of the storage package as a new version of its name (no second build); the asset is reopened from the library; queries can then name it by package id. Registering an admitted package returns its admission.".into(),
            ToolAction::Check => "Freeze a snapshot of a query crate from a verus-query.json over its declared storage uses (admitted package ids or workspace storage manifests): coverage of the statement's demand (storage_does_not_cover_demand), storage composition, source rules, framework files; writes the use-specific framework files into your workspace crate (read-only) so direct rust_verify works; no Verus.".into(),
            ToolAction::Verify => "check + one Verus verification (--no-cheating) of the whole query crate; diagnostics verbatim. Optional modules (e.g. [\"agent\"]) verifies only those modules (diagnostic only).".into(),
            ToolAction::Compile => "check + the single Verus verify-and-compile invocation used for submissions; returns the build identity (argv, verified count, library).".into(),
            ToolAction::Trial => "compile (cached for identical crate content) + the storage assets (admitted asset for the current data, built once if missing; workspace storages via storage_build) + the query over the whole matrix by default (every benchmark binding x configured worker count; workers/arguments narrow it) under the host timing lease: per cell 1 warm + hot_calls hot calls (default 1: one sample, no spread estimate) compared with the SQL's prepared-data reference or, under the validation policy formal_proofs, with the saved answers of other engines where given (validation.json), reported with the user's target, the early-stop bar, median, min, max and met (summary.matrix); plus the generated tiny cases when the validation policy runs them (skipped when identical crate content over the same assets passed them); per storage use aggregate read requests/elements/bytes versus stored bytes and the child's device read bytes; diagnostic only. verification \"not_run\" builds the query crate with --no-verify instead (unproved code; result labelled diagnostic_unverified).".into(),
            ToolAction::Profile => "trial with 1 warm + 1 measured call, per-call dispatch ranges, wall, process user/system CPU and calling-thread CPU, and the measured call's fork_join calls in order with the calling thread's serial time between them; diagnostic only; verification \"not_run\" as for trial.".into(),
            ToolAction::Catalog => format!("Re-read the library now (cheap: records and file sizes, no data read): rewrites your contract's storages.json (every admitted storage version, including those other sessions admitted since your session was prepared; interface copies of new versions under admitted-storages/) and storage-budget.json, and returns the budget (used, left) and the storage list. {}", crate::tools::bench::SHARED_FACTS_MEANING),
            case => case_tool_description(case).to_string(),
        }
    };
    let mut tools: Vec<Value> =
        offered_actions(context.fixed_flat, context.cases).iter().map(|a| json!({"name":a.name(),"description":description(*a),"inputSchema":input_schema(*a, context)})).collect();
    let wait = crate::prompts::assembly::tool_description(WAIT_TOOL).filter(|_| context.role != AuthorRole::Engine).map_or_else(|| format!("{WAIT_SUMMARY}."), str::to_string);
    tools.push(json!({"name":WAIT_TOOL,"description":wait,
        "inputSchema":{"type":"object","additionalProperties":false,"properties":{
            "job_name":{"type":"string","pattern":"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$","description":"the job_name of a local job of this author call (the latest job of that name); or give job_names"},
            "job_names":{"type":"array","minItems":1,"items":{"type":"string","pattern":"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$"},
                "description":"instead of job_name, several jobs of this author call: the call returns when the first of them ends, with the answer of each job that has ended and one status line for each other"},
            "wait_seconds":{"type":"integer","minimum":0,"maximum":MAX_WAIT_SECONDS,
                "description":format!("optional: the most this call waits before it answers the job's status; default and maximum {MAX_WAIT_SECONDS}; 0 answers at once")}}}}));
    json!(tools)
}

/// What the engine tools do (the engine role's `check`, `verify`, `compile`, `trial`, `profile`); `None`: the shared
/// description of a storage tool or `catalog`.
fn engine_tool_description(action: ToolAction) -> Option<&'static str> {
    Some(match action {
        ToolAction::Check => "Freeze a snapshot of the engine crate from a verus-engine.json over its storage uses: manifest, coverage of every column of every table, storage composition, source rules (central scan, no static items, engine rules: template constants, AST fragments and the whole-statement evaluator), framework files; writes the framework files into your workspace crate (read-only) so direct rust_verify works; no Verus.",
        ToolAction::Verify => "check + one Verus verification (--no-cheating) of the whole engine crate; diagnostics verbatim. Optional modules (e.g. [\"agent::plan\"]) verifies only those modules (diagnostic only).",
        ToolAction::Compile => "check + the single Verus verify-and-compile invocation used for submissions; returns the build identity (argv, verified count, library).",
        ToolAction::Trial => "compile (cached for identical crate content; verification \"not_run\" builds it with --no-verify instead, labelled diagnostic_unverified) + the storage assets + the engine called in one fresh child per cell under the host timing lease: by default every training template at the timing binding x every configured worker count (templates, binding, workers narrow it), 1 warm + hot_calls hot calls per cell (default 1), each template answer compared with its saved answers; per cell the median, the faster baseline's time and the ratio, and the totals per worker count when every template ran. With sql: your own statements instead (status, rows and times only). Diagnostic only, never the official measurement.",
        ToolAction::Profile => "one cell (workers, and one template or one sql statement) with 1 warm + 1 measured call: per-call dispatch ranges, wall, process user/system CPU and calling-thread CPU; verification \"not_run\" as for trial.",
        _ => return None,
    })
}

/// What the case tools do (their MCP descriptions and `tools.json` entries; `generalization::case_tools`).
pub fn case_tool_description(action: ToolAction) -> &'static str {
    match action {
        ToolAction::CaseBuild => "Copy the case's sources from your workspace (case.json, generator/, bindings.json) into GenDB's case folder and run the generator in GenDB's sandbox (no network, writes only its run directory, under the cases' disk limit): size trial runs it twice at trial_bytes and compares the outputs (the same source, seed and size must give the same data), then runs each binding once, untimed, in DuckDB on the trial data (each call at most the call limit) and reports per binding its rows or its error: refused for what case_check refuses at any size (a statement or binding outside its declared domain, a binding DuckDB refuses), with a warning for a binding without an answer within the call limit or a statement with no row at any binding (the trial data are small); size case (default) once at the case size (data_bytes, else the size limit), after a reproducible trial of the same source and seed; data already built from the same generator, seed and size is not generated again. Every run reports its wall time, peak memory and output size, and the data's row counts and data size (the rows as '|'-delimited text); every build then reports the data profile of the data it kept, each value beside the given database's in the step (CURRENT FACTS, Data profile). A changed generator, seed or data_bytes is a new case. A case that counts (it passed case_check) changes only by a rebuild under its name: changed bindings are staged at once on the same data (no generator run); a changed generator, seed or data_bytes is built beside it like a new case; the counted case counts until case_check admits the rebuild, which then replaces it. Another session's case is rebuilt at the case size from GenDB's copy of its sources (your workspace is not read) and must give its recorded data (case_rebuild_differs). Refusals are named (case_not_reproducible, case_over_size, case_disk_limit, case_generator_failed, case_shared, ...)",
        ToolAction::CaseCheck => "Admit a built case on facts only: GenDB built it and it is unchanged, the schema, the size limit, every declared constraint (tested with DuckDB), the statements (the session's templates, unchanged), their bindings inside the declared domains, and DuckDB answers every binding within the call limit, and at least one binding of each statement with rows (a binding may have an empty answer). Then DuckDB's and Umbra's times at every binding and worker count (Umbra's counts where its row count equals DuckDB's; else DuckDB's is the target). Admitted at the case size, the case counts from then on, in selection and success, and cannot be retired: in the same job GenDB prepares its data and times the selected version on it (as case_add would). Its DuckDB and Umbra stores are kept while your session's disk share holds them, so a later check of new bindings on the same data loads nothing again and times only the new bindings. The answer says the disk the check needs first, every refusal, the answers' sizes and both systems' times per cell. Nothing judges whether a case is likely or interesting. A counted case is checked again only as its rebuild (case_build); another session's case: its check stands",
        ToolAction::CaseAdd => "Add a case that another session made (named by its GenDB folder, admitted at the case size) to this session's cases, or prepare again a counted case whose preparation failed; a case you check yourself counts at its check. GenDB prepares its data for the code (the case's capture, made once and shared by every session that holds it; with plain arrays GenDB's flat storages over it; the statement check), then, where the step times this session's versions, times the selected version on it (1 warm + 3 hot calls per cell; 1 warm + 1 hot where its first hot call is above the cliff limit, the larger of 1 s and 10 times the target) and the incumbent when it is no longer the selected version, for information (1 warm + 1 hot call per cell); each call stopped at the larger of 10 s and the cliff limit; every answer compared with DuckDB's. The noise is not measured here: GenDB measures it when a comparison needs it. From then on trial and profile take it as case, and (in the step) every submission is timed on it too, against the selected version. Storage assets built over it count in the cases' disk limit",
        ToolAction::CaseRelease => "Remove the data of a built case, its kept DuckDB and Umbra stores and a staged rebuild (all rebuildable: case_build compares a rebuild with its record). A counted case keeps counting and keeps its prepared data: its capture and the storages over it stay valid",
        ToolAction::CaseRetire => "End this session's use of a case that does not count (built, not admitted by case_check); refused for a case that counts (case_counted: change it by a rebuild under its name). When no session of the run holds it any more, the case is retired: its data, prepared data, storage assets over it and baseline stores are removed, its generator, note and every record stay",
        _ => "",
    }
}

/// Compact MCP answer of a job record: the full record stays in `result_record`.
pub fn compact_job_record(record: &Value) -> Value {
    let mut compact = json!({"format_version":record["format_version"],"job_id":record["job_id"],"action":record["action"],
        "status":record["status"],"failure_class":record["failure_class"],"error":record["error"],"elapsed_ns":record["elapsed_ns"],
        "result_record":record["result_record"],"paths":record["paths"],"diagnostic_only":true,"official_measurement":false});
    if let Some(label) = record.get("verification") {
        compact["verification"] = label.clone();
        compact["diagnostic_unverified"] = record["diagnostic_unverified"].clone();
    }
    if let Some(timing_lease) = record.get("timing_lease") {
        compact["timing_lease"] = timing_lease.clone();
    }
    let r = &record["result"];
    if record["status"] == "completed" {
        compact["summary"] = json!({"status":r["status"],"verification":r.pointer("/build/record/verification").or(r.get("verification")),
            "workers":r["workers"],"matrix":r.get("matrix"),"crate_version":r.get("crate_version"),"reused":r.get("reused"),"real_data":r.pointer("/real_data/cells"),
            "boundary_cases":r.pointer("/boundary/cases").and_then(Value::as_array).map(Vec::len),
            "storage":r.get("storage"),"coverage":r.get("coverage"),"registration":r.get("registration"),
            "build_reused":r.pointer("/build/reused"),
            "asset":r.get("asset").map(|a| json!({"asset":a["asset"],"built_now":a["built_now"],"storage_bytes":a["storage_bytes"],
                "canonical_column_bytes":a["canonical_column_bytes"],"build_wall_ns":a["build_wall_ns"]})),
            "capture_extension":r.get("capture_extension"),"storage_budget":r.get("storage_budget"),"catalog":r.get("catalog"),
            "storage_budget_now":r.get("storage_budget_now"),"case":r.get("case")});
    }
    compact
}

#[cfg(test)]
mod tests {
    use super::*;
    use gendb_verification::admission::FailureClass;

    fn arguments(value: Value) -> LocalJobArguments {
        serde_json::from_value(value).unwrap()
    }

    #[test]
    fn arguments_are_checked_per_action() {
        let trial = arguments(json!({"candidate":"q.json","job_name":"t1","workers":8,"arguments":["1"],"timeout_seconds":60}));
        assert!(trial.check(ToolAction::Trial).is_ok());
        assert!(arguments(json!({"candidate":"q.json","job_name":"m"})).check(ToolAction::Trial).is_ok(), "a trial without workers times the matrix");
        assert!(arguments(json!({"candidate":"q.json","job_name":"p"})).check(ToolAction::Profile).is_err(), "a profile needs its worker count");
        assert_eq!(trial.check(ToolAction::Compile).unwrap_err().class, FailureClass::MissingInput);
        assert_eq!(trial.verification(), TrialVerification::WholeCrate, "absent means the verified default");
        assert!(serde_json::to_value(&trial).unwrap().get("verification").is_none(), "a default request is serialized unchanged");
        let unverified = arguments(json!({"candidate":"q.json","job_name":"u","workers":8,"verification":"not_run"}));
        assert!(unverified.check(ToolAction::Profile).is_ok() && unverified.verification() == TrialVerification::NotRun);
        assert!(arguments(json!({"candidate":"q.json","job_name":"c","verification":"not_run"})).check(ToolAction::Compile).unwrap_err().message.contains("verification"));
        assert!(serde_json::from_value::<LocalJobArguments>(json!({"candidate":"q.json","job_name":"x","workers":8,"verification":"skip"})).is_err(), "typed values only");
        let verify = arguments(json!({"candidate":"q.json","job_name":"v","modules":["agent"]}));
        assert!(verify.check(ToolAction::Verify).is_ok());
        assert!(verify.check(ToolAction::Check).unwrap_err().message.contains("modules"));
        let build = arguments(json!({"storage":"s.json","job_name":"b"}));
        assert!(build.check(ToolAction::StorageBuild).is_ok() && build.check(ToolAction::StorageRegister).is_ok());
        assert!(arguments(json!({"storage":"s.json","job_name":"b","timeout_seconds":60})).check(ToolAction::StorageBuild).is_err(), "an asset build runs under the framework bound");
        assert!(arguments(json!({"candidate":"q.json","job_name":"h","hot_calls":5})).check(ToolAction::Trial).is_ok());
        assert!(arguments(json!({"candidate":"q.json","job_name":"h","hot_calls":0})).check(ToolAction::Trial).unwrap_err().message.contains("hot_calls"));
        assert!(arguments(json!({"candidate":"q.json","job_name":"h","workers":8,"hot_calls":5})).check(ToolAction::Profile).is_err(), "a profile has one measured call");
        assert!(build.check(ToolAction::Check).unwrap_err().message.contains("query manifest"));
        assert!(arguments(json!({"storage":"s.json","job_name":"s","statement":0})).check(ToolAction::StorageCheck).is_err());
        assert!(arguments(json!({"job_name":"-bad","candidate":"q"})).check(ToolAction::Check).unwrap_err().message.contains("portable"));
        assert!(serde_json::from_value::<LocalJobArguments>(json!({"job_name":"x","join_build_sides":[]})).is_err(), "native arguments are unknown");
        assert_eq!(ToolAction::parse("describe_physical").unwrap_err().class, FailureClass::MissingInput);
        assert_eq!(required_tools().len(), 12);
        assert_eq!(required_tools().last().map(String::as_str), Some("mcp__gendb_local__wait"), "every role is offered wait");
        assert!(arguments(json!({"job_name":"c"})).check(ToolAction::Catalog).is_ok());
        assert!(arguments(json!({"job_name":"c","candidate":"q.json"})).check(ToolAction::Catalog).is_err(), "catalog takes only job_name");
        assert!(required_tools().contains(&"mcp__gendb_local__storage_register".to_string()));
        let flat = required_tools_of(true, false);
        assert_eq!(flat.len(), 6, "fixed_flat offers the query tools and wait only: no storage tool, no catalog");
        assert!(!flat.contains(&"mcp__gendb_local__catalog".to_string()));
        let with_cases = required_tools_of(true, true);
        assert_eq!(with_cases.len(), 11, "a run with cases adds the five case tools");
        assert!(with_cases.contains(&"mcp__gendb_local__case_add".to_string()) && !required_tools().iter().any(|t| t.contains("case_")));
        let case = |value: Value| arguments(value);
        assert!(case(json!({"case":"cases/skew","job_name":"b","size":"trial"})).check(ToolAction::CaseBuild).is_ok());
        assert!(case(json!({"case":"cases/skew","job_name":"c"})).check(ToolAction::CaseCheck).is_ok());
        assert!(case(json!({"case":"cases/skew","job_name":"a","size":"case"})).check(ToolAction::CaseAdd).is_err(), "size is a build/check argument");
        assert!(case(json!({"case":"cases/skew","job_name":"r"})).check(ToolAction::CaseRetire).unwrap_err().message.contains("reason"));
        assert!(case(json!({"case":"cases/skew","job_name":"r","reason":"degenerate"})).check(ToolAction::CaseRetire).is_ok());
        assert!(case(json!({"job_name":"b"})).check(ToolAction::CaseBuild).is_err(), "a case tool names its case");
        assert!(case(json!({"case":"cases/skew","candidate":"q.json","job_name":"b"})).check(ToolAction::CaseBuild).is_err(), "no manifest");
        assert!(case(json!({"candidate":"q.json","case":"cases/skew","job_name":"t"})).check(ToolAction::Trial).is_ok(), "a trial on a case");
        assert!(case(json!({"candidate":"q.json","case":"cases/skew","job_name":"v"})).check(ToolAction::Verify).is_err(), "case is a trial/profile argument");
        assert!(case(json!({"candidate":"q.json","size":"trial","job_name":"t"})).check(ToolAction::Trial).is_err());
        assert_eq!(ToolAction::parse("case_add").unwrap(), ToolAction::CaseAdd);
        // An A/B trial names a second manifest (`against`): a query trial's argument only.
        assert!(arguments(json!({"candidate":"q.json","against":"orig/verus-query.json","job_name":"ab"})).check(ToolAction::Trial).is_ok());
        assert!(arguments(json!({"candidate":"q.json","against":"o.json","job_name":"ab","workers":32})).check(ToolAction::Profile).unwrap_err().message.contains("against"));
        assert!(arguments(json!({"candidate":"q.json","against":"o.json","job_name":"ab"})).check(ToolAction::Compile).is_err());
        assert!(ToolAction::Compile.reads_report() && ToolAction::Check.reads_report() && !ToolAction::Trial.reads_report());
        assert!(flat.iter().all(|t| !t.contains("storage_")) && flat.contains(&"mcp__gendb_local__wait".to_string()));
        let wait = |value: Value| serde_json::from_value::<WaitArguments>(value);
        assert_eq!(wait(json!({"job_name":"t1"})).unwrap().bound().unwrap().as_secs(), MAX_WAIT_SECONDS, "absent: the longest wait");
        assert_eq!(wait(json!({"job_name":"t1","wait_seconds":0})).unwrap().bound().unwrap().as_secs(), 0, "0 answers at once");
        assert!(wait(json!({"job_name":"t1","wait_seconds":MAX_WAIT_SECONDS + 1})).unwrap().bound().unwrap_err().message.contains("wait_seconds"));
        assert!(wait(json!({"job_name":"-t"})).unwrap().bound().unwrap_err().message.contains("portable"));
        assert!(wait(json!({"job_name":"t1","candidate":"q.json"})).is_err(), "wait takes job_name, job_names and wait_seconds only");
        assert_eq!(wait(json!({"job_names":["t1","t2"]})).unwrap().names().unwrap(), ["t1", "t2"], "several jobs");
        for refused in [json!({}), json!({"job_names":[]}), json!({"job_name":"t1","job_names":["t2"]}), json!({"job_names":["t1","t1"]}), json!({"job_names":["-x"]})] {
            assert!(wait(refused.clone()).unwrap().bound().is_err(), "{refused}");
        }
    }
}
