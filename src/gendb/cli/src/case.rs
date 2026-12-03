//! `gendb case ...`: the cases of robust code synthesis, without any agent (`gendb_synthesis::workload_folder::case`):
//!
//! - `gendb case build FOLDER CASE [--trial] [--config FILE]`: run CASE's generator in the sandbox: `--trial` twice at
//!   its `trial_bytes`, compared (determinism), else once at the case size (a rebuild compared with its record);
//! - `gendb case check FOLDER CASE [--scale case|trial] [--no-umbra] [--config FILE]`: the facts of admission and the
//!   baselines (DuckDB, then Umbra unless `--no-umbra`); default scale `case` when its data exists, else `trial`;
//! - `gendb case release CASE REASON`: remove the case's data (rebuildable from its generator);
//! - `gendb case retire CASE REASON`: end the case's use: its data and stores removed, its records kept;
//! - `gendb case add RUN CASE [SUBJECT]`: the operator holds the admitted case folder CASE of the step run RUN (a
//!   folder of `RUN/generalization/cases/`, built and checked there) for a subject of the run, as the agent's
//!   `case_add` does (`generalization::case_tools::add_by_operator`): prepared for the code, and E0 and the head timed on
//!   it. SUBJECT names the query of a template run (`queries[].name`); an engine run has one subject, its engine;
//! - `gendb case retire RUN NAME REASON [SUBJECT]`: the operator ends the subject's hold of its case NAME, as
//!   `case_retire` does (the case retired when no session holds it);
//! - `gendb case release-assets RUN [--dry-run] [--links-under DIR]...`: after the run (a step run directory or a `gendb
//!   run` work folder), release its case assets and prepared data (`generalization::case_release`), or only list them
//!   with their bytes and, under each DIR, where their files' other links are.
//!
//! FOLDER is the workload folder the case is a database of (its schema, queries and settings, including
//! `case_data_bytes` and `case_disk_bytes`). Every command prints its record (JSON). Exit 0 done, 1 a refusal of the
//! case (its named fact on stderr, recorded), 2 usage, 3 any other failure.

use super::run::effective_settings;
use gendb_frontend::parser::SqlParser;
use gendb_synthesis::controller::request::WorkloadRequest;
use gendb_synthesis::generalization::case_release::{ReleaseOptions, release_case_assets};
use gendb_synthesis::generalization::case_tools;
use gendb_synthesis::generalization::subjects::{engine, template};
use gendb_verification::admission::AdmissionError;
use gendb_synthesis::workload_folder::case::admission::{CheckOptions, UmbraStore, check};
use gendb_synthesis::workload_folder::case::{CASE_SCALE, Case, Size, TRIAL_SCALE, build, release, retire};
use gendb_synthesis::workload_folder::data::duckdb::DuckdbHelper;
use gendb_synthesis::workload_folder::requests::RunContext;
use gendb_synthesis::workload_folder::settings::Settings;
use gendb_synthesis::workload_folder::{FolderError, WorkloadFolder};
use serde_json::Value;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const USAGE: &str = "usage: gendb case build FOLDER CASE [--trial] [--config FILE]
       gendb case check FOLDER CASE [--scale case|trial] [--no-umbra] [--config FILE]
       gendb case release CASE REASON
       gendb case retire CASE REASON
       gendb case add RUN CASE [SUBJECT]
       gendb case retire RUN NAME REASON [SUBJECT]
       gendb case release-assets RUN [--dry-run] [--links-under DIR]...";

/// The words after `gendb case <subcommand>`.
#[derive(Default)]
struct Words {
    positional: Vec<String>,
    trial: bool,
    no_umbra: bool,
    dry_run: bool,
    scale: Option<String>,
    config: Option<PathBuf>,
    links_under: Vec<PathBuf>,
}

fn parse(arguments: &[OsString]) -> Result<Words, String> {
    let words: Vec<&str> = arguments.iter().map(|w| w.to_str().ok_or("arguments must be UTF-8")).collect::<Result<_, _>>()?;
    let mut parsed = Words::default();
    let mut words = words.into_iter();
    while let Some(word) = words.next() {
        let mut value = || words.next().map(str::to_string).ok_or_else(|| format!("{word} needs a value"));
        match word {
            "--trial" => parsed.trial = true,
            "--no-umbra" => parsed.no_umbra = true,
            "--dry-run" => parsed.dry_run = true,
            "--scale" => parsed.scale = Some(value()?),
            "--config" => parsed.config = Some(PathBuf::from(value()?)),
            "--links-under" => parsed.links_under.push(PathBuf::from(value()?)),
            flag if flag.starts_with("--") => return Err(format!("unknown option {flag}")),
            positional => parsed.positional.push(positional.to_string()),
        }
    }
    Ok(parsed)
}

/// Entry of `gendb case` (the words after it).
pub fn main(arguments: &[OsString]) -> ExitCode {
    let Some((subcommand, rest)) = arguments.split_first() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let words = match parse(rest) {
        Ok(words) => words,
        Err(problem) => {
            eprintln!("gendb case: {problem}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    let subcommand = subcommand.to_string_lossy().to_string();
    let outcome = match (subcommand.as_str(), words.positional.as_slice()) {
        ("build", [folder, case]) => run_build(Path::new(folder), Path::new(case), &words),
        ("check", [folder, case]) => run_check(Path::new(folder), Path::new(case), &words),
        ("release", [case, reason]) => Case::open(Path::new(case)).and_then(|c| release(&c, reason)).map_err(Failure::Case),
        ("retire", [case, reason]) => Case::open(Path::new(case)).and_then(|c| retire(&c, reason)).map_err(Failure::Case),
        ("add", [run, case]) => on_step_run(Path::new(run), None, StepRunCommand::Add(Path::new(case))),
        ("add", [run, case, subject]) => on_step_run(Path::new(run), Some(subject), StepRunCommand::Add(Path::new(case))),
        ("retire", [run, name, reason]) => on_step_run(Path::new(run), None, StepRunCommand::Retire(name, reason)),
        ("retire", [run, name, reason, subject]) => on_step_run(Path::new(run), Some(subject), StepRunCommand::Retire(name, reason)),
        ("release-assets", [run]) => {
            let options = ReleaseOptions { apply: !words.dry_run, links_under: words.links_under.clone() };
            release_case_assets(Path::new(run), &options).map_err(Failure::Step)
        }
        ("help" | "--help" | "-h", _) => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        _ => {
            eprintln!("gendb case: wrong arguments for {subcommand}\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match outcome {
        Ok(record) => {
            println!("{}", serde_json::to_string_pretty(&record).expect("JSON values serialize"));
            ExitCode::SUCCESS
        }
        Err(Failure::Case(error)) => {
            eprintln!("gendb case {subcommand}: {error}");
            ExitCode::from(if is_refusal(&error) { 1 } else { 3 })
        }
        Err(Failure::Step(error)) => {
            eprintln!("gendb case {subcommand}: {error}");
            ExitCode::from(if error.message.starts_with("case_") { 1 } else { 3 })
        }
        Err(Failure::Setup(error)) => {
            eprintln!("gendb case {subcommand}: {error}");
            ExitCode::from(3)
        }
    }
}

/// A failure of the case itself (a named refusal or an error of its work), of the operator's command on a step run (a
/// named refusal when its text starts `case_`), or of the setup.
enum Failure {
    Case(FolderError),
    Step(AdmissionError),
    Setup(String),
}

/// The operator's command on a step run's cases.
enum StepRunCommand<'a> {
    Add(&'a Path),
    Retire(&'a str, &'a str),
}

/// The operator's command `command` on the step run in `run` for its subject (`subject`: the query of a template run;
/// an engine run has one): the subject opened as its session would be, then the shared case function.
fn on_step_run(run: &Path, subject: Option<&String>, command: StepRunCommand<'_>) -> Result<Value, Failure> {
    let request = WorkloadRequest::read(&run.join("request.json")).map_err(|e| Failure::Setup(format!("{}: {e} (a step run directory)", run.display())))?;
    let executable = std::env::current_exe().map_err(|e| Failure::Setup(format!("this executable: {e}")))?;
    let runtime = tokio::runtime::Runtime::new().map_err(|e| Failure::Setup(format!("async runtime: {e}")))?;
    let outcome = match (request.engine.is_some(), subject) {
        (true, None) => {
            let (subject, mut cases, mut role) = runtime.block_on(engine::open_for_operator(run, &executable)).map_err(Failure::Setup)?;
            match command {
                StepRunCommand::Add(case) => case_tools::add_by_operator(&subject, &mut cases, &mut role, case),
                StepRunCommand::Retire(name, reason) => case_tools::retire_by_operator(&subject, &mut cases, name, reason),
            }
        }
        (true, Some(_)) => return Err(Failure::Setup("an engine run has one subject, its engine: give no SUBJECT".into())),
        (false, Some(query)) => {
            let (subject, mut cases, mut role) = runtime.block_on(template::open_for_operator(run, query, &executable)).map_err(Failure::Setup)?;
            match command {
                StepRunCommand::Add(case) => case_tools::add_by_operator(&subject, &mut cases, &mut role, case),
                StepRunCommand::Retire(name, reason) => case_tools::retire_by_operator(&subject, &mut cases, name, reason),
            }
        }
        (false, None) => return Err(Failure::Setup("a template run's subject is one of its queries: give SUBJECT (queries[].name)".into())),
    };
    outcome.map_err(Failure::Step)
}

/// Whether `error` is a recorded refusal of the case (exit 1), not a failure of the tools (exit 3).
fn is_refusal(error: &FolderError) -> bool {
    (error.reason.starts_with("case_") && error.reason != "case_sandbox_unavailable") || matches!(error.reason, "data_schema" | "data_missing" | "constraint_violation" | "frontend_refusal" | "bindings_invalid")
}

/// The workload folder (with `--config`), the case and the DuckDB helper under the host's locks.
fn open(folder: &Path, case: &Path, words: &Words) -> Result<(WorkloadFolder, Case, DuckdbHelper, RunContext), Failure> {
    let settings = effective_settings(folder, words.config.as_deref(), Settings::default()).map_err(Failure::Setup)?;
    let workload = WorkloadFolder::read(folder, settings).map_err(Failure::Case)?;
    let case = Case::open(case).map_err(Failure::Case)?;
    let ctx = RunContext::from_environment(&case.root).map_err(|e| Failure::Setup(e.to_string()))?;
    let helper = DuckdbHelper::from_environment(Some(ctx.host_locks.clone())).map_err(|e| Failure::Setup(e.to_string()))?;
    Ok((workload, case, helper, ctx))
}

fn run_build(folder: &Path, case: &Path, words: &Words) -> Result<Value, Failure> {
    let (workload, case, helper, _) = open(folder, case, words)?;
    build(&workload, &case, if words.trial { Size::Trial } else { Size::Case }, &helper, None).map_err(Failure::Case)
}

fn run_check(folder: &Path, case: &Path, words: &Words) -> Result<Value, Failure> {
    let (workload, case, helper, ctx) = open(folder, case, words)?;
    let scale = words.scale.clone().unwrap_or_else(|| if case.data_dir(CASE_SCALE).is_dir() { CASE_SCALE.into() } else { TRIAL_SCALE.into() });
    let parser = SqlParser::from_environment().map_err(|e| Failure::Setup(format!("SQL frontend: {e}")))?;
    // The operator's check runs Umbra in a store of its own beside the sessions' stores.
    let umbra_store = UmbraStore::named(&case.cases_root(), "root");
    check(&workload, &case, &CheckOptions { scale, umbra: !words.no_umbra, umbra_store, keep_stores: None }, &parser, &helper, &ctx).map_err(Failure::Case)
}
