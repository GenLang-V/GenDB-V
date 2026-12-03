//! The case tools of a session with cases: `case_build`, `case_check`,
//! `case_add`, `case_release`, `case_retire`, and `trial` / `profile` with `case` on a counted case. They run as the
//! author's local jobs (recorded by the session's bench) and are never a submission.
//!
//! **Every checked case counts** (else an agent could keep its hardest checked case out and keep "success"). A case
//! counts from the moment its check at the case size admits it: `case_check` checks it, then counts it
//! (`case_set::CaseSet::count`), prepares its data for the subject's code and times the selected version on it, all one
//! job ([`part`] on a thread of its own, [`after_check`] on the owner thread, its timing on a thread of its own:
//! `controller::session::JobStart::Phased`). The agent cannot retire a counted case (`case_counted`); it changes only
//! by a rebuild under its name, which counts once its own check admits it.
//!
//! - **Which case.** The author writes its own cases as folders of its workspace (`cases/<name>/`: `case.json`,
//!   `generator/`, `bindings.json`, and `queries/` when the case has statements of its own); GenDB builds, checks and records each in its case folder
//!   (`case_set::CaseSet::case_dir`), read with the subject's workload folder. A case of the run that another session
//!   made is named by its GenDB folder (`case_set::CaseSet::named`).
//! - `case_build`: an own case that is not counted: its sources copied from the workspace, then built twice at the
//!   trial size and compared, or once at the case size (a changed generator, seed or `data_bytes` is a new case in the
//!   same folder: `workload_folder::case::build`; the same ones over data that is built already run no generator). An
//!   own counted case: what its sources in the workspace change ([`change_of`]): nothing (its data rebuilt from GenDB's
//!   copy, which must give its recorded statistics, when it was released), only its bindings (a rebuild staged beside
//!   it with the same data: `workload_folder::case::stage_bindings`, no generator), or its data (a new build staged
//!   beside it, built at either size like a new case: `workload_folder::case::stage_data`); the counted build counts
//!   until the staged one's check admits it. Another session's case, or a case another session holds too: rebuilt from
//!   GenDB's own copy at the case size only. Then the data profile of the data the build kept (`profiles::of_case`),
//!   shown in the result beside the given data's (in the step). At the trial size, then each binding runs once in
//!   DuckDB on the trial data, after the build's gate (`workload_folder::case::trial_bindings`): refused for what
//!   `case_check` refuses at any size, else per binding its rows or its error, with warnings.
//! - `case_check`: an own case that is not counted, or the staged rebuild of an own counted case, admitted on facts with
//!   DuckDB's answers and DuckDB's and Umbra's times; at the case size its baseline stores are kept while the session
//!   lives (`workload_folder::case::stores_dir`, the session's room permitting: otherwise removed, and the answer says
//!   so), so a later check of the same data loads nothing again and times only new bindings. Admitted at the case size,
//!   the case counts and is added at once ([`after_check`]; a staged rebuild first replaces the counted build:
//!   [`replace_counted`]). Its answer says the disk the check needs before it starts (its stores and its capture) and
//!   its status says what the check does while it runs (`workload_folder::case::admission`). A trial-size check counts
//!   nothing.
//! - The cases' disk for a case's whole path (its data, the check's stores, its capture: `workload_folder::case::disk`)
//!   is tested before the generator of a case-size build of a case that no session prepared (from its trial's data),
//!   before `case_check` loads anything and before a case's data is prepared (from the built data); each refusal names
//!   the largest `data_bytes` that fits.
//! - **Adding** ([`count_and_prepare`]): an admitted case counted for the subject, its data prepared for the subject's
//!   code (`Subject::prepare_dataset`; data that is gone is rebuilt from its generator first; its data profile then gets
//!   the capture's column facts, `profiles::complete_case`; an earlier run's `prepared-released.json` is removed), and
//!   E0 and the head timed on it (`measurements::on_new_case`). A preparation that fails leaves the case counted, not
//!   measured, and says why. `case_add` adds a case that another session or run made (or prepares again a counted case
//!   whose preparation failed); in a session the timing runs on a thread of its own ([`add_part`]).
//! - **Jobs on one case** ([`BusyFolders`], [`CaseUse`]): trials and profiles on a counted case and the timing of an
//!   added case read the case and run beside each other; a job that changes the case runs alone on it; the jobs on one
//!   case keep their order.
//! - `case_release`: any case's data, its kept stores and a staged rebuild removed (rebuildable); its capture, when
//!   made, stays.
//! - `case_retire`: refused for a counted case or an own checked one (`case_counted`); otherwise it ends the subject's
//!   hold of the case (`case_set::CaseSet::end_hold`); when no session of the run holds it then, the case is retired
//!   itself (`case_set::CaseSet::retire_unheld`: every asset at its capture released, its prepared data and data
//!   removed, its records kept). The result counts every byte freed as the cases' disk counts it ([`retire`]).
//! - `trial` / `profile` with `case`: the kind's diagnostic trial on the counted case's dataset (`Subject::trial`).
//! - **Before the author's first call** ([`count_admitted`], [`prepare_counted`]; `step_role`): the subject's own cases
//!   that a check admitted and that it does not count yet (an earlier session's, copied in by `case_continue`, or a
//!   count a stopped run lost) are counted; once the incumbent is evaluated, every counted case without prepared data is
//!   prepared and the selected version timed where it has no measurement.
//!
//! The operator holds and retires a case of a step run with no agent through the same functions ([`add`], [`retire`];
//! `gendb case add|retire`); the operator may retire a counted case.

use super::case_assets::CAPTURE_DIRECTORY;
use super::case_set::{CaseSet, NamedCase, PREPARED_REQUEST, check_view, refused, remove_tree};
use super::measurements;
use super::profiles;
use super::subject::Subject;
use crate::controller::records::{now_unix_ms, read_json};
use crate::controller::session::{JobStart, JobTicket};
use crate::query::host_locks::{self, SMALL_WORK_BYTES, small_work_cpu};
use crate::query::{job_status, time_ledger::{self, Work}};
use crate::tools::bench::{JobPart, Workbench};
use crate::tools::{CaseSize, LocalJobArguments, ToolAction, summary};
use crate::workload_folder::case::admission::{CheckOptions, check, check_file};
use crate::workload_folder::case::disk::{CasePath, DiskUse, MARGIN_PERCENT, Sizing};
use crate::workload_folder::case::sandbox::disk_use;
use crate::workload_folder::case::trial_bindings::{self, TrialBindings};
use crate::workload_folder::case::{self, BUILD_FILE, CASE_FILE, CASE_SCALE, Case, GENERATOR_DIRECTORY, Size, StagedKind, TRIAL_SCALE};
use crate::workload_folder::schema::Schema;
use crate::workload_folder::data::data_profile::PROFILE_FILE;
use crate::workload_folder::{SCHEMA_FILE, WorkloadFolder};
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

/// The author's case folders in its workspace.
pub const WORKSPACE_CASES: &str = "cases";
/// Beside them, GenDB's copies of the workload's schema and of its declared columns as JSON: the files a generator
/// receives as `GENDB_CASE_SCHEMA` and `GENDB_CASE_TABLES` ([`write_schema_inputs`]).
pub const WORKSPACE_SCHEMA: &str = "schema.sql";
pub const WORKSPACE_TABLES: &str = "tables.json";

/// Write the workload's `schema.sql` and its declared columns (`workload_folder::case::declared_tables`) beside the
/// author's case folders in `workspace` (`cases/`, created when missing), replacing earlier copies: the author's inputs
/// for a generator.
pub fn write_schema_inputs(workload: &WorkloadFolder, workspace: &Path) -> std::io::Result<()> {
    let dir = workspace.join(WORKSPACE_CASES);
    std::fs::create_dir_all(&dir)?;
    std::fs::copy(workload.root.join(SCHEMA_FILE), dir.join(WORKSPACE_SCHEMA))?;
    let tables = serde_json::to_string_pretty(&case::declared_tables(workload)).map_err(std::io::Error::other)?;
    std::fs::write(dir.join(WORKSPACE_TABLES), tables + "\n")
}
/// A case's statements, when its folder names them (`workload_folder::case`).
const QUERIES_DIRECTORY: &str = "queries";

/// A kept store's disk over its case's data size, as an estimate for the disk the check shows before it starts (module
/// documentation): Umbra's stores of checked cases take about 0.8 to 1.8 times their data; DuckDB's compressed store
/// less.
const STORES_PER_DATA_BYTE: u64 = 2;

/// The names of the sessions holding `folder` (their directory names), for messages and results.
fn holder_names<D: Clone>(cases: &CaseSet<D>, folder: &Path) -> Vec<String> {
    cases.holders(folder).iter().map(|s| cases.session_name(s)).collect()
}

/// The sessions other than this subject's that hold `folder`.
fn other_holders<D: Clone>(cases: &CaseSet<D>, folder: &Path) -> Vec<String> {
    let own = cases.files.subject_dir();
    cases.holders(folder).iter().filter(|s| **s != own).map(|s| cases.session_name(s)).collect()
}

/// The refusal of a change of a counted case that other sessions hold too (it would change under them).
fn shared_refusal(name: &str, others: &[String]) -> AdmissionError {
    AdmissionError::refusal(format!("case_shared: {name} is held by {} too, so it cannot change under them; build the changed case under a new name", others.join(", ")))
}

/// The refusal of `case_retire` of a counted case (module documentation).
fn counted_refusal(name: &str) -> AdmissionError {
    AdmissionError::refusal(format!(
        "case_counted: {name} passed case_check, so it counts in selection and success until the session ends; you cannot retire it. To change it, rebuild it under its name (edit cases/{name}/: its generator, seed, data_bytes or bindings; case_build, then case_check): the rebuild replaces it once its check admits it. To free disk, case_release removes its data and kept stores (rebuildable)"
    ))
}

/// What a trial-size build's `small_work` record means (`query::host_locks`).
const SMALL_WORK_RULE: &str = "a trial-size build of at most 64 MiB requested is small work: its generator, statistics, data profile and its bindings' run in DuckDB (at 1 thread) take no host lease and run on one CPU, which every session's small work shares";

/// How a job uses the case folder it names ([`BusyFolders`]; jobs that only read a held case need not wait for each
/// other): a trial or profile on a held case and the timing of an added case read the
/// case's prepared data and run beside each other; a job that changes the case (`case_build`, `case_check` until its
/// timing, `case_add`'s preparation and hold, `case_release`, `case_retire`) runs alone on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaseUse {
    Read,
    Change,
}

impl CaseUse {
    /// How `action` uses the case it names.
    pub fn of(action: ToolAction) -> CaseUse {
        if action.is_timed() { CaseUse::Read } else { CaseUse::Change }
    }
}

/// The case folders of a session on which a job runs on a thread of its own, with how ([`CaseUse`]: readers, or one job
/// that changes the case), and the jobs that wait to use a folder, by job number. A job that must wait starts once a
/// detached job has ended (`controller::session::JobStart::Busy`); the jobs on one folder keep their order (a job waits
/// while an earlier job on that folder waits). The owner thread never blocks here: a job that must wait is set aside.
/// Clones share them.
#[derive(Clone, Debug, Default)]
pub struct BusyFolders(Arc<Mutex<FolderUses>>);

#[derive(Debug, Default)]
struct FolderUses {
    /// Per folder in use: its readers, and whether a job that changes it holds it.
    held: BTreeMap<PathBuf, (usize, bool)>,
    /// Per folder: the jobs that wait to use it.
    waiting: BTreeMap<PathBuf, BTreeSet<u64>>,
}

/// One use of a case folder ([`BusyFolders::take`]); dropping it ends that use.
pub struct BusyFolder {
    folders: BusyFolders,
    folder: PathBuf,
    used: CaseUse,
}

impl BusyFolders {
    fn uses(&self) -> std::sync::MutexGuard<'_, FolderUses> {
        self.0.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Whether job `job` must wait before it uses `folder` as `used`: a job that changes the folder holds it, or (to change
    /// it) a reader holds it, or an earlier job waits for it. A job that must wait is remembered as waiting until a later
    /// ask finds that it may start.
    pub fn must_wait(&self, folder: &Path, job: u64, used: CaseUse) -> bool {
        let mut uses = self.uses();
        let (readers, changing) = uses.held.get(folder).copied().unwrap_or((0, false));
        let earlier = uses.waiting.get(folder).is_some_and(|jobs| jobs.range(..job).next().is_some());
        let waits = changing || (used == CaseUse::Change && readers > 0) || earlier;
        let jobs = uses.waiting.entry(folder.to_path_buf()).or_default();
        if waits {
            jobs.insert(job);
        } else {
            jobs.remove(&job);
            if jobs.is_empty() {
                uses.waiting.remove(folder);
            }
        }
        waits
    }

    /// Use `folder` as `used` until the returned guard is dropped (the caller asked [`BusyFolders::must_wait`] first).
    pub fn take(&self, folder: &Path, used: CaseUse) -> BusyFolder {
        let mut uses = self.uses();
        let held = uses.held.entry(folder.to_path_buf()).or_default();
        match used {
            CaseUse::Read => held.0 += 1,
            CaseUse::Change => held.1 = true,
        }
        BusyFolder { folders: self.clone(), folder: folder.to_path_buf(), used }
    }
}

impl Drop for BusyFolder {
    fn drop(&mut self) {
        let mut uses = self.folders.uses();
        if let Some(held) = uses.held.get_mut(&self.folder) {
            match self.used {
                CaseUse::Read => held.0 = held.0.saturating_sub(1),
                CaseUse::Change => held.1 = false,
            }
            if *held == (0, false) {
                uses.held.remove(&self.folder);
            }
        }
    }
}

/// A job's parts run one after the other here (no session: the operator's commands and [`run`]): its long part, and
/// after a case check that hands back its next part on the owner thread ([`after_check`]) and that part's timing.
fn whole<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, busy: &BusyFolders, part: JobPart) -> Result<Value, AdmissionError> {
    match part {
        JobPart::Done(result) => Ok(result),
        JobPart::Long(long) => long(),
        JobPart::ThenOwner(long) => {
            let checked = long()?.downcast::<CheckedCase>().map_err(|_| AdmissionError::tool("a case job handed back something other than a case check (GenDB's fault)"))?;
            let next = after_check(subject, cases, bench, *checked, busy)?;
            whole(subject, cases, bench, busy, next)
        }
    }
}

/// One case tool (module documentation); `job` is the job's evidence directory. `case_check`, `case_build` and
/// `case_add` run whole here (their parts one after the other).
pub fn run<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, workspace: &Path, job: &Path, action: ToolAction, arguments: &LocalJobArguments) -> Result<Value, AdmissionError> {
    let busy = BusyFolders::default();
    match action {
        ToolAction::CaseCheck | ToolAction::CaseBuild => {
            let first = part(subject, cases, bench, workspace, job, action, arguments, &busy)?;
            return whole(subject, cases, bench, &busy, first);
        }
        ToolAction::CaseAdd => {
            let first = add_part(subject, cases, bench, workspace, arguments, &busy)?;
            return whole(subject, cases, bench, &busy, first);
        }
        _ => {}
    }
    let (NamedCase { name, folder, own }, _) = cases.named(workspace, arguments.case.as_deref())?;
    let holders = holder_names(cases, &folder);
    let result = match action {
        ToolAction::CaseRelease => {
            let case = Case::open(&folder).map_err(refused)?;
            let release = case::release(&case, arguments.reason.as_deref().unwrap_or_default()).map_err(refused)?;
            json!({"status":"released","held_by":holders,"release":release,"case":cases.case_view(&case)})
        }
        ToolAction::CaseRetire => {
            // The agent cannot retire a counted case, nor an own case its check admitted (module documentation).
            let checked = own && Case::open(&folder).is_ok_and(|c| read_json::<Value>(&check_file(&c, CASE_SCALE)).is_ok_and(|r| r["status"] == "admitted"));
            if cases.holds(&name)? || checked {
                return Err(counted_refusal(&name));
            }
            let mut retired = retire(subject, cases, &name, &folder, arguments.reason.as_deref().unwrap_or_default())?;
            retired["case"] = Case::open(&folder).map(|c| cases.case_view(&c)).unwrap_or_else(|_| json!({"name":name,"disk":cases.disk_view()}));
            retired
        }
        other => return Err(AdmissionError::tool(format!("{} is not a case tool", other.name()))),
    };
    let mut result = result;
    // How many cases the session holds now (the case tools' answers say it).
    result["held"] = json!(cases.held()?.len());
    Ok(result)
}

/// What the author's sources in `source` change of the own case in GenDB's folder `folder` (module documentation): its
/// data (another generator, seed or `data_bytes`, or statements of its own that differ), only its bindings, or nothing
/// (`None`; a changed note or trial size changes no data and no binding: GenDB's copy of `case.json` takes it).
fn change_of(folder: &Path, source: &Path) -> Result<Option<StagedKind>, AdmissionError> {
    let (counted, wanted) = (Case::open(folder).map_err(refused)?, Case::open(source).map_err(refused)?);
    let generator = |case: &Case| case.source().map(|s| s.sha256).map_err(refused);
    let files = |dir: &Path| -> Vec<(String, Vec<u8>)> {
        let mut found: Vec<(String, Vec<u8>)> = std::fs::read_dir(dir).into_iter().flatten().flatten()
            .filter_map(|e| Some((e.file_name().to_string_lossy().to_string(), std::fs::read(e.path()).ok()?))).collect();
        found.sort();
        found
    };
    let statements_differ = source.join(QUERIES_DIRECTORY).is_dir() && files(&source.join(QUERIES_DIRECTORY)) != files(&folder.join(QUERIES_DIRECTORY));
    if generator(&counted)? != generator(&wanted)? || counted.definition.seed != wanted.definition.seed || counted.definition.data_bytes != wanted.definition.data_bytes || statements_differ {
        return Ok(Some(StagedKind::Data));
    }
    let bindings = |dir: &Path| std::fs::read(dir.join("bindings.json")).ok();
    Ok((bindings(folder) != bindings(source)).then_some(StagedKind::Bindings))
}

/// What a case's case-size build or check stages or builds (module documentation): the folder its build writes, and
/// whether that is a staged rebuild of a counted case.
struct BuildTarget {
    folder: PathBuf,
    staged: Option<StagedKind>,
    /// GenDB's copy is rebuilt (the workspace is not read).
    from_gendb_copy: bool,
}

/// `case_build` or `case_check` split at its long part (`tools::bench::Workbench::start_job`): the checks of the
/// request, the copy or staging of the case's sources and the facts the part needs, here; the generator and the data
/// profile, or the check (its loads, constraint tests and baseline timings), in a part that touches no state of the
/// session (its inputs are values; the case folder is `busy` until it ends). A build's part passes the long-work gate
/// once (`query::host_locks::one_gate`); a trial-size build of at most `SMALL_WORK_BYTES` is small work (no lease, one
/// CPU). A check at the case size then hands the job back to the owner thread ([`after_check`]).
#[allow(clippy::too_many_arguments)]
pub fn part<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, workspace: &Path, job: &Path, action: ToolAction, arguments: &LocalJobArguments, busy: &BusyFolders) -> Result<JobPart, AdmissionError> {
    let (NamedCase { name, folder, own }, source) = cases.named(workspace, arguments.case.as_deref())?;
    let holders = holder_names(cases, &folder);
    let size = arguments.size.unwrap_or(CaseSize::Case);
    let counted = own && cases.holds(&name)?;
    let view = cases.without_datasets();
    match action {
        ToolAction::CaseBuild => {
            let size = match size {
                CaseSize::Trial => Size::Trial,
                CaseSize::Case => Size::Case,
            };
            let target = match (own, counted, &source) {
                (true, true, Some(source)) => {
                    let others = other_holders(cases, &folder);
                    match change_of(&folder, source)? {
                        Some(_) if !others.is_empty() => return Err(shared_refusal(&name, &others)),
                        // Only its bindings: staged with the same data, no generator run (module documentation).
                        Some(StagedKind::Bindings) => {
                            let staged = case::stage_bindings(&Case::open(&folder).map_err(refused)?, &source.join("bindings.json")).map_err(refused)?;
                            return Ok(JobPart::Done(json!({"status":"staged","staged":{"kind":StagedKind::Bindings,"what":StagedKind::Bindings.words(),"folder":staged},
                                "case":view.case_view(&Case::open(&folder).map_err(refused)?),
                                "meaning":"a rebuild of your counted case with its new bindings, staged beside it on the same data (no generator ran); the counted build counts until case_check admits this one, which then replaces it; that check loads nothing again where the case's stores are kept and times only the new bindings"})));
                        }
                        // New data: built beside it like a new case; an earlier staged build of the same sources is
                        // built on (its trial, then its case size).
                        Some(StagedKind::Data) => {
                            let staged = case::staged_dir(&folder);
                            let same = case::staged_kind(&staged) == Some(StagedKind::Data) && change_of(&staged, source)?.is_none();
                            if !same {
                                case::stage_data(&Case::open(&folder).map_err(refused)?, source).map_err(refused)?;
                            }
                            BuildTarget { folder: staged, staged: Some(StagedKind::Data), from_gendb_copy: false }
                        }
                        None => {
                            // Its sources are the counted build's (a staged rebuild of other sources is dropped): its
                            // note and trial size as the workspace has them; its data rebuilt from GenDB's copy.
                            let _ = std::fs::remove_dir_all(case::staged_dir(&folder));
                            let _ = std::fs::copy(source.join(CASE_FILE), folder.join(CASE_FILE));
                            BuildTarget { folder: folder.clone(), staged: None, from_gendb_copy: true }
                        }
                    }
                }
                (true, false, _) if holders.is_empty() => BuildTarget { folder: folder.clone(), staged: None, from_gendb_copy: false },
                _ => BuildTarget { folder: folder.clone(), staged: None, from_gendb_copy: true },
            };
            let BuildTarget { folder: target, staged, from_gendb_copy: rebuild } = target;
            // A folder this build creates is removed again when the build is refused before any generator run (no stub
            // case is left in the run's cases).
            let fresh = !target.exists();
            match (rebuild, &source) {
                (true, _) if size == Size::Trial => {
                    return Err(AdmissionError::refusal(format!("case_held: {name} is counted ({}) or another session's, and your sources are its own: it is rebuilt from GenDB's copy at the case size only (a change of its generator, seed, data_bytes or bindings in cases/{name}/ stages a rebuild)", holders.join(", "))));
                }
                (false, Some(source)) if staged.is_none() => {
                    std::fs::create_dir_all(&target).map_err(AdmissionError::tool)?;
                    for part in [CASE_FILE, GENERATOR_DIRECTORY, "bindings.json"] {
                        copy_tree(&source.join(part), &target.join(part)).map_err(|e| AdmissionError::missing_input(format!("{}: {e} (a case folder holds case.json, generator/ and bindings.json)", source.join(part).display())))?;
                    }
                    // Its statements as its sources name them (`queries/`; absent, the workload's, copied by `case::build`).
                    let (own_queries, queries) = (source.join(QUERIES_DIRECTORY), target.join(QUERIES_DIRECTORY));
                    if own_queries.is_dir() {
                        copy_tree(&own_queries, &queries).map_err(AdmissionError::tool)?;
                    } else if queries.is_dir() {
                        std::fs::remove_dir_all(&queries).map_err(AdmissionError::tool)?;
                    }
                }
                (false, None) => return Err(AdmissionError::missing_input(format!("{name}: name your case by its folder in your workspace to build it from your sources"))),
                _ => {}
            }
            // The cases' disk for the whole path of a case-size build (module documentation), before the generator runs;
            // a case that a session prepared keeps its capture and is rebuilt only.
            if size == Size::Case && !CaseSet::<S::Dataset>::prepared_dir(&target).exists() {
                if let Some((sizing, requested)) = Case::open(&target).ok().and_then(|case| planned_path(&cases.workload.schema, &case, cases.settings.data_bytes)) {
                    cases.check_disk(&target, &disk_step(DiskStep::Build { requested }), sizing.path.whole_need(), Some(&sizing))?;
                }
            }
            // The tables that the facts show (the session's statements read them), where the kind shows columns.
            let mut read_tables: Vec<String> = vec![];
            if subject.facts().profile_columns {
                for (table, _) in profiles::read_columns(bench) {
                    if !read_tables.contains(&table) {
                        read_tables.push(table);
                    }
                }
            }
            let (parser, job, busy) = (bench.config.parser.clone(), job.to_path_buf(), busy.take(&folder, CaseUse::Change));
            // Small work (`query::host_locks`): a trial-size build of at most SMALL_WORK_BYTES runs without a lease, on one
            // CPU; any other build passes the long-work gate once (its generator runs, statistics and data profile).
            let opened = Case::open(&target).map_err(refused).and_then(|case| {
                let helper = view.helper()?;
                let small = (size == Size::Trial && case.definition.trial_bytes <= SMALL_WORK_BYTES).then(small_work_cpu).flatten();
                Ok((case, match small {
                    Some(cpu) => helper.small_work(cpu),
                    None => helper,
                }))
            });
            let small_cpu = opened.as_ref().ok().and_then(|(_, helper)| helper.cpu());
            let staged_view = staged.map(|kind| json!({"kind":kind,"what":kind.words(),"folder":target,
                "meaning":"a rebuild of your counted case under its name, built beside it; the counted build counts until case_check admits this one, which then replaces it"}));
            Ok(JobPart::Long(Box::new(move || {
                let _busy = busy;
                let (case, mut result) = host_locks::one_gate(|| {
                    let built = opened.and_then(|(case, helper)| {
                        let record = time_ledger::work(Work::Generated, || case::build(&view.workload, &case, size, &helper, view.share_for(&target).as_ref())).map_err(refused)?;
                        Ok((case, helper, record))
                    });
                    let (case, helper, record) = match built {
                        Ok(built) => built,
                        Err(error) => {
                            if fresh && !has_run_records(&target) {
                                let _ = std::fs::remove_dir_all(&target);
                            }
                            return Err(error);
                        }
                    };
                    let scale = if size == Size::Trial { TRIAL_SCALE } else { CASE_SCALE };
                    let profiled = std::time::Instant::now();
                    let mut profile = time_ledger::work(Work::Generated, || build_profile(&view, &case, scale, &parser, &helper, &job.join("data-profile")));
                    profile["read_tables"] = json!(read_tables);
                    let result = json!({"status":"built","rebuilt_from_gendb_copy":rebuild,"case":view.case_view(&case),"record":record,"data_profile":profile,"staged":staged_view,
                        "profile_seconds":profiled.elapsed().as_secs_f64(),"small_work":helper.cpu().map(|cpu| json!({"cpu":cpu,"lease":"none","rule":SMALL_WORK_RULE}))});
                    Ok((case, result))
                })?;
                // The trial's bindings after the gate: their DuckDB helper takes the long-work lease itself, or none as small
                // work (`workload_folder::case::trial_bindings`).
                if size == Size::Trial {
                    result["bindings"] = bindings_on_trial(&view, &case, &parser, &job, small_cpu)?;
                }
                Ok(result)
            })))
        }
        ToolAction::CaseCheck => {
            if !own {
                return Err(AdmissionError::refusal(format!("case_held: {name} is another session's case: its check stands (its answers are its holders' saved answers); case_add adds it")));
            }
            let others = other_holders(cases, &folder);
            if !others.is_empty() {
                return Err(shared_refusal(&name, &others));
            }
            let scale = match size {
                CaseSize::Trial => TRIAL_SCALE,
                CaseSize::Case => CASE_SCALE,
            };
            // A counted case is checked again only as its staged rebuild, at a size it was built at (module documentation).
            let (target, staged) = if counted {
                let staged = case::staged_dir(&folder);
                let built = staged.join(if scale == CASE_SCALE { BUILD_FILE } else { case::DETERMINISM_FILE }).is_file();
                match case::staged_kind(&staged) {
                    Some(kind) if built => (staged, Some(kind)),
                    _ => return Err(AdmissionError::refusal(format!("case_counted: {name} counts since its check, and no rebuild of it is built at the {} size: its check stands. To change it, edit cases/{name}/ (its generator, seed, data_bytes or bindings) and run case_build, then case_check: the rebuild replaces it once admitted",
                        if scale == CASE_SCALE { "case" } else { "trial" }))),
                }
            } else {
                (folder.clone(), None)
            };
            let case = Case::open(&target).map_err(refused)?;
            // The stores kept at the case size (module documentation).
            let keep = (scale == CASE_SCALE).then(|| case::stores_dir(&case)).flatten();
            // The cases' disk before any load (module documentation): the check's stores (kept while the room holds them),
            // then at the case size the capture, which is required; from the built data.
            let sizing = built_path(&view.workload.schema, &case, scale);
            let capture_need = if staged == Some(StagedKind::Bindings) { 0 } else { sizing.map_or(0, |s| s.path.capture_need()) };
            let step = if scale == CASE_SCALE { DiskStep::Check } else { DiskStep::TrialCheck };
            let disk = view.check_disk(&target, &disk_step(step), capture_need, sizing.as_ref().filter(|_| scale == CASE_SCALE))?;
            let stores_need = keep.as_ref().filter(|stores| !stores.is_dir()).map_or(0, |_| stores_estimate(&case));
            let plan = json!({"stores_bytes":stores_need,"capture_bytes":capture_need,"room_bytes":disk["room_bytes"],
                "meaning":"the disk this check needs before it starts (estimates): DuckDB's and Umbra's stores, kept for a later check of the same data while your session's room holds them, and the case's capture, which its preparation needs"});
            let plan_words = format!("checking {name}: it needs about {} for DuckDB's and Umbra's stores and {} for its capture; your session's room {}", gb(stores_need), gb(capture_need), gb(disk["room_bytes"].as_u64().unwrap_or(0)));
            let options = CheckOptions { scale: scale.to_string(), umbra: true, umbra_store: view.umbra_store(), keep_stores: keep.clone() };
            let (helper, context, parser, busy) = (view.helper()?, view.context(&job.join("check")), bench.config.parser.clone(), busy.take(&folder, CaseUse::Change));
            let checking = move || -> Result<(Value, Value), AdmissionError> {
                job_status::detail(Some(plan_words));
                let started = now_unix_ms();
                let outcome = check(&view.workload, &case, &options, &parser, &helper, &context);
                let record: Value = read_json(&check_file(&case, scale)).unwrap_or(Value::Null);
                let stores = keep.as_deref().map_or(Value::Null, |stores| settle_stores(&view, &target, stores, capture_need));
                if let Err(error) = outcome {
                    // A refusal of this check names every fact's outcome (its record is this check's).
                    let mut refusal = refused(error);
                    if record["at_unix_ms"].as_u64().is_some_and(|at| at >= started) {
                        refusal.message = format!("{}; {}", refusal.message, summary::check_facts_line(&record));
                    }
                    if let Some(words) = stores["words"].as_str() {
                        refusal.message = format!("{}; {words}", refusal.message);
                    }
                    return Err(refusal);
                }
                Ok((json!({"status":"admitted","case":view.case_view(&case),"check":check_view(&record),"disk_plan":plan,"stores":stores}), stores))
            };
            if scale != CASE_SCALE {
                // A trial-size check counts nothing (module documentation).
                return Ok(JobPart::Long(Box::new(move || {
                    let _busy = busy;
                    checking().map(|(result, _)| result)
                })));
            }
            Ok(JobPart::ThenOwner(Box::new(move || {
                let (result, _) = checking()?;
                Ok(Box::new(CheckedCase { name, folder, staged, result, changing: busy }) as Box<dyn std::any::Any + Send>)
            })))
        }
        other => Err(AdmissionError::tool(format!("{} is not a case tool with a part of its own", other.name()))),
    }
}

/// The disk of a case's kept stores as estimated before its check (module documentation): [`STORES_PER_DATA_BYTE`]
/// times its data size.
fn stores_estimate(case: &Case) -> u64 {
    let build: Value = read_json(&case.root.join(BUILD_FILE)).unwrap_or(Value::Null);
    build["data_bytes"].as_u64().unwrap_or(0).saturating_mul(STORES_PER_DATA_BYTE)
}

/// Bytes as the answers show them.
fn gb(bytes: u64) -> String {
    crate::prompts::data_sections::format::size(&json!(bytes))
}

/// After a check at the case size (module documentation): its kept stores in `stores` stay while the session's room
/// still holds `capture_need` (the case's capture, which its preparation needs), else they are removed and the answer
/// says so; never removed silently. Returns their bytes (measured), whether kept, and the words of the answer.
fn settle_stores(view: &CaseSet<()>, folder: &Path, stores: &Path, capture_need: u64) -> Value {
    let bytes = disk_use(stores).0;
    let room = DiskUse::of(view.cases_root(), view.settings.disk_bytes, view.share_for(folder).as_ref()).room();
    if bytes == 0 {
        return json!({"kept":false,"bytes":0,"words":null});
    }
    if room >= capture_need {
        return json!({"kept":true,"bytes":bytes,"dir":stores,
            "words":format!("its DuckDB and Umbra stores ({}) are kept while your session lives: a later case_check of the same data with new bindings loads nothing again and times only the new bindings", gb(bytes))});
    }
    let _ = std::fs::remove_dir_all(stores);
    json!({"kept":false,"bytes":bytes,"removed":true,
        "words":format!("its DuckDB and Umbra stores ({}) were removed: your session's room ({}) does not hold them beside the case's capture ({}); a later case_check of new bindings loads the case into DuckDB and Umbra again", gb(bytes), gb(room), gb(capture_need))})
}

/// What a case check at the case size made for its next part on the owner thread ([`after_check`]): the case, its
/// folder, whether it is a staged rebuild of a counted case, the check's result, and the case folder kept busy for it.
pub struct CheckedCase {
    name: String,
    folder: PathBuf,
    staged: Option<StagedKind>,
    result: Value,
    changing: BusyFolder,
}

/// The part of `case_check` on the owner thread after an admitted check at the case size (module documentation): a
/// staged rebuild replaces the counted build ([`replace_counted`]); then the case counts, its data is prepared and the
/// selected version's timing on it is set up ([`count_and_prepare`]), which runs on a thread of its own (it reads the
/// case: trials on it run beside it).
pub fn after_check<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, checked: CheckedCase, busy: &BusyFolders) -> Result<JobPart, AdmissionError> {
    let CheckedCase { name, folder, staged, mut result, changing } = checked;
    if let Some(kind) = staged {
        result["replaced"] = replace_counted(subject, cases, &name, &folder, kind)?;
    }
    let (added, timing) = count_and_prepare(subject, cases, bench, &name, &folder)?;
    result["case"] = added["case"].clone();
    result["added"] = added;
    result["held"] = json!(cases.held()?.len());
    drop(changing);
    match timing {
        Some(timing) => {
            let reading = busy.take(&folder, CaseUse::Read);
            Ok(JobPart::Long(Box::new(move || {
                let _reading = reading;
                result["added"]["timings"] = json!(timing.run());
                Ok(result)
            })))
        }
        None => Ok(JobPart::Done(result)),
    }
}

/// A staged rebuild of the counted case `name` (folder `folder`) of `kind` replaces its counted build (module
/// documentation): for new data, every storage asset at the old capture released and the old prepared data and data
/// removed; for new bindings, the subject's own prepared request removed (the capture and its assets stay: the same
/// data); then the counted build's records archived (`workload_folder::case::archive_build`), the staged build moved in
/// (`workload_folder::case::adopt_staged`, the stores of other data removed) and the step's records of the replaced
/// build renamed with it (`case_set::CaseSet::record_replaced`).
fn replace_counted<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, name: &str, folder: &Path, kind: StagedKind) -> Result<Value, AdmissionError> {
    let n = std::fs::read_dir(folder.join(case::REPLACED_DIRECTORY)).map_or(0, |d| d.count()) as u32 + 1;
    let prepared = CaseSet::<S::Dataset>::prepared_dir(folder);
    let (released, freed) = match kind {
        StagedKind::Data => {
            let released = subject.release(&prepared, &format!("case {name}: replaced by a rebuild under its name"))?;
            let freed = remove_tree(&prepared).map_err(AdmissionError::tool)? + remove_tree(&folder.join("data")).map_err(AdmissionError::tool)?;
            (released, freed)
        }
        StagedKind::Bindings => (Value::Null, remove_tree(&cases.own_prepared(folder)).map_err(AdmissionError::tool)?),
    };
    let archive = case::archive_build(folder, n, kind).map_err(refused)?;
    case::adopt_staged(folder, kind).map_err(refused)?;
    let stores_freed = match (kind, case::data_identity(folder)) {
        (StagedKind::Data, Some(identity)) => case::remove_other_stores(folder, &identity),
        _ => 0,
    };
    let _ = std::fs::remove_file(folder.join(case::PREPARED_RELEASED_FILE));
    let versions: Vec<PathBuf> = subject.versions().into_iter().map(|v| v.records).collect();
    let records = cases.record_replaced(&versions, name, n, kind, &archive)?;
    Ok(json!({"kind":kind,"what":kind.words(),"archive":archive,"replaced_as":records["replaced_as"],"records":records,"released_assets":released,"freed_bytes":freed + stores_freed}))
}

/// Count the admitted case `name` (folder `folder`) for the subject, then prepare its data for the subject's code and
/// set up the timing of E0 and the head on it (module documentation, Adding): the result (every field of `case_add`'s
/// but `timings`) and the timing, which none is when the preparation failed (the case then counts, not measured, and
/// the result says why).
pub fn count_and_prepare<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, name: &str, folder: &Path) -> Result<(Value, Option<measurements::NewCaseTiming<S::Runner>>), AdmissionError> {
    let case = Case::open(folder).map_err(refused)?;
    if case.retired().is_some() {
        return Err(AdmissionError::refusal(format!("case_retired: {name} was retired")));
    }
    let check: Value = read_json(&check_file(&case, CASE_SCALE)).unwrap_or(Value::Null);
    if check["status"] != "admitted" {
        return Err(AdmissionError::refusal(format!("case_not_admitted: {name} is not admitted at the case size: case_build, then case_check (status {})", check["status"])));
    }
    // Counted and prepared under the case's use lock, shared: a closing session never releases a case meanwhile
    // (`case_set`, release at close).
    let _using = super::case_set::use_lock(cases.cases_root(), folder, libc::LOCK_SH).map_err(AdmissionError::tool)?;
    cases.count(name, folder)?;
    if let Err(error) = prepare_data(subject, cases, bench, name, folder, &case) {
        return Ok((json!({"status":"counted_not_prepared","case":cases.case_view(&case),"check":check_view(&check),"error":error.to_string(),
            "meaning":"the case counts from its check, but its data could not be prepared for your code, so no version was timed on it: it counts as not measured until case_add prepares it (free disk first when the disk is the reason)"}), None));
    }
    let timing = measurements::new_case_timing(subject, bench, cases, name);
    let noise = (cases.is_step() && subject.facts().scored).then(|| measurements::noise_on(subject, &cases.files, name));
    let result = json!({"status":"added","case":cases.case_view(&case),"check":check_view(&check),"request":cases.own_prepared(folder).join(PREPARED_REQUEST),"noise":noise});
    Ok((result, Some(timing)))
}

/// The counted case's data prepared for the subject's code (module documentation, Adding): data that is gone rebuilt
/// from its generator first (it must give its recorded statistics), the cases' disk rule before the capture, then the
/// capture and the storages over it and the subject's request.
fn prepare_data<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, name: &str, folder: &Path, case: &Case) -> Result<(), AdmissionError> {
    let prepared = CaseSet::<S::Dataset>::prepared_dir(folder);
    if !prepared.join(CAPTURE_DIRECTORY).is_dir() {
        if !case::built_data_present(&cases.workload, case) {
            let helper = cases.helper()?;
            time_ledger::work(Work::Generated, || host_locks::one_gate(|| case::build(&cases.workload, case, Size::Case, &helper, cases.share_for(folder).as_ref()).map_err(refused)))?;
        }
        // The cases' disk rule before the capture is made (every value twice: the Arrow streams and the native buffers).
        let sizing = built_path(&cases.workload.schema, case, CASE_SCALE);
        cases.check_disk(folder, &disk_step(DiskStep::Add), sizing.map_or(0, |s| s.path.capture_need()), sizing.as_ref())?;
    }
    // The case's capture and the storages over it: loaded work (`query::time_ledger`; its waits for the host apart).
    let dataset = time_ledger::work(Work::Loaded, || subject.prepare_dataset(bench, &cases.workload, case, &prepared))?;
    // Prepared anew: an earlier run's release record (a copied case folder) no longer holds.
    let _ = std::fs::remove_file(folder.join(case::PREPARED_RELEASED_FILE));
    profiles::complete_case(folder, &prepared.join(CAPTURE_DIRECTORY));
    cases.set_prepared(name, dataset);
    Ok(())
}

/// Count the subject's own cases that a check admitted and that it does not count yet (module documentation, Before
/// the author's first call): their names.
pub fn count_admitted<D: Clone>(cases: &CaseSet<D>) -> Result<Vec<String>, AdmissionError> {
    let found = cases.admitted_uncounted()?;
    for (name, folder) in &found {
        cases.count(name, folder)?;
    }
    Ok(found.into_iter().map(|(name, _)| name).collect())
}

/// Prepare every counted case without prepared data for the subject and time the selected version where it has no
/// measurement (module documentation, Before the author's first call): per case what happened.
pub fn prepare_counted<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench) -> Vec<Value> {
    let mut outcomes = vec![];
    for held in cases.held().unwrap_or_default() {
        if cases.is_prepared(&held.folder) {
            continue;
        }
        match count_and_prepare(subject, cases, bench, &held.name, &held.folder) {
            Ok((result, timing)) => {
                let timings = timing.map(measurements::NewCaseTiming::run);
                outcomes.push(json!({"name":held.name,"status":result["status"],"error":result["error"],"timings":timings}));
            }
            Err(error) => outcomes.push(json!({"name":held.name,"status":"refused","error":error.to_string()})),
        }
    }
    for name in measurements::unmeasured_held_cases(subject, cases) {
        outcomes.push(json!({"name":name,"status":"timed","timings":measurements::on_new_case(subject, bench, cases, &name)}));
    }
    outcomes
}

/// The bindings of a trial-size build run once in DuckDB on its trial data (`workload_folder::case::trial_bindings`),
/// after the build's gate (`job`: the job's evidence directory): the run's record, or the refusal of what `case_check`
/// refuses at any size. A run that cannot start, or whose DuckDB store the cases' disk test refuses (as a trial-size
/// check tests it), is a fact of the record (`status` `not_run`, with the reason), never a refusal of the case.
fn bindings_on_trial(view: &CaseSet<()>, case: &Case, parser: &gendb_frontend::parser::SqlParser, job: &Path, small_work: Option<usize>) -> Result<Value, AdmissionError> {
    let not_run = |reason: String| json!({"status":"not_run","reason":reason});
    let sizing = built_path(&view.workload.schema, case, TRIAL_SCALE);
    if let Err(refusal) = view.check_disk(&case.root, &disk_step(DiskStep::TrialBindings), sizing.map_or(0, |s| s.path.capture_need()), None) {
        return Ok(not_run(refusal.message));
    }
    let helper = match view.helper() {
        Ok(helper) => helper,
        Err(error) => return Ok(not_run(error.message)),
    };
    match trial_bindings::run(&view.workload, case, parser, helper.python(), &view.context(&job.join("bindings")), small_work) {
        Ok(TrialBindings { refusal: Some(refusal), .. }) => Err(refused(refusal)),
        Ok(TrialBindings { record, refusal: None }) => Ok(record),
        Err(error) => Ok(not_run(error.to_string())),
    }
}

/// The data profile of `case`'s data at `scale` after a build (`profiles::of_case`) as the result shows it: the case's
/// tables, keys and foreign keys and, in the step, the given data's beside them; or why there is none (a profile never
/// fails the build). The answer shows the tables that the session's statements read (`read_tables`, added by the
/// caller; `tools::summary`).
fn build_profile<D: Clone>(cases: &CaseSet<D>, case: &Case, scale: &str, parser: &gendb_frontend::parser::SqlParser, helper: &crate::workload_folder::data::duckdb::DuckdbHelper, work: &Path) -> Value {
    match profiles::of_case(&cases.workload, case, scale, parser, helper, work) {
        Ok(_) => {
            let given = Some(profiles::given_file(cases)).filter(|file| cases.is_step() && file.is_file());
            json!({"scale":scale,"case":profiles::view_of(&case.root.join(PROFILE_FILE), &[]),"given":given.map(|file| profiles::view_of(&file, &[]))})
        }
        Err(error) => json!({"scale":scale,"error":error.to_string()}),
    }
}

/// [`trial`] started (`controller::session::JobStart`): its build and timing on a thread of their own where the kind
/// detaches them (`Subject::start_trial`), the case folder busy until they end.
#[allow(clippy::too_many_arguments)]
pub fn start_trial<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, role: &mut S::Role, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket, case: &Path,
    busy: &BusyFolders) -> JobStart {
    let mut folder = None;
    let started = subject.start_trial(role, evidence_root, action, arguments, ticket, |bench, workspace| {
        let (named, _) = cases.named(workspace, Some(case))?;
        folder = Some(named.folder.clone());
        cases.dataset(subject, bench, &named.name)
    });
    match (started, folder) {
        (JobStart::Detached(run), Some(folder)) => {
            let busy = busy.take(&folder, CaseUse::Read);
            JobStart::Detached(Box::new(move || {
                let _busy = busy;
                run()
            }))
        }
        (started, _) => started,
    }
}

/// `trial` or `profile` (`action`) of a workspace candidate on the held case the author's `case` names: the role's job
/// with that case's dataset (`Subject::trial`).
#[allow(clippy::too_many_arguments)]
pub fn trial<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, role: &mut S::Role, evidence_root: &Path, action: &str, arguments: Value, ticket: JobTicket, case: &Path) -> Result<Value, AdmissionError> {
    subject.trial(role, evidence_root, action, arguments, ticket, |bench, workspace| {
        let (named, _) = cases.named(workspace, Some(case))?;
        cases.dataset(subject, bench, &named.name)
    })
}

/// `case_retire` (module documentation) of the case `name` (folder `folder`) with `reason`: this subject's hold ended,
/// then the case retired when no session holds it any more. `freed_bytes`: every byte both steps freed (the cases'
/// disk measure: allocated blocks of the subject's prepared request, the prepared data, the data and the stores, and
/// the library bytes of the released assets). The agent's tool refuses a counted case before this ([`run`]).
pub fn retire<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, name: &str, folder: &Path, reason: &str) -> Result<Value, AdmissionError> {
    let held = cases.holds(name)?;
    let hold = if held { cases.end_hold(name, folder, reason)? } else { Value::Null };
    let hold_freed = hold["freed_bytes"].as_u64().unwrap_or(0);
    let still = holder_names(cases, folder);
    if still.is_empty() {
        let retirement = cases.retire_unheld(subject, folder, reason)?;
        let freed = hold_freed + retirement["freed_bytes"].as_u64().unwrap_or(0);
        Ok(json!({"status":"retired","hold":hold,"retirement":retirement,"freed_bytes":freed}))
    } else if held {
        Ok(json!({"status":"hold_ended","hold":hold,"held_by":still,"freed_bytes":hold_freed,"meaning":"the case stays for the sessions that hold it"}))
    } else {
        Err(AdmissionError::refusal(format!("case_held: {name} is held by {}; it is retired once no session holds it", still.join(", "))))
    }
}

/// The operator's `gendb case add RUN CASE [SUBJECT]` (no agent): the run's case folder `folder` held by the subject of
/// `role` as `case_add` holds it.
pub fn add_by_operator<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, role: &mut S::Role, folder: &Path) -> Result<Value, AdmissionError> {
    let named = cases.named_folder(folder)?;
    if cases.holds(&named.name)? && cases.is_prepared(&named.folder) {
        return Err(AdmissionError::refusal(format!("case_held: {} is already a case of this subject", named.name)));
    }
    add(subject, cases, S::bench(role), &named.name, &named.folder)
}

/// The operator's `gendb case retire RUN NAME REASON` (no agent): the held case `name` retired as `case_retire` retires
/// it (the operator may retire a counted case).
pub fn retire_by_operator<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, name: &str, reason: &str) -> Result<Value, AdmissionError> {
    let held = cases.held()?.into_iter().find(|c| c.name == name).ok_or_else(|| AdmissionError::refusal(format!("case_unknown: {name} is not a case this subject holds")))?;
    retire(subject, cases, name, &held.folder, reason)
}

/// `case_add` (module documentation) whole: the admitted case `name` (folder `folder`) counted, prepared, and E0 and
/// the head timed on it.
pub fn add<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, name: &str, folder: &Path) -> Result<Value, AdmissionError> {
    let (mut result, timing) = count_and_prepare(subject, cases, bench, name, folder)?;
    result["timings"] = json!(timing.map(measurements::NewCaseTiming::run));
    Ok(result)
}

/// `case_add` of the case its `case` argument names, split at its timing (`tools::bench::Workbench::start_job`; run
/// whole on the session's owner thread, a case_add would make every later job of the session wait for its timing):
/// here the checks, the count, the case's data prepared for the subject's code
/// (what changes the case and the session's state), and the timing set up; the timing itself
/// (`measurements::NewCaseTiming`: its windows wait for the host's timing slot) in a part of its own, which reads the
/// case ([`CaseUse::Read`]: trials on the case run beside it; a job that changes the case waits for it). A case the
/// session counts already is refused, unless its preparation failed (then it is prepared again).
pub fn add_part<S: Subject>(subject: &S, cases: &mut CaseSet<S::Dataset>, bench: &mut Workbench, workspace: &Path, arguments: &LocalJobArguments, busy: &BusyFolders) -> Result<JobPart, AdmissionError> {
    let (NamedCase { name, folder, own: _ }, _) = cases.named(workspace, arguments.case.as_deref())?;
    if cases.holds(&name)? && cases.is_prepared(&folder) {
        return Err(AdmissionError::refusal(format!("case_held: {name} counts already in this session (its data prepared and timed)")));
    }
    let (mut result, timing) = count_and_prepare(subject, cases, bench, &name, &folder)?;
    // How many cases the session holds now (the case tools' answers say it).
    result["held"] = json!(cases.held()?.len());
    let Some(timing) = timing else { return Ok(JobPart::Done(result)) };
    let reading = busy.take(&folder, CaseUse::Read);
    Ok(JobPart::Long(Box::new(move || {
        let _reading = reading;
        result["timings"] = json!(timing.run());
        Ok(result)
    })))
}

/// The steps of a case's path at which the cases' disk is tested (module documentation).
#[derive(Clone, Copy, Debug)]
enum DiskStep {
    /// A case-size build of `requested` data bytes, before its generator runs.
    Build { requested: u64 },
    /// A check at the case size, before its loads.
    Check,
    /// A check at the trial size, before its loads.
    TrialCheck,
    /// The bindings of a trial-size build, before DuckDB loads the trial data.
    TrialBindings,
    /// `case_add`, before the capture.
    Add,
}

/// What a disk test at `step` estimates, as its refusal names it.
fn disk_step(step: DiskStep) -> String {
    let copies = format!("each value twice at its type's width, with a {MARGIN_PERCENT}% margin");
    match step {
        DiskStep::Build { requested } => format!("the case's whole path at data_bytes {}: its data, the check's stores, then its capture (from its trial's data: {copies})",
            crate::prompts::data_sections::format::size(&json!(requested))),
        DiskStep::Check => format!("the check's stores, then the case's capture ({copies})"),
        DiskStep::TrialCheck => format!("the check's DuckDB and Umbra stores (at most a capture of this data: {copies})"),
        DiskStep::TrialBindings => format!("the DuckDB store of the trial's bindings (at most a capture of this data: {copies})"),
        DiskStep::Add => format!("the case's capture ({copies})"),
    }
}

/// The whole path of `case`'s data at `scale` (`workload_folder::case::disk::CasePath`): the statistics and data size of
/// its build record (the trial: of its first run) and its Parquet files on disk, which a rebuild at another size frees
/// first; `None` without the record.
fn built_path(schema: &Schema, case: &Case, scale: &str) -> Option<Sizing> {
    let record: Value = if scale == TRIAL_SCALE {
        read_json::<Value>(&case.root.join(case::DETERMINISM_FILE)).ok()?["runs"][0].clone()
    } else {
        read_json(&case.root.join(case::BUILD_FILE)).ok()?
    };
    let parquet = case::sandbox::disk_use(&case.data_dir(scale)).0;
    let path = CasePath::of(schema, &record["statistics"], record["data_bytes"].as_u64()?, parquet)?;
    Some(Sizing { path, freed_bytes: parquet })
}

/// The whole path of a case-size build of `case` before its generator runs, with the size it asks for (its
/// `data_bytes`, else the size limit `limit`): its passed trial's first run scaled to that size; `None` without a
/// reproducible trial of its generator and seed, or for a size above the limit (the build itself refuses then).
fn planned_path(schema: &Schema, case: &Case, limit: u64) -> Option<(Sizing, u64)> {
    let trial: Value = read_json(&case.root.join(case::DETERMINISM_FILE)).ok()?;
    let source = case.source().ok()?;
    if trial["status"] != "reproducible" || trial["source"]["sha256"] != json!(source.sha256) || trial["seed"] != json!(case.definition.seed) {
        return None;
    }
    let requested = case.definition.data_bytes.unwrap_or(limit);
    if requested > limit {
        return None;
    }
    let path = CasePath::of_run(schema, &trial["runs"][0])?.scaled(requested);
    Some((Sizing { path, freed_bytes: 0 }, requested))
}

/// Whether the case folder `folder` holds a generator run's record (`runs/*.json`): a refused build's evidence, kept.
fn has_run_records(folder: &Path) -> bool {
    std::fs::read_dir(folder.join(case::RUNS_DIRECTORY)).into_iter().flatten().flatten().any(|e| e.path().extension().is_some_and(|x| x == "json"))
}

/// Copy the file or directory `from` to `to`, replacing `to`.
fn copy_tree(from: &Path, to: &Path) -> std::io::Result<()> {
    if to.is_dir() {
        std::fs::remove_dir_all(to)?;
    }
    if from.is_dir() {
        std::fs::create_dir_all(to)?;
        for entry in std::fs::read_dir(from)? {
            let entry = entry?;
            copy_tree(&entry.path(), &to.join(entry.file_name()))?;
        }
        Ok(())
    } else {
        std::fs::copy(from, to).map(drop)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload_folder::case::disk::{DiskUse, refusal};

    /// Review render (not a check) of the disk tests of a case under the current rule, from a held case of the same
    /// generator and seed (`GENDB_RENDER_CASE`, read only): its built data's path (its record's statistics; a record made
    /// before the columns' text bytes takes each string column's bytes from its capture's native column files, which
    /// hold exactly those bytes; its Parquet files on disk) scaled to the data size `GENDB_RENDER_SIZE`, tested against
    /// a session's disk as it stood (`GENDB_RENDER_DISK`: `own,share,run,limit,sessions` in bytes, with the case's data
    /// on disk) at the case-size build (before the data), before the check and at `case_add`; written to
    /// `GENDB_RENDER_OUT`.
    #[test]
    #[ignore = "review render: GENDB_RENDER_CASE, GENDB_RENDER_SIZE, GENDB_RENDER_DISK, GENDB_RENDER_OUT; -- --ignored"]
    fn render_disk_tests_of_a_case() {
        let env = |name: &str| std::env::var(name).unwrap_or_else(|_| panic!("{name}"));
        let case = Case::open(Path::new(&env("GENDB_RENDER_CASE"))).unwrap();
        let schema = crate::workload_folder::schema::parse(&std::fs::read_to_string(case.root.join(SCHEMA_FILE)).unwrap()).unwrap();
        let size: u64 = env("GENDB_RENDER_SIZE").parse().unwrap();
        let numbers: Vec<u64> = env("GENDB_RENDER_DISK").split(',').map(|n| n.trim().parse().unwrap()).collect();
        let mut build: Value = read_json(&case.root.join(case::BUILD_FILE)).unwrap();
        let native: Value = read_json(&case.root.join("prepared/capture/inputs/native-buffers/manifest.json")).unwrap_or(Value::Null);
        for column in native["columns"].as_array().into_iter().flatten() {
            let (table, field) = (&column["binding"]["table"], &column["binding"]["field"]["name"]);
            let entry = &mut build["statistics"]["tables"][table.as_str().unwrap()]["columns"][field.as_str().unwrap()];
            if entry["text_bytes"].is_null() && column["bytes"].is_object() {
                entry["text_bytes"] = column["bytes"]["bytes"].clone();
            }
        }
        let parquet = case::sandbox::disk_use(&case.data_dir(CASE_SCALE)).0;
        let path = CasePath::of(&schema, &build["statistics"], build["data_bytes"].as_u64().unwrap(), parquet).unwrap().scaled(size);
        let mut lines = vec![format!("From {} ({} data bytes, its Parquet {parquet} bytes) scaled to {size} data bytes: {path:?}; capture need {}, whole need {}.",
            case.name(), build["data_bytes"], path.capture_need(), path.whole_need())];
        for (step, need, freed) in [(DiskStep::Build { requested: size }, path.whole_need(), 0), (DiskStep::Check, path.capture_need(), path.parquet_bytes), (DiskStep::Add, path.capture_need(), path.parquet_bytes)] {
            // Before the build the case's data is not on disk yet.
            let own = if freed == 0 { numbers[0].saturating_sub(path.parquet_bytes) } else { numbers[0] };
            let run = if freed == 0 { numbers[2].saturating_sub(path.parquet_bytes) } else { numbers[2] };
            let disk = DiskUse { run_bytes: run, limit_bytes: numbers[3], own: Some((own, numbers[1])) };
            lines.push(format!("\n{step:?}: room {} bytes, need {need} bytes.", disk.room()));
            lines.push(if need > disk.room() { refusal(&disk, Some(numbers[4]), &[], &disk_step(step), need, Some(&Sizing { path, freed_bytes: freed })).to_string() } else { "fits".to_string() });
        }
        std::fs::write(env("GENDB_RENDER_OUT"), lines.join("\n") + "\n").unwrap();
    }
}
