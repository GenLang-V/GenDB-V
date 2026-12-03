//! The run's cases as one subject sees and holds them: the registry of the
//! cases a subject holds, a held case's prepared data, the case folders of the run and who holds them, retirement and
//! release, and the cases' disk use.
//!
//! - **The run's cases** are GenDB's case folders under `<run>/generalization/cases/` (`workload_folder::case`: the
//!   generator, bindings, build, checks and baselines of each); one disk limit (`case_disk_bytes`) bounds them together
//!   with the storage assets built at their captures (`workload_folder::case::assets`). A subject's own case folders are
//!   named `<key>-<name>` ([`CaseSet::case_dir`]; template kind: the query's name in lower case, or `workload-storage`).
//!   The case set belongs to the run: every session sees every case of the run ([`CaseSet::run_cases`]) and may hold a
//!   case another session made ([`CaseSet::named`]; it is named by its GenDB folder, and held under that folder's name).
//! - **The registry** ([`Holdings`], `cases.json`, format 1) lists the cases a subject holds, in the order added; a
//!   retired case keeps its entry with its retirement. Changes are made under the registry's lock (`cases.lock`), so a
//!   command of the operator and the session's controller may both change it. Its places: the template kind's
//!   `<session>/generalization/cases.json`; the engine kind's `<run>/engine/generalization/cases.json` (its subject is
//!   the run's engine, over every session). Who holds a case of the run is read from every subject's registry
//!   ([`CaseSet::holders`]).
//! - **A held case** is prepared under `<case>/prepared/`: what every subject holding it shares (its capture,
//!   `case_assets`) and each subject's own request under `prepared/<key>/` ([`CaseSet::own_prepared`]). Its data may be
//!   released and rebuilt: the capture keeps its identity (`case_assets`).
//! - **Retirement** ends a subject's hold of a case: its own prepared request is removed and its registry entry marked.
//!   A case that no session of the run holds any more is retired itself: every storage asset at its capture released
//!   (`Subject::release`), its prepared data removed, and the case folder retired (`workload_folder::case::retire`: its
//!   data and stores removed, its records and generator kept). An agent cannot retire a counted case
//!   (`case_tools`); the operator's command can.
//! - **Counted cases**: a case of the subject counts from the moment its check
//!   at the case size admits it ([`CaseSet::count`]: its registry entry, written before its data is prepared, so a case
//!   whose preparation fails still counts, not measured). A counted case changes only by a rebuild under its name; once
//!   the rebuild is admitted, the replaced build's entry becomes `<name>~<n>` with its archive folder, retired with the
//!   reason, and each version's measurement and the noise measured there go with it ([`CaseSet::record_replaced`]), so
//!   it leaves the score and the published table keeps it with its last numbers. A staged rebuild's folder
//!   (`<key>-<name>~next`, `workload_folder::case::staged_dir`) is no case of the run.
//! - **Continued cases**: a step session that continues an earlier one (the request's
//!   `cases_from`) counts every case that passed its check there from its start (`case_continue`).
//! - **Release at close** (a run's sessions run a few at a time, so the cases' disk is shared over time): when a
//!   session closes, every case folder of the run that it made or held and that no other open session
//!   holds gives back its prepared data ([`CaseSet::release_at_close`]): every storage asset at its capture
//!   (`Subject::release`), its prepared tree (capture, flat storages, every subject's request and statement check), its
//!   kept stores and a staged rebuild. Its data, generator and records stay, so its records, step pages and a later
//!   continued session read what they read before, and a later `case_add` prepares it again from its data
//!   (`case_tools::count_and_prepare`). A session counts and prepares a case under the case's use lock taken shared, the
//!   release takes it exclusively and reads the holders under it ([`use_lock`]), so no session starts to hold a case
//!   while it is released. A session is open while its ledger records no close.
//!
//! Trust: host code; nothing here is proof.

use super::case_tools::WORKSPACE_CASES;
use super::records::StepFiles;
use super::subject::Subject;
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::controller::request::CasesRequest;
use crate::file_lock::FileLock;
use crate::tools::bench::Workbench;
use crate::workload_folder::case::admission::{UmbraStore, check_file};
use crate::workload_folder::case::disk::{DiskShare, DiskUse, Sizing};
use crate::workload_folder::case::{self, BUILD_FILE, CASE_SCALE, Case, RELEASED_FILE};
use crate::controller::workload_run::lifecycle::storage_session_directory;
use crate::workload_folder::data::data_profile::PROFILE_FILE;
use crate::workload_folder::data::duckdb::DuckdbHelper;
use crate::workload_folder::requests::RunContext;
use crate::workload_folder::{FolderError, WorkloadFolder};
use gendb_verification::admission::AdmissionError;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The run's cases directory (`<run>/generalization/cases`): every case of the run, under one disk limit.
pub const CASES_DIRECTORY: &str = "generalization/cases";
/// Beside it, the data profiles of the run's given data (`profiles`).
const PROFILES_DIRECTORY: &str = "profiles";
/// Beside it, the use locks of the run's case folders ([`use_lock`]).
const USE_LOCKS_DIRECTORY: &str = "case-use";
/// A subject's registry of the cases it holds, and its lock beside it.
pub const REGISTRY_FILE: &str = "cases.json";
const REGISTRY_LOCK: &str = "cases.lock";
/// The engine kind's subject directory under the run (`<run>/engine`, `engine::rounds::engine_directory`).
pub const ENGINE_SUBJECT_DIRECTORY: &str = "engine";
/// A held case's data prepared for the subjects' code (`<case>/prepared/`), and a subject's request in its own
/// directory there.
pub use crate::workload_folder::case::PREPARED_DIRECTORY;
pub const PREPARED_REQUEST: &str = "request.json";

/// A case folder's refusal as a job's named refusal.
pub fn refused(error: FolderError) -> AdmissionError {
    AdmissionError::refusal(error.to_string())
}

/// One case a subject holds: an entry of its registry.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct HeldCase {
    pub name: String,
    /// GenDB's case folder.
    pub folder: PathBuf,
    pub added_unix_ms: u64,
    /// Its retirement, when retired (it then leaves the score; its records stay).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub retired: Option<Value>,
}

impl HeldCase {
    /// A case the subject holds from now on.
    pub fn new(name: &str, folder: &Path) -> HeldCase {
        HeldCase { name: name.to_string(), folder: folder.to_path_buf(), added_unix_ms: now_unix_ms(), retired: None }
    }
}

/// When the subject whose step records are `files` began to count its present build of the case `name` (its held
/// registry entry's time; 0 without one): a race on `name` that began before it timed a build that a rebuild under the
/// same name replaced (module documentation; `measurements::recorded_unfinished` reads only later ones).
pub fn counted_since(files: &StepFiles, name: &str) -> u64 {
    files.holdings().held().ok().and_then(|held| held.into_iter().find(|c| c.name == name)).map_or(0, |c| c.added_unix_ms)
}

/// The registry file.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
struct Registry {
    format_version: u32,
    cases: Vec<HeldCase>,
}

/// A subject's registry in directory `dir` (module documentation).
#[derive(Clone, Debug)]
pub struct Holdings {
    dir: PathBuf,
}

impl Holdings {
    pub fn at(dir: &Path) -> Holdings {
        Holdings { dir: dir.to_path_buf() }
    }

    pub fn file(&self) -> PathBuf {
        self.dir.join(REGISTRY_FILE)
    }

    /// Every entry, retired ones included, in the order added; none without a registry.
    pub fn all(&self) -> Result<Vec<HeldCase>, String> {
        let file = self.file();
        if !file.is_file() {
            return Ok(vec![]);
        }
        read_json::<Registry>(&file).map(|r| r.cases).map_err(|e| e.to_string())
    }

    /// The cases held now (not retired).
    pub fn held(&self) -> Result<Vec<HeldCase>, String> {
        Ok(self.all()?.into_iter().filter(|c| c.retired.is_none()).collect())
    }

    /// Change the entries under the registry's lock and write them (format 1).
    pub fn update(&self, change: impl FnOnce(&mut Vec<HeldCase>) -> Result<(), String>) -> Result<(), String> {
        std::fs::create_dir_all(&self.dir).map_err(|e| format!("{}: {e}", self.dir.display()))?;
        let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(self.dir.join(REGISTRY_LOCK)).map_err(|e| e.to_string())?;
        let _lock = FileLock::acquire(lock, libc::LOCK_EX).map_err(|e| e.to_string())?;
        let mut cases = self.all()?;
        change(&mut cases)?;
        write_json_atomic(&self.file(), &Registry { format_version: 1, cases }).map_err(|e| e.to_string())
    }
}

/// The run's cases as one subject sees and holds them (module documentation); `D` is the kind's dataset of a held case.
pub struct CaseSet<D> {
    /// The cases' limits and whether the session is the step (`generalize`).
    pub settings: CasesRequest,
    /// The workload folder read with the subject's statements: the schema and statements every case of it shares.
    pub workload: WorkloadFolder,
    /// The run's cases directory.
    root: PathBuf,
    /// The subject's key: its case folders' prefix (`<key>-`) and its prepared directory in a case.
    key: String,
    /// Where the subject's step records are (its registry among them).
    pub files: StepFiles,
    /// The run's machine (host leases, author executable) for the cases' checks; its `work` is replaced per use.
    machine: RunContext,
    /// The held cases prepared in this process, by name.
    prepared: BTreeMap<String, D>,
    /// The run's sessions that can hold cases, fixed for the run: each has the limit over them as its share of the
    /// cases' disk (`workload_folder::case::disk`).
    sessions: u64,
    /// What this subject's session continues (the request's `cases_from` and `findings`; `case_continue`).
    pub continued: super::case_continue::Continued,
}

/// A case a tool names: its name in this subject's records, its GenDB folder, and whether the subject made it (its
/// sources are in the subject's workspace).
#[derive(Clone, Debug, PartialEq)]
pub struct NamedCase {
    pub name: String,
    pub folder: PathBuf,
    pub own: bool,
}

/// How a session names the run's cases: its own case folders (`<key>-<name>`) by `<name>`, the folder's name in its
/// workspace; another session's case by its GenDB folder's name. One rule for every tool result, fact, record and the
/// report's check ([`CaseNames::known`]); the run's folder keeps its prefix as a path only.
#[derive(Clone, Debug)]
pub struct CaseNames {
    /// The run's cases directory.
    root: PathBuf,
    /// The session's key: its case folders' prefix.
    key: String,
    /// The session's registry.
    holdings: Holdings,
}

impl CaseNames {
    /// The case folder `folder_name` of the run's cases directory as the session names it, and whether the session
    /// made it.
    pub fn of_folder(&self, folder_name: &str) -> (String, bool) {
        match folder_name.strip_prefix(&format!("{}-", self.key)) {
            Some(own) => (own.to_string(), true),
            None => (folder_name.to_string(), false),
        }
    }

    /// The name of the case that a tool's `case` argument names (a folder of the workspace, its bare name, or a case
    /// folder of the run), for results: the argument's last component when it names neither.
    pub fn of_argument(&self, workspace: &Path, case: &Path) -> String {
        let path = if case.is_absolute() { case.to_path_buf() } else { workspace.join(case) };
        let bare = workspace.join(WORKSPACE_CASES).join(case);
        let path = if !path.exists() && case.components().count() == 1 && bare.is_dir() { bare } else { path };
        let path = path.canonicalize().unwrap_or(path);
        let name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        let root = self.root.canonicalize().unwrap_or_else(|_| self.root.clone());
        if !path.starts_with(workspace) && path.parent() == Some(root.as_path()) { self.of_folder(&name).0 } else { name }
    }

    /// Every name by which the session's records may name one of its cases: the registry's cases (held or retired), the
    /// session's own case folders of the run (by their names without the prefix), and the other sessions' case folders
    /// (by their folder names, as the session holds them).
    pub fn known(&self) -> Result<std::collections::BTreeSet<String>, String> {
        let mut names: std::collections::BTreeSet<String> = self.holdings.all()?.into_iter().map(|c| c.name).collect();
        let prefix = format!("{}-", self.key);
        names.extend(std::fs::read_dir(&self.root).into_iter().flatten().flatten().filter_map(|e| e.file_name().to_str().and_then(|n| n.strip_prefix(&prefix)).map(str::to_string))
            .filter(|n| !n.ends_with(case::STAGED_SUFFIX)));
        Ok(names)
    }
}

impl<D: Clone> CaseSet<D> {
    pub fn new(settings: CasesRequest, workload: WorkloadFolder, root: PathBuf, key: String, files: StepFiles, machine: RunContext, sessions: u64) -> Self {
        CaseSet { settings, workload, root, key, files, machine, prepared: BTreeMap::new(), sessions: sessions.max(1), continued: Default::default() }
    }

    /// The subject's own case folder `name` of the run's cases directory (`<key>-<name>`), whatever its state.
    pub fn own_folder_name(&self, folder: &Path) -> Option<String> {
        folder.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_prefix(&format!("{}-", self.key))).filter(|n| !n.ends_with(case::STAGED_SUFFIX)).map(str::to_string)
    }

    /// Whether the session is the step (`generalize`); otherwise the cases are the author's information.
    pub fn is_step(&self) -> bool {
        self.settings.generalize
    }

    /// The run's cases directory.
    pub fn cases_root(&self) -> &Path {
        &self.root
    }

    /// The subject's key: its case folders' prefix (`<key>-`) and its prepared directory in a case.
    pub fn key(&self) -> &str {
        &self.key
    }

    /// GenDB's case folder of the subject's own case `name`.
    pub fn case_dir(&self, name: &str) -> PathBuf {
        self.root.join(format!("{}-{name}", self.key))
    }

    /// The run's data profiles of its given data (`<run>/generalization/profiles`, beside the cases' directory).
    pub fn profiles_dir(&self) -> PathBuf {
        self.root.parent().unwrap_or(&self.root).join(PROFILES_DIRECTORY)
    }

    /// How this subject names the run's cases ([`CaseNames`]).
    pub fn names(&self) -> CaseNames {
        CaseNames { root: self.root.clone(), key: self.key.clone(), holdings: self.files.holdings() }
    }

    /// Every name by which this subject's records may name one of its cases ([`CaseNames::known`]).
    pub fn case_names(&self) -> Result<std::collections::BTreeSet<String>, AdmissionError> {
        self.names().known().map_err(AdmissionError::tool)
    }

    /// The case `case` of a tool (module documentation): a folder of the author's workspace is the subject's own case
    /// (GenDB's folder [`CaseSet::case_dir`]); a folder of the run's cases directory is that case (the subject's own,
    /// named without its prefix, or another session's, named by its folder). Names are letters, digits, `_` and `-`.
    pub fn named(&self, workspace: &Path, case: Option<&Path>) -> Result<(NamedCase, Option<PathBuf>), AdmissionError> {
        let case = case.ok_or_else(|| AdmissionError::missing_input("case names a case folder in your workspace, or a case of the run by its GenDB folder (CURRENT FACTS, Cases)"))?;
        let path = if case.is_absolute() { case.to_path_buf() } else { workspace.join(case) };
        // A bare name of a case folder in the workspace names `cases/<name>`.
        let bare = workspace.join(WORKSPACE_CASES).join(case);
        let path = if !path.exists() && case.components().count() == 1 && bare.is_dir() { bare } else { path };
        let path = path.canonicalize().map_err(|_| self.no_such_case(workspace, case))?;
        let root = self.root.canonicalize().unwrap_or_else(|_| self.root.clone());
        let name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') || !path.is_dir() {
            return Err(AdmissionError::missing_input(format!("case {}: a folder whose name is letters, digits, _ and -", case.display())));
        }
        if path.starts_with(workspace) {
            return Ok((NamedCase { name: name.clone(), folder: self.case_dir(&name), own: true }, Some(path)));
        }
        if path.parent() == Some(root.as_path()) {
            return Ok((self.run_case(&name), None));
        }
        Err(AdmissionError::missing_input(format!("case {}: a folder inside your workspace, or a case folder of the run ({})", case.display(), self.root.display())))
    }

    /// The refusal of a `case` argument that names no folder: how a case is named, and the session's case folders (its
    /// own in the workspace, and the run's).
    fn no_such_case(&self, workspace: &Path, case: &Path) -> AdmissionError {
        let folders = |dir: &Path, keep: &dyn Fn(&Path) -> bool| -> Vec<PathBuf> {
            let mut found: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir() && keep(p)).collect();
            found.sort();
            found
        };
        let listed = |paths: Vec<String>| if paths.is_empty() { "none".to_string() } else { paths.join(", ") };
        let own = folders(&workspace.join(WORKSPACE_CASES), &|_| true).iter().filter_map(|p| p.file_name().map(|n| format!("{WORKSPACE_CASES}/{}", n.to_string_lossy()))).collect();
        let run = folders(&self.root, &|p| p.join(case::CASE_FILE).is_file()).iter().map(|p| p.display().to_string()).collect();
        let message = crate::prompts::assembly::message(crate::prompts::texts::MSG_CASE_NOT_FOUND, &[("<argument>", &case.display().to_string()), ("<list>", &listed(own))]);
        AdmissionError::missing_input(format!("{message} The run's case folders: {}.", listed(run)))
    }

    /// The case folder `name` of the run's cases directory as this subject names it: its own (`<key>-<name>`, named
    /// `<name>`), or another session's (named by its folder).
    fn run_case(&self, name: &str) -> NamedCase {
        let (named, own) = self.names().of_folder(name);
        NamedCase { name: named, folder: self.root.join(name), own }
    }

    /// The case folder `folder` given to the operator's command (`gendb case add|retire`): a folder of the run's cases
    /// directory, named as [`CaseSet::named`] names it.
    pub fn named_folder(&self, folder: &Path) -> Result<NamedCase, AdmissionError> {
        let path = folder.canonicalize().map_err(|e| AdmissionError::missing_input(format!("case {}: {e}", folder.display())))?;
        let root = self.root.canonicalize().unwrap_or_else(|_| self.root.clone());
        let name = path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        if path.parent() != Some(root.as_path()) || !path.join(case::CASE_FILE).is_file() {
            return Err(AdmissionError::missing_input(format!("case {}: a case folder of the run ({}): build and check it there first (gendb case build|check)", folder.display(), self.root.display())));
        }
        Ok(self.run_case(&name))
    }

    /// The cases the subject holds now; an unreadable registry is a tool failure.
    pub fn held(&self) -> Result<Vec<HeldCase>, AdmissionError> {
        self.files.holdings().held().map_err(AdmissionError::tool)
    }

    pub fn holds(&self, name: &str) -> Result<bool, AdmissionError> {
        Ok(self.held()?.iter().any(|c| c.name == name))
    }

    /// The step run's directory (the cases' directory is its `generalization/cases`).
    pub fn run_dir(&self) -> PathBuf {
        self.root.parent().and_then(Path::parent).unwrap_or(&self.root).to_path_buf()
    }

    /// The subject directories of the run that exist: the workload storage session, then the query sessions
    /// (`<run>/queries/*`, in name order), then the engine (`<run>/engine`, when it has the step's records).
    pub fn session_dirs(&self) -> Vec<PathBuf> {
        let run = self.run_dir();
        let mut queries: Vec<PathBuf> = std::fs::read_dir(run.join("queries")).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
        queries.sort();
        let engine = Some(run.join(ENGINE_SUBJECT_DIRECTORY)).filter(|engine| StepFiles::of(engine).dir().is_dir());
        std::iter::once(storage_session_directory(&run)).filter(|p| p.is_dir()).chain(queries).chain(engine).collect()
    }

    /// A session's name in facts and results: its directory relative to the run (`queries/query-0003`,
    /// `workload-storage/session`).
    pub fn session_name(&self, session: &Path) -> String {
        session.strip_prefix(self.run_dir()).unwrap_or(session).display().to_string()
    }

    /// The session directories of the run whose registry holds the case folder `folder` now (this subject's included).
    pub fn holders(&self, folder: &Path) -> Vec<PathBuf> {
        self.session_dirs().into_iter().filter(|session| StepFiles::of(session).holdings().held().unwrap_or_default().iter().any(|c| c.folder == folder)).collect()
    }

    /// The case's prepared directory that every holder shares, and this subject's own directory there.
    pub fn prepared_dir(folder: &Path) -> PathBuf {
        folder.join(PREPARED_DIRECTORY)
    }

    pub fn own_prepared(&self, folder: &Path) -> PathBuf {
        Self::prepared_dir(folder).join(&self.key)
    }

    /// Hold the case `name` (folder `folder`) with its prepared `dataset`.
    pub fn hold(&mut self, name: &str, folder: &Path, dataset: D) -> Result<(), AdmissionError> {
        self.count(name, folder)?;
        self.set_prepared(name, dataset);
        Ok(())
    }

    /// Count the case `name` (folder `folder`) for the subject from now on (module documentation): its registry entry,
    /// unless it holds the case already.
    pub fn count(&self, name: &str, folder: &Path) -> Result<(), AdmissionError> {
        let entry = HeldCase::new(name, folder);
        self.files.holdings().update(|cases| {
            if !cases.iter().any(|c| c.name == entry.name && c.retired.is_none()) {
                cases.push(entry);
            }
            Ok(())
        })
        .map_err(AdmissionError::tool)
    }

    /// The held case `name` prepared in this process as `dataset`.
    pub fn set_prepared(&mut self, name: &str, dataset: D) {
        self.prepared.insert(name.to_string(), dataset);
    }

    /// Whether this subject has its own prepared request at the held case folder `folder` (its data prepared for it).
    pub fn is_prepared(&self, folder: &Path) -> bool {
        self.own_prepared(folder).join(PREPARED_REQUEST).is_file()
    }

    /// The subject's own case folders of the run that a check at the case size admitted and that it does not count yet
    /// (an earlier session's cases copied in by `case_continue`, or a check whose count a stopped run lost), by name; a
    /// retired case is not among them.
    pub fn admitted_uncounted(&self) -> Result<Vec<(String, PathBuf)>, AdmissionError> {
        let held = self.held()?;
        let mut found = vec![];
        for entry in std::fs::read_dir(&self.root).into_iter().flatten().flatten() {
            let folder = entry.path();
            let Some(name) = self.own_folder_name(&folder) else { continue };
            let admitted = Case::open(&folder).is_ok_and(|c| c.retired().is_none() && read_json::<Value>(&check_file(&c, CASE_SCALE)).is_ok_and(|r| r["status"] == "admitted"));
            if admitted && !held.iter().any(|c| c.name == name) {
                found.push((name, folder));
            }
        }
        found.sort();
        Ok(found)
    }

    /// Record that a rebuild under its name replaced the counted case `name` (module documentation): its registry entry
    /// becomes `<name>~<n>` (folder `archive`, the replaced build's records; retired with the reason `kind` gives), each
    /// recorded version's measurement there (`StepFiles::measurement` under each of `versions`, the versions' records:
    /// its record and its evidence) and the noise measured there renamed with it. Returns what was renamed.
    pub fn record_replaced(&mut self, versions: &[PathBuf], name: &str, n: u32, kind: case::StagedKind, archive: &Path) -> Result<Value, AdmissionError> {
        let replaced = format!("{name}~{n}");
        let mut moved = vec![];
        for records in versions {
            let (dir, to) = (StepFiles::measurement(records, name), StepFiles::measurement(records, &replaced));
            for (from, to) in [(dir.with_extension("json"), to.with_extension("json")), (dir, to)] {
                if from.exists() {
                    std::fs::rename(&from, &to).map_err(|e| AdmissionError::tool(format!("{}: {e}", from.display())))?;
                    moved.push(json!(to));
                }
            }
        }
        let mut noise: Value = read_json(&self.files.noise()).unwrap_or(Value::Null);
        let mut renamed_noise = 0;
        for list in ["datasets", "unmeasured", "failed"] {
            for dataset in noise[list].as_array_mut().into_iter().flatten().filter(|d| d["name"] == json!(name) && d["given"] == false) {
                dataset["name"] = json!(replaced);
                renamed_noise += 1;
            }
        }
        if renamed_noise > 0 {
            write_json_atomic(&self.files.noise(), &noise).map_err(AdmissionError::tool)?;
        }
        let retirement = json!({"at_unix_ms":now_unix_ms(),"reason":format!("replaced: rebuilt under the same name, {}; the rebuild counts as {name}", kind.words()),"replaced_by":name,"kind":kind});
        self.files
            .holdings()
            .update(|cases| {
                if let Some(case) = cases.iter_mut().find(|c| c.name == name && c.retired.is_none()) {
                    case.name = replaced.clone();
                    case.folder = archive.to_path_buf();
                    case.retired = Some(retirement.clone());
                }
                Ok(())
            })
            .map_err(AdmissionError::tool)?;
        self.prepared.remove(name);
        Ok(json!({"replaced_as":replaced,"archive":archive,"measurements_moved":moved,"noise_datasets_renamed":renamed_noise}))
    }

    /// The prepared data of the held case `name`: prepared in this process, or prepared again by `subject` from its
    /// recorded request (a resumed controller; the statement check runs again). Refused by name when its prepared data
    /// was released after the run (`case_release`).
    pub fn dataset<S: Subject<Dataset = D>>(&mut self, subject: &S, bench: &mut Workbench, name: &str) -> Result<D, AdmissionError> {
        if let Some(prepared) = self.prepared.get(name) {
            return Ok(prepared.clone());
        }
        let held = self.held()?.into_iter().find(|c| c.name == name).ok_or_else(|| AdmissionError::missing_input(format!("{name} is not a case this session holds (case_add)")))?;
        super::case_release::refuse_released(name, &held.folder, &self.own_prepared(&held.folder).join(PREPARED_REQUEST))?;
        if !self.is_prepared(&held.folder) {
            return Err(AdmissionError::refusal(format!("case_not_prepared: {name} counts, but its data was never prepared for your code (its preparation failed, CURRENT FACTS, Cases): case_add prepares it")));
        }
        let dataset = subject.reopen_dataset(bench, &Self::prepared_dir(&held.folder))?;
        self.prepared.insert(name.to_string(), dataset.clone());
        Ok(dataset)
    }

    /// End the subject's hold of the case `name` (folder `folder`): its own prepared request removed, its entry marked
    /// retired (it leaves the score; its records stay). Returns what was removed, with its allocated bytes freed.
    pub fn end_hold(&mut self, name: &str, folder: &Path, reason: &str) -> Result<Value, AdmissionError> {
        let own = self.own_prepared(folder);
        let freed = remove_tree(&own).map_err(AdmissionError::tool)?;
        self.prepared.remove(name);
        let retirement = json!({"at_unix_ms":now_unix_ms(),"reason":reason});
        self.files
            .holdings()
            .update(|cases| {
                if let Some(case) = cases.iter_mut().find(|c| c.name == name && c.retired.is_none()) {
                    case.retired = Some(retirement);
                }
                Ok(())
            })
            .map_err(AdmissionError::tool)?;
        Ok(json!({"hold_ended":name,"prepared_removed":own,"freed_bytes":freed}))
    }

    /// Retire the case folder `folder` that no session holds any more (module documentation): every storage asset at
    /// its capture released by `subject`, its prepared data removed, the folder retired. Returns what was released and
    /// removed, with `freed_bytes`: every byte freed (the prepared data's and, by the retirement, the data's and the
    /// stores' allocated blocks that are gone, after the assets' release, so that a capture file whose hard link the
    /// release removed counts once; and the library bytes each released asset freed).
    pub fn retire_unheld<S: Subject<Dataset = D>>(&mut self, subject: &S, folder: &Path, reason: &str) -> Result<Value, AdmissionError> {
        let prepared = Self::prepared_dir(folder);
        let released = subject.release(&prepared, reason)?;
        let prepared_freed = remove_tree(&prepared).map_err(AdmissionError::tool)?;
        let case = Case::open(folder).map_err(refused)?;
        let retirement = case::retire(&case, reason).map_err(refused)?;
        let assets_freed: u64 = released.as_array().into_iter().flatten().filter_map(|a| a["freed_bytes"].as_u64()).sum();
        let freed = prepared_freed + retirement["freed_bytes"].as_u64().unwrap_or(0) + assets_freed;
        Ok(json!({"released_assets":released,"prepared_removed":prepared,"prepared_freed_bytes":prepared_freed,"retirement":retirement,"freed_bytes":freed}))
    }

    /// At the close of the subject's session (module documentation, release at close): every case folder of the run that
    /// the subject made or held and that no other open session holds gives back its prepared data. Each folder is
    /// released under its use lock taken exclusively ([`use_lock`]), after the holders are read under it; `subject`
    /// releases the storage assets at its capture. One row per folder that had something to release: released, with
    /// the bytes freed, or kept, with the open sessions that hold it, or the error that left it as it was.
    pub fn release_at_close<S: Subject<Dataset = D>>(&self, subject: &S, reason: &str) -> Vec<Value> {
        self.release_unheld(|prepared| subject.release(prepared, reason))
    }

    /// [`CaseSet::release_at_close`] with `release_assets` releasing the storage assets at the capture under a case's
    /// prepared directory.
    fn release_unheld(&self, release_assets: impl Fn(&Path) -> Result<Value, AdmissionError>) -> Vec<Value> {
        let me = canonical(&self.files.subject_dir());
        let mut folders: Vec<PathBuf> = std::fs::read_dir(&self.root).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir() && self.own_folder_name(p).is_some()).collect();
        folders.extend(self.files.holdings().all().unwrap_or_default().into_iter().map(|c| c.folder));
        folders.sort();
        folders.dedup();
        let mut rows = vec![];
        for folder in folders {
            let prepared = Self::prepared_dir(&folder);
            let stores = folder.join(case::STORES_DIRECTORY);
            if !folder.join(case::CASE_FILE).is_file() || !(prepared.exists() || stores.exists() || case::staged_dir(&folder).exists()) {
                continue;
            }
            let name = self.names().of_folder(&folder.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default()).0;
            let row = (|| -> Result<Value, String> {
                let _exclusive = use_lock(&self.root, &folder, libc::LOCK_EX)?;
                let open: Vec<String> = self.holders(&folder).into_iter().filter(|s| canonical(s) != me && session_open(s)).map(|s| self.session_name(&s)).collect();
                if !open.is_empty() {
                    return Ok(json!({"case":name,"folder":folder,"status":"kept","held_by_open_sessions":open}));
                }
                let released = release_assets(&prepared).map_err(|e| e.to_string())?;
                let prepared_freed = remove_tree(&prepared)?;
                let stores_freed = case::remove_stores(&folder) + case::remove_staged(&folder);
                let assets_freed: u64 = released.as_array().into_iter().flatten().filter_map(|a| a["freed_bytes"].as_u64()).sum();
                Ok(json!({"case":name,"folder":folder,"status":"released","released_assets":released,"prepared_freed_bytes":prepared_freed,"stores_freed_bytes":stores_freed,
                    "freed_bytes":prepared_freed + stores_freed + assets_freed}))
            })();
            rows.push(row.unwrap_or_else(|error| json!({"case":name,"folder":folder,"status":"failed","error":error})));
        }
        rows
    }

    /// This set without its prepared datasets: what a case job that runs on a thread of its own reads (the names, files,
    /// limits, disk and machine; `case_tools::part`).
    pub fn without_datasets(&self) -> CaseSet<()> {
        CaseSet { settings: self.settings.clone(), workload: self.workload.clone(), root: self.root.clone(), key: self.key.clone(), files: self.files.clone(),
            machine: self.machine.clone(), prepared: BTreeMap::new(), sessions: self.sessions, continued: self.continued.clone() }
    }

    /// Where this session's case checks run Umbra (`workload_folder::case::admission::UmbraStore::of_session`).
    pub fn umbra_store(&self) -> UmbraStore {
        UmbraStore::of_session(&self.root, &self.key, self.sessions, self.settings.data_bytes)
    }

    /// The machine of a case's check or request in work folder `work`.
    pub fn context(&self, work: &Path) -> RunContext {
        RunContext { work: work.to_path_buf(), ..self.machine.clone() }
    }

    /// The DuckDB helpers under the run's host leases.
    pub fn helper(&self) -> Result<DuckdbHelper, AdmissionError> {
        DuckdbHelper::from_environment(Some(self.machine.host_locks.clone())).map_err(|e| AdmissionError::tool(e.to_string()))
    }

    /// The subject's share of the cases' disk (`workload_folder::case::disk`): its case folders' prefix, the run's
    /// sessions with cases, and the cases it holds.
    pub fn share(&self) -> DiskShare {
        DiskShare { key: self.key.clone(), sessions: self.sessions, held: self.held().unwrap_or_default().into_iter().map(|c| c.folder).collect() }
    }

    /// The share a write into the case folder `folder` is checked against: the subject's for a folder it made; none
    /// (the run's limit) for another session's.
    pub fn share_for(&self, folder: &Path) -> Option<DiskShare> {
        folder.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(&format!("{}-", self.key))).then(|| self.share())
    }

    /// The cases' disk rule before a step that writes `estimate` bytes of `what` into the case folder `folder`
    /// (`workload_folder::case::disk::check_room`; with `sizing` a refusal names the largest data size of the case that
    /// fits); the disk as it stands, or the refusal.
    pub fn check_disk(&self, folder: &Path, what: &str, estimate: u64, sizing: Option<&Sizing>) -> Result<Value, AdmissionError> {
        case::disk::check_room(&self.root, self.settings.disk_bytes, self.share_for(folder).as_ref(), what, estimate, sizing).map(|d| d.view()).map_err(refused)
    }

    /// The limits and disk use as facts and records show them.
    pub fn limits_view(&self) -> Value {
        json!({"data_bytes":self.settings.data_bytes,"disk_bytes":self.settings.disk_bytes,"call_limit_seconds":self.settings.call_limit_seconds,
            "workers":self.workload.settings.threads()})
    }

    /// The cases' disk: the run's use against the limit, the subject's own use against its share (and the room), the
    /// recorded assets.
    pub fn disk_view(&self) -> Value {
        let mut view = DiskUse::of(&self.root, self.settings.disk_bytes, Some(&self.share())).view();
        view["cases_root"] = json!(self.root);
        view["sessions"] = json!(self.sessions);
        view["assets_bytes"] = json!(case::assets::recorded_bytes(&self.root));
        view["assets_record"] = json!(case::assets::record_file(&self.root));
        view
    }

    /// The subject's statement names (the workload folder's queries).
    fn statement_names(&self) -> Vec<String> {
        self.workload.queries.iter().map(|q| q.name.clone()).collect()
    }

    /// A check record's cells of the subject's statements.
    fn own_cells(&self, check: &Value) -> Value {
        let names = self.statement_names();
        json!(check_view(check)["cells"].as_array().into_iter().flatten().filter(|c| c["query"].as_str().is_some_and(|q| names.iter().any(|n| n == q))).cloned().collect::<Vec<_>>())
    }

    /// What a case tool's result says of a case: its name as this subject names it ([`CaseNames`]), its folder, note,
    /// sizes, generator measurements and disk use.
    pub fn case_view(&self, case: &Case) -> Value {
        let build: Value = read_json(&case.root.join(BUILD_FILE)).unwrap_or(Value::Null);
        json!({"name":self.names().of_folder(&case.name()).0,"folder":case.root,"note":case.definition.note,"data_bytes":build["data_bytes"],"generator":build["measured"],
            "disk":self.disk_view(),"limits":{"data_bytes":self.settings.data_bytes}})
    }

    /// Every case folder of the run that the subject does not hold (`held` names the held folders), with its state:
    /// the subject's own (named without the prefix) and other sessions' (named by their folders, with the note, the
    /// statements and, for the subject's statements, the baselines per cell), and which sessions hold it.
    pub fn run_cases(&self, held: &[PathBuf]) -> Vec<Value> {
        let mut cases = vec![];
        let mut folders: Vec<PathBuf> = std::fs::read_dir(&self.root).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.join(case::CASE_FILE).is_file()).collect();
        folders.sort();
        for root in folders {
            // A staged rebuild is no case of the run (module documentation).
            if held.contains(&root) || root.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.ends_with(case::STAGED_SUFFIX)) {
                continue;
            }
            let folder_name = root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
            let own = folder_name.strip_prefix(&format!("{}-", self.key)).map(str::to_string);
            let status = |file: &str| read_json::<Value>(&root.join(file)).ok();
            let check = status("check-case.json").unwrap_or(Value::Null);
            let holders: Vec<String> = self.holders(&root).iter().map(|s| self.session_name(s)).collect();
            let mut view = json!({"name":own.clone().unwrap_or(folder_name),"own":own.is_some(),"folder":root,"trial":status(case::DETERMINISM_FILE).map(|d| d["status"].clone()),
                "built":root.join(BUILD_FILE).is_file(),"check_trial":status("check-trial.json").map(|c| c["status"].clone()),"check_case":check["status"],
                "released":root.join(RELEASED_FILE).is_file(),"retired":root.join(case::RETIRED_FILE).is_file(),"held_by":holders});
            if own.is_none() {
                let note = Case::open(&root).ok().map(|c| c.definition.note);
                view["note"] = json!(note);
                view["statements"] = check["facts"]["statements"].clone();
                view["cells"] = self.own_cells(&check);
            }
            cases.push(view);
        }
        cases
    }

    /// A held case as the facts show it: its folder, note, size, rows, generator measurements, the baselines per cell of
    /// the subject's statements, `timings` (each version's measurement on it, by version number), and its data profile's
    /// file (`profiles`).
    pub fn held_view(&self, held: &HeldCase, timings: serde_json::Map<String, Value>) -> Value {
        let case = Case::open(&held.folder).ok();
        let build: Value = read_json(&held.folder.join(BUILD_FILE)).unwrap_or(Value::Null);
        let check: Value = case.as_ref().and_then(|c| read_json(&check_file(c, CASE_SCALE)).ok()).unwrap_or(Value::Null);
        let profile = Some(held.folder.join(PROFILE_FILE)).filter(|file| file.is_file());
        json!({"name":held.name,"folder":held.folder,"note":case.map(|c| c.definition.note),"data_bytes":build["data_bytes"],"rows":build["statistics"]["tables"],
            "generator":build["measured"],"cells":self.own_cells(&check),"timings":timings,"added_unix_ms":held.added_unix_ms,"released":held.folder.join(RELEASED_FILE).is_file(),
            "data_profile":profile,"prepared":self.is_prepared(&held.folder)})
    }
}

/// The use lock of the case folder `folder` of the cases' directory `cases_root` (module documentation, release at
/// close), taken with `operation` (`LOCK_SH` while a session counts and prepares the case, `LOCK_EX` while a closing
/// session releases it): a file `<case name>.lock` in `case-use/` beside the cases' directory, so no listing of the
/// cases sees it.
pub(crate) fn use_lock(cases_root: &Path, folder: &Path, operation: libc::c_int) -> Result<FileLock, String> {
    let dir = cases_root.parent().unwrap_or(cases_root).join(USE_LOCKS_DIRECTORY);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let name = folder.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    let file = dir.join(format!("{name}.lock"));
    let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    FileLock::acquire(lock, operation).map_err(|e| format!("{}: {e}", file.display()))
}

/// Whether the session in `session` is open: its ledger records no close (a session that has not started holds no
/// case; a subject without a ledger of its own, the engine, counts as open).
fn session_open(session: &Path) -> bool {
    read_json::<Value>(&session.join("ledger.json")).map_or(true, |ledger| ledger.get("closed").is_none_or(Value::is_null))
}

/// `path` canonical where it exists (two names of one session directory compare equal).
fn canonical(path: &Path) -> PathBuf {
    path.canonicalize().unwrap_or_else(|_| path.to_path_buf())
}

/// Remove the prepared tree `dir` (absent: nothing): its directories are made writable first, since the statement
/// checks' frozen crates under it are sealed read-only; no file's mode is changed (a file may be a hard link of a
/// library asset), and symbolic links are removed, never followed. Returns the tree's allocated bytes that are gone
/// (`workload_folder::case::sandbox::disk_use` before less after, the measure of the cases' disk; a file whose other
/// hard link stays elsewhere is counted as the disk rule counts it).
pub(crate) fn remove_tree(dir: &Path) -> Result<u64, String> {
    use std::os::unix::fs::PermissionsExt;
    let before = case::sandbox::disk_use(dir).0;
    let mut pending = vec![dir.to_path_buf()];
    while let Some(next) = pending.pop() {
        let Ok(meta) = std::fs::symlink_metadata(&next) else { continue };
        if !meta.is_dir() {
            continue;
        }
        std::fs::set_permissions(&next, std::fs::Permissions::from_mode(meta.permissions().mode() | 0o700)).map_err(|e| format!("{}: {e}", next.display()))?;
        for entry in std::fs::read_dir(&next).map_err(|e| format!("{}: {e}", next.display()))?.flatten() {
            pending.push(entry.path());
        }
    }
    match std::fs::remove_dir_all(dir) {
        Err(error) if error.kind() != std::io::ErrorKind::NotFound => Err(format!("{}: {error}", dir.display())),
        _ => Ok(before.saturating_sub(case::sandbox::disk_use(dir).0)),
    }
}

/// The check record's view in facts and results: status, refusals, DuckDB's and Umbra's times and the target per cell
/// (ns), the answers' sizes, the validation, Umbra's state and its server's crashes, the generator's measurements, every
/// fact's outcome and the phases' times.
pub fn check_view(record: &Value) -> Value {
    let ns = |ms: &Value| ms.as_f64().map(|ms| (ms * 1e6).round() as u64);
    let cells: Vec<Value> = record["cells"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|c| json!({"query":c["query"],"binding":c["binding"],"workers":c["threads"].as_str().and_then(|t| t.parse::<u64>().ok()),"duckdb_ns":ns(&c["duckdb_ms"]),"umbra_ns":ns(&c["umbra_ms"]),
            "umbra_status":c["umbra_status"],"target_ns":ns(&c["target_ms"])}))
        .collect();
    json!({"status":record["status"],"refusals":record["refusals"],"cells":cells,"answers":record["facts"]["answers"]["answers"],"constraints":record["facts"]["constraints"],
        "size":record["facts"]["size"],"umbra":record["umbra"]["status"],"umbra_crashes":record["umbra"]["crashes"],"generator":record["generator"],"facts_checked":record["facts_checked"],"phases":record["phases"],
        "record":record["folder"].as_str().map(|f| Path::new(f).join(format!("check-{}.json", record["scale"].as_str().unwrap_or_default())))})
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(name: &str) -> HeldCase {
        HeldCase { name: name.into(), folder: PathBuf::from("/c").join(name), added_unix_ms: 1, retired: None }
    }

    /// The registry starts empty, keeps its order, and a retired case is no member any more (its entry stays); an
    /// entry writes the four fields of format 1 only.
    #[test]
    fn the_registry_lists_its_held_cases() {
        let dir = crate::controller::test_support::scratch_root("case-registry");
        let holdings = Holdings::at(&dir);
        assert!(holdings.held().unwrap().is_empty());
        holdings
            .update(|r| {
                r.extend([case("skew"), case("dense")]);
                Ok(())
            })
            .unwrap();
        assert_eq!(holdings.held().unwrap().iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["skew", "dense"]);
        holdings
            .update(|r| {
                r[0].retired = Some(json!({"at_unix_ms": 2, "reason": "disk", "released": false}));
                Ok(())
            })
            .unwrap();
        assert_eq!(holdings.held().unwrap().iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["dense"]);
        assert_eq!(holdings.all().unwrap().len(), 2, "a retired case keeps its entry");
        let written: Value = read_json(&holdings.file()).unwrap();
        assert_eq!((written["format_version"].as_u64(), written["cases"][1]["name"].as_str()), (Some(1), Some("dense")));
        let template = serde_json::to_value(HeldCase { added_unix_ms: 7, ..HeldCase::new("bursts", Path::new("/run/generalization/cases/q18-bursts")) }).unwrap();
        assert_eq!(template, json!({"name":"bursts","folder":"/run/generalization/cases/q18-bursts","added_unix_ms":7}));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A tool names an own case by its workspace folder or its GenDB folder, and another session's case by its GenDB
    /// folder; the run's cases are listed with the sessions that hold them, whichever session's registry it is.
    #[test]
    fn the_run_shares_its_cases_between_sessions() {
        let run = crate::controller::test_support::scratch_root("case-set-run");
        std::fs::create_dir_all(&run).unwrap();
        let run = run.canonicalize().unwrap();
        let folder = run.join("workload");
        std::fs::create_dir_all(folder.join("queries")).unwrap();
        std::fs::write(folder.join("schema.sql"), "CREATE TABLE t (\n    id integer NOT NULL\n);\n").unwrap();
        std::fs::write(folder.join("queries/Q1.sql"), "SELECT id FROM t;\n").unwrap();
        let workload = WorkloadFolder::read(&folder, crate::workload_folder::settings::Settings::default()).unwrap();
        let root = run.join(CASES_DIRECTORY);
        for name in ["q1-skew", "workload-storage-wide"] {
            std::fs::create_dir_all(root.join(name)).unwrap();
            std::fs::write(root.join(name).join(case::CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
        }
        let session = run.join("queries/query-0000");
        let storage = storage_session_directory(&run);
        let workspace = session.join("author");
        std::fs::create_dir_all(workspace.join("cases/skew")).unwrap();
        std::fs::create_dir_all(&storage).unwrap();
        let settings = CasesRequest { workload: folder.clone(), data_bytes: 10, disk_bytes: 100, call_limit_seconds: 60, generalize: true, sessions: None, workers: None };
        let machine = RunContext { work: session.clone(), host_locks: crate::query::host_locks::HostLocks { activity_lock: run.join("a"), build_lock: run.join("b"), race_lock: run.join("r") },
            author_executable: "claude".into() };
        let cases: CaseSet<()> = CaseSet::new(settings, workload, root.clone(), "q1".into(), StepFiles::of(&session), machine, 2);
        let own = NamedCase { name: "skew".into(), folder: root.join("q1-skew"), own: true };
        assert_eq!(cases.named(&workspace, Some(Path::new("cases/skew"))).unwrap(), (own.clone(), Some(workspace.join("cases/skew"))));
        assert_eq!(cases.named(&workspace, Some(&root.join("q1-skew"))).unwrap(), (own.clone(), None));
        let other = NamedCase { name: "workload-storage-wide".into(), folder: root.join("workload-storage-wide"), own: false };
        assert_eq!(cases.named(&workspace, Some(&root.join("workload-storage-wide"))).unwrap(), (other.clone(), None));
        assert!(cases.named(&workspace, Some(&run)).is_err(), "neither the workspace nor the run's cases");
        // A bare name of a case folder names `cases/<name>`; a name of no folder is refused
        // with the way to name a case and the case folders.
        assert_eq!(cases.named(&workspace, Some(Path::new("skew"))).unwrap(), (own.clone(), Some(workspace.join("cases/skew"))));
        let missing = cases.named(&workspace, Some(Path::new("nothing"))).unwrap_err().message;
        assert!(missing.starts_with("no case at `nothing`. Name a case by its folder path in your workspace: `cases/<name>`. Your case folders: cases/skew.")
            && missing.contains(&format!("The run's case folders: {}, {}.", root.join("q1-skew").display(), root.join("workload-storage-wide").display())), "{missing}");
        StepFiles::of(&storage).holdings().update(|c| { c.push(HeldCase::new("wide", &other.folder)); Ok(()) }).unwrap();
        assert_eq!(cases.holders(&other.folder), vec![storage.clone()]);
        assert_eq!(cases.session_dirs(), vec![storage.clone(), session.clone()]);
        // One name per case: the session's own folder by its name without the prefix, from
        // any argument form; another session's by its folder; a case view names the case so.
        let names = cases.names();
        for argument in [PathBuf::from("cases/skew"), PathBuf::from("skew"), root.join("q1-skew")] {
            assert_eq!(names.of_argument(&workspace, &argument), "skew", "{}", argument.display());
        }
        assert_eq!(names.of_argument(&workspace, &root.join("workload-storage-wide")), "workload-storage-wide");
        assert_eq!(names.of_folder("q1-skew"), ("skew".to_string(), true));
        assert!(names.known().unwrap().contains("skew") && !names.known().unwrap().contains("q1-skew"));
        let listed = cases.run_cases(&[]);
        assert_eq!(listed.iter().map(|c| (c["name"].as_str().unwrap(), c["own"].as_bool().unwrap())).collect::<Vec<_>>(), [("skew", true), ("workload-storage-wide", false)]);
        assert_eq!(listed[1]["held_by"], json!(["workload-storage/session"]));
        assert_eq!(cases.own_prepared(&other.folder), other.folder.join(PREPARED_DIRECTORY).join("q1"));
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// Release at close: the closing session's own case and a case it held that only closed sessions hold give
    /// back their prepared data, stores and staged rebuild (their data and records stay); a case it held that an open
    /// session holds too is kept; another session's case that it never held is not touched.
    #[test]
    fn a_closing_session_gives_back_the_cases_no_open_session_holds() {
        let run = crate::controller::test_support::scratch_root("case-set-release-at-close");
        std::fs::create_dir_all(&run).unwrap();
        let run = run.canonicalize().unwrap();
        let folder = run.join("workload");
        std::fs::create_dir_all(folder.join("queries")).unwrap();
        std::fs::write(folder.join("schema.sql"), "CREATE TABLE t (\n    id integer NOT NULL\n);\n").unwrap();
        std::fs::write(folder.join("queries/Q1.sql"), "SELECT id FROM t;\n").unwrap();
        let workload = WorkloadFolder::read(&folder, crate::workload_folder::settings::Settings::default()).unwrap();
        let root = run.join(CASES_DIRECTORY);
        for name in ["q1-own", "workload-storage-wide", "workload-storage-tall", "q2-other"] {
            let case = root.join(name);
            for dir in ["data/case", "prepared/capture", "stores/abc"] {
                std::fs::create_dir_all(case.join(dir)).unwrap();
                std::fs::write(case.join(dir).join("bytes"), vec![1u8; 4096]).unwrap();
            }
            std::fs::write(case.join(case::CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
        }
        std::fs::create_dir_all(case::staged_dir(&root.join("q1-own")).join("data")).unwrap();
        let (me, open, storage) = (run.join("queries/query-0000"), run.join("queries/query-0001"), storage_session_directory(&run));
        let hold = |session: &Path, cases: &[(&str, &str)]| {
            StepFiles::of(session).holdings().update(|held| { held.extend(cases.iter().map(|(name, folder)| HeldCase::new(name, &root.join(folder)))); Ok(()) }).unwrap();
        };
        hold(&me, &[("own", "q1-own"), ("workload-storage-wide", "workload-storage-wide"), ("workload-storage-tall", "workload-storage-tall")]);
        hold(&open, &[("workload-storage-wide", "workload-storage-wide"), ("other", "q2-other")]);
        hold(&storage, &[("tall", "workload-storage-tall")]);
        std::fs::write(storage.join("ledger.json"), r#"{"closed":{"reason":"storages_admitted"}}"#).unwrap();
        std::fs::write(open.join("ledger.json"), r#"{"closed":null}"#).unwrap();
        let settings = CasesRequest { workload: folder.clone(), data_bytes: 10, disk_bytes: 100, call_limit_seconds: 60, generalize: true, sessions: None, workers: None };
        let machine = RunContext { work: me.clone(), host_locks: crate::query::host_locks::HostLocks { activity_lock: run.join("a"), build_lock: run.join("b"), race_lock: run.join("r") },
            author_executable: "claude".into() };
        let cases: CaseSet<()> = CaseSet::new(settings, workload, root.clone(), "q1".into(), StepFiles::of(&me), machine, 2);
        let asked = std::sync::Mutex::new(vec![]);
        let rows = cases.release_unheld(|prepared| {
            asked.lock().unwrap().push(prepared.to_path_buf());
            Ok(json!([{"asset":"a","freed_bytes":7}]))
        });
        let status = |case: &str| rows.iter().find(|r| r["folder"] == json!(root.join(case))).map(|r| r["status"].as_str().unwrap_or_default().to_string());
        assert_eq!((status("q1-own"), status("workload-storage-tall"), status("workload-storage-wide"), status("q2-other")),
            (Some("released".into()), Some("released".into()), Some("kept".into()), None), "{rows:?}");
        assert_eq!(rows.iter().find(|r| r["status"] == "kept").unwrap()["held_by_open_sessions"], json!(["queries/query-0001"]));
        for released in ["q1-own", "workload-storage-tall"] {
            let case = root.join(released);
            assert!(!case.join("prepared").exists() && !case.join("stores").exists() && case.join("data/case/bytes").is_file() && case.join(case::CASE_FILE).is_file(), "{released}");
        }
        assert!(!case::staged_dir(&root.join("q1-own")).exists(), "the staged rebuild goes too");
        for kept in ["workload-storage-wide", "q2-other"] {
            assert!(root.join(kept).join("prepared/capture/bytes").is_file() && root.join(kept).join("stores").is_dir(), "{kept}");
        }
        let mut asked = asked.into_inner().unwrap();
        asked.sort();
        assert_eq!(asked, vec![root.join("q1-own/prepared"), root.join("workload-storage-tall/prepared")], "the assets released at the released cases' captures only");
        assert!(cases.release_unheld(|_| Ok(json!([]))).iter().all(|r| r["status"] == "kept"), "a second close finds only the kept case");
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// An own case that a check admitted is counted once (its entry before any preparation); a
    /// rebuild under its name that replaces it renames its entry to `<name>~<n>` (the archive, retired with the reason),
    /// each version's measurement there and the noise measured there, and the races of the replaced build are older than
    /// the new count; a staged rebuild's folder is no case of the run.
    #[test]
    fn a_counted_case_is_replaced_by_a_rebuild_under_its_name() {
        let run = crate::controller::test_support::scratch_root("case-set-replace");
        let folder_root = run.join("workload");
        std::fs::create_dir_all(folder_root.join("queries")).unwrap();
        std::fs::write(folder_root.join("schema.sql"), "CREATE TABLE t (\n    id integer NOT NULL\n);\n").unwrap();
        std::fs::write(folder_root.join("queries/Q1.sql"), "SELECT id FROM t;\n").unwrap();
        let workload = WorkloadFolder::read(&folder_root, crate::workload_folder::settings::Settings::default()).unwrap();
        let root = run.join(CASES_DIRECTORY);
        for (name, status) in [("q1-skew", "admitted"), ("q1-wide", "refused"), ("q1-skew~next", "admitted")] {
            std::fs::create_dir_all(root.join(name)).unwrap();
            std::fs::write(root.join(name).join(case::CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
            std::fs::write(root.join(name).join("check-case.json"), json!({"status":status}).to_string()).unwrap();
        }
        let session = run.join("queries/query-0000");
        std::fs::create_dir_all(&session).unwrap();
        let settings = CasesRequest { workload: folder_root.clone(), data_bytes: 10, disk_bytes: 100, call_limit_seconds: 60, generalize: true, sessions: None, workers: None };
        let machine = RunContext { work: session.clone(), host_locks: crate::query::host_locks::HostLocks { activity_lock: run.join("a"), build_lock: run.join("b"), race_lock: run.join("r") },
            author_executable: "claude".into() };
        let mut cases: CaseSet<()> = CaseSet::new(settings, workload, root.clone(), "q1".into(), StepFiles::of(&session), machine, 1);
        let uncounted = cases.admitted_uncounted().unwrap();
        assert_eq!(uncounted, vec![("skew".to_string(), root.join("q1-skew"))], "admitted, own, not staged");
        cases.count("skew", &root.join("q1-skew")).unwrap();
        cases.count("skew", &root.join("q1-skew")).unwrap();
        assert_eq!(cases.held().unwrap().len(), 1, "counted once");
        assert!(cases.admitted_uncounted().unwrap().is_empty() && !cases.is_prepared(&root.join("q1-skew")));
        assert!(cases.run_cases(&[]).iter().all(|c| c["name"] != "skew~next"), "a staged rebuild is no case of the run");
        // A version's measurement and the noise on the counted build.
        let version = session.join("iterations/0000");
        let measured = StepFiles::measurement(&version, "skew");
        std::fs::create_dir_all(&measured).unwrap();
        std::fs::write(measured.with_extension("json"), r#"{"status":"timed"}"#).unwrap();
        std::fs::create_dir_all(cases.files.dir()).unwrap();
        write_json_atomic(&cases.files.noise(), &json!({"datasets":[{"name":"skew","given":false},{"name":"given","given":true}]})).unwrap();
        let before = counted_since(&cases.files, "skew");
        std::thread::sleep(std::time::Duration::from_millis(5));
        let archive = root.join("q1-skew/replaced/1");
        let record = cases.record_replaced(&[version.clone()], "skew", 1, case::StagedKind::Bindings, &archive).unwrap();
        assert_eq!((record["replaced_as"].as_str(), record["noise_datasets_renamed"].as_u64()), (Some("skew~1"), Some(1)), "{record}");
        assert!(StepFiles::measurement(&version, "skew~1").with_extension("json").is_file() && !measured.with_extension("json").exists());
        let noise: Value = read_json(&cases.files.noise()).unwrap();
        assert_eq!((noise["datasets"][0]["name"].as_str(), noise["datasets"][1]["name"].as_str()), (Some("skew~1"), Some("given")));
        let all = cases.files.holdings().all().unwrap();
        assert_eq!((all[0].name.as_str(), all[0].folder.as_path(), all[0].retired.as_ref().map(|r| r["replaced_by"].clone())), ("skew~1", archive.as_path(), Some(json!("skew"))));
        assert!(cases.held().unwrap().is_empty() && counted_since(&cases.files, "skew") == 0);
        cases.count("skew", &root.join("q1-skew")).unwrap();
        assert!(counted_since(&cases.files, "skew") > before, "the rebuild counts from now: earlier races were the replaced build's");
        std::fs::remove_dir_all(&run).unwrap();
    }

    /// Retirement counts every byte it frees as the cases' disk counts it (not the data alone, which can be a small
    /// part of it): the hold's own prepared request, the prepared
    /// data (its capture), the data at both sizes and the baselines' stores, each by its allocated blocks; their sum is
    /// what the case folder lost, less the retirement's own record.
    #[test]
    fn a_retirement_counts_the_allocated_bytes_of_everything_it_removes() {
        use crate::workload_folder::case::sandbox::disk_use;
        let run = crate::controller::test_support::scratch_root("case-retire-bytes");
        let folder_root = run.join("workload");
        std::fs::create_dir_all(folder_root.join("queries")).unwrap();
        std::fs::write(folder_root.join("schema.sql"), "CREATE TABLE t (\n    id integer NOT NULL\n);\n").unwrap();
        std::fs::write(folder_root.join("queries/Q1.sql"), "SELECT id FROM t;\n").unwrap();
        let workload = WorkloadFolder::read(&folder_root, crate::workload_folder::settings::Settings::default()).unwrap();
        let root = run.join(CASES_DIRECTORY);
        let folder = root.join("q1-skew");
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join(case::CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
        // Files of known sizes where a held case keeps them (the stores of a check that ended early stay).
        for (file, bytes) in [("data/case/t/part-0.parquet", 3 << 20), ("data/trial/t.parquet", 64 << 10), ("baselines/case/duckdb.db", 512 << 10),
            ("baselines/case/answers/duckdb/Q1/c0.json", 100), ("prepared/capture/inputs/column-0-values.bin", 5 << 20), ("prepared/q1/request.json", 300),
            ("prepared/q1/run/flat-storage.json", 200 << 10)] {
            std::fs::create_dir_all(folder.join(file).parent().unwrap()).unwrap();
            std::fs::write(folder.join(file), vec![7u8; bytes]).unwrap();
        }
        let session = run.join("queries/query-0000");
        std::fs::create_dir_all(&session).unwrap();
        let settings = CasesRequest { workload: folder_root.clone(), data_bytes: 10, disk_bytes: 100, call_limit_seconds: 60, generalize: true, sessions: None, workers: None };
        let machine = RunContext { work: session.clone(), host_locks: crate::query::host_locks::HostLocks { activity_lock: run.join("a"), build_lock: run.join("b"), race_lock: run.join("r") },
            author_executable: "claude".into() };
        let mut cases: CaseSet<()> = CaseSet::new(settings, workload, root.clone(), "q1".into(), StepFiles::of(&session), machine, 1);
        cases.hold("skew", &folder, ()).unwrap();
        let blocks = |path: &str| disk_use(&folder.join(path)).0;
        let file_blocks = |path: &str| { use std::os::unix::fs::MetadataExt; std::fs::metadata(folder.join(path)).unwrap().blocks() * 512 };
        let (own, prepared, data, store) = (blocks("prepared/q1"), blocks("prepared"), blocks("data"), file_blocks("baselines/case/duckdb.db"));
        assert!(data >= (3 << 20) + (64 << 10) && store >= 512 << 10 && prepared >= (5 << 20) + (200 << 10), "allocated blocks of the files written");
        let before = disk_use(&folder).0;
        // The hold ends: the subject's own prepared request goes.
        let hold = cases.end_hold("skew", &folder, "disk").unwrap();
        assert_eq!(hold["freed_bytes"].as_u64(), Some(own), "{hold}");
        assert!(!folder.join("prepared/q1").exists() && !cases.holds("skew").unwrap());
        // No session holds it: the prepared data, then the data and the stores (`retire_unheld` after the assets' release).
        let prepared_freed = remove_tree(&CaseSet::<()>::prepared_dir(&folder)).unwrap();
        assert_eq!(prepared_freed, prepared - own, "the capture's blocks");
        let retirement = case::retire(&Case::open(&folder).unwrap(), "disk").unwrap();
        assert_eq!(retirement["freed_bytes"].as_u64(), Some(data + store), "the data at both sizes and the store, by their blocks: {retirement}");
        let total = hold["freed_bytes"].as_u64().unwrap() + prepared_freed + retirement["freed_bytes"].as_u64().unwrap();
        let record = file_blocks(case::RETIRED_FILE);
        assert_eq!(total, before - disk_use(&folder).0 + record, "every byte the folder lost, as the cases' disk measures it");
        assert!(folder.join("baselines/case/answers/duckdb/Q1/c0.json").is_file(), "the answers stay");
        assert_eq!(remove_tree(&folder.join("prepared")).unwrap(), 0, "nothing left: nothing freed");
        std::fs::remove_dir_all(&run).unwrap();
    }
}
