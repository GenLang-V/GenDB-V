//! The release of a finished run's case assets (`gendb case release-assets RUN [--dry-run] [--links-under DIR]...`):
//! disk upkeep after a run of robust code synthesis, never during one.
//!
//! - **Released.** Every published storage asset of the run's library that exists only for a case: its key is at a
//!   case's capture (`case_assets::at_case_capture`, whichever run's case it was), or, in the first form of a case
//!   capture (before labelled captures), its key's source files are the data of a case folder of this run's cases
//!   directory. Each goes through the library's own release (`gendb_artifacts::verus::release_storage_asset`, under its
//!   key's lock: the directory removed and the key's stream ended by a release record, so the key has no asset and its
//!   next use builds one; the package and every record stay). Also what is left of each case folder's `prepared/` (its
//!   capture, flat storages, requests and statement checks) and of its `stores/` (the baselines' stores a session kept,
//!   `workload_folder::case::stores_dir`; a session removes its own at its end). Then each case folder with a build records the release
//!   (`prepared-released.json`), and a session asking for a held case's prepared data is refused by name
//!   (`case_prepared_released`, [`refuse_released`]).
//! - **Kept.** Every other asset (the given data's), every package and admission, the cases' records, generators,
//!   bindings, baselines and Parquet data, every session's records. Serving the admitted packages, `gendb step-report`
//!   and the pages read none of what is released. A new run started from this one (`start_from`) seeds no case asset
//!   (`storage::engine_library::seed_engine_library`), and a case that it holds again is prepared anew from its data
//!   (`case_tools::add`).
//! - **Only after the run.** Refused while a controller of the run is alive (`case_run_running`, [`live_controllers`])
//!   or a session's run lock (`<session>/controller.lock`) is held (`case_session_open`). The command holds every
//!   session's lock while it works, so no controller opens a session meanwhile.
//! - **Bytes**: allocated blocks (`st_blocks` x 512), each file once by its inode. A file frees its blocks only when
//!   every link of it is in the released set (the case assets and the prepared trees). The files with links elsewhere
//!   are counted apart; `--links-under DIR` finds where those links are (a walk of DIR's metadata).
//! - The dry run lists exactly what the release does and writes nothing (no lock file, no record). A second release
//!   finds nothing and writes nothing. Each release that does something appends its record to
//!   `<run>/generalization/case-asset-releases.jsonl`.
//!
//! Trust: host code, nothing proved; the run directory and its library are GenDB's.

use super::case_assets::{at_case_capture, content_labels, is_case_label};
use super::case_set::{CASES_DIRECTORY, PREPARED_DIRECTORY, remove_tree};
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::controller::workload_run::lifecycle::storage_session_directory;
use crate::file_lock::FileLock;
use crate::workload_folder::case::{BUILD_FILE, CASE_FILE, Case, PREPARED_RELEASED_FILE, STORES_DIRECTORY};
use gendb_artifacts::verus::{self as records, VERUS_STORAGE_ASSET_KIND, VerusStorageAssetKeyV1, VerusStorageAssetV1, VerusStoragePackageV1};
use gendb_artifacts::{ContentId, ObjectStore};
use gendb_runtime::process_stop::{ProcessStat, live_launches};
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// The run's record of its releases, beside its cases' directory (`<run>/generalization/`), one JSON line each.
pub const RELEASES_FILE: &str = "case-asset-releases.jsonl";
/// A process start time is known to the second of the boot time: a controller counts as alive when it started at most
/// this long after its preparation record was written.
const START_SLACK_MS: u64 = 1_000;

/// What `gendb case release-assets` does: release (`apply`) or only list, and where to look for the other links of
/// the released files.
#[derive(Clone, Debug, Default)]
pub struct ReleaseOptions {
    pub apply: bool,
    pub links_under: Vec<PathBuf>,
}

/// The step run directory of `path`: itself when it holds `request.json`, else a `gendb run` work folder's
/// `steps/synthesize` (template mode) or `steps/engine` (engine mode); canonical.
pub fn step_run_directory(path: &Path) -> Result<PathBuf, AdmissionError> {
    [path.to_path_buf(), path.join("steps/synthesize"), path.join("steps/engine")]
        .into_iter()
        .find(|dir| dir.join("request.json").is_file())
        .map(|dir| dir.canonicalize().unwrap_or(dir))
        .ok_or_else(|| AdmissionError::missing_input(format!("{}: a step run directory (request.json) or a gendb run work folder (steps/synthesize or steps/engine)", path.display())))
}

/// Release (with `options.apply`; else list) the case assets and prepared data of the finished run `run`, a step run
/// directory or a work folder ([`step_run_directory`]), in the library its request names (module documentation).
/// Returns the record.
pub fn release_case_assets(run: &Path, options: &ReleaseOptions) -> Result<Value, AdmissionError> {
    let run = step_run_directory(run)?;
    let request: Value = read_json(&run.join("request.json")).map_err(AdmissionError::tool)?;
    let library = request["library"].as_str().map(|l| run.join(l)).ok_or_else(|| AdmissionError::missing_input(format!("{}: no library", run.join("request.json").display())))?;
    release_in(&run, &library, options)
}

/// [`release_case_assets`] of the step run directory `run` with its library `library`.
fn release_in(run: &Path, library: &Path, options: &ReleaseOptions) -> Result<Value, AdmissionError> {
    let controllers = live_controllers(run)?;
    if !controllers.is_empty() {
        return Err(AdmissionError::refusal(format!("case_run_running: a controller of {} is alive ({}); release a run's case assets after it ended", run.display(), controllers.join(", "))));
    }
    let _sessions = hold_sessions(run)?;
    let store = ObjectStore::open_existing(library).map_err(|e| AdmissionError::missing_input(format!("the run's library {}: {e}", library.display())))?;
    let cases_root = run.join(CASES_DIRECTORY);
    let cases = run_cases(&cases_root);
    let plan = Plan::of(&store, &cases_root, &cases)?;
    let mut record = plan.view(run, library, options);
    if !options.apply {
        return Ok(record);
    }
    if plan.is_empty() {
        record["nothing"] = json!("no case asset is published, no prepared data is left and every built case records its release: nothing was written");
        return Ok(record);
    }
    let at = now_unix_ms();
    for (_, prepared) in &plan.prepared {
        remove_tree(prepared).map_err(AdmissionError::tool)?;
    }
    for (row, asset) in record["released"]["assets"].as_array_mut().into_iter().flatten().zip(&plan.assets) {
        let reason = format!("a finished run's case asset (gendb case release-assets), at the capture of {}", asset.case_text());
        let lock = records::lock_storage_asset(&store, asset.record.key.clone()).map_err(AdmissionError::tool)?;
        let done = records::release_storage_asset(&store, &lock, asset.id, &reason, at).map_err(AdmissionError::tool)?;
        row["release"] = json!(done.as_ref().map(|d| d.release));
        row["library_freed_bytes"] = json!(done.map(|d| d.freed_bytes));
    }
    for case in &plan.case_records {
        write_case_record(case, &plan, run, library, at)?;
    }
    record["at_unix_ms"] = json!(at);
    let file = run.join(CASES_DIRECTORY).parent().unwrap_or(run).join(RELEASES_FILE);
    append_line(&file, &record)?;
    record["record"] = json!(file);
    Ok(record)
}

/// The refusal of a held case's prepared data when it was released after the run (module documentation): `name`'s
/// folder `folder` holds the release record and the subject's own prepared request `own_request` is gone.
pub(crate) fn refuse_released(name: &str, folder: &Path, own_request: &Path) -> Result<(), AdmissionError> {
    let released = folder.join(PREPARED_RELEASED_FILE);
    if released.is_file() && !own_request.is_file() {
        return Err(AdmissionError::refusal(format!(
            "case_prepared_released: the prepared data and storage assets of case {name} were released after the run ({}); hold it again in a new run (gendb case add) to prepare it anew from its data",
            released.display()
        )));
    }
    Ok(())
}

/// A case folder of the run: its name and folder, and whether it has a build (its labels, a capture's identity).
struct RunCase {
    name: String,
    root: PathBuf,
    built: bool,
}

/// Every case folder of the run's cases directory `cases_root` (a folder with `case.json`), in name order.
fn run_cases(cases_root: &Path) -> Vec<RunCase> {
    let mut cases: Vec<RunCase> = std::fs::read_dir(cases_root)
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.join(CASE_FILE).is_file())
        .map(|root| RunCase { name: root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default(), built: root.join(BUILD_FILE).is_file(), root })
        .collect();
    cases.sort_by(|a, b| a.name.cmp(&b.name));
    cases
}

/// One published asset that exists only for a case.
struct CaseAsset {
    id: ContentId,
    record: VerusStorageAssetV1,
    storage: String,
    directory: PathBuf,
    /// The case folder of this run whose capture it is at (`None`: a case of another run, its label not among this
    /// run's cases), and how its key names it.
    case: Option<String>,
    form: &'static str,
}

impl CaseAsset {
    fn case_text(&self) -> String {
        match &self.case {
            Some(case) => format!("case {case}"),
            None => "a case of another run".to_string(),
        }
    }
}

/// What a release of the run does and keeps.
struct Plan {
    assets: Vec<CaseAsset>,
    /// `(case, prepared directory)` of every case folder whose `prepared/` exists.
    prepared: Vec<(String, PathBuf)>,
    /// The case folders that get the release record: those with something released now, and every built case
    /// without the record.
    case_records: Vec<PathBuf>,
    /// The published assets that stay: `(asset id, record, storage, directory)`.
    kept: Vec<(ContentId, VerusStorageAssetV1, String, PathBuf)>,
    /// `(case, its data directory)` of every case folder.
    case_data: Vec<(String, PathBuf)>,
}

impl Plan {
    /// The plan over the library `store` and the run's cases `cases` (under `cases_root`). Reads only.
    fn of(store: &ObjectStore, cases_root: &Path, cases: &[RunCase]) -> Result<Plan, AdmissionError> {
        let mut labels: BTreeMap<String, String> = BTreeMap::new();
        for case in cases.iter().filter(|c| c.built) {
            let Ok(of_case) = Case::open(&case.root).map_err(|e| e.to_string()).and_then(|c| content_labels(&c).map_err(|e| e.to_string())) else { continue };
            labels.extend(of_case.into_values().map(|label| (label, case.name.clone())));
        }
        let mut storages: BTreeMap<ContentId, String> = BTreeMap::new();
        let (mut assets, mut kept) = (vec![], vec![]);
        for (id, record) in published_assets(store)? {
            let package = record.key.storage_package;
            if !storages.contains_key(&package) {
                let name = store.read(package).and_then(|o| o.decode::<VerusStoragePackageV1>()).map(|p| p.name).map_err(AdmissionError::tool)?;
                storages.insert(package, name);
            }
            let storage = storages[&package].clone();
            let owner = if at_case_capture(&record.key) {
                let label = record.key.tables.iter().find(|t| is_case_label(&t.source_version)).map(|t| t.source_version.clone()).unwrap_or_default();
                Some((labels.get(&label).cloned(), "labelled case capture"))
            } else {
                first_form_case(&record.key, cases_root).map(|case| (Some(case), "first form: the capture of the case folder's data files"))
            };
            let directory = records::storage_asset_directory(store, &record).map_err(AdmissionError::tool)?;
            match owner {
                Some((case, form)) => assets.push(CaseAsset { id, record, storage, directory, case, form }),
                None => kept.push((id, record, storage, directory)),
            }
        }
        // Each case's prepared data, and the baselines' stores a session kept for it (removed at its session's end;
        // a stopped run's are released here).
        let prepared: Vec<(String, PathBuf)> = cases.iter().map(|c| (c.name.clone(), c.root.join(PREPARED_DIRECTORY)))
            .chain(cases.iter().map(|c| (format!("{} (its kept baseline stores)", c.name), c.root.join(STORES_DIRECTORY))))
            .filter(|(_, p)| p.symlink_metadata().is_ok()).collect();
        let touched: BTreeSet<&str> = assets.iter().filter_map(|a| a.case.as_deref()).chain(prepared.iter().map(|(c, _)| c.as_str())).collect();
        let case_records = cases.iter().filter(|c| touched.contains(c.name.as_str()) || (c.built && !c.root.join(PREPARED_RELEASED_FILE).is_file())).map(|c| c.root.clone()).collect();
        let case_data = cases.iter().map(|c| (c.name.clone(), c.root.join("data"))).collect();
        Ok(Plan { assets, prepared, case_records, kept, case_data })
    }

    fn is_empty(&self) -> bool {
        self.assets.is_empty() && self.prepared.is_empty() && self.case_records.is_empty()
    }

    /// The record of the plan (module documentation): what is released, its bytes, where the other links are (with
    /// `options.links_under`) and what stays.
    fn view(&self, run: &Path, library: &Path, options: &ReleaseOptions) -> Value {
        let mut released = InodeSet::default();
        let asset_rows: Vec<(Value, Vec<(u64, u64)>)> = self
            .assets
            .iter()
            .map(|a| {
                let (files, inodes) = released.add_tree(&a.directory);
                let tables: Vec<&str> = a.record.key.tables.iter().map(|t| t.table.as_str()).collect();
                (json!({"asset":a.id,"storage":a.storage,"package":a.record.key.storage_package,"tables":tables,"case":a.case,"of":if a.case.is_some() { "this run" } else { "another run (its label is no case of this run)" },
                    "key":a.form,"directory":a.directory,"directory_present":a.directory.is_dir(),"storage_bytes":a.record.storage_bytes,"files":files}), inodes)
            })
            .collect();
        let prepared_rows: Vec<(Value, Vec<(u64, u64)>)> = self
            .prepared
            .iter()
            .map(|(case, dir)| {
                let (files, inodes) = released.add_tree(dir);
                (json!({"case":case,"directory":dir,"files":files}), inodes)
            })
            .collect();
        let finish = |rows: Vec<(Value, Vec<(u64, u64)>)>| -> Vec<Value> {
            rows.into_iter()
                .map(|(mut row, inodes)| {
                    row["allocated_bytes"] = json!(released.bytes_of(&inodes, |_| true));
                    row["linked_elsewhere_bytes"] = json!(released.bytes_of(&inodes, |i| i.links_here < i.links));
                    row
                })
                .collect()
        };
        let elsewhere: BTreeMap<(u64, u64), Inode> = released.inodes.iter().filter(|(_, i)| i.links_here < i.links).map(|(k, i)| (*k, i.clone())).collect();
        let mut record = json!({"format":"gendb.case_asset_release.v1","mode":if options.apply { "applied" } else { "dry_run" },"run":run,"library":library,
            "released":{"assets":finish(asset_rows),"prepared":finish(prepared_rows),"case_records":self.case_records.iter().map(|c| c.join(PREPARED_RELEASED_FILE)).collect::<Vec<_>>()},
            "bytes":{"measure":"allocated blocks (st_blocks x 512), each file once by its inode",
                "released_set_bytes":released.total(),"freed_bytes":released.bytes_where(|i| i.links_here == i.links),
                "linked_elsewhere_bytes":released.bytes_where(|i| i.links_here < i.links),"linked_elsewhere_files":elsewhere.len(),
                "links_elsewhere":elsewhere.values().map(|i| i.links - i.links_here).sum::<u64>()},
            "kept":self.kept_view(),
            "meaning":"each case asset is released through the library's release record (its directory removed, its key's stream ended; its next use builds it again) and each case's prepared/ is removed; a file frees its blocks only when every link of it is released"});
        if !options.links_under.is_empty() {
            let mut skip: BTreeSet<PathBuf> = self.assets.iter().map(|a| a.directory.clone()).chain(self.prepared.iter().map(|(_, p)| p.clone())).collect();
            skip = skip.into_iter().map(|p| p.canonicalize().unwrap_or(p)).collect();
            record["links_elsewhere"] = find_links(&elsewhere, &skip, &options.links_under);
        }
        record
    }

    /// What stays: the assets at other captures and the cases' data, with their bytes, and every record.
    fn kept_view(&self) -> Value {
        let mut assets = InodeSet::default();
        let rows: Vec<Value> = self
            .kept
            .iter()
            .map(|(id, record, storage, directory)| {
                let (files, inodes) = assets.add_tree(directory);
                let tables: Vec<&str> = record.key.tables.iter().map(|t| t.table.as_str()).collect();
                json!({"asset":id,"storage":storage,"tables":tables,"directory":directory,"storage_bytes":record.storage_bytes,"files":files,
                    "allocated_bytes":assets.bytes_of(&inodes, |_| true),"capture":record.key.tables.first().map(|t| capture_text(&t.source_version))})
            })
            .collect();
        let mut data = InodeSet::default();
        let case_data: Vec<Value> = self
            .case_data
            .iter()
            .map(|(case, dir)| {
                let (files, inodes) = data.add_tree(dir);
                json!({"case":case,"files":files,"allocated_bytes":data.bytes_of(&inodes, |_| true)})
            })
            .collect();
        json!({"assets":rows,"assets_bytes":assets.total(),"case_data":case_data,"case_data_bytes":data.total(),
            "unchanged":"every package, admission and record of the library; each case folder's records, generator, bindings, baselines and data; every session's records"})
    }
}

/// Every published asset of `store` (its key's current asset), at every capture.
fn published_assets(store: &ObjectStore) -> Result<Vec<(ContentId, VerusStorageAssetV1)>, AdmissionError> {
    let mut published = vec![];
    for object in store.list_kind(VERUS_STORAGE_ASSET_KIND).map_err(AdmissionError::tool)? {
        let asset: VerusStorageAssetV1 = object.decode().map_err(AdmissionError::tool)?;
        if records::resolve_storage_asset(store, &asset.key).map_err(AdmissionError::tool)?.is_some_and(|(current, _)| current == object.id) {
            published.push((object.id, asset));
        }
    }
    Ok(published)
}

/// The case folder of this run's cases directory `cases_root` whose data files a key's tables are stamped from (the
/// first form of a case capture: lifecycle stamps, `[[path, device, inode, ...], ...]`, of `<case>/data/...`).
fn first_form_case(key: &VerusStorageAssetKeyV1, cases_root: &Path) -> Option<String> {
    key.tables.iter().filter(|t| t.source_version.starts_with('[')).find_map(|table| {
        let stamps: Vec<Value> = serde_json::from_str(&table.source_version).ok()?;
        stamps.iter().filter_map(|stamp| stamp.get(0).and_then(Value::as_str)).find_map(|file| {
            let mut parts = Path::new(file).strip_prefix(cases_root).ok()?.components();
            let case = parts.next()?.as_os_str().to_string_lossy().to_string();
            (parts.next()?.as_os_str() == "data").then_some(case)
        })
    })
}

/// A capture's source version as the record shows it: a stamp's first file, else the label.
fn capture_text(source_version: &str) -> String {
    let first_file = serde_json::from_str::<Vec<Value>>(source_version).ok().and_then(|stamps| stamps.first().and_then(|s| s.get(0)).and_then(Value::as_str).map(str::to_string));
    first_file.unwrap_or_else(|| source_version.to_string())
}

/// One file of a measured set: its link count, its links inside the set and its allocated bytes.
#[derive(Clone, Debug)]
struct Inode {
    links: u64,
    links_here: u64,
    allocated: u64,
}

/// Files by filesystem identity `(device, inode)`.
#[derive(Default)]
struct InodeSet {
    inodes: BTreeMap<(u64, u64), Inode>,
}

impl InodeSet {
    /// Add every file under `dir` (directories walked, symbolic links not followed); returns its file count and the
    /// identities of its files.
    fn add_tree(&mut self, dir: &Path) -> (u64, Vec<(u64, u64)>) {
        let mut identities = vec![];
        for meta in tree_files(dir) {
            let key = (meta.dev(), meta.ino());
            let inode = self.inodes.entry(key).or_insert(Inode { links: meta.nlink(), links_here: 0, allocated: meta.blocks() * 512 });
            inode.links_here += 1;
            identities.push(key);
        }
        (identities.len() as u64, identities)
    }

    /// The allocated bytes of the distinct files among `identities` that `keep` accepts.
    fn bytes_of(&self, identities: &[(u64, u64)], keep: impl Fn(&Inode) -> bool) -> u64 {
        identities.iter().collect::<BTreeSet<_>>().into_iter().filter_map(|k| self.inodes.get(k)).filter(|i| keep(i)).map(|i| i.allocated).sum()
    }

    /// The allocated bytes of the files of the set that `keep` accepts.
    fn bytes_where(&self, keep: impl Fn(&Inode) -> bool) -> u64 {
        self.inodes.values().filter(|i| keep(i)).map(|i| i.allocated).sum()
    }

    /// The allocated bytes of every file of the set.
    fn total(&self) -> u64 {
        self.bytes_where(|_| true)
    }
}

/// The metadata of every regular file under `dir` (none when it is missing); symbolic links are not followed.
fn tree_files(dir: &Path) -> Vec<std::fs::Metadata> {
    let mut files = vec![];
    let mut pending = vec![dir.to_path_buf()];
    while let Some(next) = pending.pop() {
        let Ok(entries) = std::fs::read_dir(&next) else { continue };
        for entry in entries.flatten() {
            let Ok(meta) = entry.metadata() else { continue };
            if meta.is_dir() {
                pending.push(entry.path());
            } else if meta.is_file() {
                files.push(meta);
            }
        }
    }
    files
}

/// Where the other links of `wanted` (released files with links outside the released set) are under `roots`, the
/// released directories `skip` left out (each directory walked once): per holder (a library for
/// `<library>/assets/<64 hex>/...`, else the file's directory) its links and their files' allocated bytes, largest
/// first, and how many links were not found there.
fn find_links(wanted: &BTreeMap<(u64, u64), Inode>, skip: &BTreeSet<PathBuf>, roots: &[PathBuf]) -> Value {
    let mut holders: BTreeMap<PathBuf, (u64, u64)> = BTreeMap::new();
    let mut found: BTreeMap<(u64, u64), u64> = BTreeMap::new();
    let mut visited: BTreeSet<(u64, u64)> = BTreeSet::new();
    let mut pending: Vec<PathBuf> = roots.iter().map(|r| r.canonicalize().unwrap_or_else(|_| r.clone())).collect();
    while let Some(dir) = pending.pop() {
        let Ok(meta) = std::fs::symlink_metadata(&dir) else { continue };
        if skip.contains(&dir) || !meta.is_dir() || !visited.insert((meta.dev(), meta.ino())) {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let Ok(meta) = entry.metadata() else { continue };
            if meta.is_dir() {
                pending.push(entry.path());
            } else if meta.is_file()
                && meta.nlink() > 1
                && let Some(inode) = wanted.get(&(meta.dev(), meta.ino()))
            {
                let slot = holders.entry(holder_of(&entry.path())).or_default();
                slot.0 += 1;
                slot.1 += inode.allocated;
                *found.entry((meta.dev(), meta.ino())).or_default() += 1;
            }
        }
    }
    let not_found: u64 = wanted.iter().map(|(k, i)| (i.links - i.links_here).saturating_sub(found.get(k).copied().unwrap_or(0))).sum();
    let mut rows: Vec<(PathBuf, (u64, u64))> = holders.into_iter().collect();
    rows.sort_by(|a, b| b.1.1.cmp(&a.1.1));
    json!({"searched_under":roots,"holders":rows.iter().map(|(h, (links, bytes))| json!({"holder":h,"links":links,"allocated_bytes":bytes})).collect::<Vec<_>>(),
        "links_not_found":not_found,"meaning":"where the released files' other links are: a holder keeps those files' blocks until its links go too"})
}

/// The holder of a link at `file`: the library of `<library>/assets/<64 hex>/...`, else the file's directory.
fn holder_of(file: &Path) -> PathBuf {
    let parts: Vec<_> = file.components().collect();
    let library = parts.windows(2).position(|w| w[0].as_os_str() == "assets" && ContentId::parse_hex(&w[1].as_os_str().to_string_lossy()).is_ok());
    match library {
        Some(at) => parts[..at].iter().collect(),
        None => file.parent().unwrap_or(file).to_path_buf(),
    }
}

/// The controllers of the run alive now: an engine run's live launches (`processes/launch-*.json`,
/// `gendb_runtime::process_stop::live_launches`), and a template run's controller processes named by their preparation
/// records (`workload-preparation-<ms>-<pid>.json`: a live process of that pid that started before its record was
/// written; a reused pid starts later).
fn live_controllers(run: &Path) -> Result<Vec<String>, AdmissionError> {
    let mut live: Vec<String> = live_launches(run).map_err(AdmissionError::tool)?.iter().map(|l| format!("launch {} (pid {})", l.id, l.pid)).collect();
    for entry in std::fs::read_dir(run).map_err(|e| AdmissionError::tool(format!("{}: {e}", run.display())))?.flatten() {
        let name = entry.file_name().to_string_lossy().to_string();
        let recorded = name.strip_prefix("workload-preparation-").and_then(|rest| rest.strip_suffix(".json")).and_then(|rest| rest.split_once('-'));
        let Some((Ok(written_ms), Ok(pid))) = recorded.map(|(ms, pid)| (ms.parse::<u64>(), pid.parse::<i32>())) else { continue };
        if process_started_unix_ms(pid).is_some_and(|started| started <= written_ms + START_SLACK_MS) {
            live.push(format!("controller pid {pid} ({name})"));
        }
    }
    Ok(live)
}

/// When the live process `pid` started (Unix ms), from its start ticks and the boot time; `None` when it is gone.
fn process_started_unix_ms(pid: i32) -> Option<u64> {
    let stat = ProcessStat::read(pid).filter(|s| !matches!(s.state, 'Z' | 'X' | 'x'))?;
    let boot_seconds: u64 = std::fs::read_to_string("/proc/stat").ok()?.lines().find_map(|l| l.strip_prefix("btime "))?.trim().parse().ok()?;
    // SAFETY: sysconf has no preconditions.
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
    (ticks > 0).then(|| boot_seconds * 1000 + stat.start_ticks * 1000 / ticks as u64)
}

/// Every session directory of the run that may hold a run lock: the query sessions (`queries/*`), the workload storage
/// session, and the engine's branch sessions (`engine/branches/*/sessions/*`).
fn session_directories(run: &Path) -> Vec<PathBuf> {
    let children = |dir: PathBuf| -> Vec<PathBuf> {
        let mut found: Vec<PathBuf> = std::fs::read_dir(dir).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
        found.sort();
        found
    };
    let mut sessions = children(run.join("queries"));
    sessions.push(storage_session_directory(run));
    for branch in children(run.join("engine/branches")) {
        sessions.extend(children(branch.join("sessions")));
    }
    sessions
}

/// Hold the run lock of every session of the run until dropped (opened read-only: nothing is created); refused when
/// one is held (`case_session_open`: a controller runs that session).
fn hold_sessions(run: &Path) -> Result<Vec<FileLock>, AdmissionError> {
    let mut held = vec![];
    for session in session_directories(run) {
        let path = session.join("controller.lock");
        let Ok(file) = std::fs::File::open(&path) else { continue };
        held.push(
            FileLock::acquire(file, libc::LOCK_EX | libc::LOCK_NB)
                .map_err(|_| AdmissionError::refusal(format!("case_session_open: {} is held: a controller runs this session; nothing was released", path.display())))?,
        );
    }
    Ok(held)
}

/// Write the release record of the case folder `case` (module documentation).
fn write_case_record(case: &Path, plan: &Plan, run: &Path, library: &Path, at: u64) -> Result<(), AdmissionError> {
    let name = case.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    let assets: Vec<Value> = plan.assets.iter().filter(|a| a.case.as_deref() == Some(name.as_str())).map(|a| json!({"storage":a.storage,"asset":a.id,"directory":a.directory})).collect();
    let prepared = plan.prepared.iter().find(|(c, _)| *c == name).map(|(_, p)| p);
    let record = json!({"format":"gendb.case_prepared_release.v1","at_unix_ms":at,"run":run,"library":library,"prepared_removed":prepared,"assets_released":assets,
        "meaning":"after the run, the case's prepared data (capture, flat storages, requests, statement checks) and the storage assets at its capture in the run's library were released (gendb case release-assets); its records, generator, bindings, baselines and data stay. No session of this run uses it again; gendb case add of a copy of this folder in a new run prepares it anew from its data"});
    write_json_atomic(&case.join(PREPARED_RELEASED_FILE), &record).map_err(AdmissionError::tool)
}

/// Append `record` as one JSON line to `file`, synced.
fn append_line(file: &Path, record: &Value) -> Result<(), AdmissionError> {
    use std::io::Write;
    let fail = |e: std::io::Error| AdmissionError::tool(format!("{}: {e}", file.display()));
    std::fs::create_dir_all(file.parent().unwrap_or(file)).map_err(fail)?;
    let mut out = std::fs::OpenOptions::new().create(true).append(true).open(file).map_err(fail)?;
    writeln!(out, "{}", serde_json::to_string(record).map_err(AdmissionError::tool)?).map_err(fail)?;
    out.sync_all().map_err(fail)
}

#[cfg(test)]
mod tests;
