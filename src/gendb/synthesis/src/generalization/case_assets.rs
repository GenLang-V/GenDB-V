//! The storage side of the run's cases: a case's capture, the assets built at it and
//! their release. Independent of the kind and of the storage setting.
//!
//! - **The capture** ([`capture`], `<case>/prepared/capture/`): made once from the case's data by a labelled import of
//!   every column of every table (`gendb_storage::import::import_labelled`), each table's source version a saved content
//!   label made from the case's build record ([`content_labels`]: the generator's source digest, the seed, the
//!   requested size and that table's statistics). Every request over the case names it as its prepared workload, so it
//!   is reused, never imported again: its row order and versions, and so every asset key over it, are the same for
//!   every session that holds the case. A rebuild must give equal statistics (`case_rebuild_differs`), so the label
//!   stays true. Then the case's Parquet data can be released once the capture exists, and a released case rebuilt keeps
//!   its capture and the assets over it. The capture's dataset (its recorded file locations) is the case's dataset in
//!   every later request, so a request over a released case reads no file.
//! - **Flat storages over the capture** ([`flat_storages`], `<case>/prepared/flat/`, once per case): GenDB's flat storage
//!   of every table built over the capture into the run's library, which must be the given data's own flat packages
//!   with new assets at the case's capture (`case_storage_differs`). Plain arrays read them; the engine's version 0
//!   reads them too.
//! - **The cases' disk** ([`CaseDisk`], `storage::asset_home::AssetDisk`): a storage asset built at a case's capture
//!   (into the library, a session's trial assets or a diagnostic directory) is checked against `case_disk_bytes` before
//!   its build starts, with every byte under the cases' directory and every recorded asset already counted, and its
//!   build is recorded (`workload_folder::case::assets`, `generalization/library-assets.json`). The storage budget does
//!   not count these builds.
//! - **Release** ([`release_capture_assets`]): every admitted storage package's published asset at a case's capture is
//!   released from the library, flat and designed alike, whichever session built it. An asset key is at a case's
//!   capture when a table's source version is a case's content label ([`at_case_capture`]): such an asset exists only
//!   for that case, so a new library never carries it (`storage::engine_library::seed_engine_library`), and a finished
//!   run's are released by `gendb case release-assets` (`generalization::case_release`).
//!
//! Trust: the labelled capture is trusted to hold the data its label names; equal statistics are taken for equal data
//! (64-bit digests, `workload_folder::case::statistics`). A file changed by hand after the build is not detected; the
//! case folders are GenDB's, outside every author workspace.

use super::case_set::refused;
use crate::controller::records::{now_unix_ms, read_json};
use crate::controller::workload_run::flat_preparation::prepare_flat_storage;
use crate::query::assets::SpaceNeed;
use crate::query::host_locks::HostLocks;
use crate::storage::asset_home::{AssetDisk, AssetHome, BuiltAsset};
use crate::storage::flat::flat_readiness;
use crate::tools::bench::Workbench;
use crate::workload_folder::requests::{FlatStorages, RunContext, ScaleInputs, flat_preparation_request};
use crate::workload_folder::{WorkloadFolder, write_request};
use crate::workload_folder::case::admission::case_folder;
use crate::workload_folder::case::assets::{self as case_assets, CaseAsset};
use crate::workload_folder::case::disk::{DiskShare, check_room};
use crate::workload_folder::case::{BUILD_FILE, CASE_SCALE, Case};
use gendb_artifacts::verus::{self as records, admitted_storages};
use gendb_artifacts::{ObjectStore, content_id};
use gendb_storage::import::{ColumnDemand, DatasetSpec, PreparedRecord, PreparedSource, import_labelled};
use gendb_storage::versions::CurrentCapture;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// A case's capture under its prepared directory (`<case>/prepared/capture`), and its flat storages' preparation
/// (`<case>/prepared/flat`).
pub const CAPTURE_DIRECTORY: &str = "capture";
const FLAT_DIRECTORY: &str = "flat";
/// The kind of a content label (its prefix).
const LABEL_KIND: &str = "gendb.case_content.v1";

/// Whether `source_version` is a case's content label (a table of a case's capture).
pub fn is_case_label(source_version: &str) -> bool {
    source_version.strip_prefix(LABEL_KIND).is_some_and(|rest| rest.starts_with(':'))
}

/// Whether the asset key `key` is at a case's capture: a table's source version is a case's content label (module
/// documentation, Release).
pub fn at_case_capture(key: &records::VerusStorageAssetKeyV1) -> bool {
    key.tables.iter().any(|table| is_case_label(&table.source_version))
}

/// The saved content label of every table of the built case `case` (module documentation), from its `build.json`.
pub fn content_labels(case: &Case) -> Result<BTreeMap<String, String>, AdmissionError> {
    let build: Value = read_json(&case.root.join(BUILD_FILE)).map_err(|e| AdmissionError::refusal(format!("case_not_built: {}: {e} (build the case at its size first)", case.root.display())))?;
    let tables = build["statistics"]["tables"].as_object().ok_or_else(|| AdmissionError::tool(format!("{}: no table statistics", case.root.join(BUILD_FILE).display())))?;
    tables
        .iter()
        .map(|(table, statistics)| {
            let identity = json!({"source":build["source"]["sha256"],"seed":build["seed"],"data_bytes_requested":build["data_bytes_requested"],"duckdb":build["statistics"]["duckdb"],
                "table":table,"statistics":statistics});
            let digest = content_id(1, LABEL_KIND, &identity).map_err(AdmissionError::tool)?;
            Ok((table.clone(), format!("{LABEL_KIND}:{}", digest.to_hex())))
        })
        .collect()
}

/// The capture of the admitted case `case` (read with the subject's workload folder `workload`) under `prepared`
/// (module documentation): made now when absent (the case's data must be present; the import holds the host's shared
/// long-work lease of `locks`, so no timed cell runs beside it), else reopened. Returns its root and its dataset (the
/// recorded file locations).
pub fn capture(workload: &WorkloadFolder, case: &Case, prepared: &Path, locks: &HostLocks) -> Result<(PathBuf, DatasetSpec), AdmissionError> {
    let root = prepared.join(CAPTURE_DIRECTORY);
    if let Ok(record) = PreparedRecord::read(&root) {
        return Ok((root, record.dataset));
    }
    let folder = case_folder(workload, case, CASE_SCALE).map_err(refused)?;
    let locations = folder.locations(CASE_SCALE).map_err(|e| AdmissionError::refusal(format!("case_released: {e} (the case's data is released and its capture was never made: rebuild it with case_build)")))?;
    let dataset = folder.schema.dataset(&locations);
    let mut demand = ColumnDemand::default();
    for table in &dataset.tables {
        demand.add_columns(&dataset, &table.name, &(0..table.fields.len()).collect::<Vec<_>>()).map_err(|e| AdmissionError::tool(e.to_string()))?;
    }
    std::fs::create_dir_all(prepared).map_err(AdmissionError::tool)?;
    let _lease = locks.long_work().map_err(AdmissionError::tool)?;
    let (source, _) = import_labelled(&dataset, &demand, &content_labels(case)?, &root).map_err(|e| AdmissionError::tool(format!("the case's capture: {e}")))?;
    Ok((root, source.dataset().clone()))
}

/// GenDB's flat storages over the case's capture `capture` (module documentation), prepared once under `prepared` into
/// `library` from the case folder `folder` read at the case size (`base`, machine `ctx`); the bench's given data names
/// the flat packages they must be. Returns the preparation's record.
pub fn flat_storages(bench: &Workbench, library: &Path, folder: &WorkloadFolder, ctx: &RunContext, base: &ScaleInputs, capture: &Path, prepared: &Path) -> Result<FlatStorages, AdmissionError> {
    let flat_dir = prepared.join(FLAT_DIRECTORY);
    if !flat_dir.join("flat-storage.json").is_file() {
        let mut flat_request = flat_preparation_request(folder, ctx, base, library).map_err(refused)?;
        flat_request.prepared_workload = Some(capture.to_path_buf());
        let file = prepared.join("flat-request.json");
        write_request(&file, &flat_request).map_err(refused)?;
        prepare_flat_storage(&file, &flat_dir).map_err(|e| AdmissionError::tool(format!("the case's flat storages: {e}")))?;
    }
    let flat = FlatStorages::read(&flat_dir.join("flat-storage.json")).map_err(refused)?;
    let store = bench.store()?;
    let given = CurrentCapture::of(&bench.capture.current()).map_err(AdmissionError::tool)?;
    let packages: Vec<String> = match flat_readiness(&store, bench.schema(), &given)? {
        Ok(ready) => ready.iter().filter_map(|r| r["package"].as_str().map(str::to_string)).collect(),
        Err(missing) => return Err(AdmissionError::tool(format!("the given data's flat storages: {}", missing.join("; ")))),
    };
    match flat.packages.iter().find(|p| !packages.contains(&p.to_hex())) {
        Some(other) => Err(AdmissionError::refusal(format!("case_storage_differs: the case's flat storage {other} is not one of the given data's: the case's schema gives other flat storages"))),
        None => Ok(flat),
    }
}

/// The cases' disk of one case's capture (module documentation).
pub struct CaseDisk {
    /// The run's cases directory.
    pub cases_root: PathBuf,
    pub limit_bytes: u64,
    /// The case folder's name and its capture.
    pub case: String,
    pub capture: PathBuf,
    /// The share of the session that made the case (`workload_folder::case::disk`): a build at the case's capture counts
    /// in its maker's use; none when the session building it did not make it (the run's limit then).
    pub share: Option<DiskShare>,
}

impl CaseDisk {
    /// The cases' disk of the case whose prepared directory is `prepared` (`<cases>/<case>/prepared`), under the disk
    /// limit `limit_bytes`, built by the session `key` of the run's `sessions` sessions with cases.
    pub fn of_prepared(prepared: &Path, limit_bytes: u64, key: &str, sessions: u64) -> CaseDisk {
        let case_dir = prepared.parent().unwrap_or(prepared);
        let case = case_dir.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        let share = case.starts_with(&format!("{key}-")).then(|| DiskShare { key: key.to_string(), sessions, held: vec![case_dir.to_path_buf()] });
        CaseDisk { cases_root: case_dir.parent().unwrap_or(case_dir).to_path_buf(), limit_bytes, case, capture: prepared.join(CAPTURE_DIRECTORY), share }
    }

    /// The home of the assets built at this case's capture.
    pub fn home(self) -> AssetHome {
        AssetHome::Cases(Arc::new(self))
    }

    /// Every byte the cases use now: under the cases' directory and in the recorded assets, each file once.
    pub fn used_bytes(&self) -> u64 {
        crate::workload_folder::case::disk::run_bytes(&self.cases_root)
    }
}

impl AssetDisk for CaseDisk {
    /// The cases' disk rule (`workload_folder::case::disk::check_room`) with the build's estimate (a build without one
    /// is checked with none), refused as `case_disk_limit`.
    fn check_before_build(&self, storage: &str, need: &SpaceNeed) -> Result<Value, AdmissionError> {
        let estimate = need.estimate_bytes.unwrap_or(0);
        let what = format!("building storage {storage} at case {} (basis {})", self.case, need.basis);
        let disk = check_room(&self.cases_root, self.limit_bytes, self.share.as_ref(), &what, estimate, None).map_err(refused)?;
        Ok(json!({"home":"cases","case":self.case,"disk":disk.view(),"estimate_bytes":estimate,"basis":need.basis,"limit_bytes":self.limit_bytes}))
    }

    fn record_built(&self, built: &BuiltAsset<'_>) -> Result<(), AdmissionError> {
        let asset = CaseAsset { case: self.case.clone(), capture: self.capture.clone(), storage: built.storage.to_string(), package: built.package.to_hex(), asset: built.asset.to_hex(),
            directory: built.directory.to_path_buf(), storage_bytes: built.storage_bytes, kind: built.kind.to_string(), built_unix_ms: now_unix_ms() };
        case_assets::record(&self.cases_root, asset).map_err(refused)
    }
}

/// Release from `library` every admitted storage package's published asset at the case capture `capture_root` (over
/// `dataset`) with `reason` (module documentation); returns what was released.
pub fn release_capture_assets(library: &Path, capture_root: &Path, dataset: &DatasetSpec, reason: &str) -> Result<Value, AdmissionError> {
    if !capture_root.is_dir() {
        return Ok(json!([]));
    }
    let store = ObjectStore::open(library).map_err(AdmissionError::tool)?;
    let source = PreparedSource::open(capture_root, dataset).map_err(|e| AdmissionError::tool(e.to_string()))?;
    let capture = CurrentCapture::of(&source).map_err(AdmissionError::tool)?;
    let mut released = vec![];
    for storage in admitted_storages(&store).map_err(AdmissionError::tool)? {
        // A package storing a table the capture does not hold has no asset there.
        let Ok(key) = capture.asset_key(storage.package_id, &storage.package) else { continue };
        let lock = records::lock_storage_asset(&store, key).map_err(AdmissionError::tool)?;
        if let Some((asset, _)) = records::locked_storage_asset(&store, &lock).map_err(AdmissionError::tool)? {
            let outcome = records::release_storage_asset(&store, &lock, asset, &format!("case retired: {reason}"), now_unix_ms()).map_err(AdmissionError::tool)?;
            released.push(json!({"storage":storage.package.name,"package":storage.package_id,"asset":asset,"freed_bytes":outcome.map(|o| o.freed_bytes)}));
        }
    }
    Ok(json!(released))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A case's labels name its build (one per table; the same statistics give the same label, other statistics
    /// another); a build at a case's capture is refused when the cases' disk with its estimate would pass the limit,
    /// and a recorded build counts in the cases' use.
    #[test]
    fn labels_follow_the_build_and_the_cases_disk_bounds_builds() {
        let run = crate::controller::test_support::scratch_root("case-assets-disk");
        let cases_root = run.join("generalization/cases");
        let folder = cases_root.join("q1-skew");
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join(crate::workload_folder::case::CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
        let build = |digest: &str| json!({"source":{"sha256":"s"},"seed":1,"data_bytes_requested":100,"statistics":{"duckdb":"1.5.6","tables":{
            "t":{"rows":3,"text_bytes":30,"columns":{"id":{"values":3,"min":"1","max":"3","digest":digest}}},"u":{"rows":1,"text_bytes":2,"columns":{}}}}});
        let labels_of = |digest: &str| {
            std::fs::write(folder.join(BUILD_FILE), build(digest).to_string()).unwrap();
            content_labels(&Case::open(&folder).unwrap()).unwrap()
        };
        let first = labels_of("7");
        assert_eq!(first.keys().collect::<Vec<_>>(), ["t", "u"]);
        assert!(first.values().all(|l| l.starts_with(LABEL_KIND) && !l.starts_with('[')), "{first:?}");
        assert_eq!(labels_of("7"), first, "a rebuild with equal statistics keeps the labels");
        let other = labels_of("8");
        assert!(other["t"] != first["t"] && other["u"] == first["u"], "only the changed table's label changes");
        let disk = CaseDisk { cases_root: cases_root.clone(), limit_bytes: 1_000_000, case: "q1-skew".into(), capture: folder.join("prepared/capture"), share: None };
        let used = disk.used_bytes();
        assert!(disk.check_before_build("s", &SpaceNeed::new(None, None, Some(1_000))).is_ok());
        let refused = disk.check_before_build("s", &SpaceNeed::new(None, None, Some(1_000_000))).unwrap_err();
        assert!(refused.message.starts_with("case_disk_limit"), "{refused:?}");
        let parts = run.join("library/assets/a");
        std::fs::create_dir_all(&parts).unwrap();
        std::fs::write(parts.join("part-0000.bin"), vec![1u8; 200_000]).unwrap();
        let id = gendb_artifacts::ContentId::from_bytes([0; 32]);
        disk.record_built(&BuiltAsset { storage: "s", package: id, asset: id, directory: &parts, storage_bytes: 200_000, kind: "library" }).unwrap();
        assert!(disk.used_bytes() >= used + 200_000, "the recorded asset counts");
        std::fs::remove_dir_all(&run).unwrap();
    }
}
