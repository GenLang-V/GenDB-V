//! `gendb prepare-designed-storage REQUEST RUN_DIR`: the assets of the admitted storages that a request's statements
//! read, over the capture of the request's data (a new database of the same schema), built by their stored builders,
//! in a run directory of its own (route `designed_storage_preparation`). It is the designed-storage counterpart of
//! `gendb prepare-flat-storage`: an imported package set is then served on that database by `gendb serve` and `gendb
//! evaluate` (a storage use without an asset for the capture is refused there by name).
//!
//! 1. The statements are translated and the capture of every column of every table is prepared as for any run
//!    (`preparation::prepare_statements_capture`; a rerun reuses it). A refused statement is recorded as any run
//!    records it.
//! 2. For every accepted statement, its admitted package as serving looks it up (`gendb_runtime::serve::
//!    admitted_package`, with the request's declared constraints); for every storage use of that package, the storages
//!    it is built from first: the asset for the capture is looked up (`lookup_storage_asset`) and, when absent, built
//!    into the library by the storage's stored builder (`storage::build::build_library_asset`), under the host's
//!    long-work lease. No Verus run, no query run, no admission: the packages, their builds and their proofs are the
//!    imported ones, and the builders are the admitted ones.
//! 3. A storage whose build fails or is refused (the storage policy, its assumed constraints, the storage budget of
//!    the request's `data_allowance`, a flat storage without its asset) is recorded with its full text and does not
//!    stop the others; every statement that reads it is listed as not servable with that reason.
//!
//! Its record is `<run>/designed-storage.json` (also the run's summary): per storage its name, package, asset, parts
//! directory, `storage_bytes`, `build_wall_ns`, whether this run built it, the wall time of the step and the outcome
//! (`built`, `reused`, `refused` with the text); per statement its admitted package and storage uses and whether every
//! use has an asset; the capture (`prepared_workload`, for the serving request) and the wall times of the capture and
//! of the builds. A rerun builds only what is still absent.

use super::lifecycle::{Route, publish_summary, record_request, record_route};
use super::preparation::prepare_statements_capture;
use super::WorkloadError;
use crate::controller::crash_dumps;
use crate::controller::records::{self, RecordError};
use crate::controller::request::WorkloadRequest;
use crate::query::assets::TrialAssets;
use crate::storage::asset_home::AssetHome;
use crate::storage::build::{StorageBuildContext, build_library_asset};
use crate::storage::{catalog, flat};
use gendb_artifacts::{ContentId, ObjectStore};
use gendb_frontend::parser::SqlParser;
use gendb_runtime::serve::{AdmittedPackage, admitted_package};
use gendb_storage::versions::CurrentCapture;
use gendb_verification::admission::AdmissionError;
use gendb_verification::admission::execution::CandidateRunner;
use gendb_verification::admission::storage::{AssetLookup, check_storage_assumptions, lookup_storage_asset, run_constraints_digest};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

/// The run's record of the preparation (module documentation).
pub const RECORD_FILE: &str = "designed-storage.json";

/// Prepare the admitted storages' assets for `request` (read from `request_path`) over its data in `run_dir`
/// (module documentation); `worker`: the executable that runs the stored builders (`<worker> worker REQUEST RESULT`).
pub fn prepare_designed_storage(request_path: &Path, run_dir: &Path, worker: &Path) -> Result<Value, WorkloadError> {
    let _ = crash_dumps::contain();
    let started = Instant::now();
    let request = WorkloadRequest::read(request_path)?;
    request.validate()?;
    if request.storage_policy.is_fixed_flat() {
        return Err(WorkloadError::invalid("prepare-designed-storage builds admitted designed storages; a fixed_flat request is prepared by prepare-flat-storage"));
    }
    if request.engine.is_some() {
        return Err(WorkloadError::invalid("prepare-designed-storage prepares a template request's storages, not an engine run's"));
    }
    records::create_dir(run_dir)?;
    let root = run_dir.canonicalize().map_err(|e| RecordError::new(run_dir, e))?;
    record_route(&root, Route::DesignedPreparation)?;
    record_request(&root, &serde_json::to_value(&request).map_err(|e| WorkloadError::invalid(e.to_string()))?)?;
    let parser = SqlParser::from_environment().map_err(WorkloadError::Frontend)?;
    let (statements, refused, data) = prepare_statements_capture(&request, &root, &parser)?;
    let capture_ns = started.elapsed().as_nanos() as u64;
    let store = ObjectStore::open_existing(&request.library).map_err(|e| WorkloadError::invalid(format!("library {}: {e}", request.library.display())))?;
    let capture = CurrentCapture::of(&data.capture.current()).map_err(|e| WorkloadError::invalid(format!("the capture: {e}")))?;
    let tables = &statements[0].1.instance.doc.tables;
    let runner = CandidateRunner { worker: worker.to_path_buf() };
    let mut trials = TrialAssets::open(&root).map_err(|e| WorkloadError::invalid(e.to_string()))?;
    let keep = BTreeSet::new();
    let home = AssetHome::Library;
    let mut context = StorageBuildContext {
        library: &request.library,
        locks: &request.host_locks,
        runner: &runner,
        capture: &data.capture,
        statements: &[],
        tables,
        build_workers: request.hardware.threads.iter().copied().max().unwrap_or(1) as u32,
        trials: &mut trials,
        keep: &keep,
        policy: &request.storage_policy,
        allowance: request.data_allowance.as_ref().map(|a| a.live_bytes),
        home: &home,
        asset_upkeep: None,
    };
    let builds_started = Instant::now();
    let mut storages = Storages { rows: BTreeMap::new(), out: root.join("builds") };
    let mut statement_rows = vec![];
    for (index, statement) in &statements {
        let name = request.queries[*index].name.clone().unwrap_or_else(|| format!("q{:02}", index + 1));
        let row = match admitted_package(&store, &statement.instance) {
            Ok(Some(AdmittedPackage::StoredDataV4 { statement: key, resolved, .. })) => {
                let mut uses = vec![];
                let mut missing = vec![];
                for storage_use in &resolved.package.storage_uses {
                    let outcome = storages.ensure(&mut context, &store, storage_use.package, &capture);
                    if let Some(reason) = outcome {
                        missing.push(json!({"storage":storage_use.name,"package":storage_use.package,"reason":reason}));
                    }
                    uses.push(json!({"name":storage_use.name,"package":storage_use.package}));
                }
                json!({"query":name,"index":index,"statement":key,"admission":resolved.admission_id,"package":resolved.admission.package,"storage_uses":uses,
                    "servable":missing.is_empty(),"not_servable":missing})
            }
            Ok(Some(AdmittedPackage::SavedV3 { statement: key, .. })) => {
                json!({"query":name,"index":index,"statement":key,"servable":true,"storage_uses":[],"note":"a saved ABI v3 package: it reads no storage"})
            }
            Ok(None) => json!({"query":name,"index":index,"servable":false,"not_servable":[{"reason":"no admitted package of this statement in the library"}]}),
            Err(error) => json!({"query":name,"index":index,"servable":false,"not_servable":[{"reason":format!("the admitted package: {error}")}]}),
        };
        statement_rows.push(row);
    }
    let builds_ns = builds_started.elapsed().as_nanos() as u64;
    let refused: Vec<Value> = refused.into_iter().map(|(index, record)| json!({"index":index,"query":request.queries[index].name,"servable":false,"refusal":record})).collect();
    let servable = statement_rows.iter().filter(|r| r["servable"] == true).count();
    let rows: Vec<Value> = storages.rows.into_values().collect();
    let record = json!({
        "format_version": 1,
        "status": "closed",
        "route": "prepare-designed-storage",
        "prepared_workload": data.source.root(),
        "library": request.library,
        "statements": statement_rows,
        "refused_statements": refused,
        "servable_statements": servable,
        "storages": rows,
        "built": rows.iter().filter(|r| r["outcome"] == "built").count(),
        "reused": rows.iter().filter(|r| r["outcome"] == "reused").count(),
        "refused": rows.iter().filter(|r| r["outcome"] == "refused").count(),
        "capture_ns": capture_ns,
        "builds_ns": builds_ns,
        "wall_ns": started.elapsed().as_nanos() as u64,
        "data_preparation": {"record":data.record,"preparation_ns":data.preparation_ns as u64,"report":data.report},
        "meaning": "the admitted storages' assets over this capture, built by their stored builders (no Verus, no query run, no admission); serve the request's statements with prepared_workload = this capture and the same library",
    });
    records::write_new_json(&records::next_free_record(&root, RECORD_FILE, "designed-storage"), &record)?;
    publish_summary(&root, &record)?;
    Ok(record)
}

/// The storages of one preparation: one row per storage package (module documentation), and where the builds'
/// evidence goes.
struct Storages {
    rows: BTreeMap<ContentId, Value>,
    out: std::path::PathBuf,
}

impl Storages {
    /// The asset of the admitted storage `package` for `capture`, its derivation sources first: `None` when it has
    /// one (found or built now), else the reason it has none. Each package is decided once.
    fn ensure(&mut self, context: &mut StorageBuildContext<'_>, store: &ObjectStore, package: ContentId, capture: &CurrentCapture) -> Option<String> {
        if let Some(row) = self.rows.get(&package) {
            return (row["outcome"] == "refused").then(|| row["reason"].as_str().unwrap_or_default().to_string());
        }
        let started = Instant::now();
        let (outcome, mut row) = match self.decide(context, store, package, capture) {
            Ok((built, row)) => (if built { "built" } else { "reused" }, row),
            Err((name, reason)) => ("refused", json!({"name":name,"reason":reason})),
        };
        row["package"] = json!(package);
        row["outcome"] = json!(outcome);
        row["step_wall_ns"] = json!(started.elapsed().as_nanos() as u64);
        let reason = (outcome == "refused").then(|| row["reason"].as_str().unwrap_or_default().to_string());
        self.rows.insert(package, row);
        reason
    }

    /// The asset of `package` (its sources first): whether this call built it, and its row; or the storage's name and
    /// the reason it has no asset.
    fn decide(&mut self, context: &mut StorageBuildContext<'_>, store: &ObjectStore, package: ContentId, capture: &CurrentCapture) -> Result<(bool, Value), (String, String)> {
        let unnamed = |error: AdmissionError| (package.to_hex(), error.to_string());
        let (record, declaration) = catalog::admitted_storage(store, package).map_err(unnamed)?;
        let name = record.name.clone();
        let named = |error: AdmissionError| (name.clone(), error.to_string());
        let declared = run_constraints_digest(context.tables).map_err(named)?;
        check_storage_assumptions(&record, declared).map_err(named)?;
        if let Some(reason) = context.policy.ineligible(store, package, &name).map_err(named)? {
            return Err((name, reason));
        }
        if let Some(derivation) = record.derived_from.as_ref() {
            for source in &derivation.sources {
                if let Some(reason) = self.ensure(context, store, source.package, capture) {
                    return Err((name, format!("its source storage {} has no asset for this capture: {reason}", source.name)));
                }
            }
        }
        let asset = match lookup_storage_asset(store, package, capture, declared).map_err(named)? {
            AssetLookup::Published(asset) => asset,
            AssetLookup::Absent(_) if flat::flat_ineligibility(store, package, &name).map_err(named)?.is_none() => return Err((name.clone(), flat::not_prepared(&name).to_string())),
            AssetLookup::Absent(slot) => {
                let _lease = context.locks.long_work().map_err(|e| (name.clone(), format!("the host's long-work lease: {e}")))?;
                build_library_asset(context, store, slot, &record, &declaration, capture, &self.out.join(&name)).map_err(named)?
            }
        };
        Ok((asset.built, json!({"name":name,"asset":asset.id,"directory":asset.directory,"storage_bytes":asset.asset.storage_bytes,"build_wall_ns":asset.asset.build_wall_ns,
            "built_now":asset.built})))
    }
}
