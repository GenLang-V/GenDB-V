//! The import route (`gendb import REQUEST.json PUBLISHED_DIR RUN_DIR`): the packages of a published run folder
//! (`crate::published`, for example GenDB-V's `results/<workload>/<run>/`) admitted into the request's library without
//! any author, over the request's own dataset at any scale. `gendb serve` and `gendb evaluate` then run them like
//! synthesized packages.
//!
//! Phases:
//! 1. request: read and validated as for `synthesize`; an engine request, or a query naming `reselect_from` or
//!    `continue_from`, is refused. The published folder is read, and every request query must match exactly one
//!    published query by its template text (otherwise the import is refused before anything is written);
//! 2. lifecycle: the run's immutable `request.json`, its published folder (`published.json`) and route `import`; a
//!    rerun names the same request and folder, and a rerun of a closed import returns its summary;
//! 3. preparation (`preparation::prepare_workload`, as for `synthesize`): statements, the capture of the request's
//!    dataset, every statement's preflight under the request's validation policy; refusals close their query;
//! 4. storages (not under `fixed_flat`): every published storage the ready queries read, with the storages it is built
//!    from, sources first. Each is seeded from its published author files and manifest and frozen with fresh framework
//!    files. When the library already admitted a version equal to it ([`equal_admitted_version`]: the same author
//!    files, stored columns, admitted sources, constraint assumption, stored-data declaration and code generation;
//!    usable in this run), that admitted version is used as it is, as a `continue_from` incumbent uses the storages
//!    its source admitted: nothing is verified, built or registered again. Otherwise it is verified and compiled
//!    whole, built over this run's data and registered in the library: the path of the `storage_register` tool
//!    (`Workbench::check_storage`, `Workbench::register`). `<run>/storages/<name>-v<N>/registration.json` (written
//!    last) makes a rerun reuse it; a refused attempt is recorded beside it and refuses the storages built from it and
//!    the queries that read them. Under `fixed_flat` the queries read the prepared flat storages (`gendb
//!    prepare-flat-storage` with the same request first);
//! 5. queries: one import session per ready query (`controller::import`, at most `max_concurrent_queries` at once):
//!    its author files frozen with fresh framework files over the admitted storages, evaluated, qualified and closed by
//!    the query role;
//! 6. summary: what was admitted and what was refused, with the reason; `prepared_workload` names this run's prepared
//!    data, which the serving request (`gendb serve`) and the evaluation request (`gendb evaluate`) read.
//!
//! The import writes no output home (the published folder is the readable output); a request's `output_home` and
//! `workload_storage` are not used.
//!
//! Trust: outside the TCB, like the controller. Nothing published is trusted; admission decisions are those of the
//! normal storage and query paths.

use super::lifecycle::{Route, is_resumable, latest_summary, publish_summary, query_directory, record_refusal, record_request, record_route};
use super::preparation::{PreparedData, PreparedQuery, prepare_workload};
use super::sessions::{bench, query_session, socket_directory};
use super::{WorkloadError, preparation_summary, refuse_engine_request};
use crate::controller::crash_dumps;
use crate::controller::import::{ImportCandidate, ImportSession, run_import_sessions};
use crate::controller::records::{self, RecordError, now_unix_ms};
use crate::controller::request::WorkloadRequest;
use crate::controller::session::RetainedRole;
use crate::published::{PublishedQuery, PublishedRun, PublishedStorage, seed_storage_workspace};
use crate::query::QuerySession;
use crate::query::candidate::CompilerChoice;
use crate::storage::catalog;
use crate::storage::freeze::{FrozenStorage, freeze_storage};
use crate::storage::manifest::DataPolicy;
use crate::storage::policy::StoredDataPolicy;
use gendb_artifacts::verus::{self as library_records, VerusDerivationV1, VerusSourceOwnerV1, VerusStoragePackageV1};
use gendb_artifacts::{ContentId, ObjectStore, blob_id};
use gendb_frontend::ast::TableDef;
use gendb_frontend::parser::SqlParser;
use gendb_verification::admission::storage::run_constraints_digest;
use gendb_verification::admission::{AdmissionError, FailureClass};
use gendb_verification::obligations::DeclaredSource;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// The record of an admitted imported storage (`<run>/storages/<name>-v<N>/registration.json`), written last.
const REGISTRATION_FILE: &str = "registration.json";
/// The run's published folder (`<run>/published.json`), written once.
const PUBLISHED_FILE: &str = "published.json";

/// Import the published packages of `published_dir` for `request` (read from `request_path`) in the run directory
/// `run_dir` (see the module documentation). `framework_executable` is the running gendb binary (it runs candidate
/// libraries as `gendb worker`). Returns the import summary.
pub async fn import(request_path: &Path, published_dir: &Path, run_dir: &Path, framework_executable: &Path) -> Result<Value, WorkloadError> {
    // Before any child starts: every process of the run inherits it; the outcome is observed, never assumed.
    let _ = crash_dumps::contain();
    let request = WorkloadRequest::read(request_path)?;
    request.validate()?;
    refuse_engine_request(&request)?;
    if request.cases.is_some() {
        return Err(WorkloadError::invalid("an import admits published packages without an author: a request with cases is a synthesis request"));
    }
    if let Some(index) = request.queries.iter().position(|q| q.reselect_from.is_some() || q.continue_from.is_some()) {
        return Err(WorkloadError::invalid(format!("queries[{index}] names reselect_from or continue_from: an import admits published packages, not another session's")));
    }
    let published = PublishedRun::read(published_dir).map_err(|e| WorkloadError::invalid(format!("published run: {e}")))?;
    let matched = match_queries(&request, &published)?;
    records::create_dir(run_dir)?;
    let root = run_dir.canonicalize().map_err(|e| RecordError::new(run_dir, e))?;
    record_route(&root, Route::Import)?;
    record_request(&root, &serde_json::to_value(&request).map_err(|e| WorkloadError::invalid(e.to_string()))?)?;
    record_published(&root, &published.root)?;
    if let Some(summary) = latest_summary(&root)?
        && summary["status"] == "closed"
    {
        return Ok(summary);
    }
    let parser = SqlParser::from_environment().map_err(WorkloadError::Frontend)?;
    let prepared = prepare_workload(&request, &root, &parser, framework_executable).await?;
    let preparation = preparation_summary(&prepared);
    let Some(data) = prepared.data.as_ref() else {
        let queries: Vec<Value> = prepared.queries.iter().map(|q| match q {
            PreparedQuery::Refused(record) => record.clone(),
            PreparedQuery::Ready(_) => unreachable!("data is prepared when a statement is ready"),
        }).collect();
        return finish(&root, &request, &published, &matched, vec![], queries, preparation, None);
    };
    let ready: Vec<Arc<QuerySession>> = prepared.queries.iter().filter_map(|q| match q {
        PreparedQuery::Ready(session) => Some(session.clone()),
        PreparedQuery::Refused(_) => None,
    }).collect();
    let ready_published: Vec<&PublishedQuery> = prepared.queries.iter().zip(&matched).filter(|(q, _)| matches!(q, PreparedQuery::Ready(_))).map(|(_, p)| *p).collect();
    let (storages, storage_records) = match request.storage_policy.is_fixed_flat() {
        true => (StorageUses::Flat(flat_packages(&request, data, &ready)?), vec![]),
        false => {
            let plan = published.storage_plan(&ready_published).map_err(|e| WorkloadError::invalid(format!("published run: {e}")))?;
            let (outcomes, records) = import_storages(&request, &root, &plan, &published, data, ready, &parser)?;
            (StorageUses::Imported(outcomes), records)
        }
    };
    let queries = import_queries(&request, &root, &published, &matched, prepared.queries, data, &storages, &parser)?;
    finish(&root, &request, &published, &matched, storage_records, queries, preparation, Some(data.source.root().to_path_buf()))
}

/// Record the run's published folder once (`<run>/published.json`), or refuse a rerun that names another one.
fn record_published(root: &Path, published: &Path) -> Result<(), WorkloadError> {
    let path = root.join(PUBLISHED_FILE);
    if !path.exists() {
        return Ok(records::write_new_json(&path, &json!({"format_version":1,"published_run":published}))?);
    }
    let recorded: Value = records::read_json(&path)?;
    if recorded["published_run"] != json!(published) {
        return Err(WorkloadError::invalid(format!("this run imports {}; use another run directory to import {}", recorded["published_run"], published.display())));
    }
    Ok(())
}

/// Each request query's published package: the one published query with the same template text. Any query without
/// exactly one refuses the import (named), before anything is written.
fn match_queries<'a>(request: &WorkloadRequest, published: &'a PublishedRun) -> Result<Vec<&'a PublishedQuery>, WorkloadError> {
    let mut matched = vec![];
    let mut unmatched = vec![];
    for (index, query) in request.queries.iter().enumerate() {
        match published.queries_for_sql(&query.sql).as_slice() {
            [one] => matched.push(*one),
            found => unmatched.push(format!("queries[{index}] ({}): {} published queries have its template text", query.name.as_deref().unwrap_or("unnamed"), found.len())),
        }
    }
    if !unmatched.is_empty() {
        let names: Vec<&str> = published.queries.iter().map(|q| q.name.as_str()).collect();
        return Err(WorkloadError::invalid(format!(
            "published_package_missing: every request query needs the published query with the same template text (query.sql) in {} (published: {}); {}",
            published.root.display(),
            names.join(", "),
            unmatched.join("; ")
        )));
    }
    Ok(matched)
}

/// The admitted package of each storage a query reads.
enum StorageUses {
    /// `fixed_flat`: the library's current flat package of each storage name.
    Flat(BTreeMap<String, ContentId>),
    /// Otherwise: per published storage (`<name>-v<N>`), its imported package or why it was refused.
    Imported(BTreeMap<String, Result<ContentId, String>>),
}

impl StorageUses {
    /// The admitted packages `query` reads, in use order, or why one has none.
    fn of(&self, published: &PublishedRun, query: &PublishedQuery) -> Result<Vec<(String, ContentId)>, String> {
        query
            .uses
            .iter()
            .map(|name| {
                let package = match self {
                    StorageUses::Flat(packages) => packages
                        .get(name)
                        .copied()
                        .ok_or_else(|| format!("flat_storage_not_prepared: the query reads {name}, which is not a prepared flat storage of this library")),
                    StorageUses::Imported(outcomes) => {
                        let storage = published.storage_read_by(&query.crate_src, name)?;
                        match outcomes.get(&storage.label()) {
                            Some(Ok(package)) => Ok(*package),
                            Some(Err(reason)) => Err(format!("published_storage_refused: storage {} was not imported ({reason})", storage.label())),
                            None => Err(format!("storage {} was not planned", storage.label())),
                        }
                    }
                }?;
                Ok((name.clone(), package))
            })
            .collect()
    }
}

/// Under `fixed_flat`: the current flat package of every table's flat storage (prepared by `gendb prepare-flat-storage`;
/// `prepare_workload` has already refused a library without them).
fn flat_packages(request: &WorkloadRequest, data: &PreparedData, ready: &[Arc<QuerySession>]) -> Result<BTreeMap<String, ContentId>, WorkloadError> {
    let store = ObjectStore::open(&request.library).map_err(|e| WorkloadError::invalid(format!("library: {e}")))?;
    let capture = gendb_storage::versions::CurrentCapture::of(&data.capture.current()).map_err(|e| WorkloadError::invalid(e.to_string()))?;
    let Some(statement) = ready.first() else { return Ok(BTreeMap::new()) };
    let schema = &statement.statement().instance.doc.tables;
    let ready = crate::storage::flat::flat_readiness(&store, schema, &capture).map_err(|e| WorkloadError::invalid(e.to_string()))?;
    let records = ready.map_err(|missing| WorkloadError::invalid(format!("flat_storage_not_prepared: {}", missing.join("; "))))?;
    records
        .iter()
        .map(|record| {
            let name = record["storage"].as_str().unwrap_or_default().to_string();
            let package = serde_json::from_value(record["package"].clone()).map_err(|e| WorkloadError::invalid(format!("flat storage {name}: {e}")))?;
            Ok((name, package))
        })
        .collect()
}

/// Phase 4: import every planned storage in order on one bench over the ready statements (the workload storage
/// session's bench). Returns each storage's outcome by label and the summary records in plan order.
fn import_storages(
    request: &WorkloadRequest,
    root: &Path,
    plan: &[&PublishedStorage],
    published: &PublishedRun,
    data: &PreparedData,
    statements: Vec<Arc<QuerySession>>,
    parser: &SqlParser,
) -> Result<(BTreeMap<String, Result<ContentId, String>>, Vec<Value>), WorkloadError> {
    let mut outcomes: BTreeMap<String, Result<ContentId, String>> = BTreeMap::new();
    let mut summaries = vec![];
    if plan.is_empty() {
        return Ok((outcomes, summaries));
    }
    let directory = root.join("storages");
    let mut bench = bench(request, data, statements, parser);
    let workspace = bench.open_workspace(&directory.join("author")).map_err(|e| WorkloadError::invalid(format!("storage import workspace: {e}")))?;
    let store = bench.store().map_err(|e| WorkloadError::invalid(format!("library: {e}")))?;
    for storage in plan {
        let label = storage.label();
        let storage_dir = directory.join(&label);
        records::create_dir(&storage_dir)?;
        let registration = storage_dir.join(REGISTRATION_FILE);
        if registration.exists() {
            let record: Value = records::read_json(&registration)?;
            let package: Option<ContentId> = serde_json::from_value(record["package"].clone()).ok();
            let versions = library_records::storage_versions(&store, &storage.name).map_err(|e| WorkloadError::invalid(format!("library: {e}")))?;
            if let Some(package) = package.filter(|p| versions.iter().any(|(_, admitted)| admitted.package == *p)) {
                outcomes.insert(label.clone(), Ok(package));
                summaries.push(storage_outcome(&label, &record, &registration));
                continue;
            }
        }
        let sources: Result<Vec<(String, ContentId)>, String> = published.sources_of(storage).and_then(|sources| {
            sources
                .iter()
                .map(|source| match outcomes.get(&source.label()) {
                    Some(Ok(package)) => Ok((source.name.clone(), *package)),
                    Some(Err(reason)) => Err(format!("its source storage {} was not imported ({reason})", source.label())),
                    None => Err(format!("its source storage {} was not planned before it", source.label())),
                })
                .collect()
        });
        let attempt = storage_dir.join(format!("attempt-{}", now_unix_ms()));
        let outcome = sources.map_err(AdmissionError::refusal).and_then(|sources| {
            let manifest = seed_storage_workspace(storage, &sources, &workspace).map_err(AdmissionError::tool)?;
            records::create_dir(&attempt).map_err(AdmissionError::tool)?;
            let frozen_dir = attempt.join("frozen");
            let frozen = freeze_storage(&workspace, &manifest, &frozen_dir, bench.schema(), Some(&store), &BTreeMap::new())?;
            let published_record = json!({"format_version":1,"storage":label,"name":storage.name,"published_storage":storage.crate_src,"attempt":attempt});
            let content = StorageContent::of_frozen(&frozen, &frozen_dir)?;
            if let Some(admitted) = equal_admitted_version(&store, bench.schema(), &request.storage_policy, &storage.name, &content)? {
                let mut record = published_record;
                record["package"] = json!(admitted.package);
                record["admission"] = json!(admitted.admission);
                record["admitted_now"] = json!(false);
                record["reused"] = json!(REUSED_ADMITTED_VERSION);
                return Ok((admitted.package, record));
            }
            let (mut checked, _) = bench.check_storage(&frozen, &frozen_dir, &attempt.join("check"), &BTreeSet::new())?;
            let registered_by = json!({"role":"import","published_storage":storage.crate_src,"run":root});
            let admitted = bench.register(&mut checked, &frozen, registered_by)?;
            let mut record = published_record;
            record["package"] = json!(admitted.package);
            record["admission"] = json!(admitted.admission);
            record["asset"] = json!(admitted.asset);
            record["admitted_now"] = json!(admitted.admitted_now);
            record["check"] = checked.record;
            Ok((admitted.package, record))
        });
        match outcome {
            Ok((package, record)) => {
                records::write_new_json(&registration, &record)?;
                match record["reused"].is_string() {
                    true => eprintln!("import: storage {label} is the library's admitted version (package {package})"),
                    false => eprintln!("import: storage {label} admitted (package {package})"),
                }
                outcomes.insert(label.clone(), Ok(package));
                summaries.push(storage_outcome(&label, &record, &registration));
            }
            Err(error) => {
                let path = storage_dir.join(format!("refusal-{}.json", now_unix_ms()));
                let record = json!({"format_version":1,"storage":label,"published_storage":storage.crate_src,"attempt":attempt,
                    "failure_class":error.class,"error":error.to_string(),"resumable":error.class == FailureClass::ToolFailure});
                records::write_new_json(&path, &record)?;
                eprintln!("import: storage {label} refused ({})", error);
                outcomes.insert(label.clone(), Err(error.to_string()));
                summaries.push(json!({"storage":label,"status":"refused","failure_class":error.class,"error":error.to_string(),
                    "resumable":record["resumable"],"record":path}));
            }
        }
    }
    Ok((outcomes, summaries))
}

/// The summary entry of an admitted storage (`reused`: present when it is the library's admitted version).
fn storage_outcome(label: &str, record: &Value, path: &Path) -> Value {
    let mut outcome = json!({"storage":label,"status":"admitted","package":record["package"],"admission":record["admission"],"asset":record["asset"],
        "admitted_now":record["admitted_now"],"record":path});
    if record["reused"].is_string() {
        outcome["reused"] = record["reused"].clone();
    }
    outcome
}

/// What decides whether a published storage is a version the library already admitted ([`equal_admitted_version`]).
/// Framework files are not part of it: a fresh generation may differ in text from the admitted build's, and the
/// admitted version carries its own checked build, which a query's admission composes with as with any admitted
/// storage. The descriptive texts (part labels, layout, the reasons of the part declarations) are not part of it
/// either: a published manifest may omit them.
#[derive(Clone, Debug, PartialEq, Eq)]
struct StorageContent {
    /// Author files (the interface and the builder), relative to the crate's `src/`, with the blob id of their bytes.
    author_files: BTreeMap<String, ContentId>,
    /// The stored columns (the declaration the framework files are generated from).
    declaration: DeclaredSource,
    /// The admitted storages it is built from, in use order, and the one it extends.
    derivation: Option<VerusDerivationV1>,
    /// Whether its builder assumes the run's declared integrity constraints (storage entry v2).
    assumes_declared_constraints: bool,
    /// The stored-data declaration per part: part, table, kind and columns (empty for the free-text form).
    declared_parts: Vec<(usize, String, String, Vec<String>)>,
    /// rustc code generation options, as Verus is given them (`opt-level=<n>`, `target-cpu=<cpu>`).
    codegen: Vec<String>,
}

impl StorageContent {
    /// The content of the frozen storage `frozen` (frozen under `frozen_dir`).
    fn of_frozen(frozen: &FrozenStorage, frozen_dir: &Path) -> Result<Self, AdmissionError> {
        let src = frozen_dir.join("crate").join("src");
        let author_files = frozen
            .author_files
            .iter()
            .map(|path| Ok((path.clone(), blob_id(&std::fs::read(src.join(path)).map_err(AdmissionError::tool)?))))
            .collect::<Result<_, AdmissionError>>()?;
        Ok(Self {
            author_files,
            declaration: frozen.declaration.clone(),
            derivation: frozen.derivation.clone(),
            assumes_declared_constraints: frozen.manifest.uses_declared_constraints,
            declared_parts: declared_parts(&frozen.manifest.data_policy),
            codegen: compiler_codegen(&frozen.compiler),
        })
    }

    /// The content of the admitted package `id` (`package` its record): its checked build's author sources and
    /// codegen options, its record, and the stored-data declaration of its registration.
    fn of_admitted(store: &ObjectStore, id: ContentId, package: &VerusStoragePackageV1) -> Result<Self, AdmissionError> {
        let build = library_records::storage_build(store, package).map_err(AdmissionError::tool)?;
        let author_files = build.sources.iter().filter(|s| s.owner == VerusSourceOwnerV1::Agent).map(|s| (s.path.clone(), s.blob)).collect();
        let declaration = serde_json::from_value(package.declaration.clone()).map_err(|e| AdmissionError::tool(format!("storage {} declaration: {e}", package.name)))?;
        let description = catalog::description_of(store, id, &package.name)?;
        let data_policy: DataPolicy = serde_json::from_value(description["data_policy"].clone()).unwrap_or_default();
        Ok(Self {
            author_files,
            declaration,
            derivation: package.derived_from.clone(),
            assumes_declared_constraints: package.assumed_constraints.is_some(),
            declared_parts: declared_parts(&data_policy),
            codegen: build_codegen(&build.argv),
        })
    }
}

/// The codegen options a frozen crate's compiler choice gives Verus (as `gendb_verification::verus::verus_args`
/// writes them after `-C`).
fn compiler_codegen(choice: &CompilerChoice) -> Vec<String> {
    let mut codegen = vec![format!("opt-level={}", choice.opt_level.min(3))];
    codegen.extend(choice.target_cpu.as_ref().map(|cpu| format!("target-cpu={cpu}")));
    codegen
}

/// The codegen options of a recorded Verus argv: every value after `-C`, in order.
fn build_codegen(argv: &[String]) -> Vec<String> {
    argv.windows(2).filter(|pair| pair[0] == "-C").map(|pair| pair[1].clone()).collect()
}

/// The meaning of a stored-data declaration, without its reasons: per part, its index, table, kind and columns.
fn declared_parts(policy: &DataPolicy) -> Vec<(usize, String, String, Vec<String>)> {
    match policy {
        DataPolicy::Parts(parts) => parts.iter().map(|p| (p.part, p.table.clone(), p.kind.name().to_string(), p.columns.clone())).collect(),
        DataPolicy::Text(_) => vec![],
    }
}

/// `reused` of a registration record whose storage is the library's admitted version.
const REUSED_ADMITTED_VERSION: &str = "the library's admitted version of this published storage (equal content): used as admitted, not verified, built or registered again";

/// An admitted version of a storage, by its admission and package.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AdmittedVersion {
    admission: ContentId,
    package: ContentId,
}

/// The newest admitted version of storage `name` whose content equals `content` and which this run may use: its
/// builder's constraint assumption fits the run's declarations over `schema` (the exact-set rule) and `policy` does
/// not exclude it. `None` when there is none (the published storage is then checked and registered as a new version).
fn equal_admitted_version(
    store: &ObjectStore,
    schema: &[TableDef],
    policy: &StoredDataPolicy,
    name: &str,
    content: &StorageContent,
) -> Result<Option<AdmittedVersion>, AdmissionError> {
    let declared = run_constraints_digest(schema)?;
    for (admission, version) in library_records::storage_versions(store, name).map_err(AdmissionError::tool)? {
        let package: VerusStoragePackageV1 = store.read(version.package).and_then(|o| o.decode()).map_err(AdmissionError::tool)?;
        if package.check_declared_constraints(declared).is_err() || policy.ineligible(store, version.package, name)?.is_some() {
            continue;
        }
        if StorageContent::of_admitted(store, version.package, &package)? == *content {
            return Ok(Some(AdmittedVersion { admission, package: version.package }));
        }
    }
    Ok(None)
}

/// Phase 5: one import session per ready query whose storages are admitted; the others are refused by name. Returns
/// one outcome per request query, in request order.
#[allow(clippy::too_many_arguments)]
fn import_queries(
    request: &WorkloadRequest,
    root: &Path,
    published: &PublishedRun,
    matched: &[&PublishedQuery],
    queries: Vec<PreparedQuery>,
    data: &PreparedData,
    storages: &StorageUses,
    parser: &SqlParser,
) -> Result<Vec<Value>, WorkloadError> {
    let sockets = socket_directory()?;
    let mut outcomes: Vec<Option<Value>> = vec![];
    let mut sessions = vec![];
    for (index, query) in queries.into_iter().enumerate() {
        let source = matched[index];
        let session = match query {
            PreparedQuery::Refused(record) => {
                outcomes.push(Some(record));
                continue;
            }
            PreparedQuery::Ready(session) => session,
        };
        match storages.of(published, source) {
            Err(reason) => {
                let record = json!({"status":"refused","sql":request.queries[index].sql,"error":reason,"failure_class":"published_storage_refused",
                    "inference_dispatched":false,"calls":0,"iterations":0,"published_query":source.name,
                    "reason":"refused before its import session: a storage it reads has no admitted package in this import"});
                record_refusal(root, index, &record)?;
                outcomes.push(Some(record));
            }
            Ok(uses) => {
                let directory = query_directory(root, index);
                let (role, run_request) = query_session(request, index, session, data, parser);
                let role = RetainedRole::start(role, &directory, &sockets)?;
                let candidate = ImportCandidate { published_run: published.root.clone(), query: source.clone(), uses };
                sessions.push(ImportSession { directory, request: run_request, role, candidate, on_close: None });
                outcomes.push(None);
            }
        }
    }
    eprintln!("import: {} query sessions, {} at a time (max_concurrent_queries)", sessions.len(), request.max_concurrent_queries.min(sessions.len()));
    let mut completed = run_import_sessions(sessions, &root.join("queries"), request.max_concurrent_queries)?.into_iter();
    Ok(outcomes.into_iter().map(|outcome| outcome.unwrap_or_else(|| completed.next().unwrap_or(Value::Null))).collect())
}

/// Phase 6: the import summary (closed, or resumable when a session or a storage stopped in the framework), published
/// as the run's newest summary. `matched`: each request query's published query.
#[allow(clippy::too_many_arguments)]
fn finish(
    root: &Path,
    request: &WorkloadRequest,
    published: &PublishedRun,
    matched: &[&PublishedQuery],
    storages: Vec<Value>,
    sessions: Vec<Value>,
    preparation: Value,
    prepared_workload: Option<PathBuf>,
) -> Result<Value, WorkloadError> {
    let queries: Vec<Value> = request
        .queries
        .iter()
        .zip(sessions)
        .enumerate()
        .map(|(index, (query, outcome))| query_outcome(root, index, query.name.as_deref(), &matched[index].name, outcome))
        .collect();
    let admitted: Vec<&Value> = queries.iter().filter(|q| q["status"] == "admitted").map(|q| &q["query"]).collect();
    let mut summary = json!({"status":"closed","route":"import","published_run":published.root,
        "admitted":{"storages":storages.iter().filter(|s| s["status"] == "admitted").map(|s| &s["storage"]).collect::<Vec<_>>(),"queries":admitted},
        "refused":storages.iter().filter(|s| s["status"] != "admitted").chain(queries.iter().filter(|q| q["status"] != "admitted")).collect::<Vec<_>>(),
        "storages":storages,"queries":queries,"preparation":preparation,"storage_policy":request.storage_policy.kind(),
        "prepared_workload":prepared_workload,"library":request.library,"inference_dispatched":false,"reported_cost_usd":"0",
        "not_used":{"output_home":request.output_home,"workload_storage":request.workload_storage.is_some()},
        "scope":"published packages admitted without an author: each published crate's author files frozen with this run's framework files, verified and compiled whole by Verus, storages built over this run's data, queries evaluated and qualified under the request's validation policy; serve them with gendb serve (prepared_workload above) or measure them with gendb evaluate"});
    let storage_resumable = summary["storages"].as_array().is_some_and(|s| s.iter().any(|s| s["resumable"] == true));
    if is_resumable(&summary) || storage_resumable {
        summary["status"] = json!("resumable");
    }
    publish_summary(root, &summary)?;
    Ok(summary)
}

/// The summary entry of request query `index` (`name`, importing the published query `published`): admitted (with its
/// admission), refused (with why) or a framework error; `session` names the full record.
fn query_outcome(root: &Path, index: usize, name: Option<&str>, published: &str, outcome: Value) -> Value {
    let qualified = outcome["qualification"][0]["result"]["qualified"] == true;
    let status = match outcome["status"].as_str() {
        Some("closed") if qualified => "admitted",
        Some("framework_error" | "accounting_unresolved") => "framework_error",
        _ => "refused",
    };
    let error = [&outcome["qualification"][0]["result"]["error"], &outcome["trajectory"][0]["evaluation"]["error"], &outcome["error"]]
        .into_iter()
        .find(|e| !e.is_null())
        .cloned()
        .unwrap_or(Value::Null);
    json!({"query":name.map(str::to_string).unwrap_or_else(|| format!("query-{index:04}")),"status":status,
        "published_query":published,
        "admission":outcome["qualification"][0]["result"]["admission"],"error":if status == "admitted" { Value::Null } else { error },
        "resumable":status == "framework_error","session":query_directory(root, index).join("summary.json")})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::storage::engine_library::tests::{Fixture, payload, remove_scratch, schema};

    /// The content of the fixture's admitted storage `name` storing `lineitem(l_a, l_b)` as one base payload part,
    /// as a frozen published copy of it would have (the fixture's build records no codegen option).
    fn fixture_content(name: &str) -> StorageContent {
        let selection = BTreeMap::from([(0, BTreeSet::from([0, 1]))]);
        StorageContent {
            author_files: BTreeMap::from([
                ("builder/mod.rs".to_string(), blob_id(format!("BUILDER {name}").as_bytes())),
                (format!("stores/{name}/interface/mod.rs"), blob_id(format!("INTERFACE {name}").as_bytes())),
            ]),
            declaration: DeclaredSource::for_storage(&schema(), &selection).unwrap(),
            derivation: None,
            assumes_declared_constraints: false,
            declared_parts: vec![(0, "lineitem".into(), "base_payload".into(), vec!["l_a".into(), "l_b".into()])],
            codegen: vec![],
        }
    }

    /// A published storage equal to an admitted version is that version (the import then verifies, builds and
    /// registers nothing); any difference in an author file, the stored columns, the sources, the constraint
    /// assumption, the stored-data declaration or the codegen options makes it a new version. The reasons of a part
    /// declaration are not compared.
    #[test]
    fn a_published_storage_equal_to_an_admitted_version_is_that_version() {
        let root = crate::controller::test_support::scratch_root("import-equal-admitted-storage");
        let mut fixture = Fixture::new(&root, "library");
        let package = fixture.storage("store_a", &[(0, &[0, 1])], payload("lineitem", &["l_a", "l_b"]), None, 1);
        let physical = StoredDataPolicy::PhysicalOnly { eligible_storages: vec![] };
        let found = |content: &StorageContent| equal_admitted_version(&fixture.store, &schema(), &physical, "store_a", content).unwrap().map(|v| v.package);

        let equal = fixture_content("store_a");
        assert_eq!(found(&equal), Some(package));
        let admission = equal_admitted_version(&fixture.store, &schema(), &physical, "store_a", &equal).unwrap().unwrap().admission;
        assert!(library_records::storage_versions(&fixture.store, "store_a").unwrap().iter().any(|(id, v)| *id == admission && v.package == package));

        let mut builder = equal.clone();
        builder.author_files.insert("builder/mod.rs".into(), blob_id(b"BUILDER store_a, changed"));
        let mut extra = equal.clone();
        extra.author_files.insert("builder/more.rs".into(), blob_id(b"MORE"));
        let mut columns = equal.clone();
        columns.declaration = DeclaredSource::for_storage(&schema(), &BTreeMap::from([(0, BTreeSet::from([0]))])).unwrap();
        let mut derived = equal.clone();
        derived.derivation = Some(VerusDerivationV1 { sources: vec![], extends: None });
        let mut constraints = equal.clone();
        constraints.assumes_declared_constraints = true;
        let mut parts = equal.clone();
        parts.declared_parts[0].2 = "index_keys".into();
        let mut codegen = equal.clone();
        codegen.codegen = compiler_codegen(&CompilerChoice::default());
        for (what, content) in [("builder", builder), ("extra file", extra), ("columns", columns), ("derivation", derived), ("constraints", constraints), ("parts", parts), ("codegen", codegen)] {
            assert_eq!(found(&content), None, "{what}");
        }
        assert_eq!(found(&fixture_content("store_b")), None, "another storage's files");

        let with_reason = |why: &str| DataPolicy::Parts(vec![serde_json::from_value(json!({"part":0,"table":"lineitem","kind":"base_payload","columns":["l_a"],"why":why})).unwrap()]);
        assert_eq!(declared_parts(&with_reason("the one copy")), declared_parts(&with_reason("as published")));
        remove_scratch(&root);
    }

    /// The codegen options of a frozen crate's compiler choice read the same as those of the Verus argv that choice
    /// gives (`verus_args`: `-C opt-level=<n>`, optionally `-C target-cpu=<cpu>`).
    #[test]
    fn codegen_options_of_a_compiler_choice_and_of_its_recorded_argv_agree() {
        let argv = |extra: &[&str]| {
            let mut argv: Vec<String> = ["crate/src/lib.rs", "--edition=2021", "--crate-type=cdylib", "--crate-name=gendb_storage", "--no-cheating", "--output-json", "--error-format=json", "-C", "opt-level=3"]
                .map(String::from)
                .to_vec();
            argv.extend(extra.iter().map(|s| s.to_string()));
            argv.extend(["--num-threads", "8", "--compile", "-o", "lib.so"].map(String::from));
            argv
        };
        let native = CompilerChoice { opt_level: 3, target_cpu: Some("native".into()) };
        assert_eq!(build_codegen(&argv(&["-C", "target-cpu=native"])), compiler_codegen(&native));
        assert_eq!(build_codegen(&argv(&[])), compiler_codegen(&CompilerChoice::default()));
        assert_ne!(build_codegen(&argv(&[])), compiler_codegen(&native));
    }
}
