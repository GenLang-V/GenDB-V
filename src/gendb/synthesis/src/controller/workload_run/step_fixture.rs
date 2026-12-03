//! The $0 fixture trial of the step of robust code synthesis in template mode (`generalization`). FRAMEWORK
//! TEST ONLY: two scripted authors (no provider, no LLM, zero cost) drive the public controller end to end over a tiny
//! TPC-H workload folder with GenDB's plain arrays:
//!
//! 1. the given data: the fixture's generator (`step_fixture/tpch_generator.py`, shape `given`: dbgen's shape at about
//!    4 MB), its DuckDB baselines (answers and times), `gendb prepare-flat-storage`;
//! 2. the source run: one session of Q18 whose scripted author submits the published plain-array package of Q18
//!    (`GENDB_STEP_PUBLISHED`, read with `published::seed_query_workspace`), verified whole, timed and admitted;
//! 3. the step: a run whose request continues that session (`continue_from`, E0) with `cases.generalize`. The incumbent
//!    is frozen and evaluated (its cells on the given data recorded from that evaluation: not timed again); the scripted
//!    adversary writes a case (shape `bursts`: sparse order keys, hashed line order, bursts of 20 to 59 lines per
//!    order), builds it at its trial size and its case size, checks it (DuckDB and Umbra), adds it (E0, the head, timed
//!    on it alone, no noise: the case is large enough and the step's call limit short enough (1 s) that E0's calls there
//!    pass the limit, so its first unfinished call ends each such cell), runs a trial on it, writes its report and
//!    submits the incumbent's code with one comment added (a new crate: verified whole, raced against the head on the
//!    given data and on the case; when the comparison reaches G with a ratio inside the band, E0's noise is measured then: E0 against itself on the
//!    given data and on the case). In its second call it writes its final report and submits the same code again: the unchanged
//!    resubmission ends the session (`step_ended_by_author`), which qualifies its selection by the step's noise-aware
//!    order and records `generalization/step.json`, then `REPORT.md` and `GENERALIZATION.md` beside it.
//!
//! Checks: every case tool's job completed, no noise at `case_add` (every A/A race inside submission 1's evaluation,
//! after its races), the A/A race and its interval exactly when the decision needed them, the submission's comparison with the head (both sides' score parts and finished cells in one
//! window) and the selection by its decision, the timings on the case, the report (format 3, its coverage record and
//! properties counted), E0's measurement on the given data (its own evaluation's cells) and the given-database condition
//! as the cases' test on the selected version's given cells (the race
//! against E0 published as information), the data profiles of the given data and of the case (the
//! foreign key the case's shape moves has other values in the two; the case's column facts added at `case_add`), the
//! first prompt's Method and Data profile, E0's cells on the case unfinished at the call limit after their first call,
//! the end by the unchanged resubmission, its report published as the selected version's when submission 1 was
//! selected and else apart as later findings (it describes submission 1; E0 has no report), the step's record (the
//! coverage counts beside the unchanged status) and the two readable records. The cost of a cell's process start beside the cell is printed
//! (`process start`: per cell of the races, the child's wall time less its calls). Nothing here is a timing experiment.
//!
//! A second trial runs the step over **designed storage** on the public
//! fixture's schema and hand-written sources (`public_fixture`: the `sensor_days` storage and its query; GenDB's flat
//! storages complete the coverage of the other columns, policy `unrestricted`):
//!
//! 1. the source run: the workload storage session admits `sensor_days`, the query session a package over it;
//! 2. the step: first the step's storage session (no timed score): it builds, checks and holds two cases of its own
//!    (shape: dense sensor ids in hashed row order), runs a diagnostic query over the admitted storage on each (the
//!    storage's asset is built at each case's capture by its verified builder and counted in the cases' disk), retires
//!    one (no other session holds it: its asset is released), writes its report and registers a new `sensor_days`
//!    version beside the admitted one; its close gives back the prepared data of both cases (release at close: no
//!    open session holds them); then the query session: it sees the storage session's case and report, holds that
//!    case (its capture and asset prepared again; E0 timed on it alone), runs a trial on it, releases its data,
//!    rebuilds it from GenDB's copy (equal statistics: the capture and the asset stay; a second trial builds nothing)
//!    and submits E0's code with one comment, raced against E0 on the given data and on the case; its close gives back
//!    that case's prepared data.
//!
//! Needs (run with `-- --ignored`, not under a host lease: the trial takes the host's leases itself): `TMPDIR` a
//! scratch directory, `GENDB_HOME` naming the host's lock files (`workload_folder::requests::RunContext`), `GENDB_WORKER`
//! the `gendb` executable,
//! `GENDB_STEP_PUBLISHED` a published plain-array run folder holding Q18 (GenDB-V's
//! `results/tpch-sf100/gendb-v-plain-array-storage`), `GENDB_STEP_WORKLOAD` the TPC-H workload folder whose `schema.sql`
//! and `queries/Q18.sql` are copied (GenDB-V's `benchmarks/tpc-h`), the pinned Verus and frontend, and a `PYTHONPATH`
//! with duckdb 1.5.6 and pyarrow for the frontend's Python; docker with the pinned Umbra image for Umbra's times (else
//! the case's targets are DuckDB's).

use super::authors::WorkloadAuthors;
use super::*;
use crate::controller::author::{AuthorCall, AuthorTransport, CandidateSubmission, Capability};
use crate::controller::ledger::{Receipt, Tokens};
use crate::controller::session::forward_job;
use crate::controller::test_support::{receipt, scratch_root};
use crate::published::{PublishedRun, seed_query_workspace};
use crate::tools::LocalToolContext;
use crate::workload_folder::WorkloadFolder;
use crate::workload_folder::requests::{Baselines, RunContext, ScaleInputs, templates_request, write_inputs};
use crate::workload_folder::settings::{DecimalText, Goal, Mode, Settings, Storage};
use std::fs;
use std::process::Command;

/// The fixture's generator; `@SHAPE@` names the database (module documentation).
const GENERATOR: &str = include_str!("step_fixture/tpch_generator.py");
/// Two step sessions sharing the host's timing slot.
mod two_sessions;
/// The designed-storage trial's generator of the public fixture's schema.
const SENSOR_GENERATOR: &str = include_str!("step_fixture/sensor_generator.py");
const SCALE: &str = "tiny";
/// The workers of every cell.
const WORKERS: [usize; 2] = [1, 2];

fn env_path(name: &str) -> PathBuf {
    PathBuf::from(std::env::var_os(name).unwrap_or_else(|| panic!("{name}: see the module documentation")))
}

fn write_file(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

/// The workload folder: the TPC-H schema, Q18, and its bindings on the given data.
fn workload_folder(root: &Path, tpch: &Path) -> PathBuf {
    let folder = root.join("tpch");
    write_file(&folder.join("schema.sql"), &fs::read_to_string(tpch.join("schema.sql")).unwrap());
    write_file(&folder.join("queries/Q18.sql"), &fs::read_to_string(tpch.join("queries/Q18.sql")).unwrap());
    write_file(&folder.join("bindings.json"), &json!({"queries":{"Q18":[{"binding_id":"v0","arguments":["150"]},{"binding_id":"v1","arguments":["200"]}]}}).to_string());
    folder
}

/// The folder read with the run's settings on top of `extra`.
fn read_folder(folder: &Path, extra: Settings) -> WorkloadFolder {
    let settings = Settings {
        mode: Some(Mode::Templates),
        goal: Some(Goal::Fast),
        storage: Some(Storage::Plain),
        scale: Some(SCALE.into()),
        threads: Some(WORKERS.to_vec()),
        max_submissions: extra.max_submissions.or(Some(1)),
        validate_constraints: Some(false),
        ..extra
    };
    WorkloadFolder::read(folder, settings).unwrap()
}

/// The given data: the generator with shape `given` at about 4 MB, run directly (the case tools run the adversary's).
fn given_data(folder: &WorkloadFolder, python: &Path) {
    let out = folder.data_dir(SCALE);
    fs::create_dir_all(&out).unwrap();
    let work = folder.root.join("given-generator");
    write_file(&work.join("main.py"), &GENERATOR.replace("@SHAPE@", "given"));
    let tables: Vec<Value> = folder.schema.tables.iter().map(|t| json!({"name": t.name, "fields": t.fields})).collect();
    write_file(&work.join("tables.json"), &json!(tables).to_string());
    let helpers = crate::workload_folder::case::HELPER_DIRECTORY;
    let python_path = std::env::var("PYTHONPATH").map_or_else(|_| helpers.to_string(), |p| format!("{helpers}:{p}"));
    let status = Command::new(python)
        .arg(work.join("main.py"))
        .envs([("GENDB_CASE_SEED", "7".to_string()), ("GENDB_CASE_DATA_BYTES", "4000000".to_string()), ("GENDB_CASE_OUT", out.display().to_string()),
            ("GENDB_CASE_SCHEMA", folder.root.join("schema.sql").display().to_string()), ("GENDB_CASE_TABLES", work.join("tables.json").display().to_string()),
            ("GENDB_CASE_THREADS", "4".to_string()), ("PYTHONPATH", python_path)])
        .status()
        .unwrap();
    assert!(status.success(), "the given data's generator");
    folder.check_data(SCALE).unwrap();
}

/// The published package of Q18 as a one-query published folder (`published::PublishedRun`: `query.sql` and the
/// complete crate `crates/q18/`), copied from the published run `published` (its storage manifests are not read: the
/// queries read GenDB's flat storages).
fn published_q18(root: &Path, published: &Path) -> PathBuf {
    let folder = root.join("published-q18");
    write_file(&folder.join("query.sql"), &fs::read_to_string(published.join("queries/q18/query.sql")).unwrap());
    fs::create_dir_all(folder.join("crates")).unwrap();
    let status = Command::new("cp").arg("-r").arg(published.join("crates/queries/q18")).arg(folder.join("crates/q18")).status().unwrap();
    assert!(status.success(), "copy the published crate of Q18");
    folder
}

/// Every query's author retries a call that gave no submission at most twice (a failed script stops the session).
fn with_bounded_retries(mut request: WorkloadRequest) -> WorkloadRequest {
    for query in &mut request.queries {
        query.limits.max_retries_per_iteration = 2;
    }
    request
}

/// The machine of the fixture's requests: its work folder, the host's lock files of `$GENDB_HOME` (so its timings and
/// Verus runs take turns with the host's), a scripted author.
fn machine(root: &Path) -> RunContext {
    RunContext { author_executable: "fixture".into(), ..RunContext::from_environment(root).unwrap() }
}

/// The given data's DuckDB baselines (answers and times) over `request`, as `gendb run` takes them.
fn baselines(folder: &WorkloadFolder, ctx: &RunContext, request: &WorkloadRequest, python: &Path) -> Baselines {
    let base = ctx.work.join("baselines");
    let request_file = base.join("request.json");
    crate::workload_folder::write_request(&request_file, request).unwrap();
    let bindings = ctx.paths(None).bindings(SCALE);
    let helper = concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines/duckdb_baselines.py");
    let status = Command::new(python).arg(helper).args([request_file.as_os_str(), bindings.as_os_str(), base.join(SCALE).as_os_str()]).args(["--timed", "all"]).status().unwrap();
    assert!(status.success(), "the DuckDB baselines of the given data");
    let _ = folder;
    Baselines::read(&base.join(SCALE)).unwrap()
}

/// A scripted author's tool job through the session socket.
fn job(context: &LocalToolContext, call_dir: &Path, action: &str, arguments: Value) -> Value {
    forward_job(&context.session_service, &call_dir.join("local-jobs"), action, arguments).unwrap()
}

/// What a scripted author does in its one call.
#[derive(Clone)]
enum Script {
    /// The source run's author: the published package of Q18 written into the workspace and submitted.
    SubmitPublished { published: PathBuf },
    /// The step's adversary: one case built and checked (it counts at once: GenDB prepares it and times the incumbent on
    /// it in the check's job), its retirement refused, its bindings changed (a rebuild staged on the same data, checked
    /// again: no store loaded again) and trialled; a report; the incumbent's code with one comment added, submitted; in
    /// its second call the final report and the same code again (the session's end).
    Attack,
    /// A session continuing the step session above (its cases counted from the start, its report and the request's
    /// findings as reference files): a report, the incumbent's code with one comment added, submitted.
    Continue,
    /// The designed source run's storage author: `sensor_days` (blocks of 2) checked, built and submitted.
    SourceStorage,
    /// The designed source run's query author: the public fixture's query over the admitted `sensor_days`.
    SourceQuery,
    /// The step's storage session (module documentation, second trial).
    StepStorage,
    /// The step's query session over designed storage (module documentation, second trial).
    StepQuery,
}

/// A case folder of the designed trial in the workspace `ws`: the sensor generator with `seed`, one binding of Q1.
fn write_sensor_case(ws: &Path, name: &str, seed: u64) -> String {
    let case = ws.join("cases").join(name);
    write_file(&case.join("case.json"), &json!({"format":"gendb.case.v1","seed":seed,"trial_bytes":4_000,"data_bytes":40_000,
        "note":{"weakness":"scripted fixture: dense ids in hashed row order, days spread over 400 days","where":["storages/sensor_days/crate/src/builder/mod.rs"],"why":"a load's row order is not the schema's"}}).to_string());
    write_file(&case.join("generator/main.py"), SENSOR_GENERATOR);
    write_file(&case.join("bindings.json"), &json!({"queries":{"Q1":[{"binding_id":"c0","arguments":["2000-06-01"]}]}}).to_string());
    format!("cases/{name}")
}

/// The admitted package of storage `name` in a contract's `storages.json`.
fn admitted_storage(storages: &Path, name: &str) -> Result<Value, String> {
    let storages: Value = records::read_json(storages).map_err(|e| e.to_string())?;
    storages["storages"].as_array().into_iter().flatten().find(|s| s["name"] == json!(name) && s["applicable"] == true).map(|s| s["package"].clone()).ok_or(format!("no admitted {name}"))
}

/// The workspace storage `sensor_copy`: built from the admitted `sensor_days` `package` and extending
/// it (every part inherited, none added: the verification fixture `derived_builder.rs`, its interface `sensor_days`'s
/// text). The manifest path relative to the workspace.
fn write_sensor_copy(ws: &Path, package: &Value) -> String {
    let base = ws.join("storages/sensor_copy");
    write_file(&base.join("crate/src/stores/sensor_copy/interface/mod.rs"), &super::public_fixture::fixture("interface.rs"));
    write_file(&base.join("crate/src/builder/mod.rs"), &super::public_fixture::fixture("derived_builder.rs"));
    let manifest = json!({"format_version":1,"name":"sensor_copy","crate_dir":"crate","tables":[{"table":"sensor","columns":["id","reading","day"]}],
        "parts":["block_min_day (Date32 per block)","block_max_day (Date32 per block)","id per row","reading coefficient (scale 2) per row","day (Date32) per row"],
        "layout":{"summary":"sensor_days's parts, inherited unchanged","units":"rows, blocks of 2 rows, Date32 days","choice":"fixture replay (not synthesized): a storage that extends an admitted one"},
        "built_from":{"sources":[{"name":"sensor_days","admitted":package}],"extends":"sensor_days"},
        "modules":[{"file":"stores/sensor_copy/interface/mod.rs","role":"interface","items":["represents","blocks_before"]},{"file":"builder/mod.rs","role":"builder","items":["build"]}],
        "notes":"copied from verification/tests/fixtures/verus_storage by the scripted fixture author"});
    write_file(&ws.join("storages/sensor_copy/verus-storage.json"), &manifest.to_string());
    "storages/sensor_copy/verus-storage.json".into()
}

/// The public fixture's query crate over the workspace storage `sensor_copy` (`storage`: its manifest), as `manifest` in
/// the workspace `ws`: the fixture query's code with the storage's module renamed; it reads `sensor_copy` only, not its
/// source `sensor_days`.
fn write_copy_query(ws: &Path, manifest: &str, storage: &str) {
    write_file(&ws.join("verus-copy/src/agent/mod.rs"), &super::public_fixture::fixture("agent.rs").replace("sensor_days", "sensor_copy"));
    write_file(&ws.join(manifest), &json!({"format_version":2,"crate_dir":"verus-copy","storage_uses":[{"name":"sensor_copy","workspace":storage}],
        "modules":[{"file":"mod.rs","role":"entry","items":["query"]}]}).to_string());
}

/// The public fixture's query crate over the admitted `sensor_days` `package`, as `manifest` in the workspace `ws`.
fn write_sensor_query(ws: &Path, manifest: &str, package: &Value) {
    write_file(&ws.join("verus/src/agent/mod.rs"), &super::public_fixture::fixture("agent.rs"));
    write_file(&ws.join(manifest), &json!({"format_version":2,"crate_dir":"verus","storage_uses":[{"name":"sensor_days","admitted":package}],
        "modules":[{"file":"mod.rs","role":"entry","items":["query"]}]}).to_string());
}

struct ScriptedAuthor {
    script: Script,
}

impl ScriptedAuthor {
    fn run(&self, request: &AuthorCall) -> Result<CandidateSubmission, String> {
        let ws = request.workspace;
        let context: LocalToolContext = records::read_json(&ws.join(crate::tools::CONTEXT_FILE)).map_err(|e| e.to_string())?;
        fs::create_dir_all(request.call_dir.join("local-jobs")).map_err(|e| e.to_string())?;
        // The call's prompt where a provider transport saves it (`RunLayout::prompt`), for the checks.
        fs::write(request.call_dir.join(crate::controller::layout::PROMPT_FILE), request.prompt).map_err(|e| e.to_string())?;
        let mut jobs = vec![];
        let submission = match &self.script {
            Script::SubmitPublished { published } => {
                let run = PublishedRun::read(published)?;
                let full_context: Value = records::read_json(&ws.parent().unwrap().join("context.json")).map_err(|e| e.to_string())?;
                let query = run.queries_for_sql(full_context["sql"].as_str().unwrap_or_default()).first().copied().cloned().ok_or("no published query with the session's SQL")?;
                let storages: Value = records::read_json(&ws.join("contract/verus/storages.json")).map_err(|e| e.to_string())?;
                let uses = query
                    .uses
                    .iter()
                    .map(|name| {
                        let entry = storages["storages"].as_array().into_iter().flatten().find(|s| s["name"] == json!(name) && s["applicable"] == true).ok_or(format!("no flat storage {name}"))?;
                        Ok((name.clone(), serde_json::from_value(entry["package"].clone()).map_err(|e| e.to_string())?))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                seed_query_workspace(&query, &uses, ws)?
            }
            Script::Attack if request.call.iteration > 1 => {
                // The final report, handed in with the same code again: the unchanged resubmission ends the session.
                write_file(&ws.join("REPORT.json"), &json!({"format":"gendb.weakness_report.v3","weaknesses":[{"weakness":"scripted fixture weakness","where":["agent/mod.rs"],
                    "why":"fixture","cases":["bursts"],"status":"fixed"},{"weakness":"scripted fixture: the general path is quadratic in the lines of an order","where":["agent/mod.rs"],
                    "why":"fixture","cases":["bursts"],"status":"open"}],
                    "coverage":[{"freedom":"scripted fixture: child rows per parent of a foreign key","given":"a few","decision":"attacked","cases":["bursts"]},
                        {"freedom":"scripted fixture: text columns","given":"short","decision":"cannot_change_cost","reason":"fixture"},
                        {"freedom":"scripted fixture: several load batches","given":"one load","decision":"not_attacked","reason":"fixture"}],
                    "properties":[{"property":"scripted fixture: the lines of an order lie together","where":["agent/mod.rs"],"found":"fixture","absent":"fixture: the general path","cases":["bursts"]}]}).to_string());
                let incumbent: Value = records::read_json(&ws.parent().unwrap().join("iterations/0000/incumbent.json")).map_err(|e| e.to_string())?;
                let submission: CandidateSubmission = serde_json::from_value(incumbent["submission"].clone()).map_err(|e| e.to_string())?;
                CandidateSubmission { candidate_manifest: submission.candidate_manifest, rationale: "scripted fixture: the same code again, with the final report".into(), data_access_analysis: "unchanged".into() }
            }
            Script::Attack => {
                let case = ws.join("cases/bursts");
                write_file(&case.join("case.json"), &json!({"format":"gendb.case.v1","seed":11,"trial_bytes":1_000_000,"data_bytes":12_000_000,
                    "note":{"weakness":"scripted fixture: sparse order keys, lines in hashed order, bursts of lines per order","where":["agent/mod.rs"],"why":"a valid database need not be dbgen's"}}).to_string());
                write_file(&case.join("generator/main.py"), &GENERATOR.replace("@SHAPE@", "bursts"));
                write_file(&case.join("bindings.json"), &json!({"queries":{"Q18":[{"binding_id":"c0","arguments":["300"]}]}}).to_string());
                jobs.push(job(&context, request.call_dir, "case_build", json!({"case":"cases/bursts","size":"trial","job_name":"build-trial"})));
                jobs.push(job(&context, request.call_dir, "case_build", json!({"case":"cases/bursts","job_name":"build-case"})));
                jobs.push(job(&context, request.call_dir, "case_check", json!({"case":"cases/bursts","job_name":"check-case"})));
                // A checked case counts: its retirement is refused.
                jobs.push(job(&context, request.call_dir, "case_retire", json!({"case":"cases/bursts","reason":"fixture: a counted case cannot be retired","job_name":"retire-counted"})));
                // Only its bindings change: a rebuild staged on the same data, checked again on the kept stores.
                write_file(&case.join("bindings.json"), &json!({"queries":{"Q18":[{"binding_id":"c0","arguments":["300"]},{"binding_id":"c1","arguments":["250"]}]}}).to_string());
                jobs.push(job(&context, request.call_dir, "case_build", json!({"case":"cases/bursts","job_name":"rebuild-bindings"})));
                jobs.push(job(&context, request.call_dir, "case_check", json!({"case":"cases/bursts","job_name":"check-bindings"})));
                let incumbent: Value = records::read_json(&ws.parent().unwrap().join("iterations/0000/incumbent.json")).map_err(|e| e.to_string())?;
                let submission: CandidateSubmission = serde_json::from_value(incumbent["submission"].clone()).map_err(|e| e.to_string())?;
                let manifest = submission.candidate_manifest.clone();
                jobs.push(job(&context, request.call_dir, "trial", json!({"candidate":manifest,"case":"cases/bursts","job_name":"trial-on-case","workers":1})));
                write_file(&ws.join("REPORT.json"), &json!({"format":"gendb.weakness_report.v3","weaknesses":[{"weakness":"scripted fixture weakness","where":["agent/mod.rs"],
                    "why":"fixture","cases":["bursts"],"status":"fixed"}],
                    "coverage":[{"freedom":"scripted fixture: child rows per parent of a foreign key","given":"a few","decision":"attacked","cases":["bursts"]},
                        {"freedom":"scripted fixture: several load batches","given":"one load","decision":"not_attacked","reason":"fixture"}],"properties":[]}).to_string());
                let crate_dir = ws.join(manifest.parent().unwrap()).join("crate/src/agent/mod.rs");
                let mut code = fs::read_to_string(&crate_dir).map_err(|e| format!("{}: {e}", crate_dir.display()))?;
                code.push_str("\n// step fixture: a new crate version of the same code\n");
                fs::write(&crate_dir, code).map_err(|e| e.to_string())?;
                CandidateSubmission { candidate_manifest: manifest, rationale: "scripted fixture: the incumbent's code, one comment added".into(), data_access_analysis: "unchanged".into() }
            }
            Script::Continue => {
                write_file(&ws.join("REPORT.json"), &json!({"format":"gendb.weakness_report.v3","weaknesses":[{"weakness":"scripted fixture weakness","where":["agent/mod.rs"],
                    "why":"fixture","cases":["bursts"],"status":"open"}],
                    "coverage":[{"freedom":"scripted fixture: child rows per parent of a foreign key","given":"a few","decision":"attacked","cases":["bursts"]}],"properties":[]}).to_string());
                let incumbent: Value = records::read_json(&ws.parent().unwrap().join("iterations/0000/incumbent.json")).map_err(|e| e.to_string())?;
                let submission: CandidateSubmission = serde_json::from_value(incumbent["submission"].clone()).map_err(|e| e.to_string())?;
                let manifest = submission.candidate_manifest.clone();
                let crate_dir = ws.join(manifest.parent().unwrap()).join("crate/src/agent/mod.rs");
                let mut code = fs::read_to_string(&crate_dir).map_err(|e| format!("{}: {e}", crate_dir.display()))?;
                code.push_str("\n// step fixture: the continued session's version of the same code\n");
                fs::write(&crate_dir, code).map_err(|e| e.to_string())?;
                CandidateSubmission { candidate_manifest: manifest, rationale: "scripted fixture: the incumbent's code, one comment added".into(), data_access_analysis: "unchanged".into() }
            }
            Script::SourceStorage | Script::StepStorage => {
                let call = request.call_dir;
                let mut cases = vec![];
                if matches!(self.script, Script::StepStorage) {
                    for (name, seed) in [("wide", 5), ("scratch", 6)] {
                        let case = write_sensor_case(ws, name, seed);
                        jobs.push(job(&context, call, "case_build", json!({"case":case,"size":"trial","job_name":format!("build-trial-{name}")})));
                        jobs.push(job(&context, call, "case_build", json!({"case":case,"job_name":format!("build-case-{name}")})));
                        jobs.push(job(&context, call, "case_check", json!({"case":case,"job_name":format!("check-case-{name}")})));
                        cases.push(case);
                    }
                    let package = admitted_storage(&ws.join("contract/storage/storages.json"), "sensor_days")?;
                    // A storage built from an admitted source that the query does not read
                    // (`sensor_copy` extends `sensor_days`): a trial over it at a case where `sensor_days` has no asset
                    // yet builds the source's asset there first (otherwise: `missing_input` at every new case,
                    // the step's head timings included).
                    let copy = write_sensor_copy(ws, &package);
                    jobs.push(job(&context, call, "storage_check", json!({"storage":copy,"job_name":"copy-check"})));
                    write_copy_query(ws, "verus-query-copy.json", &copy);
                    jobs.push(job(&context, call, "trial", json!({"candidate":"verus-query-copy.json","case":"cases/scratch","statement":0,"workers":2,"verification":"not_run","job_name":"copy-at-scratch"})));
                    // A diagnostic query over the admitted storage on each case: its asset is built at the case's capture.
                    write_sensor_query(ws, "verus-query-diagnostic.json", &package);
                    for case in &cases {
                        let name = case.trim_start_matches("cases/");
                        // The step's case cells run at 2 workers only (`cases.workers`, the trial's test).
                        jobs.push(job(&context, call, "trial", json!({"candidate":"verus-query-diagnostic.json","case":case,"statement":0,"workers":2,"verification":"not_run","job_name":format!("diagnostic-{name}")})));
                    }
                    // A checked case counts: its retirement is refused.
                    jobs.push(job(&context, call, "case_retire", json!({"case":"cases/scratch","reason":"fixture: a counted case cannot be retired","job_name":"retire-scratch"})));
                    write_file(&ws.join("REPORT.json"), &json!({"format":"gendb.weakness_report.v1","weaknesses":[{"weakness":"scripted fixture weakness of the storage","where":["storages/sensor_days/crate/src/builder/mod.rs"],
                        "why":"fixture","cases":["wide"],"status":"open"}]}).to_string());
                }
                // The admitted version (blocks of 2) in the source run; a new version beside it (blocks of 3) in the step.
                let block = if cases.is_empty() { 2 } else { 3 };
                let storage = super::public_fixture::write_storage(ws, "storages/sensor_days", &["id", "reading", "day"], block);
                jobs.push(job(&context, call, "storage_check", json!({"storage":storage,"job_name":"storage-check"})));
                jobs.push(job(&context, call, "storage_build", json!({"storage":storage,"job_name":"storage-build"})));
                write_file(&ws.join("verus-storages.json"), &json!({"format_version":1,"storages":[storage]}).to_string());
                CandidateSubmission { candidate_manifest: "verus-storages.json".into(), rationale: "fixture replay of the hand-written storage (not synthesis)".into(), data_access_analysis: "zone map of day".into() }
            }
            Script::SourceQuery => {
                let package = admitted_storage(&ws.join("contract/verus/storages.json"), "sensor_days")?;
                write_sensor_query(ws, "verus-query.json", &package);
                CandidateSubmission { candidate_manifest: "verus-query.json".into(), rationale: "fixture replay of the hand-written query (not synthesis)".into(), data_access_analysis: "zone map of day".into() }
            }
            Script::StepQuery => {
                let call = request.call_dir;
                let full_context: Value = records::read_json(&ws.parent().unwrap().join("context.json")).map_err(|e| e.to_string())?;
                // The storage session's case `wide` (its `scratch` counts there too: a checked case is never retired).
                let shared = full_context["cases"]["other_cases"].as_array().into_iter().flatten().find(|c| c["own"] == false && c["name"] == "workload-storage-wide")
                    .and_then(|c| c["folder"].as_str().map(str::to_string)).ok_or("no case of the storage session in the facts")?;
                jobs.push(job(&context, call, "case_add", json!({"case":shared,"job_name":"add-shared"})));
                let incumbent: Value = records::read_json(&ws.parent().unwrap().join("iterations/0000/incumbent.json")).map_err(|e| e.to_string())?;
                let submission: CandidateSubmission = serde_json::from_value(incumbent["submission"].clone()).map_err(|e| e.to_string())?;
                let manifest = submission.candidate_manifest.clone();
                jobs.push(job(&context, call, "trial", json!({"candidate":manifest,"case":shared,"workers":2,"job_name":"trial-shared"})));
                jobs.push(job(&context, call, "case_release", json!({"case":shared,"reason":"fixture: release a held case","job_name":"release-shared"})));
                jobs.push(job(&context, call, "case_build", json!({"case":shared,"job_name":"rebuild-shared"})));
                jobs.push(job(&context, call, "trial", json!({"candidate":manifest,"case":shared,"workers":2,"job_name":"trial-after-rebuild"})));
                write_file(&ws.join("REPORT.json"), &json!({"format":"gendb.weakness_report.v1","weaknesses":[{"weakness":"scripted fixture weakness","where":["agent/mod.rs"],
                    "why":"fixture","cases":["workload-storage-wide"],"status":"fixed"}]}).to_string());
                let seeded: Value = records::read_json(&ws.join(&manifest)).map_err(|e| e.to_string())?;
                let agent = ws.join(manifest.parent().unwrap()).join(seeded["crate_dir"].as_str().unwrap_or("verus")).join("src/agent/mod.rs");
                let mut code = fs::read_to_string(&agent).map_err(|e| format!("{}: {e}", agent.display()))?;
                code.push_str("\n// step fixture: a new crate version of the same code\n");
                fs::write(&agent, code).map_err(|e| e.to_string())?;
                CandidateSubmission { candidate_manifest: manifest, rationale: "scripted fixture: the incumbent's code, one comment added".into(), data_access_analysis: "unchanged".into() }
            }
        };
        records::write_new_json(&request.call_dir.join("fixture-jobs.json"), &jobs).map_err(|e| e.to_string())?;
        Ok(submission)
    }
}

impl AuthorTransport for ScriptedAuthor {
    fn capability(&self) -> Capability {
        Capability {
            transport: "fixture-script".into(),
            executable: "fixture".into(),
            version: "1".into(),
            model: "none (scripted fixture)".into(),
            effort: "none".into(),
            persistent_sessions: true,
            hard_usd_cap: false,
            cost_semantics: "scripted fixture: no provider, zero cost".into(),
        }
    }

    /// The script runs no shell command: every tool it calls is a framework job that takes its own lease (a timed case
    /// check or trial needs the exclusive timing lease, which a whole-invocation shared lease of this process would
    /// block).
    fn tool_activity_lock(&mut self, _path: &Path) -> Result<bool, String> {
        Ok(true)
    }

    fn invoke(&mut self, request: &AuthorCall) -> Receipt {
        let mut settled = receipt(request.call, request.session_id, Some("0"));
        settled.tokens = Some(Tokens::default());
        settled.raw_result = Some(json!({"session_id":request.session_id,"fixture_script":true}));
        match self.run(request) {
            Ok(submission) => {
                settled.outcome = "success".into();
                settled.output = Some(json!(submission));
            }
            Err(error) => settled.outcome = format!("fixture_script_failed: {error}"),
        }
        settled
    }
}

/// The A/A race's record named by the noise record.
fn aa_race_file(noise: &Value) -> PathBuf {
    PathBuf::from(noise["race"].as_str().unwrap())
}

/// Per cell of a race's record (`evaluation::race::RaceTiming`), the cost of the process start beside the cell:
/// the child's wall time (`child_wall_ns`, `QuerySession::measure_cell`) less its calls' wall times, against
/// the cell's median, both sides.
fn process_start(race: &Value) -> String {
    let mut lines = vec![];
    for pair in race["pairs"].as_array().into_iter().flatten() {
        for side in ["parent", "candidate"] {
            let record = &pair[side]["timed"]["record"];
            let calls: u64 = record["warm_wall_ns"].as_u64().unwrap_or(0) + record["hot_wall_ns"].as_array().into_iter().flatten().filter_map(Value::as_u64).sum::<u64>();
            let (child, median) = (record["child_wall_ns"].as_u64(), record["median_hot_wall_ns"].as_u64());
            if let (Some(child), Some(median)) = (child, median) {
                lines.push(format!("{} w{} {side}: start {:.1} ms, median {:.3} ms", pair["binding"].as_str().unwrap_or("?"), pair["workers"], child.saturating_sub(calls) as f64 / 1e6, median as f64 / 1e6));
            }
        }
    }
    lines.join("; ")
}

fn job_named<'a>(jobs: &'a Value, name: &str) -> &'a Value {
    jobs.as_array().unwrap().iter().find(|j| j["paths"]["request"].as_str().is_some_and(|p| p.ends_with(&format!("-{name}/request.json")))).unwrap_or_else(|| panic!("job {name} in {jobs}"))
}

#[tokio::test]
#[ignore = "the pinned Verus and frontend, duckdb 1.5.6 and pyarrow, the gendb worker, a published plain-array Q18; TMPDIR, GENDB_HOME, GENDB_WORKER, GENDB_STEP_PUBLISHED, GENDB_STEP_WORKLOAD; -- --ignored"]
async fn the_step_attacks_an_admitted_package_with_a_case_and_scores_both_parts() {
    let worker = env_path("GENDB_WORKER");
    let root = scratch_root("robust-step");
    let published = published_q18(&root, &env_path("GENDB_STEP_PUBLISHED"));
    let ctx = machine(&root);
    let python = SqlParser::from_environment().unwrap().python().to_path_buf();
    let folder_dir = workload_folder(&root, &env_path("GENDB_STEP_WORKLOAD"));
    let folder = read_folder(&folder_dir, Settings::default());
    given_data(&folder, &python);

    // 1. The given data's inputs, baselines and flat storages, as `gendb run` writes them.
    let data_size = folder.data_size(SCALE).unwrap();
    let base = ScaleInputs { name: SCALE.into(), locations: folder.locations(SCALE).unwrap(), capture: None, data_size, baselines: None };
    write_inputs(&folder, &ctx.paths(None), std::slice::from_ref(&base)).unwrap();
    let prepare = templates_request(&folder, &ctx, &base).unwrap();
    let baselines = baselines(&folder, &ctx, &prepare, &python);
    let prepare_file = root.join("requests/prepare.json");
    crate::workload_folder::write_request(&prepare_file, &prepare).unwrap();
    let flat = flat_preparation::prepare_flat_storage(&prepare_file, &root.join("steps/prepare")).unwrap();
    assert_eq!(flat["status"], "closed", "{flat}");
    let full = ScaleInputs { capture: Some(root.join("steps/prepare/data")), baselines: Some(baselines), ..base };

    // 2. The source run: the published package of Q18 admitted by a scripted author.
    let source = with_bounded_retries(templates_request(&folder, &ctx, &full).unwrap());
    let source_run = root.join("runs/source");
    let authors = WorkloadAuthors { storage: None, queries: vec![ScriptedAuthor { script: Script::SubmitPublished { published: published.clone() } }] };
    let summary = run_workload(&source, &source_run, authors, &worker).await.unwrap();
    assert_eq!(summary["queries"][0]["resolution"]["status"], "verified_package_served", "{summary}");

    // 3. The step: the same query continuing that session, with the cases' limits and generalize.
    let step_settings = Settings {
        generalize: Some(true),
        case_disk_bytes: Some(4_000_000_000),
        case_data_bytes: Some(20_000_000),
        session_budget_usd: Some(DecimalText::Text("1".into())),
        // E0's calls on the case pass this limit (its general path on the case's bursts of lines takes seconds).
        call_limit_seconds: Some(1),
        max_submissions: Some(2),
        ..Settings::default()
    };
    let step_folder = read_folder(&folder_dir, step_settings);
    let mut step = with_bounded_retries(templates_request(&step_folder, &ctx, &full).unwrap());
    step.queries[0].continue_from = Some(source_run.join("queries/query-0000"));
    step.output_home = None;
    let cases = step.cases.clone().expect("the step's cases");
    assert!(cases.generalize && cases.data_bytes == 20_000_000 && step.queries[0].objective.early_stop().is_none(), "{cases:?}");
    let step_run = root.join("runs/step");
    let authors = WorkloadAuthors { storage: None, queries: vec![ScriptedAuthor { script: Script::Attack }] };
    let summary = run_workload(&step, &step_run, authors, &worker).await.unwrap();
    records::write_new_json(&root.join("step-summary-copy.json"), &summary).unwrap();
    let session = &summary["queries"][0];
    assert_eq!(session["status"], "closed", "{summary}");

    // The adversary's jobs: built twice at the trial size and once at the case size, checked (counted at once: E0 timed
    // on it in the check's job), its retirement refused, its bindings changed (staged, checked again on the kept stores),
    // trialled on the case.
    let session_dir = step_run.join("queries/query-0000");
    let jobs: Value = records::read_json(&session_dir.join("calls/0001/fixture-jobs.json")).unwrap();
    for name in ["build-trial", "build-case", "check-case", "rebuild-bindings", "check-bindings", "trial-on-case"] {
        assert_eq!(job_named(&jobs, name)["status"], "completed", "{name}: {jobs}");
    }
    let trial = &job_named(&jobs, "build-trial")["result"]["record"];
    assert_eq!(trial["status"], "reproducible", "{trial}");
    let checked = &job_named(&jobs, "check-case")["result"];
    let check = &checked["check"];
    assert!(check["cells"].as_array().is_some_and(|c| c.len() == 2 && c.iter().all(|c| c["target_ns"].as_u64().is_some())), "one binding at two worker counts: {check}");
    // A checked case counts at once: the check's job prepared it and timed E0 on it.
    let added = &checked["added"];
    assert_eq!((added["status"].as_str(), added["timings"][0]["version"].as_str(), added["timings"][0]["timing"]["status"].as_str()), (Some("added"), Some("incumbent"), Some("timed")), "{checked}");
    assert!(checked["disk_plan"]["capture_bytes"].as_u64().is_some_and(|b| b > 0) && checked["stores"]["kept"] == true, "the disk shown first, the stores kept: {checked}");
    assert!(job_named(&jobs, "check-case")["summary_text"].as_str().is_some_and(|t| t.contains("Counted: bursts counts from now on") && t.contains("Stores: its DuckDB and Umbra stores")), "{}", job_named(&jobs, "check-case"));
    let retire = job_named(&jobs, "retire-counted");
    assert!(retire["status"] == "refused" && retire["error"].as_str().is_some_and(|e| e.contains("case_counted: bursts passed case_check")), "a counted case cannot be retired: {retire}");
    // Only its bindings changed: staged without a generator run, checked again without a load
    // into DuckDB or Umbra, only the new binding timed; the rebuild replaced the counted build (kept as `bursts~1`).
    let staged = &job_named(&jobs, "rebuild-bindings")["result"];
    assert_eq!((staged["status"].as_str(), staged["staged"]["kind"].as_str()), (Some("staged"), Some("bindings")), "{staged}");
    let rechecked = &job_named(&jobs, "check-bindings")["result"];
    assert!(rechecked["check"]["cells"].as_array().is_some_and(|c| c.len() == 4), "two bindings at two worker counts: {rechecked}");
    assert_eq!((rechecked["replaced"]["kind"].as_str(), rechecked["replaced"]["replaced_as"].as_str(), rechecked["added"]["status"].as_str()), (Some("bindings"), Some("bursts~1"), Some("added")), "{rechecked}");
    let case_dir = step_run.join("generalization/cases/q18-bursts");
    let check_record: Value = records::read_json(&case_dir.join("check-case.json")).unwrap();
    let answers = &check_record["facts"]["answers"];
    assert!(answers["store_kept"] == true && answers["load_seconds"].as_f64() == Some(0.0), "DuckDB's store was not loaded again: {answers}");
    let duckdb_blocks: Vec<String> = fs::read_dir(case_dir.join("baselines/case/blocks/duckdb/Q18")).unwrap().flatten().map(|e| e.file_name().to_string_lossy().to_string()).collect();
    assert_eq!(duckdb_blocks.len(), 4, "{duckdb_blocks:?}");
    if check["umbra"] == "timed" {
        let umbra: Value = records::read_json(&case_dir.join("baselines/case/umbra.json")).unwrap();
        let reused: Vec<(&str, bool)> = umbra["blocks"].as_array().unwrap().iter().map(|b| (b["binding"].as_str().unwrap(), b["reused"] == true)).collect();
        assert!(umbra["load"]["kept"] == true && reused.iter().all(|(binding, reused)| (*binding == "c0") == *reused), "Umbra's store not loaded again, only c1 timed: {umbra}");
    }
    assert!(case_dir.join("replaced/1/check-case.json").is_file() && case_dir.join("replaced/1/bindings.json").is_file() && !step_run.join("generalization/cases/q18-bursts~next").exists(),
        "the replaced build's records archived, the staged rebuild moved in");
    let registry = crate::generalization::records::StepFiles::of(&session_dir).holdings().all().unwrap();
    assert_eq!(registry.iter().map(|c| (c.name.as_str(), c.retired.is_some())).collect::<Vec<_>>(), [("bursts~1", true), ("bursts", false)], "{registry:?}");
    assert!(session_dir.join("iterations/0000/cases/bursts~1.json").is_file(), "E0's measurement on the replaced build goes with it");
    let on_case = &job_named(&jobs, "trial-on-case")["result"]["real_data"]["cells"];
    assert!(on_case.as_array().is_some_and(|c| !c.is_empty() && c.iter().all(|c| c["binding"] == "c0" || c["binding"] == "c1")), "the trial ran at the case's bindings: {on_case}");

    // Both versions timed on the case: E0 alone when added (the head: each cell as one side of a race times it; no
    // noise there), the submission in its race against E0 there. E0's calls on the case pass the call limit: such a
    // cell is unfinished after its first call (no later call of E0 there).
    for iteration in ["0000", "0001"] {
        let timing: Value = records::read_json(&session_dir.join(format!("iterations/{iteration}/cases/bursts.json"))).unwrap();
        assert_eq!(timing["status"], "timed", "{iteration}: {timing}");
    }
    let e0_on_case: Value = records::read_json(&session_dir.join("iterations/0000/cases/bursts.json")).unwrap();
    assert!(e0_on_case["cells"].as_array().unwrap().iter().any(|c| c["cell"] == json!({"status":"unfinished","reason":"over_time_limit"})), "{e0_on_case}");
    assert_eq!((e0_on_case["calls"].as_str(), e0_on_case["race"].is_null()), (Some(crate::generalization::measurements::HEAD_CALLS), true), "E0 alone, as the head: {e0_on_case}");
    // E0's cells on the given data are its own evaluation's (1 warm + 3 hot calls each): success's given condition
    // judges E0 by them; it is not timed against itself for them.
    let e0_given: Value = records::read_json(&session_dir.join("iterations/0000/given-data/given.json")).unwrap();
    assert!(e0_given["status"] == "timed" && e0_given["source"] == "evaluation"
        && e0_given["cells"].as_array().is_some_and(|c| c.len() == 4 && c.iter().all(|c| c["target_ns"].as_u64().is_some_and(|t| t > 0) && c["hot_calls"] == 3)), "{e0_given}");
    // The noise of the head (E0) is measured in the submission's evaluation exactly when its comparison reaches G (as
    // many cliff cells and passed success tests) with a ratio where an interval could decide (with one held
    // case from 1 to 1/0.75; identical code lands near 1, on either side); then the A/A races of E0 on the
    // given data and on the case give the interval of G (the geometric aggregate's statistic over both datasets), and the
    // given data's alone the interval of G_given. Otherwise the record says the noise was not needed, and why.
    let first: Value = records::read_json(&session_dir.join("iterations/0001/evaluation.json")).unwrap();
    let step = &first[crate::generalization::measurements::STEP_FIELD];
    let decided_rule = session["objective"]["comparisons"][0]["decision"]["rule"].as_str().map(str::to_string);
    let noise_needed = step["noise"]["source"] == "measured";
    let noise: Value = records::read_json(&session_dir.join("generalization/noise.json")).unwrap_or(Value::Null);
    assert_eq!(noise.is_object(), noise_needed, "the noise is measured exactly when the decision needs it ({decided_rule:?}, {}): {noise}", step["noise"]);
    if !noise_needed {
        // A ratio below 1 or above the band's upper edge decides without the noise.
        let (ratio, edge, upper) = (step["decision"]["ratio"].as_f64(), step["noise"]["band"]["low"].as_f64().unwrap_or(1.0), step["noise"]["band"]["high"].as_f64().unwrap_or(1.0));
        assert!(step["noise"]["source"] == "not_needed" && step["noise_interval"].is_null() && edge == crate::generalization::score::noise_band(1).low
            && (!matches!(decided_rule.as_deref(), Some("score" | "noise")) || step["decision"]["reason"].as_str().is_some_and(|r| r.contains("decided without the noise")) && ratio.is_some_and(|r| !(1.0..=upper).contains(&r))),
            "not needed: a count decided, or a ratio below 1 or above the band: {step}");
    }
    // No noise at case_add: every A/A race of the session lies inside submission 1's evaluation, after its races (the
    // comparison reached G there) and before its decision, which is judged by that record's interval; case_add came
    // before them all.
    let window = |entry: &Value, end: &str| entry["window"][end].as_u64().unwrap();
    let raced_from = step["datasets"].as_array().unwrap().iter().map(|d| window(d, "start_unix_ms")).min().unwrap();
    let raced_until = step["datasets"].as_array().unwrap().iter().map(|d| window(d, "end_unix_ms")).max().unwrap();
    assert!(e0_on_case["at_unix_ms"].as_u64().unwrap() < raced_from, "case_add before the submission's races: {e0_on_case}");
    let aa_races: Vec<PathBuf> = fs::read_dir(session_dir.join("generalization")).unwrap().flatten().map(|e| e.path())
        .filter(|p| p.file_name().is_some_and(|n| n.to_string_lossy().starts_with("noise-timing"))).map(|p| p.join("race.json")).collect();
    assert_eq!(aa_races.is_empty(), !noise_needed, "an A/A race exactly when the decision needs the noise: {aa_races:?}");
    for race in &aa_races {
        let aa: Value = records::read_json(race).unwrap();
        let (start, end) = (aa["window_start_unix_ms"].as_u64().unwrap(), aa["window_end_unix_ms"].as_u64().unwrap());
        assert!(start >= raced_until && end <= noise["measured_unix_ms"].as_u64().unwrap(), "{} inside submission 1's evaluation, after its races ({raced_until}): {start}..{end}", race.display());
    }
    if noise_needed {
        assert_eq!(step["noise_interval"], noise["interval"], "the decision was judged by this noise record: {step}");
        assert!(noise["interval"]["low"].as_f64().unwrap() <= 1.0 && noise["interval"]["high"].as_f64().unwrap() >= 1.0, "{noise}");
        assert!(noise["given"]["interval"]["low"].as_f64().unwrap() <= 1.0 && noise["given"]["interval"]["high"].as_f64().unwrap() >= 1.0, "{noise}");
        let datasets: Vec<(&str, bool, usize)> = noise["datasets"].as_array().unwrap().iter().map(|d| (d["name"].as_str().unwrap(), d["given"] == true, d["pairs"].as_array().map_or(0, Vec::len))).collect();
        // Only cells where both sides finished enter the noise: E0 does not finish the case's cells within the call
        // limit, so the case is measured by a later head that finishes cells there, or listed as unmeasured.
        assert_eq!((noise["rule"].as_str(), noise["version"].as_str(), noise["given"]["cells"].as_u64(), datasets[0]),
            (Some(crate::evaluation::noise::GEOMETRIC_NOISE_RULE), Some("0000"), Some(4), ("given", true, 4)), "two bindings at two worker counts on the given data: {noise}");
        let bursts_unmeasured = noise["unmeasured"].as_array().is_some_and(|u| u.iter().any(|d| d["name"] == "bursts"));
        assert!(datasets.iter().any(|d| d.0 == "bursts" && d.2 > 0) != bursts_unmeasured, "the case is measured on finished cells or unmeasured: {noise}");
        assert_eq!(noise["cells"].as_u64(), Some(datasets.iter().map(|d| d.2 as u64).sum::<u64>()), "{noise}");
        let aa: Value = records::read_json(Path::new(noise["race"].as_str().unwrap())).unwrap();
        assert_eq!((aa["parent"].as_str(), aa["candidate"].as_str(), aa["pairs"].as_array().map(Vec::len)), (Some("0000"), Some("0000"), Some(4)), "{aa}");
    }
    let report: Value = records::read_json(&session_dir.join("iterations/0001/weakness-report.json")).unwrap();
    assert_eq!((report["status"].as_str(), report["open"].as_u64(), report["properties"].as_u64()), (Some("valid"), Some(0), Some(0)), "{report}");
    assert_eq!(report["coverage"], json!({"attacked":1,"cannot_change_cost":0,"not_attacked":1}), "{report}");
    // The data profiles: the given data's of the run and the case's, with the same
    // fields; the foreign key of the lines to their orders differs where the case's shape moves it (bursts of lines per
    // order, lines in hashed order); the case's column facts were added from its capture at case_add.
    let given_profile: Value = records::read_json(&step_run.join("generalization/profiles/given-tpch.json")).unwrap();
    let case_profile: Value = records::read_json(&step_run.join("generalization/cases/q18-bursts/data-profile.json")).unwrap();
    let lines_to_orders = |profile: &Value| profile["foreign_keys"].as_array().unwrap().iter().find(|f| f["child"] == "lineitem" && f["columns"] == json!(["l_orderkey"])).cloned().unwrap();
    let (given_fk, case_fk) = (lines_to_orders(&given_profile), lines_to_orders(&case_profile));
    assert!(given_fk["children_per_parent"]["max"].as_u64().unwrap() <= 7 && case_fk["children_per_parent"]["max"].as_u64().unwrap() >= 20, "{given_fk} {case_fk}");
    assert!(given_fk["value_runs_over_distinct"] == json!(1.0) && case_fk["value_runs_over_distinct"].as_f64().unwrap() > 1.0, "{given_fk} {case_fk}");
    assert!(given_profile["column_facts"].is_object() && case_profile["column_facts"].is_object() && case_profile["scale"] == "case", "{case_profile}");
    let built = &job_named(&jobs, "build-case")["result"]["data_profile"];
    assert!(built["case"]["foreign_keys"].is_array() && built["given"]["foreign_keys"].is_array(), "the case_build result has both profiles: {built}");
    assert!(job_named(&jobs, "build-case")["summary_text"].as_str().is_some_and(|t| t.contains("each value beside the given database's")), "{}", job_named(&jobs, "build-case"));
    let first_prompt = fs::read_to_string(session_dir.join("calls/0001/prompt.txt")).unwrap();
    assert!(first_prompt.contains("\n# Method\n") && first_prompt.contains("\n## Data profile\n") && first_prompt.contains("given-tpch.json"), "the step's first prompt has its Method and the given data's profile");
    // The submission's comparison with the head (E0) in one window, and the selection by its decision.
    let objective = &session["objective"];
    assert_eq!(objective["kind"], "robust_step", "{objective}");
    let comparisons = objective["comparisons"].as_array().unwrap();
    assert_eq!((comparisons.len(), comparisons[0]["iteration"].as_u64(), comparisons[0]["head"].as_u64()), (1, Some(1), Some(0)), "{objective}");
    let decision = &comparisons[0]["decision"];
    for side in ["head_score", "candidate_score"] {
        let score = &decision[side];
        let unfinished_on_case = e0_on_case["cells"].as_array().unwrap().iter().filter(|c| c["cell"]["status"] == "unfinished").count() as u64;
        let exact = |g: &Value| serde_json::from_value::<crate::evaluation::score::NormalizedTime>(g.clone()).is_ok();
        assert!(exact(&score["g_given"]) && exact(&score["g_cases"]) && score["cells"] == 8 && score["finished"].as_u64() <= Some(8 - unfinished_on_case), "{side}: {decision}");
    }
    let selected = if decision["replaces_head"] == true { 1 } else { 0 };
    assert_eq!(objective["selected_iteration"].as_u64(), Some(selected), "the selection follows the decision: {decision}");
    let admitted = &session["qualification"][0];
    assert_eq!((admitted["iteration"].as_u64(), admitted["result"]["qualified"].as_bool()), (Some(selected), Some(true)), "the selected version is the one admitted: {session}");
    // Identical code replaces the head only beyond the noise, or inside it where the newer version wins (equal
    // inside the noise, the newest version wins).
    let newest_wins = decision["difference"] == "equal_within_noise" && decision["reason"].as_str().is_some_and(|r| r.contains("the newest version wins"));
    assert!(decision["replaces_head"] == false || decision["difference"] == "better" || newest_wins, "identical code replaces the head only beyond the noise: {decision}");
    assert_eq!(session["reason"], "step_ended_by_author", "the unchanged resubmission ends the session: {session}");
    assert_eq!(objective["status"] == "met", objective["success"]["met"] == true, "the step's status is its success alone: {objective}");
    // The given-database condition is the cases' test on the selected version's given
    // cells: submission 1's in its race against E0, E0's in its race against itself; the race against E0 is information.
    let given = &objective["success"]["given"];
    let beats = given["by_workers"].as_array().is_some_and(|w| w.len() == 2 && w.iter().all(|w| w["beats"] == true));
    assert_eq!((given["cells"].as_u64(), given["met"] == true), (Some(4), given["every_cell_finished"] == true && beats), "{given}");
    let information = &objective["information_against_incumbent"];
    if selected == 1 {
        assert!(given["source"] == "datasets" && given["against"] == 0 && information["ratio_over_incumbent"].is_number() && information["source"] == "datasets", "{objective}");
    } else {
        assert!(given["source"] == "incumbent_evaluation" && information["reason"] == "the selected version is the incumbent", "{objective}");
    }
    eprintln!("decision: {} ({})", decision["difference"], decision["reason"]);
    let aa_race = noise.is_object().then(|| aa_race_file(&noise));
    for race in aa_race.into_iter().chain([session_dir.join("iterations/0001/given/race.json"), session_dir.join("iterations/0001/cases/bursts/race.json")]) {
        eprintln!("process start ({}): {}", race.display(), process_start(&records::read_json(&race).unwrap()));
    }
    let record: Value = records::read_json(&session_dir.join("generalization/step.json")).unwrap();
    assert_eq!(record["cases"][0]["name"], "bursts", "{record}");
    // The published report is the selected version's. The final report, handed in with the unchanged
    // resubmission of submission 1, describes submission 1: it is the published report when submission 1 replaced E0;
    // when E0 stayed selected (identical code inside the noise), no report describes E0 and it is published apart as
    // later findings.
    let status = &record["status"];
    let final_counts = (json!({"attacked":1,"cannot_change_cost":1,"not_attacked":1}), Some(1));
    let status_properties = if selected == 1 { &status["report"]["properties"] } else { &status["later_report"]["properties"] };
    assert_eq!(status_properties.as_u64(), Some(1), "the final report's properties are counted: {record}");
    let (published, apart) = if selected == 1 { (&status["report"], &status["later_report"]) } else { (&status["later_report"], &status["report"]) };
    assert!(apart.is_null() && published["iteration"].as_u64() == Some(2) && published["describes"].as_u64() == Some(1)
        && published["file"].as_str().is_some_and(|f| f.ends_with("iterations/0002/weakness-report.json")), "the final report, of submission 1: {record}");
    assert_eq!((published["coverage"].clone(), published["open"].as_u64()), final_counts, "{record}");
    if selected == 1 {
        assert_eq!((status["coverage"]["counts"].clone(), status["open_weaknesses"].as_u64()), final_counts, "{record}");
        assert!(status["coverage"]["file"].as_str().is_some_and(|f| f.ends_with("iterations/0002/weakness-report.json")), "the coverage names the final report's copy: {record}");
    } else {
        assert!(status["coverage"]["counts"].is_null() && status["open_weaknesses"].is_null(), "no report describes the incumbent: {record}");
    }
    assert_eq!(record["status"]["status"], if record["status"]["success"]["met"] == true { "met" } else { "unmet" }, "the coverage record changes no status: {record}");
    assert!(record["cases"][0]["totals"].as_array().is_some_and(|t| t.iter().all(|w| w["duckdb_ns"].as_u64().is_some())), "{record}");
    // The readable records, written from the JSON records once the session's summary was final.
    let step_dir = session_dir.join("generalization");
    let report_md = fs::read_to_string(step_dir.join(crate::output::generalization::REPORT_MARKDOWN)).unwrap();
    assert!(report_md.contains("submission 2") && report_md.contains("## Open (1)\n\n1. **scripted fixture: the general path is quadratic in the lines of an order**")
        && report_md.matches("## Open (1)").count() == 1, "the final report once: {report_md}");
    if selected == 1 {
        assert!(report_md.contains("| scripted fixture: the lines of an order lie together | `agent/mod.rs` | fixture | fixture: the general path | bursts |"), "{report_md}");
    }
    if selected == 1 {
        assert!(report_md.contains("1 attacked, 1 not attacked, 1 cannot change cost.") && !report_md.contains("## Later findings"), "{report_md}");
    } else {
        assert!(report_md.contains("No report handed in describes the selected version (`0000`).") && report_md.contains("## Later findings (not the selected version)"), "{report_md}");
    }
    let page = fs::read_to_string(step_dir.join(crate::output::generalization::GENERALIZATION_MARKDOWN)).unwrap();
    for expected in ["- Session: closed (`step_ended_by_author`). The status below is the step's record at the close", "### bursts (`q18-bursts`)", "unfinished (over_time_limit)", "## Given data\n",
        "### bursts~1 (`1`)", "replaced: rebuilt under the same name",
        "its cells decide the given-database condition.", "### Against the incumbent (information)", "## Properties of the data that the code uses", "Data profile of the case, each value beside the given database's"] {
        assert!(page.contains(expected), "{expected}\n{page}");
    }
    let report_line = if selected == 1 { "- Report: valid; 1 open, 1 fixed, 0 blocked, 0 beyond cases; 1 property (REPORT.md)." } else {
        "- Report: no report describes the selected version; the report handed in with submission 2 describes submission 1 (later findings, REPORT.md)." };
    assert!(page.contains(report_line), "{report_line}\n{page}");
    let closed_summary: Value = records::read_json(&session_dir.join("summary.json")).unwrap();
    assert!(closed_summary["role_records"]["report"].as_str().is_some_and(|f| f.ends_with("REPORT.md")), "{}", closed_summary["role_records"]);
    assert!(!case_dir.join(crate::workload_folder::case::STORES_DIRECTORY).exists(), "the kept stores went with the session");

    // 4. A session continuing that one, from its selected version, counts its checked case
    //    from its start: copied with its recorded answers and targets (no store loaded), prepared and E0 timed on it
    //    before the author's first call; its final report and the request's findings among the reference files.
    let findings = root.join("findings.md");
    write_file(&findings, "1. scripted fixture: a reader's finding about `agent/mod.rs`.\n");
    let continued_settings = Settings { generalize: Some(true), case_disk_bytes: Some(4_000_000_000), case_data_bytes: Some(20_000_000), session_budget_usd: Some(DecimalText::Text("1".into())),
        call_limit_seconds: Some(1), max_submissions: Some(1), ..Settings::default() };
    let mut continued = with_bounded_retries(templates_request(&read_folder(&folder_dir, continued_settings), &ctx, &full).unwrap());
    continued.queries[0].continue_from = Some(session_dir.clone());
    continued.queries[0].cases_from = Some(session_dir.clone());
    continued.queries[0].findings = Some(findings);
    continued.output_home = None;
    continued.validate().unwrap();
    let continued_run = root.join("runs/continued");
    let authors = WorkloadAuthors { storage: None, queries: vec![ScriptedAuthor { script: Script::Continue }] };
    let summary = run_workload(&continued, &continued_run, authors, &worker).await.unwrap();
    records::write_new_json(&root.join("continued-summary-copy.json"), &summary).unwrap();
    let next = continued_run.join("queries/query-0000");
    let copied: Value = records::read_json(&next.join("generalization/continued.json")).unwrap();
    assert_eq!((copied["cases"][0]["name"].as_str(), copied["cases"][0]["earlier_state"].as_str(), copied["cases"][0]["data"].as_str()), (Some("bursts"), Some("held at its end"), Some("hard-linked")), "{copied}");
    let next_case = continued_run.join("generalization/cases/q18-bursts");
    let next_check: Value = records::read_json(&next_case.join("check-case.json")).unwrap();
    assert_eq!(next_check["at_unix_ms"], check_record["at_unix_ms"], "the recorded check, not a new one");
    // The helpers' outputs are the earlier check's, copied with its records: no helper ran here, and no store was made.
    let helper_output = |case: &Path| fs::read(case.join("baselines/case/helper-duckdb.out")).unwrap();
    assert!(helper_output(&next_case) == helper_output(&case_dir) && !next_case.join(crate::workload_folder::case::STORES_DIRECTORY).exists(), "nothing loaded into DuckDB or Umbra");
    let next_registry = crate::generalization::records::StepFiles::of(&next).holdings().held().unwrap();
    assert_eq!(next_registry.iter().map(|c| c.name.as_str()).collect::<Vec<_>>(), ["bursts"], "counted from the start");
    let e0_next: Value = records::read_json(&next.join("iterations/0000/cases/bursts.json")).unwrap();
    let first_call = fs::metadata(next.join("calls/0001/prompt.txt")).unwrap().modified().unwrap().duration_since(std::time::UNIX_EPOCH).unwrap().as_millis() as u64;
    assert!(e0_next["status"] == "timed" && e0_next["at_unix_ms"].as_u64().unwrap() <= first_call, "E0 timed on the continued case before the first call: {e0_next}");
    let prompt = fs::read_to_string(next.join("calls/0001/prompt.txt")).unwrap();
    assert!(prompt.contains("bursts"), "the first prompt's facts name the continued case");
    let contract = next.join("author/contract/verus");
    assert!(fs::read_to_string(contract.join("earlier-report.md")).unwrap().contains("scripted fixture: the general path is quadratic in the lines of an order")
        && fs::read_to_string(contract.join("findings.md")).unwrap().contains("not measured"), "the earlier report and the findings are reference files");
    assert!(next.join("author/cases/bursts/bindings.json").is_file(), "the case's sources in the workspace: it is rebuilt under its name like an own case");
    assert_eq!(summary["queries"][0]["status"], "closed", "{summary}");
    fs::remove_dir_all(root.join("tpch/data")).ok();
}

/// The designed trial's workload folder: the public fixture's schema and data (`public_fixture::dataset`), its query as
/// Q1 with its date parameter, and two bindings on the given data.
fn sensor_folder(root: &Path) -> PathBuf {
    let folder = root.join("sensors");
    write_file(&folder.join("schema.sql"), "CREATE TABLE site (\n    code text NOT NULL,\n    region integer NOT NULL\n);\n\nCREATE TABLE sensor (\n    id integer NOT NULL,\n    site integer NOT NULL,\n    reading numeric(10,2) NOT NULL,\n    day date NOT NULL,\n    tag text NOT NULL,\n    note text\n);\n");
    write_file(&folder.join("queries/Q1.sql"), &format!("-- $1 bound date min 2000-01-01 max 2030-12-31\n{}", super::public_fixture::fixture("query.sql")));
    write_file(&folder.join("bindings.json"), &json!({"queries":{"Q1":[{"binding_id":"v0","arguments":["2000-01-03"]},{"binding_id":"v1","arguments":["2000-01-06"]}]}}).to_string());
    folder
}

/// The designed trial's folder settings: `storage` on top of `extra`.
fn sensor_settings(storage: Storage, extra: Settings) -> Settings {
    Settings { mode: Some(Mode::Templates), goal: Some(Goal::Fast), storage: Some(storage), scale: Some(SCALE.into()), threads: Some(WORKERS.to_vec()), max_submissions: Some(1), validate_constraints: Some(false), ..extra }
}

/// The designed trials' given data and source run (module documentation, second trial, step 1): the given data's
/// machine, workload folder and inputs (with its capture and baselines), and the source run.
struct DesignedSource {
    ctx: RunContext,
    folder_dir: PathBuf,
    full: ScaleInputs,
    run: PathBuf,
}

/// The designed trials' request over the given data with the folder settings `extra` (designed storage).
fn designed_request(source: &DesignedSource, extra: Settings) -> WorkloadRequest {
    use crate::storage::policy::StoredDataPolicy;
    let folder = WorkloadFolder::read(&source.folder_dir, sensor_settings(Storage::Designed, extra)).unwrap();
    let mut request = with_bounded_retries(templates_request(&folder, &source.ctx, &source.full).unwrap());
    // The public fixture's storage declares no data_policy, and the flat storages count in no budget here.
    request.storage_policy = StoredDataPolicy::Unrestricted;
    request.data_allowance = None;
    request.output_home = None;
    if let Some(storage) = request.workload_storage.as_mut() {
        storage.limits.max_retries_per_iteration = 2;
    }
    request
}

/// The given data under `root` (its inputs, baselines, and GenDB's flat storages with the capture: they store every
/// column, so with `sensor_days` the designed storages cover both tables, `storage::coverage`), then the source run: the
/// workload storage session admits sensor_days, the query session a package over it.
async fn designed_source(root: &Path, worker: &Path) -> DesignedSource {
    let ctx = machine(root);
    let python = SqlParser::from_environment().unwrap().python().to_path_buf();
    let folder_dir = sensor_folder(root);
    let plain = WorkloadFolder::read(&folder_dir, sensor_settings(Storage::Plain, Settings::default())).unwrap();
    super::public_fixture::dataset(&plain.data_dir(SCALE));
    plain.check_data(SCALE).unwrap();
    let base = ScaleInputs { name: SCALE.into(), locations: plain.locations(SCALE).unwrap(), capture: None, data_size: plain.data_size(SCALE).unwrap(), baselines: None };
    write_inputs(&plain, &ctx.paths(None), std::slice::from_ref(&base)).unwrap();
    let prepare = templates_request(&plain, &ctx, &base).unwrap();
    let baselines = baselines(&plain, &ctx, &prepare, &python);
    let prepare_file = root.join("requests/prepare.json");
    crate::workload_folder::write_request(&prepare_file, &prepare).unwrap();
    let flat = flat_preparation::prepare_flat_storage(&prepare_file, &root.join("steps/prepare")).unwrap();
    assert_eq!(flat["status"], "closed", "{flat}");
    let full = ScaleInputs { capture: Some(root.join("steps/prepare/data")), baselines: Some(baselines), ..base };
    let source = DesignedSource { ctx, folder_dir, full, run: root.join("runs/source") };
    let request = designed_request(&source, Settings::default());
    let authors = WorkloadAuthors { storage: Some(ScriptedAuthor { script: Script::SourceStorage }), queries: vec![ScriptedAuthor { script: Script::SourceQuery }] };
    let summary = run_workload(&request, &source.run, authors, worker).await.unwrap();
    records::write_new_json(&root.join("source-summary-copy.json"), &summary).unwrap();
    assert_eq!(summary["workload_storage"]["resolution"]["status"], "storages_admitted", "{summary}");
    assert_eq!(summary["queries"][0]["resolution"]["status"], "verified_package_served", "{summary}");
    source
}

#[tokio::test]
#[ignore = "the pinned Verus and frontend, duckdb 1.5.6 and pyarrow, the gendb worker; TMPDIR, GENDB_HOME, GENDB_WORKER; -- --ignored"]
async fn the_step_over_designed_storage_shares_its_cases_and_counts_their_assets() {
    use crate::workload_folder::case::assets as case_assets;
    let worker = env_path("GENDB_WORKER");
    let root = scratch_root("robust-step-designed");
    // 1 and 2. The given data and the source run.
    let source = designed_source(&root, &worker).await;
    let source_run = source.run.clone();
    let designed = |extra: Settings| designed_request(&source, extra);

    // 3. The step: the storage session first, then the query session continuing the source run's.
    let step_settings = Settings {
        generalize: Some(true),
        case_disk_bytes: Some(2_000_000_000),
        case_data_bytes: Some(1_000_000),
        session_budget_usd: Some(DecimalText::Text("1".into())),
        call_limit_seconds: Some(60),
        ..Settings::default()
    };
    let mut step = designed(step_settings);
    step.queries[0].continue_from = Some(source_run.join("queries/query-0000"));
    // The case cells at 2 workers only (`cases.workers`): the given data stays at 1 and 2.
    step.cases.as_mut().unwrap().workers = Some(vec![2]);
    assert!(step.cases.as_ref().is_some_and(|c| c.generalize) && step.workload_storage.as_ref().is_some_and(|s| !s.limits.max_cost_usd.is_unset()), "{step:?}");
    step.validate().unwrap();
    let step_run = root.join("runs/step");
    let authors = WorkloadAuthors { storage: Some(ScriptedAuthor { script: Script::StepStorage }), queries: vec![ScriptedAuthor { script: Script::StepQuery }] };
    let summary = run_workload(&step, &step_run, authors, &worker).await.unwrap();
    records::write_new_json(&root.join("step-summary-copy.json"), &summary).unwrap();
    assert_eq!(summary["workload_storage"]["resolution"]["status"], "storages_admitted", "{summary}");
    assert_eq!(summary["queries"][0]["status"], "closed", "{summary}");

    // The storage session: its cases built, checked and held (no version timed), the admitted storage's asset built at
    // each case's capture and counted in the cases' disk, the retired case's asset released.
    let cases_root = step_run.join(crate::generalization::case_set::CASES_DIRECTORY);
    let storage_dir = step_run.join("workload-storage/session");
    let storage_jobs: Value = records::read_json(&storage_dir.join("calls/0001/fixture-jobs.json")).unwrap();
    for name in ["build-trial-wide", "build-case-wide", "check-case-wide", "build-trial-scratch", "build-case-scratch", "check-case-scratch",
        "diagnostic-wide", "diagnostic-scratch", "storage-check", "storage-build", "copy-check", "copy-at-scratch"] {
        assert_eq!(job_named(&storage_jobs, name)["status"], "completed", "{name}: {storage_jobs}");
    }
    // A storage built from a source the query does not read, at a new case: the source's asset was built there first.
    let copy = job_named(&storage_jobs, "copy-at-scratch");
    assert!(copy["result"]["storage"].as_array().is_some_and(|s| s.iter().any(|u| u["name"] == "sensor_copy")), "{copy}");
    assert!(case_assets::recorded(&cases_root).iter().any(|a| a.case == "workload-storage-scratch" && a.storage == "sensor_days"), "sensor_days built at the case for sensor_copy");
    // A checked case counts at once: prepared in the check's job, no version timed in the storage session.
    assert_eq!(job_named(&storage_jobs, "check-case-wide")["result"]["added"]["timings"][0]["status"], "not_timed", "{storage_jobs}");
    let built = &job_named(&storage_jobs, "diagnostic-wide")["result"]["storage"][0];
    assert_eq!(built["asset_built_now"], true, "the admitted storage's asset is built at the case's capture: {built}");
    let recorded = case_assets::recorded(&cases_root);
    let wide = recorded.iter().find(|a| a.case == "workload-storage-wide" && a.kind == "library").unwrap_or_else(|| panic!("{recorded:?}"));
    let scratch = recorded.iter().find(|a| a.case == "workload-storage-scratch" && a.kind == "library").unwrap_or_else(|| panic!("{recorded:?}"));
    let refused = job_named(&storage_jobs, "retire-scratch");
    assert!(refused["status"] == "refused" && refused["error"].as_str().is_some_and(|e| e.contains("case_counted")), "a counted case cannot be retired: {refused}");
    // Release at close: the storage session's close gave back the prepared data of both its cases (no open
    // session held them then); `scratch` stays released (no session held it later), its data and records kept.
    let released_at_close = |session: &Path| -> Value { records::read_json(&session.join("generalization").join(crate::generalization::step_role::RELEASED_AT_CLOSE_FILE)).unwrap() };
    let storage_released = released_at_close(&storage_dir);
    for case in ["workload-storage-wide", "workload-storage-scratch"] {
        let row = storage_released["cases"].as_array().unwrap().iter().find(|r| r["folder"].as_str().is_some_and(|f| f.ends_with(case))).unwrap_or_else(|| panic!("{case}: {storage_released}"));
        assert!(row["status"] == "released" && row["freed_bytes"].as_u64().is_some_and(|b| b > 0) && row["released_assets"].as_array().is_some_and(|a| !a.is_empty()), "{case}: {row}");
    }
    assert!(!scratch.directory.exists() && !cases_root.join("workload-storage-scratch/prepared").exists() && !cases_root.join("workload-storage-scratch/retired.json").exists()
        && cases_root.join("workload-storage-scratch/data").is_dir(), "released at close: its asset and prepared data gone, its data kept, not retired");
    let storage_step: Value = records::read_json(&storage_dir.join("generalization/step.json")).unwrap();
    assert_eq!((storage_step["scored"].as_bool(), storage_step["status"]["kind"].as_str()), (Some(false), Some(crate::prompts::policy::STORAGE_OBJECTIVE)), "{storage_step}");

    // The query session: it held the storage session's case (E0 timed alone there, the asset reused), released and rebuilt
    // its data (equal statistics: capture and asset kept), and raced its submission against E0 on it.
    let session_dir = step_run.join("queries/query-0000");
    let jobs: Value = records::read_json(&session_dir.join("calls/0001/fixture-jobs.json")).unwrap();
    for name in ["add-shared", "trial-shared", "release-shared", "rebuild-shared", "trial-after-rebuild"] {
        assert_eq!(job_named(&jobs, name)["status"], "completed", "{name}: {jobs}");
    }
    assert_eq!(job_named(&jobs, "add-shared")["result"]["timings"][0]["timing"]["status"], "timed", "{jobs}");
    let rebuilt = &job_named(&jobs, "rebuild-shared")["result"];
    assert_eq!((rebuilt["rebuilt_from_gendb_copy"].as_bool(), rebuilt["record"]["differences"].as_array().map(Vec::len)), (Some(true), Some(0)), "{rebuilt}");
    let after = &job_named(&jobs, "trial-after-rebuild")["result"]["storage"][0];
    assert_eq!(after["asset_built_now"], false, "the rebuilt case keeps its capture and its asset: {after}");
    let measured: Value = records::read_json(&session_dir.join("iterations/0001/cases/workload-storage-wide.json")).unwrap();
    assert_eq!(measured["status"], "timed", "{measured}");
    // `cases.workers` [2]: the case's baselines and every case cell at 2 workers only; the given data at 1 and 2.
    let case_workers = |cells: &Value| cells.as_array().unwrap_or_else(|| panic!("{cells}")).iter().map(|c| c["workers"].as_u64().unwrap()).collect::<std::collections::BTreeSet<_>>();
    assert_eq!(case_workers(&measured["cells"]), [2].into(), "{measured}");
    let wide_targets: Value = records::read_json(&cases_root.join("workload-storage-wide/baselines/case/targets.json")).unwrap();
    assert!(wide_targets.as_object().unwrap().iter().filter(|(k, _)| k.starts_with('Q')).all(|(_, b)| b.as_object().unwrap().values().all(|w| w.as_object().unwrap().keys().all(|t| t == "2"))), "{wide_targets}");
    let query_step: Value = records::read_json(&session_dir.join("generalization/step.json")).unwrap();
    assert_eq!((query_step["scored"].as_bool(), query_step["cases"][0]["name"].as_str()), (Some(true), Some("workload-storage-wide")), "{query_step}");
    let context: Value = records::read_json(&session_dir.join("context.json")).unwrap();
    assert!(context["cases"]["run_reports"].as_array().is_some_and(|r| r.iter().any(|r| r["session"] == "workload-storage/session")), "the storage session's report is in the facts");
    // The query session prepared the storage session's released case again (capture and asset built anew), and its own
    // close gave the prepared data back: no open session holds a case now, so no library asset at a case's capture is left.
    let add = &job_named(&jobs, "add-shared")["result"];
    assert_eq!(add["status"], "added", "{add}");
    let query_released = released_at_close(&session_dir);
    assert!(query_released["cases"].as_array().unwrap().iter().any(|r| r["status"] == "released" && r["folder"].as_str().is_some_and(|f| f.ends_with("workload-storage-wide"))), "{query_released}");
    let library_assets: Vec<_> = case_assets::recorded(&cases_root).into_iter().filter(|a| a.kind == "library").collect();
    assert!(!wide.directory.exists() && !cases_root.join("workload-storage-wide/prepared").exists() && library_assets.iter().all(|a| !a.directory.exists()), "every library asset released at the last close: {library_assets:?}");
    eprintln!("cases' disk: {} bytes under {}, {} in assets ({} recorded)", crate::workload_folder::case::sandbox::disk_use(&cases_root).0, cases_root.display(), case_assets::recorded_bytes(&cases_root), recorded.len());
    fs::remove_dir_all(root.join("sensors/data")).ok();
}

/// `gendb prepare-designed-storage` (for a measurement on held-out data): over a new database of the same schema (the
/// given data's files in another folder: a capture of their own), the source run's admitted `sensor_days` is built by
/// its stored builder into the library (no Verus, no admission); the statement is then servable there; a rerun builds
/// nothing; the package serves a binding on the new capture.
#[tokio::test]
#[ignore = "the pinned Verus and frontend, duckdb 1.5.6 and pyarrow, the gendb worker; TMPDIR, GENDB_HOME, GENDB_WORKER; -- --ignored"]
async fn designed_storage_preparation_builds_the_admitted_storages_over_new_data() {
    let worker = env_path("GENDB_WORKER");
    let root = scratch_root("designed-preparation");
    let source = designed_source(&root, &worker).await;
    let mut request = designed_request(&source, Settings::default());
    request.workload_storage = None;
    request.prepared_workload = None;
    let new_data = root.join("new-data");
    fs::create_dir_all(&new_data).unwrap();
    for table in &mut request.dataset.tables {
        let mut moved = vec![];
        for (k, location) in table.locations.iter().enumerate() {
            let target = new_data.join(format!("{}-{k}.parquet", table.name));
            fs::copy(location, &target).unwrap();
            moved.push(target);
        }
        table.locations = moved;
    }
    let file = root.join("requests/designed-preparation.json");
    crate::workload_folder::write_request(&file, &request).unwrap();
    let run = root.join("steps/designed-storage");
    let record = designed_preparation::prepare_designed_storage(&file, &run, &worker).unwrap();
    assert_eq!((record["status"].as_str(), record["servable_statements"].as_u64()), (Some("closed"), Some(1)), "{record}");
    let sensor_days = record["storages"].as_array().unwrap().iter().find(|s| s["name"] == "sensor_days").unwrap_or_else(|| panic!("{record}"));
    assert_eq!((sensor_days["outcome"].as_str(), sensor_days["built_now"].as_bool()), (Some("built"), Some(true)), "{sensor_days}");
    assert!(record["statements"][0]["not_servable"].as_array().is_some_and(Vec::is_empty), "{record}");
    // A rerun finds every asset: nothing is built again.
    let again = designed_preparation::prepare_designed_storage(&file, &run, &worker).unwrap();
    assert!(again["built"] == 0 && again["storages"].as_array().unwrap().iter().all(|s| s["outcome"] == "reused"), "{again}");
    // The package serves a binding on the new capture from the same library.
    let mut serve_request = request.clone();
    serve_request.prepared_workload = Some(PathBuf::from(record["prepared_workload"].as_str().unwrap()));
    serve_request.queries[0].arguments = vec![vec!["2000-01-04".into()]];
    let served = serving::serve_workload(&serve_request, &root.join("serve"), &worker).unwrap();
    records::write_new_json(&root.join("served-copy.json"), &served).unwrap();
    assert_eq!(served["status"], "executed", "{served}");
    fs::remove_dir_all(root.join("sensors/data")).ok();
}
