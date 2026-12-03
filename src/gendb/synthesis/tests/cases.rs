//! The cases of robust code synthesis on a tiny workload folder written here (`workload_folder::case`): a hand-written
//! Python generator is built twice at its trial size with the same data, built at its case size, checked and measured
//! with the DuckDB baselines, released and built again to the same statistics; a generator that is not deterministic,
//! an output above the size limit, a run past the disk limit, a failing generator, a constraint violation, a new query
//! in templates mode, a binding outside its domain, a statement whose every binding has an empty answer and (engine
//! mode) a statement DuckDB cannot answer within the call limit are each refused by name; a binding with an empty
//! answer beside one with rows is admitted, timed and saved like any other.
//!
//! These tests run the generator sandbox (Landlock, namespaces), the DuckDB helpers and the SQL frontend, so they are
//! ignored by default: run them with `-- --ignored` where the frontend's Python has duckdb 1.5.6 and pyarrow (for
//! example with `PYTHONPATH` naming a folder that holds duckdb 1.5.6). With `GENDB_TEST_UMBRA=1` the first case's check
//! also loads and times Umbra (docker and the pinned image).

use arrow::array::{ArrayRef, Date32Array, Decimal128Array, Int32Array, Int64Array, StringArray};
use arrow::datatypes::{DataType, Field, Schema};
use arrow::record_batch::RecordBatch;
use gendb_frontend::parser::SqlParser;
use gendb_synthesis::query::host_locks::HostLocks;
use gendb_synthesis::workload_folder::case::admission::{CheckOptions, UmbraStore, check};
use gendb_synthesis::workload_folder::case::{BUILD_FILE, CASE_SCALE, Case, Limits, Size, TRIAL_SCALE, build, release, retire};
use gendb_synthesis::workload_folder::data::duckdb::DuckdbHelper;
use gendb_synthesis::workload_folder::requests::RunContext;
use gendb_synthesis::workload_folder::settings::{Mode, Settings};
use gendb_synthesis::workload_folder::{FolderError, WorkloadFolder};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const SCHEMA: &str = "\
CREATE TABLE owner (id bigint NOT NULL, name text NOT NULL, credit numeric(15,2) NOT NULL);
CREATE TABLE item (owner bigint NOT NULL, line integer NOT NULL, qty numeric(12,2) NOT NULL, day date NOT NULL);
ALTER TABLE owner ADD PRIMARY KEY (id);
ALTER TABLE item ADD PRIMARY KEY (owner, line);
ALTER TABLE item ADD FOREIGN KEY (owner) REFERENCES owner (id);
ALTER TABLE owner ADD CONSTRAINT credit_ok CHECK (credit >= 0);
";
const Q1: &str = "-- $1 low bigint min 0 max 1000000\nSELECT o.name, sum(i.qty) AS total FROM owner o JOIN item i ON i.owner = o.id WHERE o.id >= $1 GROUP BY o.name ORDER BY total DESC, o.name LIMIT 10;\n";
const Q2: &str = "SELECT count(*) AS n, sum(qty) AS q FROM item;\n";

/// A deterministic generator: about `data_bytes / 300` owners with 4 items each, every value a hash of the row and the
/// seed, written in key order. `OWNER_ID` is the owner key's expression (a duplicate-key generator replaces it) and
/// `CREDIT` the credit's (a non-deterministic one replaces it).
const GENERATOR: &str = r#"import duckdb
import gendb_case

run = gendb_case.Run()
n = max(1, run.data_bytes // 300)
con = duckdb.connect()
con.execute(f"SET threads = {run.threads}")
gendb_case.write_table(run, "owner", f"SELECT OWNER_ID AS id, 'owner-' || (range + 1) AS name, CREDIT AS credit FROM range({n}) ORDER BY range", con)
gendb_case.write_table(run, "item", f"SELECT o + 1 AS owner, l + 1 AS line, CAST(hash(o, l, {run.seed}) % 1000 AS DECIMAL(12,2)) AS qty, "
                       f"DATE '1995-01-01' + CAST(hash(l, o) % 1000 AS INTEGER) AS day FROM range({n}) t(o), range(4) u(l) ORDER BY o, l", con)
"#;
const OWNER_ID: &str = "range + 1";
const CREDIT: &str = "CAST(hash(range, {run.seed}) % 100000 AS DECIMAL(15,2))";

fn generator(owner_id: &str, credit: &str) -> String {
    GENERATOR.replace("OWNER_ID", owner_id).replace("CREDIT", credit)
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("gendb-cases-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_parquet(path: &Path, fields: Vec<Field>, columns: Vec<ArrayRef>) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let batch = RecordBatch::try_new(Arc::new(Schema::new(fields)), columns).unwrap();
    let mut writer = parquet::arrow::ArrowWriter::try_new(std::fs::File::create(path).unwrap(), batch.schema(), None).unwrap();
    writer.write(&batch).unwrap();
    writer.close().unwrap();
}

/// The workload folder under `root` (its own data at scale `tiny`, 10 owners, with a manifest of 5,000,000 data bytes:
/// the default size limit is a tenth of it) with `settings` as its `gendb.toml`.
fn workload(root: &Path, settings: &str) -> PathBuf {
    let folder = root.join("workload");
    std::fs::create_dir_all(folder.join("queries")).unwrap();
    std::fs::write(folder.join("schema.sql"), SCHEMA).unwrap();
    std::fs::write(folder.join("queries/Q1.sql"), Q1).unwrap();
    std::fs::write(folder.join("queries/Q2.sql"), Q2).unwrap();
    std::fs::write(folder.join("bindings.json"), r#"{"queries": {"Q1": [{"binding_id": "v0", "arguments": ["1"]}]}}"#).unwrap();
    std::fs::write(folder.join("gendb.toml"), settings).unwrap();
    let data = folder.join("data/tiny");
    let field = |name: &str, ty: DataType| Field::new(name, ty, false);
    let ids: Vec<i64> = (1..=10).collect();
    write_parquet(&data.join("owner.parquet"), vec![field("id", DataType::Int64), field("name", DataType::Utf8), field("credit", DataType::Decimal128(15, 2))], vec![
        Arc::new(Int64Array::from(ids.clone())) as ArrayRef,
        Arc::new(StringArray::from(ids.iter().map(|i| format!("o{i}")).collect::<Vec<_>>())),
        Arc::new(Decimal128Array::from(ids.iter().map(|&i| i128::from(i) * 100).collect::<Vec<_>>()).with_precision_and_scale(15, 2).unwrap()),
    ]);
    write_parquet(&data.join("item.parquet"), vec![field("owner", DataType::Int64), field("line", DataType::Int32), field("qty", DataType::Decimal128(12, 2)), field("day", DataType::Date32)], vec![
        Arc::new(Int64Array::from(ids.clone())) as ArrayRef,
        Arc::new(Int32Array::from(vec![1; 10])),
        Arc::new(Decimal128Array::from(vec![500i128; 10]).with_precision_and_scale(12, 2).unwrap()),
        Arc::new(Date32Array::from(vec![9000; 10])),
    ]);
    std::fs::write(data.join("MANIFEST.json"), r#"{"original_data_bytes": 5000000}"#).unwrap();
    folder
}

/// A case folder `cases/<name>` with `generator` as `generator/main.py`, its bindings and optionally its own queries.
fn case(root: &Path, name: &str, generator: &str, bindings: Value, queries: &[(&str, &str)]) -> Case {
    let dir = root.join("cases").join(name);
    std::fs::create_dir_all(dir.join("generator")).unwrap();
    std::fs::write(dir.join("generator/main.py"), generator).unwrap();
    std::fs::write(dir.join("case.json"), serde_json::to_vec_pretty(&json!({"format": "gendb.case.v1", "seed": 7, "trial_bytes": 30000, "data_bytes": 300000,
        "note": {"weakness": "test fixture", "where": ["synthesis/tests/cases.rs"], "why": "a framework test"}})).unwrap()).unwrap();
    std::fs::write(dir.join("bindings.json"), serde_json::to_vec_pretty(&json!({"queries": bindings})).unwrap()).unwrap();
    for (file, text) in queries {
        std::fs::create_dir_all(dir.join("queries")).unwrap();
        std::fs::write(dir.join("queries").join(file), text).unwrap();
    }
    Case::open(&dir).unwrap()
}

fn tools(root: &Path) -> (DuckdbHelper, SqlParser, RunContext) {
    let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
    let ctx = RunContext { work: root.to_path_buf(), host_locks: locks, author_executable: "claude".into() };
    (DuckdbHelper::from_environment(None).unwrap(), SqlParser::from_environment().unwrap(), ctx)
}

fn read(path: &Path) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn refused(outcome: Result<Value, FolderError>) -> FolderError {
    outcome.expect_err("refused")
}

const SETTINGS: &str = "case_disk_bytes = 200000000\nthreads = [1, 2]\n";

/// The whole life of one case: trial (twice, equal), case size, check with the DuckDB baselines, release, rebuild to
/// the same statistics, retirement; the default size limit is a tenth of the target scale's data size.
#[test]
#[ignore = "runs the generator sandbox, the DuckDB helpers (duckdb 1.5.6, pyarrow) and the SQL frontend; -- --ignored"]
fn a_case_is_built_checked_released_rebuilt_and_retired() {
    let root = scratch("life");
    let workload = WorkloadFolder::read(&workload(&root, SETTINGS), Settings::read(&root.join("workload"), None).unwrap()).unwrap();
    let (helper, parser, ctx) = tools(&root);
    let limits = Limits::of(&workload).unwrap();
    assert_eq!((limits.data_bytes, limits.data_bytes_from.as_str(), limits.disk_bytes), (500_000, "tenth_of_tiny", 200_000_000));
    // v2: no owner has an id this large, so its answer is empty (admitted: v0 and v1 have rows).
    let case = case(&root, "skew", &generator(OWNER_ID, CREDIT),
        json!({"Q1": [{"binding_id": "v0", "arguments": ["5"]}, {"binding_id": "v1", "arguments": ["40"]}, {"binding_id": "v2", "arguments": ["1000000"]}]}), &[]);

    // A case-size build needs a reproducible trial first.
    assert_eq!(refused(build(&workload, &case, Size::Case, &helper, None)).reason, "case_trial_required");
    let trial = build(&workload, &case, Size::Trial, &helper, None).unwrap();
    assert_eq!(trial["status"], "reproducible", "{trial}");
    assert!(trial["differences"].as_array().unwrap().is_empty());
    assert_eq!(trial["runs"][0]["rows"], json!({"item": 400, "owner": 100}));
    for run in trial["runs"].as_array().unwrap() {
        let measured = &run["measured"];
        assert!(measured["wall_seconds"].as_f64().unwrap() > 0.0 && measured["max_process_rss_bytes"].as_u64().unwrap() > 0 && measured["output_file_bytes"].as_u64().unwrap() > 0, "{measured}");
    }
    assert!(case.data_dir(TRIAL_SCALE).join("owner.parquet").is_file() && case.root.join("schema.sql").is_file() && case.root.join("queries/Q1.sql").is_file());
    let trial_check = check(&workload, &case, &CheckOptions { scale: TRIAL_SCALE.into(), umbra: false, umbra_store: UmbraStore::named(&case.cases_root(), "test"), keep_stores: None }, &parser, &helper, &ctx).unwrap();
    assert_eq!(trial_check["status"], "admitted", "{trial_check}");
    // A new trial replaces the trial data, and with it the trial's checks and baselines.
    build(&workload, &case, Size::Trial, &helper, None).unwrap();
    assert!(!case.root.join("check-trial.json").exists() && !case.root.join("baselines/trial").exists());

    // The case size: built once, its statistics the reference; the trial data goes.
    let built = build(&workload, &case, Size::Case, &helper, None).unwrap();
    assert_eq!((built["kind"].as_str(), built["rows"].clone()), (Some("case"), json!({"item": 4000, "owner": 1000})));
    let reference = read(&case.root.join(BUILD_FILE));
    let data_bytes = reference["data_bytes"].as_u64().unwrap();
    assert!(data_bytes > 0 && data_bytes <= limits.data_bytes && !case.data_dir(TRIAL_SCALE).exists());
    assert_eq!(read(&case.data_dir(CASE_SCALE).join("MANIFEST.json"))["original_data_bytes"], json!(data_bytes));

    // Admitted on facts, with DuckDB's times at every binding and worker count and its answers: Q1's v2 empty, saved
    // and timed like the others (a statement needs one binding with rows).
    let umbra = std::env::var("GENDB_TEST_UMBRA").is_ok_and(|v| v == "1");
    let checked = check(&workload, &case, &CheckOptions { scale: CASE_SCALE.into(), umbra, umbra_store: UmbraStore::named(&case.cases_root(), "test"), keep_stores: None }, &parser, &helper, &ctx).unwrap();
    assert_eq!(checked["status"], "admitted", "{checked}");
    let cells = checked["cells"].as_array().unwrap();
    assert_eq!(cells.len(), 8, "Q1 at v0, v1 and v2, Q2 at v0, each at 1 and 2 workers: {cells:?}");
    assert!(cells.iter().all(|c| c["duckdb_ms"].as_f64().is_some_and(|ms| ms > 0.0) && c["target_ms"].as_f64().is_some_and(|ms| ms > 0.0)), "{cells:?}");
    let answers = checked["facts"]["answers"]["answers"].as_array().unwrap();
    let rows_of = |binding: &str| answers.iter().find(|a| a["query"] == "Q1" && a["binding"] == binding).map(|a| (a["rows"].as_u64(), a["ok"].as_bool()));
    assert_eq!((rows_of("v0"), rows_of("v2")), (Some((Some(10), Some(true))), Some((Some(0), Some(true)))), "{answers:?}");
    assert_eq!(read(&case.root.join("baselines/case/answers/duckdb/Q1/v2.json"))["run"]["result"], json!([]), "the saved answer is empty");
    let facts = checked["facts_checked"].as_array().unwrap();
    assert!(facts.iter().any(|f| f["fact"] == "DuckDB answers every binding within the call limit, and at least one with rows" && f["status"] == "passed"), "{facts:?}");
    // The cells of the empty binding, for the record (their targets are the baselines' times of a statement that finds no row).
    for c in cells.iter().filter(|c| c["binding"] == "v2") {
        eprintln!("empty binding cell: {c}");
    }
    assert!(!case.root.join("baselines/case/duckdb.db").exists(), "the DuckDB store is removed after the baselines");
    if umbra {
        assert_eq!(checked["umbra"]["status"], "timed", "{}", checked["umbra"]);
        assert!(cells.iter().all(|c| c["umbra_ms"].as_f64().is_some()), "{cells:?}");
        assert!(!UmbraStore::named(&case.cases_root(), "test").store.exists(), "the Umbra store is removed after its timing");
    }

    // Released and rebuilt: the same statistics as the reference.
    let released = release(&case, "test").unwrap();
    assert!(released["freed_bytes"].as_u64().unwrap() > 0 && !case.data_dir(CASE_SCALE).exists());
    let rebuilt = build(&workload, &case, Size::Case, &helper, None).unwrap();
    assert_eq!((rebuilt["kind"].as_str(), rebuilt["differences"].as_array().map(Vec::len)), (Some("rebuild"), Some(0)), "{rebuilt}");
    assert!(case.data_dir(CASE_SCALE).join("item.parquet").is_file());
    // Each column's text bytes (the capture's estimate reads a string column's); the table's text size is theirs and
    // one delimiter per value and per line.
    let owner = &reference["statistics"]["tables"]["owner"];
    let column_text: u64 = owner["columns"].as_object().unwrap().values().map(|c| c["text_bytes"].as_u64().expect("a column's text bytes")).sum();
    assert_eq!(owner["text_bytes"].as_u64(), Some(column_text + owner["rows"].as_u64().unwrap() * 4), "{owner}");
    let capture = gendb_synthesis::workload_folder::case::disk::capture_bytes(&workload.schema, &reference["statistics"]).unwrap();
    assert!(capture > 0 && capture < 2 * data_bytes * 4, "{capture} for {data_bytes}");
    // Another data_bytes is a new case in the same folder when no session prepared it: built anew, not compared.
    let resized = |bytes: u64| {
        let mut definition = read(&case.root.join("case.json"));
        definition["data_bytes"] = json!(bytes);
        std::fs::write(case.root.join("case.json"), definition.to_string()).unwrap();
        Case::open(&case.root).unwrap()
    };
    // A size above the limit is refused before anything of the case goes.
    assert_eq!(refused(build(&workload, &resized(limits.data_bytes + 1), Size::Case, &helper, None)).reason, "case_over_size");
    assert!(case.data_dir(CASE_SCALE).join("item.parquet").is_file() && case.root.join(BUILD_FILE).is_file(), "the old data and record stay");
    let smaller = build(&workload, &resized(150_000), Size::Case, &helper, None).unwrap();
    assert_eq!((smaller["kind"].as_str(), smaller["rows"].clone()), (Some("case"), json!({"item": 2000, "owner": 500})), "{smaller}");
    assert_eq!(read(&case.root.join(BUILD_FILE))["data_bytes_requested"], json!(150_000));
    // A case that a session prepared keeps its generator, seed and size: another size is refused before the generator runs.
    std::fs::create_dir_all(case.root.join("prepared")).unwrap();
    let runs = std::fs::read_dir(case.root.join("runs")).unwrap().count();
    let held = refused(build(&workload, &resized(300_000), Size::Case, &helper, None));
    assert!(held.reason == "case_held" && held.detail.contains("its data_bytes (150000 recorded, 300000 now)") && held.detail.contains("A counted case is rebuilt beside itself (case_build stages it)."), "{held}");
    assert_eq!(std::fs::read_dir(case.root.join("runs")).unwrap().count(), runs, "no generator ran");
    std::fs::remove_dir_all(case.root.join("prepared")).unwrap();
    // A changed generator is a new case: the old data and reference go, and a trial is needed again.
    std::fs::write(case.root.join("generator/main.py"), generator(OWNER_ID, "CAST(hash(range, {run.seed}) % 99999 AS DECIMAL(15,2))")).unwrap();
    assert_eq!(refused(build(&workload, &case, Size::Case, &helper, None)).reason, "case_trial_required");
    assert!(!case.data_dir(CASE_SCALE).exists() && !case.root.join(BUILD_FILE).exists());

    let retired = retire(&case, "test").unwrap();
    assert!(retired["reason"] == "test" && case.root.join("generator/main.py").is_file());
    assert_eq!(refused(build(&workload, &case, Size::Trial, &helper, None)).reason, "case_retired");
    std::fs::remove_dir_all(&root).unwrap();
}

/// Each refusal of a generator run is named: not deterministic, above the size limit, past the disk limit, failing.
#[test]
#[ignore = "runs the generator sandbox, the DuckDB helpers (duckdb 1.5.6, pyarrow) and the SQL frontend; -- --ignored"]
fn generators_that_break_a_fact_are_refused_by_name() {
    let root = scratch("generators");
    let folder = workload(&root, &format!("{SETTINGS}case_data_bytes = 100000\n"));
    let workload = WorkloadFolder::read(&folder, Settings::read(&folder, None).unwrap()).unwrap();
    let (helper, _, _) = tools(&root);
    let bindings = json!({"Q1": [{"binding_id": "v0", "arguments": ["1"]}]});

    let random = case(&root, "random", &generator(OWNER_ID, "CAST(random() * 1000 AS DECIMAL(15,2))"), bindings.clone(), &[]);
    let error = refused(build(&workload, &random, Size::Trial, &helper, None));
    assert_eq!(error.reason, "case_not_reproducible", "{error}");
    assert!(error.detail.contains("owner.credit"), "{error}");
    assert_eq!(read(&random.root.join("determinism.json"))["status"], "not_reproducible");

    let large = case(&root, "large", &generator(OWNER_ID, CREDIT).replace("run.data_bytes // 300", "run.data_bytes // 3"), bindings.clone(), &[]);
    let error = refused(build(&workload, &large, Size::Trial, &helper, None));
    assert_eq!(error.reason, "case_over_size", "{error}");

    let disk_folder = workload_with(&root, "disk", "case_disk_bytes = 3000000\n");
    let filler = case(&root, "filler", "import os, gendb_case\nrun = gendb_case.Run()\nos.makedirs(run.out, exist_ok=True)\nwith open(os.path.join(run.out, 'x'), 'wb') as f:\n    while True:\n        f.write(b'0' * 1048576)\n        f.flush()\n", bindings.clone(), &[]);
    let error = refused(build(&disk_folder, &filler, Size::Trial, &helper, None));
    assert_eq!(error.reason, "case_disk_limit", "{error}");

    let failing = case(&root, "failing", "raise SystemExit(4)\n", bindings, &[]);
    assert_eq!(refused(build(&workload, &failing, Size::Trial, &helper, None)).reason, "case_generator_failed");
    std::fs::remove_dir_all(&root).unwrap();
}

/// A second workload folder under `root/<name>` with `settings` (its own disk limit).
fn workload_with(root: &Path, name: &str, settings: &str) -> WorkloadFolder {
    let folder = workload(&root.join(name), settings);
    WorkloadFolder::read(&folder, Settings::read(&folder, None).unwrap()).unwrap()
}

/// Each refusal of an admission fact is named: a declared constraint broken, a new query in templates mode, a binding
/// outside its domain, an empty answer, and (engine mode) a statement DuckDB cannot answer within the call limit.
#[test]
#[ignore = "runs the generator sandbox, the DuckDB helpers (duckdb 1.5.6, pyarrow) and the SQL frontend; -- --ignored"]
fn cases_that_break_an_admission_fact_are_refused_by_name() {
    let root = scratch("admission");
    let folder = workload(&root, SETTINGS);
    let workload = WorkloadFolder::read(&folder, Settings::read(&folder, None).unwrap()).unwrap();
    let (helper, parser, ctx) = tools(&root);
    let at_trial = || CheckOptions { scale: TRIAL_SCALE.into(), umbra: false, umbra_store: UmbraStore::named(&root, "test"), keep_stores: None };
    let good = generator(OWNER_ID, CREDIT);
    let one = json!({"Q1": [{"binding_id": "v0", "arguments": ["1"]}]});

    let duplicates = case(&root, "duplicates", &generator("range % 50 + 1", CREDIT), one.clone(), &[]);
    build(&workload, &duplicates, Size::Trial, &helper, None).unwrap();
    let error = refused(check(&workload, &duplicates, &at_trial(), &parser, &helper, &ctx));
    assert_eq!(error.reason, "constraint_violation", "{error}");
    assert_eq!(read(&duplicates.root.join("check-trial.json"))["status"], "refused");

    let new_query = case(&root, "new_query", &good, one.clone(), &[("Q1.sql", Q1), ("Q9.sql", "SELECT count(*) AS n FROM owner;\n")]);
    build(&workload, &new_query, Size::Trial, &helper, None).unwrap();
    assert_eq!(refused(check(&workload, &new_query, &at_trial(), &parser, &helper, &ctx)).reason, "case_new_query");

    let outside = case(&root, "outside", &good, json!({"Q1": [{"binding_id": "v0", "arguments": ["2000000"]}]}), &[]);
    build(&workload, &outside, Size::Trial, &helper, None).unwrap();
    let error = refused(check(&workload, &outside, &at_trial(), &parser, &helper, &ctx));
    assert_eq!(error.reason, "case_binding_outside_domain", "{error}");

    let empty = case(&root, "empty", &good, json!({"Q1": [{"binding_id": "v0", "arguments": ["1000000"]}, {"binding_id": "v1", "arguments": ["2000"]}]}), &[]);
    build(&workload, &empty, Size::Trial, &helper, None).unwrap();
    let error = refused(check(&workload, &empty, &at_trial(), &parser, &helper, &ctx));
    assert_eq!(error.reason, "case_empty_answer", "{error}");
    assert!(error.detail.contains("Q1: DuckDB's answer is empty at every binding (v0, v1)"), "{error}");
    assert!(!empty.root.join("baselines/trial/blocks").exists(), "nothing was timed");

    // Engine mode: a new statement is allowed, and one DuckDB cannot answer within the call limit is refused.
    let engine = workload_with(&root, "engine", &format!("{SETTINGS}mode = \"engine\"\ncall_limit_seconds = 1\n"));
    assert_eq!(engine.settings.mode(), Mode::Engine);
    let slow = case(&root, "slow", &good, one, &[("Q1.sql", Q1), ("Q2.sql", Q2), ("U1.sql", "SELECT count(*) AS n FROM item a, item b, item c, item d;\n")]);
    build(&engine, &slow, Size::Trial, &helper, None).unwrap();
    let error = refused(check(&engine, &slow, &at_trial(), &parser, &helper, &ctx));
    assert_eq!(error.reason, "case_unanswerable", "{error}");
    assert!(error.detail.contains("U1") && error.detail.contains("call limit"), "{error}");
    std::fs::remove_dir_all(&root).unwrap();
}
