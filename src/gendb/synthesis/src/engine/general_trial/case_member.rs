//! Run C of the trial fixture (FRAMEWORK TEST ONLY; the engine kind of the step of robust code synthesis,
//! `generalization::subjects::engine`). Same environment as the other trial tests
//! (`TMPDIR`, `GENDB_WORKER`, `GENDB_BUILD_LOCK`, `GENDB_TRIAL_DIR`; `-- --ignored`), plus the DuckDB helpers' Python
//! (duckdb 1.5.6 and pyarrow, for example through `PYTHONPATH`) and, for Umbra's times, docker with the pinned image
//! (else a case's targets are DuckDB's); no provider and no paid call. It takes the host's leases itself, so it is not
//! run under an outer lease of the same lock files.
//!
//! 1. A step run of one workload at `s1` (`cases` with `generalize`; one branch) whose root `v000` is the slowed fixture
//!    root (version 0 materializing every table eight times): E0.
//! 2. One session (the scripted author, $1 stub per call, budget $2):
//!    - call 1 submits version 0's code: the step races E0 against it on the given data (E0's noise measured there only
//!      when the comparison reaches G with a ratio inside the band); it replaces the head and is admitted as `v001`;
//!    - call 2 writes a case of the fixture's schema ([`case_source`]: [`GENERATOR`], every table, keys and foreign keys
//!      kept, its own row counts and value draws; the workload's templates and a statement of its own,
//!      [`OWN_STATEMENT`]), builds it at its trial size and its case size and checks it with the case tools
//!      ([`case_jobs`]: `case_build`, `case_check` through the session's local tools; the check counts the case at once):
//!      the head `v001` is timed on it alone (no noise there) and E0 for information (1 warm + 1 hot call per
//!      cell); it runs an
//!      unverified `trial` of its workspace's engine on the case (`case`); then it submits the copy materializing five
//!      times, raced against `v001` on the given data and on the case and decided by the two-part score with the
//!      noise-aware order (when the comparison reaches G with a ratio inside the band where an interval could decide,
//!      `v001`'s noise is measured then, on the given data and the case; a slower copy's ratio at or above 1 decides
//!      without it): slower, an attempt.
//!
//! The case is small (about 30 orders): the fixture's version 0 joins Q12's two tables as their product, in time
//! quadratic in the rows, and on a case of a few hundred orders its Q12 cells took hundreds of milliseconds against
//! DuckDB's fraction of one, so their run-to-run variation decided the score's case part and the second submission's
//! order (observed: a copy materializing twice replaced the head). The case's dates and ship modes are drawn so that
//! every binding of Q12 has rows on it.
//!
//! Checks: the noise record exactly when a decision needed it; the case held in the engine's registry and both versions' measurements on it (every cell
//! of its statements, the own statement among them); the trial on the case ran its statements; the first submission's step record (against E0, it replaces the
//! head) and its version; the second's (against `v001` on the given data and the case, the head stays) and its
//! attempt.

use super::*;

/// The environment variable naming the case's sources for the scripted author ([`case_source`]).
const CASE_SOURCE_VARIABLE: &str = "GENDB_TRIAL_CASE_SOURCE";

/// The direction of run C's first submission.
pub(super) const DIRECTION: &str = "c (trial): version 0's code, which materializes every table once instead of eight times";

/// The case folder the scripted author writes in its workspace (`cases/<name>`).
const CASE: &str = "skewed";
/// The case's statement of its own (engine mode: any supported statement; no parameters, bound at the timing binding).
const OWN_STATEMENT: (&str, &str) = ("flags", "SELECT l_returnflag, COUNT(*) AS line_count, SUM(l_quantity) AS quantity FROM lineitem GROUP BY l_returnflag ORDER BY l_returnflag;\n");

/// The case generator of run C: the fixture's eight tables with their declared keys and foreign keys, about
/// `data_bytes / 700` orders (at least 30) with one to seven lines each, every value a hash of its row and the seed, in
/// key order; order dates from October 1993 for about 900 days, each line shipped, committed and received in that
/// order, ship modes `MAIL`, `SHIP`, `AIR` and `TRUCK` (module documentation: every binding of Q12 has rows).
const GENERATOR: &str = r#"import duckdb
import gendb_case

run = gendb_case.Run()
s = run.seed
orders = max(30, run.data_bytes // 700)
customers, parts, suppliers = max(10, orders // 8), max(20, orders // 4), max(8, orders // 40)
con = duckdb.connect()


def h(*xs):
    return f"hash({', '.join(map(str, xs))}, {s})"


def pick(values, *xs):
    return "[" + ", ".join(f"'{v}'" for v in values) + f"][CAST({h(*xs)} % {len(values)} AS BIGINT) + 1]"


def write(table, sql):
    gendb_case.write_table(run, table, sql, con)


write("region", "SELECT range AS r_regionkey, ['AFRICA','AMERICA','ASIA','EUROPE','MIDDLE EAST'][range + 1] AS r_name, 'region ' || range AS r_comment FROM range(5) ORDER BY range")
write("nation", "SELECT range AS n_nationkey, 'NATION ' || range AS n_name, range % 5 AS n_regionkey, 'nation ' || range AS n_comment FROM range(25) ORDER BY range")
write("supplier", f"SELECT range + 1 AS s_suppkey, 'Supplier#' || (range + 1) AS s_name, 'addr ' || {h('range', 1)} % 1000 AS s_address, {h('range', 2)} % 25 AS s_nationkey, "
      f"'phone ' || range AS s_phone, ({h('range', 3)} % 1100000) / 100.0 - 999.99 AS s_acctbal, 'supplier ' || range AS s_comment FROM range({suppliers}) ORDER BY range")
write("customer", f"SELECT range + 1 AS c_custkey, 'Customer#' || (range + 1) AS c_name, 'addr ' || {h('range', 4)} % 1000 AS c_address, {h('range', 5)} % 25 AS c_nationkey, "
      f"'phone ' || range AS c_phone, ({h('range', 6)} % 1100000) / 100.0 - 999.99 AS c_acctbal, "
      f"{pick(['AUTOMOBILE', 'BUILDING', 'FURNITURE', 'HOUSEHOLD', 'MACHINERY'], 'range', 7)} AS c_mktsegment, 'customer ' || range AS c_comment FROM range({customers}) ORDER BY range")
write("part", f"SELECT range + 1 AS p_partkey, 'part ' || range AS p_name, 'Manufacturer#' || ({h('range', 8)} % 5 + 1) AS p_mfgr, 'Brand#' || ({h('range', 9)} % 55 + 11) AS p_brand, "
      f"{pick(['STANDARD ANODIZED TIN', 'SMALL PLATED BRASS', 'PROMO BURNISHED COPPER', 'ECONOMY BRUSHED STEEL'], 'range', 10)} AS p_type, {h('range', 11)} % 50 + 1 AS p_size, "
      f"{pick(['SM CASE', 'MED BOX', 'LG PACK', 'WRAP JAR'], 'range', 12)} AS p_container, 900 + (range % 1000) / 10.0 AS p_retailprice, 'part ' || range AS p_comment FROM range({parts}) ORDER BY range")
write("partsupp", f"SELECT p + 1 AS ps_partkey, (p + i * {suppliers // 4}) % {suppliers} + 1 AS ps_suppkey, {h('p', 'i', 13)} % 9999 + 1 AS ps_availqty, "
      f"({h('p', 'i', 14)} % 100000) / 100.0 + 1 AS ps_supplycost, 'partsupp ' || p AS ps_comment FROM range({parts}) t(p), range(4) u(i) ORDER BY p, i")
order_date = f"DATE '1993-10-01' + CAST({h('o', 15)} % 900 AS INTEGER)"
write("orders", f"SELECT o + 1 AS o_orderkey, {h('o', 16)} % {customers} + 1 AS o_custkey, CASE WHEN {h('o', 17)} % 2 = 0 THEN 'O' ELSE 'F' END AS o_orderstatus, "
      f"({h('o', 18)} % 50000000) / 100.0 AS o_totalprice, {order_date} AS o_orderdate, "
      f"{pick(['1-URGENT', '2-HIGH', '3-MEDIUM', '4-NOT SPECIFIED', '5-LOW'], 'o', 19)} AS o_orderpriority, 'Clerk#' || ({h('o', 20)} % 1000) AS o_clerk, "
      f"0 AS o_shippriority, 'order ' || o AS o_comment FROM range({orders}) t(o) ORDER BY o")
ship = f"{order_date} + CAST(1 + {h('o', 'l', 21)} % 60 AS INTEGER)"
write("lineitem", f"SELECT o + 1 AS l_orderkey, partkey AS l_partkey, (partkey - 1 + slot * {suppliers // 4}) % {suppliers} + 1 AS l_suppkey, l + 1 AS l_linenumber, "
      f"quantity AS l_quantity, quantity * (900 + (partkey - 1) % 1000 / 10.0) AS l_extendedprice, ({h('o', 'l', 22)} % 11) / 100.0 AS l_discount, "
      f"({h('o', 'l', 23)} % 9) / 100.0 AS l_tax, CASE WHEN shipdate <= DATE '1995-06-17' THEN 'R' ELSE 'N' END AS l_returnflag, "
      f"CASE WHEN shipdate <= DATE '1995-06-17' THEN 'F' ELSE 'O' END AS l_linestatus, shipdate AS l_shipdate, "
      f"shipdate + CAST(1 + {h('o', 'l', 24)} % 30 AS INTEGER) AS l_commitdate, shipdate + CAST(31 + {h('o', 'l', 25)} % 30 AS INTEGER) AS l_receiptdate, "
      f"{pick(['DELIVER IN PERSON', 'COLLECT COD', 'NONE', 'TAKE BACK RETURN'], 'o', 'l', 26)} AS l_shipinstruct, "
      f"{pick(['MAIL', 'SHIP', 'AIR', 'TRUCK'], 'o', 'l', 27)} AS l_shipmode, 'line ' || o || '-' || l AS l_comment "
      f"FROM (SELECT o, l, {h('o', 'l', 28)} % {parts} + 1 AS partkey, {h('o', 'l', 29)} % 4 AS slot, {h('o', 'l', 30)} % 50 + 1 AS quantity, {ship} AS shipdate "
      f"FROM range({orders}) t(o), range(7) u(l) WHERE l < {h('o', 31)} % 7 + 1) ORDER BY o, l")
"#;

/// The header lines of a template's parameters (`workload_folder::queries`).
fn header(parameters: &Value) -> String {
    parameters
        .as_array()
        .unwrap()
        .iter()
        .map(|p| {
            let bounds = &p["binding"]["free"];
            let mut line = format!("-- ${} {} {}", p["index"], p["name"].as_str().unwrap(), p["type"].as_str().unwrap().replace(' ', ""));
            for bound in ["min", "max"] {
                if let Some(v) = bounds[bound].as_str() {
                    line.push_str(&format!(" {bound} {v}"));
                }
            }
            line + "\n"
        })
        .collect()
}

/// The workload folder of the run's cases under `dir`: the fixture's DDL, its templates with their parameters, the case
/// limits and the run's engine settings.
fn case_workload(fixture: &TrialFixture, dir: &Path) -> PathBuf {
    fs::create_dir_all(dir.join("queries")).unwrap();
    fs::copy(fixture.dir.join("schema.sql"), dir.join("schema.sql")).unwrap();
    for (name, entry) in training_entries(&TEMPLATES) {
        let sql = fs::read_to_string(entry["sql"].as_str().unwrap()).unwrap();
        fs::write(dir.join("queries").join(format!("{name}.sql")), header(&entry["parameters"]) + &sql).unwrap();
    }
    fs::write(dir.join("gendb.toml"), format!("mode = \"engine\"\nthreads = {WORKERS:?}\ntiming_binding = \"v0\"\ncall_limit_seconds = {CALL_LIMIT_SECONDS}\nbudget_usd = \"2\"\n\
        case_data_bytes = 400000\ncase_disk_bytes = 2000000000\n")).unwrap();
    dir.to_path_buf()
}

/// The sources of the case the scripted author writes, under `dir` (module documentation): its generator, its case
/// definition, its statements (every template of the case workload `workload`, copied unchanged, and [`OWN_STATEMENT`])
/// and their bindings (the fixture's `v0` and `v1` of the templates, `v0` of its own statement).
fn case_source(fixture_bindings: &Path, workload: &Path, dir: &Path) -> PathBuf {
    fs::create_dir_all(dir.join("generator")).unwrap();
    fs::create_dir_all(dir.join("queries")).unwrap();
    fs::write(dir.join("generator/main.py"), GENERATOR).unwrap();
    fs::write(dir.join("case.json"), serde_json::to_vec_pretty(&json!({"format":"gendb.case.v1","seed":11,"trial_bytes":15000,"data_bytes":21000,
        "note":{"weakness":"trial fixture: a database of the schema with other row counts and value draws than the fixture's, and a statement of its own","where":["engine/general_trial/case_member.rs"],
            "why":"a framework test of the step's case path"}})).unwrap()).unwrap();
    let given: Value = read_json(fixture_bindings).unwrap();
    let mut queries = serde_json::Map::new();
    for (template, _) in training_entries(&TEMPLATES) {
        fs::copy(workload.join("queries").join(format!("{template}.sql")), dir.join("queries").join(format!("{template}.sql"))).unwrap();
        queries.insert(template.to_string(), given["queries"][template.as_str()].clone());
    }
    let (name, sql) = OWN_STATEMENT;
    fs::write(dir.join("queries").join(format!("{name}.sql")), sql).unwrap();
    queries.insert(name.to_string(), json!([{"binding_id":"v0","arguments":[]}]));
    fs::write(dir.join("bindings.json"), serde_json::to_vec_pretty(&json!({"queries":queries})).unwrap()).unwrap();
    dir.to_path_buf()
}

/// One local job of the session's author call `call_dir`, through the session's local tools (`local-tool.json` of the
/// workspace), as the author's tool client sends it; panics unless it completed.
fn job(workspace: &Path, call_dir: &Path, action: &str, arguments: Value) -> Value {
    let context: crate::tools::LocalToolContext = read_json(&workspace.join(crate::tools::CONTEXT_FILE)).unwrap();
    let evidence = call_dir.join("local-jobs");
    fs::create_dir_all(&evidence).unwrap();
    let record = crate::controller::session::forward_job(&context.session_service, &evidence, action, arguments).unwrap();
    assert_eq!(record["status"], "completed", "{action}: {record}");
    record
}

/// Call 2's case jobs (module documentation): the case written into the workspace (a copy of [`case_source`]'s
/// folder), built twice at its trial size and once at its case size, checked (which counts it and times the versions on
/// it), and a trial on it of the
/// workspace's engine (`v001`'s code, unverified, one worker); the job records kept beside the call (`case-jobs.json`).
pub(super) fn case_jobs(workspace: &Path, call_dir: &Path) {
    let source = std::env::var_os(CASE_SOURCE_VARIABLE).map(PathBuf::from).unwrap_or_else(|| panic!("{CASE_SOURCE_VARIABLE}: the case's sources (set by run C)"));
    let case = format!("cases/{CASE}");
    crate::engine::role::copy_tree(&source, &workspace.join(&case), false).unwrap();
    let jobs = vec![
        job(workspace, call_dir, "case_build", json!({"case":case,"size":"trial","job_name":"build-trial"})),
        job(workspace, call_dir, "case_build", json!({"case":case,"job_name":"build-case"})),
        job(workspace, call_dir, "case_check", json!({"case":case,"job_name":"check-case"})),
        job(workspace, call_dir, "trial", json!({"candidate":crate::engine::submission::MANIFEST_FILE,"case":case,"workers":1,"verification":"not_run","job_name":"trial-on-case"})),
    ];
    write_json_atomic(&call_dir.join("case-jobs.json"), &json!(jobs)).unwrap();
}

#[test]
#[ignore = "runs the pinned frontend, Verus, the gendb worker, the case sandbox and the DuckDB helpers on tiny data; TMPDIR, GENDB_WORKER, GENDB_BUILD_LOCK, GENDB_TRIAL_DIR; -- --ignored"]
fn case_member_trial() {
    let fixture = TrialFixture::prepare();
    let dir = run_folder("C");
    let library = dir.join("library");
    fixture.seed_library(&library);
    let ladder = [TrialScale { name: "s1", data: 0, capture: &fixture.s1_capture, original_data_bytes: fixture.s1_flat_bytes * 4 }];
    let shape = RunShape { branches: 1, budget: "2", cadence: "never", author_executable: Path::new("fixture") };
    let request_path = fixture.request_with(&dir.join("request.json"), &library, &dir.join("home"), &ladder, &shape);
    let workload = case_workload(&fixture, &dir.join("workload"));
    let mut request: Value = read_json(&request_path).unwrap();
    request["cases"] = json!({"workload":workload,"data_bytes":400000,"disk_bytes":2_000_000_000u64,"call_limit_seconds":CALL_LIMIT_SECONDS,"generalize":true});
    fs::write(&request_path, serde_json::to_vec_pretty(&request).unwrap()).unwrap();
    let request = WorkloadRequest::read(&request_path).unwrap();
    request.validate().unwrap();
    let run = dir.join("run");
    // 1. E0: the slowed root.
    seed_slowed_root(&request, &run, &dir);
    let engine_dir = engine_directory(&run.canonicalize().unwrap());
    // The case tools' DuckDB and Umbra timings take the host's leases (the trial's lock files) through GENDB_HOME.
    let home = dir.join("gendb-home");
    fs::create_dir_all(&home).unwrap();
    let locks = barriers();
    fs::write(home.join("config.toml"), format!("[locks]\nactivity = {:?}\nbuild = {:?}\nrace = {:?}\n", locks["activity_lock"].as_str().unwrap(), locks["build_lock"].as_str().unwrap(),
        locks["race_lock"].as_str().unwrap())).unwrap();
    // 2. One session.
    let order = json!({"mode":"synthesize","request":request_path,"run":run,"script":"C"});
    let mut command = child_command("1-synthesize", &dir, &order);
    let source = case_source(&fixture.bindings, &workload, &dir.join("case-source"));
    command.env("GENDB_HOME", &home).env(CASE_SOURCE_VARIABLE, &source).env_remove("GENDB_TEST_CRASH_AT");
    let synthesized = run_logged("1-synthesize", command, dir.join("launch-1-synthesize.log"));
    assert_eq!(synthesized.code, Some(0), "{synthesized:?}");
    let step_dir = engine_dir.join(crate::generalization::records::SUBJECT_DIRECTORY);
    let noise: Value = read_json(&step_dir.join(crate::generalization::records::NOISE_FILE)).unwrap_or(Value::Null);
    // The case held in the engine's registry; when it was added the head v001 was timed on it alone and E0 for
    // information (no longer the head: 1 warm + 1 hot call per cell); no noise there.
    let registry: Value = read_json(&step_dir.join(crate::generalization::case_set::REGISTRY_FILE)).unwrap();
    assert_eq!(registry["cases"][0]["name"].as_str(), Some(CASE), "{registry}");
    let e0_on_case: Value = read_json(&step_dir.join("incumbent/cases").join(format!("{CASE}.json"))).unwrap();
    assert_eq!((e0_on_case["status"].as_str(), e0_on_case["against"].is_null(), e0_on_case["calls"].as_str()), (Some("timed"), true, Some(crate::generalization::measurements::INFORMATION_CALLS_TEXT)),
        "E0 timed alone on the case, for information: {e0_on_case}");
    assert!(e0_on_case["cells"].as_array().unwrap().iter().all(|c| c["cell"]["status"] != "finished" || c["hot_calls"] == 1), "one hot call per finished cell: {e0_on_case}");
    let cells = (TEMPLATES.len() + 1) * WORKERS.len();
    assert_eq!(e0_on_case["cells"].as_array().map(Vec::len), Some(cells), "{e0_on_case}");
    let own = e0_on_case["cells"].as_array().unwrap().iter().filter(|c| c["template"] == OWN_STATEMENT.0).count();
    assert_eq!(own, WORKERS.len(), "the case's own statement timed at every worker count: {e0_on_case}");
    // The session's two submissions: version 0's code replaced E0 (v001); the slower copy was decided against v001.
    let session = super::super::sessions::session_directory(&engine_dir, "b1", 1);
    let evaluation = |iteration: u32| -> Value { read_json(&crate::controller::layout::RunLayout::new(&session).evaluation(iteration)).unwrap() };
    let (first, second) = (evaluation(1), evaluation(2));
    let step_of = |e: &Value| e[crate::generalization::measurements::STEP_FIELD].clone();
    assert_eq!((step_of(&first)["head_label"].as_str(), step_of(&first)["decision"]["replaces_head"].as_bool(), first["accepted"].as_bool()), (Some(tree::ROOT_VERSION), Some(true), Some(true)), "{first}");
    assert_eq!(first["version"].as_str(), Some("v001"), "{first}");
    let jobs: Value = read_json(&session.join("calls/0002/case-jobs.json")).unwrap();
    let trial_on_case = jobs.as_array().unwrap().iter().find(|j| j["action"] == "trial").expect("the trial on the case");
    assert!(trial_on_case["result"].to_string().contains(&format!("\"{}\"", OWN_STATEMENT.0)), "the trial ran the case's statements: {trial_on_case}");
    let head_on_case: Value = read_json(&session.join("iterations/0001/cases").join(format!("{CASE}.json"))).unwrap();
    assert_eq!((head_on_case["status"].as_str(), head_on_case["version"].as_str()), (Some("timed"), Some("v001")), "{head_on_case}");
    let decided = step_of(&second);
    let datasets: Vec<(&str, bool)> = decided["datasets"].as_array().unwrap().iter().map(|d| (d["dataset"].as_str().unwrap(), d["given"].as_bool().unwrap())).collect();
    assert_eq!(datasets, [(crate::generalization::score::GIVEN, true), (CASE, false)], "{decided}");
    assert!(decided["datasets"].as_array().unwrap().iter().all(|d| d["status"] == "raced"), "{decided}");
    assert_eq!((decided["head_label"].as_str(), decided["decision"]["replaces_head"].as_bool()), (Some("v001"), Some(false)), "{decided}");
    // The noise of the head v001 is measured in the second submission's evaluation exactly when its comparison reached G
    // with a ratio inside the band where an interval could decide (here the slower copy's ratio is at or above
    // 1, so the record says the noise was not needed); then v001 against itself on the given data and on the case; the
    // intervals of G and of G_given.
    if decided["noise"]["source"] == "measured" {
        assert_eq!(noise["version"].as_str(), Some("v001"), "{noise}");
        assert!(noise["interval"]["low"].as_f64().unwrap() <= 1.0 && noise["interval"]["high"].as_f64().unwrap() >= 1.0, "{noise}");
        assert!(noise["given"]["interval"]["low"].as_f64().unwrap() <= 1.0 && noise["given"]["interval"]["high"].as_f64().unwrap() >= 1.0, "{noise}");
        let covered: Vec<(&str, bool)> = noise["datasets"].as_array().unwrap().iter().map(|d| (d["name"].as_str().unwrap(), d["given"] == true)).collect();
        assert_eq!(covered, [(crate::generalization::score::GIVEN, true), (CASE, false)], "{noise}");
        assert!(decided["noise_interval"].is_object(), "the decision was judged by the head's own noise: {decided}");
    } else {
        assert!(noise["version"] != "v001" && decided["noise"]["source"] == "not_needed" && decided["noise_interval"].is_null(), "no comparison needed v001's noise: {noise} {decided}");
        assert!(!matches!(decided["decision"]["rule"].as_str(), Some("score" | "noise")) || decided["decision"]["reason"].as_str().is_some_and(|r| r.contains("decided without the noise")), "{decided}");
    }
    assert_eq!(second["accepted"].as_bool(), Some(false), "{second}");
    assert!(second["error"].as_str().unwrap().starts_with(super::super::acceptance::NOT_SELECTED_REASON), "{second}");
    let tree = VersionTree::read(&engine_dir).unwrap();
    assert_eq!((tree.versions().count(), tree.attempts().count(), tree.main_line_head()), (2, 1, Some("v001")), "E0, v001 and one attempt");
    let version: Value = read_json(&engine_dir.join("versions/v001/version.json")).unwrap();
    assert!(version["admission"].is_object(), "{version}");
    write_json_atomic(&dir.join("evidence.json"), &json!({"fixture":fixture.dir,"run":run,"noise":noise,"registry":registry,"e0_on_case":e0_on_case,"head_on_case":head_on_case,"trial_on_case":trial_on_case,
        "first":step_of(&first),"second":decided,"launch":{"name":synthesized.name,"code":synthesized.code,"signal":synthesized.signal,"log":synthesized.log}})).unwrap();
    eprintln!("run C: {} (noise {}; second submission: {})", dir.display(), noise["interval"], decided["decision"]["reason"]);
}
