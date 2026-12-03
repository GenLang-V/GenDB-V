//! The release of a finished run's case assets over a fixture run (`storage::engine_library::tests::Fixture`: fixture
//! builds and tiny assets, no Verus run, no data): what a release frees and keeps, the given data's assets resolved for
//! serving after it, a new run's seed before and after it, a second release, the dry run against the release, and the
//! refusals while the run's controller or a session runs.

use super::*;
use crate::storage::engine_library::seed_engine_library;
use crate::storage::engine_library::tests::{Fixture, capture, payload, remove_scratch};
use gendb_artifacts::verus::released_storage_asset;
use gendb_storage::versions::{CapturedTable, CurrentCapture};
use gendb_verification::admission::storage::{AssetLookup, lookup_storage_asset};

/// A finished template run over a fixture library at `<root>/run/library`: the given data's storages `base`
/// (lineitem) and `orders_flat` with their assets at the given capture; the built case `q1-skew` with an asset of
/// each storage at its labelled capture and a prepared tree (a sealed directory, and a capture file that is a hard
/// link of the case's `base` part); an asset of `base` in the first form of a case capture (stamped files of the
/// case's data); and the built case `q1-dense` that was never prepared.
struct FinishedRun {
    root: PathBuf,
    run: PathBuf,
    library: Fixture,
    base: ContentId,
    orders: ContentId,
    case_capture: CurrentCapture,
    case_dir: PathBuf,
}

fn build_record(digest: &str) -> Value {
    let table = |rows: u64| json!({"rows":rows,"text_bytes":30,"columns":{"a":{"values":rows,"min":"1","max":"3","digest":digest}}});
    json!({"source":{"sha256":"s"},"seed":1,"data_bytes_requested":100,"statistics":{"duckdb":"1.5.6","tables":{"lineitem":table(4),"orders":table(2)}}})
}

fn write_case(cases_root: &Path, name: &str, digest: &str) -> PathBuf {
    let dir = cases_root.join(name);
    std::fs::create_dir_all(dir.join("data/case")).unwrap();
    std::fs::write(dir.join(CASE_FILE), r#"{"format":"gendb.case.v1","seed":1,"trial_bytes":10,"note":{"weakness":"w","where":[],"why":"y"}}"#).unwrap();
    std::fs::write(dir.join(BUILD_FILE), build_record(digest).to_string()).unwrap();
    std::fs::write(dir.join("data/case/lineitem.parquet"), vec![1u8; 5000]).unwrap();
    dir
}

fn finished_run(name: &str) -> FinishedRun {
    let root = crate::controller::test_support::scratch_root(name);
    let run = root.join("run");
    std::fs::create_dir_all(&run).unwrap();
    let run = run.canonicalize().unwrap();
    let mut library = Fixture::new(&run, "library");
    let base = library.storage("base", &[(0, &[0, 1])], payload("lineitem", &["l_a", "l_b"]), None, 2);
    let orders = library.storage("orders_flat", &[(1, &[0])], payload("orders", &["o_a"]), None, 1);
    let cases_root = run.join(CASES_DIRECTORY);
    let case_dir = write_case(&cases_root, "q1-skew", "7");
    write_case(&cases_root, "q1-dense", "8");
    let labels = content_labels(&Case::open(&case_dir).unwrap()).unwrap();
    let table = |name: &str, version: String, rows: u64, ordinals: Vec<usize>| CapturedTable { table: name.into(), source_version: version, row_order: format!("{name}-case"), rows, ordinals };
    let case_capture = CurrentCapture { tables: vec![table("lineitem", labels["lineitem"].clone(), 4, vec![0, 1]), table("orders", labels["orders"].clone(), 2, vec![0])] };
    library.publish_asset(base, &case_capture, None, 3);
    library.publish_asset(orders, &case_capture, None, 1);
    let stamp = json!([[case_dir.join("data/case/lineitem.parquet"), 1, 2, 3, 4, 5, 6, 7]]).to_string();
    let first_form = CurrentCapture { tables: vec![CapturedTable { table: "lineitem".into(), source_version: stamp, row_order: "receipt:first".into(), rows: 4, ordinals: vec![0, 1] }, table("orders", "orders-x".into(), 2, vec![0])] };
    library.publish_asset(base, &first_form, None, 1);
    let native = case_dir.join("prepared/capture/inputs/native-buffers");
    std::fs::create_dir_all(&native).unwrap();
    std::fs::hard_link(asset_dir(&library, base, &case_capture).join("part-0000.bin"), native.join("lineitem.0.bin")).unwrap();
    let sealed = case_dir.join("prepared/q1/run/frozen");
    std::fs::create_dir_all(&sealed).unwrap();
    std::fs::write(sealed.join("lib.rs"), "fn main() {}").unwrap();
    std::fs::set_permissions(&sealed, std::os::unix::fs::PermissionsExt::from_mode(0o555)).unwrap();
    std::fs::write(run.join("request.json"), json!({"format_version":2,"library":run.join("library")}).to_string()).unwrap();
    FinishedRun { root, run, library, base, orders, case_capture, case_dir }
}

fn asset_dir(library: &Fixture, package: ContentId, capture: &CurrentCapture) -> PathBuf {
    let record: VerusStoragePackageV1 = library.store.read(package).unwrap().decode().unwrap();
    let (_, asset) = records::resolve_storage_asset(&library.store, &capture.asset_key(package, &record).unwrap()).unwrap().unwrap();
    records::storage_asset_directory(&library.store, &asset).unwrap()
}

fn key(library: &Fixture, package: ContentId, capture: &CurrentCapture) -> VerusStorageAssetKeyV1 {
    let record: VerusStoragePackageV1 = library.store.read(package).unwrap().decode().unwrap();
    capture.asset_key(package, &record).unwrap()
}

/// What a record lists: the released assets, the prepared directories and the case records.
fn listed(record: &Value) -> (BTreeSet<String>, Vec<Value>, Vec<Value>) {
    let released = &record["released"];
    let assets = released["assets"].as_array().unwrap().iter().map(|a| a["asset"].as_str().unwrap().to_string()).collect();
    (assets, released["prepared"].as_array().unwrap().iter().map(|p| p["directory"].clone()).collect(), released["case_records"].as_array().unwrap().clone())
}

fn dry() -> ReleaseOptions {
    ReleaseOptions { apply: false, links_under: vec![] }
}

fn apply() -> ReleaseOptions {
    ReleaseOptions { apply: true, links_under: vec![] }
}

/// The dry run lists the three case assets (two labelled, one of the first form), the prepared tree and both built
/// cases' records, writes nothing, and finds the one outside link of a released file; the release does exactly that:
/// the case keys have no asset (each stream ends with a release record), the prepared tree is gone, the given data's
/// assets still resolve for serving, a held case's prepared data is refused by name, the case key can be built again;
/// a second release finds nothing and writes nothing.
#[test]
fn a_release_frees_the_case_assets_and_keeps_the_given_datas() {
    let fixture = finished_run("case-release");
    let FinishedRun { root, run, library, base, orders, case_capture, case_dir } = &fixture;
    let elsewhere = root.join("other/library/assets").join(ContentId::from_bytes([3; 32]).to_hex());
    std::fs::create_dir_all(&elsewhere).unwrap();
    std::fs::hard_link(asset_dir(library, *orders, case_capture).join("part-0000.bin"), elsewhere.join("part-0000.bin")).unwrap();
    let given_dirs = [asset_dir(library, *base, &capture()), asset_dir(library, *orders, &capture())];

    let listing = release_case_assets(run, &ReleaseOptions { apply: false, links_under: vec![root.clone()] }).unwrap();
    assert_eq!(listing["mode"], "dry_run");
    let (assets, prepared, case_records) = listed(&listing);
    assert_eq!(assets.len(), 3, "{listing:#}");
    assert_eq!(prepared, vec![json!(case_dir.join(PREPARED_DIRECTORY))]);
    assert_eq!(case_records, vec![json!(run.join(CASES_DIRECTORY).join("q1-dense").join(PREPARED_RELEASED_FILE)), json!(case_dir.join(PREPARED_RELEASED_FILE))]);
    let rows = listing["released"]["assets"].as_array().unwrap();
    assert!(rows.iter().all(|r| r["case"] == "q1-skew" && r["of"] == "this run"), "{rows:#?}");
    assert_eq!(rows.iter().filter(|r| r["key"] == "labelled case capture").count(), 2);
    assert_eq!(listing["kept"]["assets"].as_array().unwrap().len(), 2, "the given data's two assets stay");
    let bytes = &listing["bytes"];
    assert_eq!((bytes["linked_elsewhere_files"].as_u64(), bytes["links_elsewhere"].as_u64()), (Some(1), Some(1)), "{bytes}");
    assert!(bytes["freed_bytes"].as_u64().unwrap() > 0 && bytes["freed_bytes"].as_u64() < bytes["released_set_bytes"].as_u64(), "{bytes}");
    let holders = listing["links_elsewhere"]["holders"].as_array().unwrap();
    assert_eq!((holders.len(), &holders[0]["holder"], listing["links_elsewhere"]["links_not_found"].as_u64()), (1, &json!(root.canonicalize().unwrap().join("other/library")), Some(0)));
    assert!(case_dir.join(PREPARED_DIRECTORY).is_dir() && !case_dir.join(PREPARED_RELEASED_FILE).exists() && !run.join("generalization").join(RELEASES_FILE).exists(), "the dry run writes nothing");
    assert!(records::resolve_storage_asset(&library.store, &key(library, *base, case_capture)).unwrap().is_some());

    let released = release_case_assets(run, &apply()).unwrap();
    assert_eq!(listed(&released), listed(&listing), "the release does what the dry run listed");
    assert!(released["released"]["assets"].as_array().unwrap().iter().all(|r| r["release"].is_string()));
    for package in [*base, *orders] {
        let case_key = key(library, package, case_capture);
        assert!(records::resolve_storage_asset(&library.store, &case_key).unwrap().is_none() && released_storage_asset(&library.store, &case_key).unwrap().is_some());
        match lookup_storage_asset(&library.store, package, &capture(), None).unwrap() {
            AssetLookup::Published(asset) => assert!(given_dirs.contains(&asset.directory) && asset.directory.join("parts.json").is_file()),
            AssetLookup::Absent(_) => panic!("the given data's asset of {package} must stay"),
        }
    }
    assert!(!case_dir.join(PREPARED_DIRECTORY).exists() && case_dir.join("data/case/lineitem.parquet").is_file() && case_dir.join(BUILD_FILE).is_file());
    assert!(elsewhere.join("part-0000.bin").is_file(), "a link outside the run is never touched");
    let lines = std::fs::read_to_string(run.join("generalization").join(RELEASES_FILE)).unwrap();
    assert_eq!(lines.lines().count(), 1);
    let refused = refuse_released("skew", case_dir, &case_dir.join("prepared/q1/request.json")).unwrap_err();
    assert!(refused.message.starts_with("case_prepared_released"), "{refused}");
    std::fs::create_dir_all(case_dir.join("prepared/q1")).unwrap();
    std::fs::write(case_dir.join("prepared/q1/request.json"), "{}").unwrap();
    refuse_released("skew", case_dir, &case_dir.join("prepared/q1/request.json")).unwrap();
    std::fs::remove_dir_all(case_dir.join(PREPARED_DIRECTORY)).unwrap();

    let again = release_case_assets(run, &apply()).unwrap();
    assert_eq!(listed(&again), (BTreeSet::new(), vec![], vec![]), "{again:#}");
    assert!(again["nothing"].is_string() && again.get("record").is_none());
    assert_eq!(std::fs::read_to_string(run.join("generalization").join(RELEASES_FILE)).unwrap().lines().count(), 1, "a second release writes nothing");

    // A case held again is prepared anew: its key has no asset now, so a build publishes one.
    let mut library = Fixture { root: library.root.clone(), store: library.store.clone(), tcb: library.tcb, evidence: library.evidence, next: 100 };
    library.publish_asset(*base, case_capture, None, 3);
    remove_scratch(root);
}

/// A new run's seed never carries a case asset: before the release it leaves the three published case assets in the
/// source (the two labelled ones by the seed's rule; the first form's is carried, as its key reads like any capture of
/// those files), after it there is none to leave, and in both the given data's assets are seeded.
#[test]
fn a_new_run_seeds_the_given_datas_assets_only() {
    let fixture = finished_run("case-release-seed");
    let FinishedRun { root, run, library, base, orders, .. } = &fixture;
    let given = BTreeSet::from([asset_dir(library, *base, &capture()), asset_dir(library, *orders, &capture())]);
    let seeded_dirs = |record: &Value| -> usize { record["storages"].as_array().unwrap().iter().map(|s| s["assets"].as_array().unwrap().len()).sum() };
    let before = seed_engine_library(&run.join("library"), &root.join("new-before"), &[], true).unwrap();
    assert_eq!((before["case_assets_left"].as_u64(), seeded_dirs(&before)), (Some(2), 3), "{before:#}");
    assert_eq!(before["applied"]["same_inodes"], true);
    release_case_assets(run, &apply()).unwrap();
    let after = seed_engine_library(&run.join("library"), &root.join("new-after"), &[], true).unwrap();
    assert_eq!((after["case_assets_left"].as_u64(), seeded_dirs(&after)), (Some(0), 2), "{after:#}");
    let target = ObjectStore::open_existing(root.join("new-after")).unwrap();
    for package in [*base, *orders] {
        match lookup_storage_asset(&target, package, &capture(), None).unwrap() {
            AssetLookup::Published(asset) => assert!(asset.directory.join("parts.json").is_file() && !given.contains(&asset.directory)),
            AssetLookup::Absent(_) => panic!("the given data's asset of {package} is seeded"),
        }
    }
    remove_scratch(root);
}

/// A held session lock refuses the release; so does a live controller named by a preparation record written after it
/// started (this test's own process), not one whose record is older than the process with its pid.
#[test]
fn an_open_session_or_a_live_controller_refuses_the_release() {
    let fixture = finished_run("case-release-refusals");
    let FinishedRun { root, run, library, base, case_capture, .. } = &fixture;
    let session = run.join("queries/query-0000");
    std::fs::create_dir_all(&session).unwrap();
    std::fs::write(session.join("controller.lock"), b"").unwrap();
    let held = FileLock::acquire(std::fs::OpenOptions::new().write(true).open(session.join("controller.lock")).unwrap(), libc::LOCK_EX).unwrap();
    let refused = release_case_assets(run, &dry()).unwrap_err();
    assert!(refused.message.starts_with("case_session_open"), "{refused}");
    drop(held);
    let pid = std::process::id();
    let live = run.join(format!("workload-preparation-{}-{pid}.json", now_unix_ms()));
    std::fs::write(&live, "{}").unwrap();
    let refused = release_case_assets(run, &apply()).unwrap_err();
    assert!(refused.message.starts_with("case_run_running") && refused.message.contains(&format!("pid {pid}")), "{refused}");
    std::fs::remove_file(&live).unwrap();
    std::fs::write(run.join(format!("workload-preparation-1000-{pid}.json")), "{}").unwrap();
    assert_eq!(release_case_assets(run, &dry()).unwrap()["mode"], "dry_run", "a record older than the process with its pid names an ended controller");
    assert!(records::resolve_storage_asset(&library.store, &key(library, *base, case_capture)).unwrap().is_some(), "nothing was released");
    remove_scratch(root);
}
