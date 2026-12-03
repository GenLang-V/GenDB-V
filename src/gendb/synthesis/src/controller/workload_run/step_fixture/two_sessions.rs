//! A fixture of two step sessions on one host at once (FRAMEWORK TEST ONLY: scripted authors, no provider, no
//! LLM, zero cost), so that the host's scheduling runs for real on tiny data: the host's one timing slot shared by a
//! submission's evaluation and another session's local jobs, first come, first served by window, trials and a profile
//! on one counted case running beside each other, and the jobs' live status. Under lock protocol 7,
//! a held window keeps long work out until it ends, so a job that needs a build while the test holds
//! the slot waits for the slot's release as long work, not in the slot's queue.
//!
//! Workload: the step fixture's tiny TPC-H data with Q06 and Q18; a source run admits both published plain-array
//! packages; the step continues both sessions:
//! - session A (Q18): builds and checks a case (`bursts`, as the step fixture's adversary: it counts at once), and
//!   builds its crate unverified once by an A/B trial on the case (the profile and the trials below reuse that build:
//!   they need no long work); while the test holds the host's timing slot: a `profile` on the case (its timing waits for
//!   the slot), then a `check` (answered while the profile waits), then two A/B trials on the case (all three start at
//!   once and wait for the slot together); then it ends its session (the incumbent's code with its final report);
//! - session B (Q06): once A's trials and profile wait for the slot, submits the incumbent's code with one comment; its
//!   evaluation's Verus run is long work, which waits for the test's window to end. Once it waits, the test records the
//!   queues and A's jobs' status, frees the slot and records, until B's evaluation has ended, every window that waits
//!   or asks in the order it asked and in the order it took the slot.
//!
//! Checks: the windows took the slot in the order they asked (first come, first served by window), so B's evaluation
//! windows, which asked after its Verus run ended, after A's profile and trials; B's long work waited while the test
//! held the slot; A's two trials started at once (the second did not queue behind the first in the session); the
//! `check` answered before the `profile`; A's jobs' status named their place in the queue; a timed job's answer names
//! its hold of the slot; both sessions closed. Needs what the step fixture needs (its module documentation); the host's
//! lock files of `$GENDB_HOME`.

use super::*;
use crate::controller::session::{read_answer, send_job};
use crate::query::host_locks::{HostLocks, Named, queue};
use crate::query::job_status;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// How long one side waits for the other's step before the fixture fails.
const PATIENCE: Duration = Duration::from_secs(30 * 60);

/// Wait until `file` exists, at most [`PATIENCE`].
fn wait_for(file: &Path) -> Result<(), String> {
    let started = Instant::now();
    while !file.exists() {
        if started.elapsed() > PATIENCE {
            return Err(format!("{} did not appear within {PATIENCE:?}", file.display()));
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    Ok(())
}

/// The published packages of `names` as a published run folder (`crates/queries/<name>/`, `queries/<name>/query.sql`).
fn published_queries(root: &Path, published: &Path, names: &[&str]) -> PathBuf {
    let folder = root.join("published-two");
    for name in names {
        write_file(&folder.join(format!("queries/{name}/query.sql")), &fs::read_to_string(published.join(format!("queries/{name}/query.sql"))).unwrap());
        fs::create_dir_all(folder.join("crates/queries")).unwrap();
        let status = Command::new("cp").arg("-r").arg(published.join(format!("crates/queries/{name}"))).arg(folder.join(format!("crates/queries/{name}"))).status().unwrap();
        assert!(status.success(), "copy the published crate of {name}");
    }
    folder
}

/// The workload folder: the TPC-H schema, Q06 and Q18, and their bindings on the given data.
fn two_query_folder(root: &Path, tpch: &Path) -> PathBuf {
    let folder = root.join("tpch");
    write_file(&folder.join("schema.sql"), &fs::read_to_string(tpch.join("schema.sql")).unwrap());
    for name in ["Q06", "Q18"] {
        write_file(&folder.join(format!("queries/{name}.sql")), &fs::read_to_string(tpch.join(format!("queries/{name}.sql"))).unwrap());
    }
    write_file(&folder.join("bindings.json"), &json!({"queries":{"Q18":[{"binding_id":"v0","arguments":["150"]},{"binding_id":"v1","arguments":["200"]}],
        "Q06":[{"binding_id":"v0","arguments":["1994-01-01","0.06","24"]}]}}).to_string());
    folder
}

/// What a session of this fixture does (module documentation).
#[derive(Clone)]
enum Slot {
    /// The source run: the published package submitted.
    Source { published: PathBuf },
    /// Session A: the case, the profile and the trials while the slot is held, then the end.
    Readers { dir: PathBuf },
    /// Session B: its submission once A's profile and trials wait for the slot; then the same code again.
    Stage { dir: PathBuf },
}

struct SlotAuthor {
    slot: Slot,
}

/// The final report of A, valid (the step fixture's adversary's): it ends A's session with the incumbent's code.
fn final_report() -> Value {
    json!({"format":"gendb.weakness_report.v3","weaknesses":[{"weakness":"scripted fixture: the general path is quadratic in the lines of an order","where":["agent/mod.rs"],
        "why":"fixture","cases":["bursts"],"status":"open"}],
        "coverage":[{"freedom":"scripted fixture: child rows per parent of a foreign key","given":"a few","decision":"attacked","cases":["bursts"]},
            {"freedom":"scripted fixture: several load batches","given":"one load","decision":"not_attacked","reason":"fixture"}],
        "properties":[]})
}

/// B's report: nothing attacked (it holds no case).
fn stage_report() -> Value {
    json!({"format":"gendb.weakness_report.v3","weaknesses":[{"weakness":"scripted fixture: nothing attacked","where":["agent/mod.rs"],"why":"fixture","cases":[],"status":"open"}],
        "coverage":[{"freedom":"scripted fixture: the order of the rows","given":"key order","decision":"not_attacked","reason":"fixture"}],"properties":[]})
}

impl SlotAuthor {
    fn run(&self, request: &AuthorCall) -> Result<CandidateSubmission, String> {
        let ws = request.workspace;
        let context: LocalToolContext = records::read_json(&ws.join(crate::tools::CONTEXT_FILE)).map_err(|e| e.to_string())?;
        let jobs_dir = request.call_dir.join("local-jobs");
        fs::create_dir_all(&jobs_dir).map_err(|e| e.to_string())?;
        fs::write(request.call_dir.join(crate::controller::layout::PROMPT_FILE), request.prompt).map_err(|e| e.to_string())?;
        let incumbent = || -> Result<CandidateSubmission, String> {
            let incumbent: Value = records::read_json(&ws.parent().unwrap().join("iterations/0000/incumbent.json")).map_err(|e| e.to_string())?;
            serde_json::from_value(incumbent["submission"].clone()).map_err(|e| e.to_string())
        };
        let mut jobs = vec![];
        let submission = match &self.slot {
            Slot::Source { published } => {
                return ScriptedAuthor { script: Script::SubmitPublished { published: published.clone() } }.run(request);
            }
            Slot::Readers { dir } => {
                let case = ws.join("cases/bursts");
                write_file(&case.join("case.json"), &json!({"format":"gendb.case.v1","seed":11,"trial_bytes":1_000_000,"data_bytes":12_000_000,
                    "note":{"weakness":"scripted fixture: sparse order keys, lines in hashed order, bursts of lines per order","where":["agent/mod.rs"],"why":"a valid database need not be dbgen's"}}).to_string());
                write_file(&case.join("generator/main.py"), &GENERATOR.replace("@SHAPE@", "bursts"));
                write_file(&case.join("bindings.json"), &json!({"queries":{"Q18":[{"binding_id":"c0","arguments":["300"]}]}}).to_string());
                for (action, arguments) in [("case_build", json!({"case":"cases/bursts","size":"trial","job_name":"slot-build-trial"})), ("case_build", json!({"case":"cases/bursts","job_name":"slot-build"})),
                    ("case_check", json!({"case":"cases/bursts","job_name":"slot-check-case"}))] {
                    jobs.push(job(&context, request.call_dir, action, arguments));
                }
                let submission = incumbent()?;
                let manifest = submission.candidate_manifest.clone();
                // The same crate under a second manifest: an A/B trial of the version against itself.
                let against = manifest.with_file_name("verus-query-against.json");
                fs::copy(ws.join(&manifest), ws.join(&against)).map_err(|e| e.to_string())?;
                // Lock protocol 7: the crate's unverified build before the test holds the slot (a build is long work, which
                // a held window keeps out); the profile and the trials below reuse it (one crate content).
                jobs.push(job(&context, request.call_dir, "trial", json!({"candidate":manifest,"against":against,"case":"cases/bursts","workers":1,
                    "verification":"not_run","job_name":"slot-build-library"})));
                // The test holds the host's timing slot from here.
                fs::write(dir.join("a-ready"), "").map_err(|e| e.to_string())?;
                wait_for(&dir.join("slot-held"))?;
                // Each job's answer is read on a thread of its own as soon as it is written, as the tool server reads it
                // (the role writes an answer with a 5-s write timeout: a reader that comes later gets it cut).
                let send = |action: &str, arguments: Value| -> Result<std::thread::JoinHandle<Result<Value, String>>, String> {
                    let stream = send_job(&context.session_service, &jobs_dir, action, arguments, Some(records::now_unix_ms()))?;
                    Ok(std::thread::spawn(move || read_answer(stream)))
                };
                let profile = send("profile", json!({"candidate":manifest,"case":"cases/bursts","workers":1,"verification":"not_run","job_name":"slot-profile"}))?;
                let checked = job(&context, request.call_dir, "check", json!({"candidate":manifest,"job_name":"slot-check"}));
                let check_answered = records::now_unix_ms();
                let trial = |name: &str| send("trial", json!({"candidate":manifest,"against":against,"case":"cases/bursts","workers":1,"verification":"not_run","job_name":name}));
                let (t1, t2) = (trial("slot-t1")?, trial("slot-t2")?);
                jobs.push(checked);
                for answer in [profile, t1, t2] {
                    jobs.push(answer.join().map_err(|_| "a reader thread panicked".to_string())??);
                }
                let add_answered = records::now_unix_ms();
                records::write_new_json(&dir.join("a-times.json"), &json!({"check_answered_unix_ms":check_answered,"add_answered_unix_ms":add_answered})).map_err(|e| e.to_string())?;
                write_file(&ws.join("REPORT.json"), &final_report().to_string());
                CandidateSubmission { candidate_manifest: manifest, rationale: "scripted fixture: the incumbent's code with the final report".into(), data_access_analysis: "unchanged".into() }
            }
            Slot::Stage { dir } if request.call.iteration > 1 => {
                let _ = dir;
                write_file(&ws.join("REPORT.json"), &stage_report().to_string());
                let submission = incumbent()?;
                CandidateSubmission { candidate_manifest: submission.candidate_manifest, rationale: "scripted fixture: the same code again".into(), data_access_analysis: "unchanged".into() }
            }
            Slot::Stage { dir } => {
                wait_for(&dir.join("a-waiting"))?;
                write_file(&ws.join("REPORT.json"), &stage_report().to_string());
                let submission = incumbent()?;
                let manifest = submission.candidate_manifest.clone();
                let seeded: Value = records::read_json(&ws.join(&manifest)).map_err(|e| e.to_string())?;
                let agent = ws.join(manifest.parent().unwrap()).join(seeded["crate_dir"].as_str().unwrap_or("crate")).join("src/agent/mod.rs");
                let mut code = fs::read_to_string(&agent).map_err(|e| format!("{}: {e}", agent.display()))?;
                code.push_str("\n// slot fixture: a new crate version of the same code\n");
                fs::write(&agent, code).map_err(|e| e.to_string())?;
                CandidateSubmission { candidate_manifest: manifest, rationale: "scripted fixture: the incumbent's code, one comment added".into(), data_access_analysis: "unchanged".into() }
            }
        };
        records::write_new_json(&request.call_dir.join("fixture-jobs.json"), &jobs).map_err(|e| e.to_string())?;
        Ok(submission)
    }
}

impl AuthorTransport for SlotAuthor {
    fn capability(&self) -> Capability {
        ScriptedAuthor { script: Script::Attack }.capability()
    }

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

/// The tickets in the queue of `lock`, in the order they asked (a ticket's name starts with its time).
fn tickets(lock: &Path) -> Vec<String> {
    let mut tickets: Vec<String> = fs::read_dir(queue(lock)).map(|d| d.flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect()).unwrap_or_default();
    tickets.sort();
    tickets
}

/// The tickets in the activity lock's queue (the timing windows that wait for the slot), in the order they asked.
fn activity_tickets(locks: &HostLocks) -> Vec<String> {
    tickets(&locks.activity_lock)
}

/// Whose request the ticket `name` in the queue of `lock` is (its session's folder name, lock protocol 7), once its file
/// is written; `None` while it is not readable.
fn ticket_session(lock: &Path, name: &str) -> Option<String> {
    let bytes = fs::read(queue(lock).join(name)).ok()?;
    serde_json::from_slice::<Named>(&bytes).ok().map(|named| named.holder.session)
}

/// The test's part (module documentation): once A is ready, hold the host's timing slot until A's two trials wait for it
/// and a third window (the profile's, which asked first) waits too (at most [`PATIENCE`]); then let B submit, and once
/// B's long work (its evaluation's Verus run) waits for the held window, record the queues and A's jobs' live status,
/// free the slot, and until B's evaluation record `b_evaluation` exists record every window that waits or asks, in the
/// order it asked and in the order it left the queue (a window leaves it when it takes the slot). The snapshot.
fn hold_the_slot(locks: HostLocks, dir: PathBuf, a_jobs: PathBuf, b_evaluation: PathBuf) -> Result<Value, String> {
    wait_for(&dir.join("a-ready"))?;
    let window = locks.timing_window()?;
    fs::write(dir.join("slot-held"), "").map_err(|e| e.to_string())?;
    let started = Instant::now();
    let status_of = |name: &str| -> Option<Value> {
        let job = fs::read_dir(&a_jobs).ok()?.flatten().map(|e| e.path()).find(|p| p.file_name().is_some_and(|n| n.to_string_lossy().ends_with(&format!("-{name}"))))?;
        records::read_json(&job.join(job_status::STATUS_FILE)).ok()
    };
    let a_names = ["slot-profile", "slot-t1", "slot-t2"];
    let waits_for_the_slot = |status: &Option<Value>| status.as_ref().is_some_and(|s| s["waiting"]["lock"] == "timing_window");
    let snapshot = (|| loop {
        let a_tickets = activity_tickets(&locks);
        let statuses: Vec<Option<Value>> = a_names.iter().map(|name| status_of(name)).collect();
        if statuses[1..].iter().all(waits_for_the_slot) && a_tickets.len() >= a_names.len() {
            fs::write(dir.join("a-waiting"), "").map_err(|e| e.to_string())?;
            break loop {
                // B's evaluation asks for long work (its Verus run) while the window holds: it waits for the window's end.
                let long_work = tickets(&locks.long_work_lock());
                if !long_work.is_empty() {
                    let statuses: Vec<Option<Value>> = a_names.iter().map(|name| status_of(name)).collect();
                    let lines: Vec<String> = statuses.iter().filter(|s| waits_for_the_slot(s)).flatten().map(|s| job_status::line(s, records::now_unix_ms())).collect();
                    let sessions: Vec<Option<String>> = long_work.iter().map(|t| ticket_session(&locks.long_work_lock(), t)).collect();
                    break Ok(json!({"a_tickets":a_tickets,"tickets":activity_tickets(&locks),"long_work_waiting":long_work,"long_work_sessions":sessions,
                        "statuses":statuses,"held_s":started.elapsed().as_secs_f64(),"lines":lines}));
                }
                if started.elapsed() > PATIENCE {
                    break Err(format!("B's long work did not wait for the held window within {PATIENCE:?}: activity tickets {:?}", activity_tickets(&locks)));
                }
                std::thread::sleep(Duration::from_millis(200));
            };
        }
        if started.elapsed() > PATIENCE {
            break Err(format!("A's profile and trials did not wait for the slot within {PATIENCE:?}: tickets {a_tickets:?}, statuses {statuses:?}"));
        }
        std::thread::sleep(Duration::from_millis(200));
    })();
    drop(window);
    let mut snapshot = snapshot?;
    // Every window that waits now or asks later, until B's evaluation has ended: in the order asked (`asked`, by ticket
    // name: its time) and in the order it took the slot (`left`), with its session once its ticket is readable.
    let mut asked: Vec<String> = snapshot["tickets"].as_array().unwrap().iter().filter_map(|t| t.as_str().map(str::to_string)).collect();
    let mut waiting = asked.clone();
    let mut sessions: BTreeMap<String, String> = BTreeMap::new();
    let released = Instant::now();
    let mut left = vec![];
    while (!waiting.is_empty() || !b_evaluation.is_file()) && released.elapsed() < PATIENCE {
        let now = activity_tickets(&locks);
        // At most one window leaves at a time (the slot is held between): the first one gone is the one that took it.
        while let Some(gone) = waiting.iter().position(|t| !now.contains(t)) {
            left.push(waiting.remove(gone));
        }
        let new: Vec<String> = now.into_iter().filter(|t| !asked.contains(t)).collect();
        for ticket in new {
            asked.push(ticket.clone());
            waiting.push(ticket);
        }
        for ticket in &waiting {
            if !sessions.contains_key(ticket) && let Some(session) = ticket_session(&locks.activity_lock, ticket) {
                sessions.insert(ticket.clone(), session);
            }
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    snapshot["asked_in_order"] = json!(asked);
    snapshot["left_in_order"] = json!(left);
    snapshot["sessions"] = json!(sessions);
    snapshot["still_waiting"] = json!(waiting);
    snapshot["released_until_b_evaluated_s"] = json!(released.elapsed().as_secs_f64());
    Ok(snapshot)
}

#[tokio::test]
#[ignore = "the step fixture's needs (its module documentation): TMPDIR, GENDB_HOME, GENDB_WORKER, GENDB_STEP_PUBLISHED, GENDB_STEP_WORKLOAD; -- --ignored"]
async fn two_sessions_share_the_timing_slot_first_come_first_served_and_read_one_case_side_by_side() {
    let worker = env_path("GENDB_WORKER");
    let root = scratch_root("slot-two-sessions");
    let published = published_queries(&root, &env_path("GENDB_STEP_PUBLISHED"), &["q06", "q18"]);
    let ctx = machine(&root);
    let python = SqlParser::from_environment().unwrap().python().to_path_buf();
    let folder_dir = two_query_folder(&root, &env_path("GENDB_STEP_WORKLOAD"));
    let folder = read_folder(&folder_dir, Settings::default());
    given_data(&folder, &python);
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

    // The source run: both published packages admitted.
    let mut source = with_bounded_retries(templates_request(&folder, &ctx, &full).unwrap());
    source.max_concurrent_queries = 2;
    let source_run = root.join("runs/source");
    let names: Vec<String> = source.queries.iter().map(|q| q.name.clone().unwrap_or_default()).collect();
    let authors = WorkloadAuthors { storage: None, queries: names.iter().map(|_| SlotAuthor { slot: Slot::Source { published: published.clone() } }).collect() };
    let summary = run_workload(&source, &source_run, authors, &worker).await.unwrap();
    for query in summary["queries"].as_array().unwrap() {
        assert_eq!(query["resolution"]["status"], "verified_package_served", "{summary}");
    }

    // The step: both sessions at once.
    let step_settings = Settings { generalize: Some(true), case_disk_bytes: Some(4_000_000_000), case_data_bytes: Some(20_000_000), session_budget_usd: Some(DecimalText::Text("1".into())),
        call_limit_seconds: Some(60), max_submissions: Some(2), ..Settings::default() };
    let step_folder = read_folder(&folder_dir, step_settings);
    let mut step = with_bounded_retries(templates_request(&step_folder, &ctx, &full).unwrap());
    step.max_concurrent_queries = 2;
    step.output_home = None;
    for (index, query) in step.queries.iter_mut().enumerate() {
        query.continue_from = Some(source_run.join(format!("queries/query-{index:04}")));
    }
    let dir = root.join("slot");
    fs::create_dir_all(&dir).unwrap();
    let step_run = root.join("runs/step");
    let a_index = names.iter().position(|n| n == "Q18").expect("Q18");
    let b_index = names.iter().position(|n| n == "Q06").expect("Q06");
    let authors = WorkloadAuthors { storage: None, queries: names.iter().map(|n| SlotAuthor { slot: if n == "Q18" { Slot::Readers { dir: dir.clone() } } else { Slot::Stage { dir: dir.clone() } } }).collect() };
    let a_jobs = step_run.join(format!("queries/query-{a_index:04}/calls/0001/local-jobs"));
    let b_evaluation = step_run.join(format!("queries/query-{b_index:04}/iterations/0001/evaluation.json"));
    let holder = {
        let (locks, dir) = (ctx.host_locks.clone(), dir.clone());
        std::thread::spawn(move || hold_the_slot(locks, dir, a_jobs, b_evaluation))
    };
    let summary = run_workload(&step, &step_run, authors, &worker).await.unwrap();
    records::write_new_json(&root.join("step-summary-copy.json"), &summary).unwrap();
    let snapshot = holder.join().unwrap();
    records::write_new_json(&root.join("slot-snapshot.json"), &snapshot.clone().unwrap_or_else(|e| json!({"error":e}))).unwrap();
    let snapshot = snapshot.unwrap();
    for query in summary["queries"].as_array().unwrap() {
        assert_eq!(query["status"], "closed", "{summary}");
    }
    eprintln!("slot held {:.1} s; status lines of A's profile and trials while it was held: {}; windows in the order they took the slot: {}",
        snapshot["held_s"].as_f64().unwrap(), snapshot["lines"], snapshot["left_in_order"]);
    let lines = snapshot["lines"].as_array().unwrap();
    assert!(lines.len() >= 2, "both trials' status named their wait: {snapshot}");
    for line in lines {
        // Its place (lock protocol 7's status: who holds the lock): requests before it, or (first of the queue) the holder.
        let line = line.as_str().unwrap();
        let place = line.contains(" before it") && line.contains(", after the one that runs") || line.contains("; it runs, then this one") || line.contains("; the one that holds it runs, then this one");
        assert!(line.starts_with("Now: waiting for the host's timing slot (one timing at a time) for ") && place, "{line}");
    }
    // B's evaluation asked for long work while the test held the slot: it waited for the window's end (protocol 7).
    assert!(!snapshot["long_work_waiting"].as_array().unwrap().is_empty(), "{snapshot}");
    // A's jobs.
    let a_session = step_run.join(format!("queries/query-{a_index:04}"));
    let call = (1..=2).map(|c| a_session.join(format!("calls/{c:04}/fixture-jobs.json"))).find(|f| f.is_file()).expect("A's call that ran its jobs");
    let jobs: Value = records::read_json(&call).unwrap();
    for name in ["slot-build-trial", "slot-build", "slot-check-case", "slot-build-library", "slot-check", "slot-profile", "slot-t1", "slot-t2"] {
        assert_eq!(job_named(&jobs, name)["status"], "completed", "{name}: {jobs}");
    }
    let times: Value = records::read_json(&dir.join("a-times.json")).unwrap();
    let profile_received = job_named(&jobs, "slot-profile")["times"]["total_s"].as_f64().unwrap();
    assert!(times["check_answered_unix_ms"].as_u64() < times["add_answered_unix_ms"].as_u64() && job_named(&jobs, "slot-check")["times"]["queued_s"].as_f64().unwrap() < profile_received,
        "the check answered while the profile waited: {times} {}", job_named(&jobs, "slot-check")["times"]);
    let (t1, t2) = (job_named(&jobs, "slot-t1"), job_named(&jobs, "slot-t2"));
    // Queued before its start (its wait for the other trial's build of the same crate content is apart, `queued_inside_s`).
    let before_start = |job: &Value| job["times"]["queued_s"].as_f64().unwrap() - job["times"]["queued_inside_s"].as_f64().unwrap();
    assert!(before_start(t1) < 5.0 && before_start(t2) < 5.0, "both trials on the case started at once: {} {}", t1["times"], t2["times"]);
    assert!(t1["summary_text"].as_str().unwrap().contains("\nTiming slot: held "), "{}", t1["summary_text"]);
    assert!(job_named(&jobs, "slot-profile")["summary_text"].as_str().unwrap().contains("\nTiming slot: held "), "{}", job_named(&jobs, "slot-profile")["summary_text"]);
    // The windows took the slot in the order they asked: B's evaluation windows (asked after its Verus run) after A's
    // profile and trials.
    assert_eq!(snapshot["left_in_order"], snapshot["asked_in_order"], "first come, first served by window: {snapshot}");
    let a_tickets = snapshot["a_tickets"].as_array().unwrap();
    let left = snapshot["left_in_order"].as_array().unwrap();
    let b_tickets: Vec<&Value> = left.iter().filter(|t| !a_tickets.contains(t)).collect();
    let taken = |ticket: &Value| left.iter().position(|t| t == ticket).unwrap();
    assert!(!b_tickets.is_empty() && a_tickets.iter().map(taken).max() < b_tickets.iter().map(|t| taken(t)).min(), "B's evaluation windows after A's: {snapshot}");
    let b_session = format!("query-{b_index:04}");
    assert!(b_tickets.iter().all(|t| snapshot["sessions"][t.as_str().unwrap()].as_str().is_none_or(|s| s == b_session)), "the later windows are B's: {snapshot}");
    let b_evaluation: Value = records::read_json(&step_run.join(format!("queries/query-{b_index:04}/iterations/0001/evaluation.json"))).unwrap();
    assert_eq!(b_evaluation["eligible"], true, "B's submission was evaluated: {}", b_evaluation["status"]);
    fs::remove_dir_all(root.join("tpch/data")).ok();
}
