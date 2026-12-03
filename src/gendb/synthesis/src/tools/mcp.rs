//! The `gendb_local` stdio MCP server started by the provider for one author call: a thin client that lists the
//! tools, forwards each job call to the session's retained role (workload storage, query or engine) and answers `wait`
//! itself. It opens no data, compiles nothing and holds no lock. It writes `service.json` when ready,
//! `mcp-protocol.json` (the JSON-RPC methods it answered), a `refused-NNNN.json` for each job call whose arguments it
//! refused, and `service-finished.json` when the provider closes its stdin.
//!
//! **Long jobs answer at once.** Claude Code runs the MCP calls of one message one after the other (a tool is run
//! beside others only when its `readOnlyHint` annotation says it changes nothing; Claude Code 2.1.286's
//! `isConcurrencySafe` of an MCP tool; a job call sent in one message with an earlier one reaches this server a few
//! milliseconds after the earlier call's answer). So a job's call is answered with the job's own
//! answer when the job ends within [`ANSWER_WITHIN`] of the call's arrival, and otherwise then with its status: the job
//! goes on, the author can work and send other calls, and [`WAIT_TOOL`] returns the job's answer (the same text its call
//! would have returned) when it ends. Rule, not a list: a job is long when it has not ended [`ANSWER_WITHIN`] after its
//! call arrived. A job that waits behind another timing for the host's timing slot is answered with its status at once
//! (else a message's n such job calls would hold the author n x 15 s, since the client sends them one after the other,
//! and such a job seldom ends within 15 s of its call): its status file says so
//! (`query::job_status::waits_behind_a_timing`). Every status answer, and `wait`'s, names what the job does
//! now and where it waits (`query::job_status::line`).
//!
//! Threads, so that no call waits behind another call's job:
//! - the reader answers `initialize`, `ping` and `tools/list` at once and hands every other call on;
//! - one forwarder takes the job calls in the order received and sends each to the role at once, with the time the
//!   call arrived (the role numbers them in that order and starts each when it can: `controller::session`); each job is
//!   answered by a thread of its own: with its answer when it ends within [`ANSWER_WITHIN`], else with its status then,
//!   its answer kept for `wait`;
//! - each [`WAIT_TOOL`] call gets its own thread: it answers from the calls this server received (their state and
//!   answers) or, for a job this server did not receive (an earlier server process of the same call), from the job's
//!   records, as soon as the job ends (of several named jobs: the first that ends) or after its bound with the job's
//!   status (queued or running, with what it does now). It takes no lock and
//!   runs nothing, so an author waits for a job without a Bash command, which would hold the shared shell lease that
//!   every timed cell needs alone (`query::host_locks`);
//! - a progress reporter: for every unanswered call whose client sent a `progressToken` (queued, running or waiting) it
//!   sends an MCP progress notification every [`PROGRESS_INTERVAL`] until the answer, so the client's silence limit
//!   (Claude Code: 1800 s for stdio servers) aborts no call that is still queued or running. This adds no deadline; the
//!   client's own limits are unchanged.

use super::{LocalJobArguments, LocalToolContext, CONTEXT_FORMAT, WAIT_TOOL, WaitArguments, summary, tool_list};
use crate::query::job_status;
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic, write_new_json};
use crate::controller::session::{read_answer, send_job};
use gendb_verification::admission::{AdmissionError, FailureClass};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{Receiver, channel};
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// Usage text of the server command (the provider appends these two arguments).
pub const USAGE: &str = "CONTEXT.json FRESH_EVIDENCE_DIRECTORY: serve the gendb_local tools of one author call over stdio MCP";

/// How often an unanswered tool call reports progress (a framework scheduling constant, far below the client's silence
/// limit; not a deadline).
pub const PROGRESS_INTERVAL: Duration = Duration::from_secs(60);

/// How often a `wait` looks again at the job records (a job this server forwards also wakes its waiters when answered).
const WAIT_POLL: Duration = Duration::from_secs(1);

/// How often a job's call looks at the job's status while it waits for the job's answer (module documentation).
const STATUS_POLL: Duration = Duration::from_millis(200);

/// How long a job's call waits for the job's answer before it answers with the job's status (module documentation): about
/// one model turn, so that a job that ends sooner costs no `wait` call, and a message's calls, which the client sends
/// one after the other, hold the author at most this long each. Basis: an author call's model turn takes about 10 to
/// 19 s (median about 14 s; `duration_api_ms` over `num_turns`); `check` jobs end within a second, and few trials end
/// within 15 s (job records).
pub const ANSWER_WITHIN: Duration = Duration::from_secs(15);

fn response(id: Value, result: Value) -> Value {
    json!({"jsonrpc":"2.0","id":id,"result":result})
}

fn error(id: Value, code: i64, message: &str) -> Value {
    json!({"jsonrpc":"2.0","id":id,"error":{"code":code,"message":message}})
}

/// The MCP result of a tool call: its plain text only. No `structuredContent`: Claude Code gives the model a result's
/// structured content instead of its text when both are present, so a JSON envelope would replace the answer (no
/// summary would reach the author).
fn tool_result(is_error: bool, text: String) -> Value {
    json!({"content":[{"type":"text","text":text}],"isError":is_error})
}

/// The MCP result of a job record: its plain-text answer (`summary_text`, `super::summary`; a record without one gets
/// its outcome, `summary::of_record`), `isError` for a refusal. The full record stays in its `result.json`.
fn job_result(record: &Value) -> Value {
    let text = record["summary_text"].as_str().map_or_else(|| summary::of_record(record), str::to_string);
    tool_result(record["status"] == "refused", text)
}

/// The failure class a forwarding error names by its prefix; any other error came from the tool path.
fn forwarding_error_class(error: &str) -> FailureClass {
    FailureClass::ALL.into_iter().find(|class| error.starts_with(&format!("{}:", class.name()))).unwrap_or(FailureClass::ToolFailure)
}

/// Write one JSON-RPC message as a line.
fn send(output: &Mutex<impl Write>, message: &Value) -> Result<(), String> {
    let mut output = output.lock().map_err(|_| "MCP output lock poisoned".to_string())?;
    serde_json::to_writer(&mut *output, message).map_err(|e| e.to_string())?;
    output.write_all(b"\n").and_then(|_| output.flush()).map_err(|e| e.to_string())
}

/// Where one received tool call stands.
enum CallState {
    /// A job call not yet sent to the role (for a moment).
    Queued,
    /// A job call sent to the role, which runs it when it can (a trial or profile includes its wait for a timing window).
    Forwarded,
    /// A job call answered with its status ([`ANSWER_WITHIN`]): its job still runs.
    Running,
    /// A `wait` call, waiting.
    Waiting,
    /// Ended: a `wait` call's answer, or a job's own answer (sent as its call's answer, or kept for `wait` when the
    /// call was answered with the job's status).
    Answered(Value),
}

/// One `tools/call` this server received.
struct ReceivedCall {
    /// 1-based, in the order received (the ordinal of a client refusal record).
    ordinal: u64,
    tool: String,
    /// A job call's `job_name` argument (`None` for a `wait` call, or when the arguments name none).
    job_name: Option<String>,
    progress_token: Option<Value>,
    received: Instant,
    /// When it arrived (Unix ms): the job's time in the session counts from it.
    received_unix_ms: u64,
    /// The last progress value sent: whole seconds since `received`, strictly increasing as MCP requires.
    reported_seconds: u64,
    next_report: Instant,
    state: CallState,
}

impl ReceivedCall {
    fn is_job(&self) -> bool {
        self.tool != WAIT_TOOL
    }

    /// Whether its job (or its wait) has ended.
    fn ended(&self) -> bool {
        matches!(self.state, CallState::Answered(_))
    }

    /// Whether the client still waits for this call's answer (the progress reporter keeps it alive).
    fn call_open(&self) -> bool {
        matches!(self.state, CallState::Queued | CallState::Forwarded | CallState::Waiting)
    }
}

/// Every tool call this server received, shared by its threads; `changed` is notified on every change.
#[derive(Default)]
struct Calls {
    table: Mutex<CallTable>,
    changed: Condvar,
}

#[derive(Default)]
struct CallTable {
    calls: Vec<ReceivedCall>,
    /// The provider closed stdin: no call follows.
    input_closed: bool,
    /// The forwarder has ended too: no job answer follows, and the progress reporter ends.
    forwarding_ended: bool,
}

/// What a `wait` finds about a job.
enum JobStatus {
    /// The MCP result of the job's call (this server's answer, or rebuilt from the job's `result.json`).
    Ended(Value),
    /// Queued behind `ahead` earlier unanswered job calls of this server.
    Queued { ahead: usize },
    /// Started by the role (its job directory, when it exists yet).
    Running { directory: Option<PathBuf> },
    /// No job of that name: neither received by this server nor recorded under the call's evidence directory.
    Unknown,
}

impl CallTable {
    /// The latest job call named `job_name`.
    fn latest_job(&self, job_name: &str) -> Option<&ReceivedCall> {
        self.calls.iter().rev().find(|call| call.is_job() && call.job_name.as_deref() == Some(job_name))
    }

    /// The job calls received before `ordinal` whose jobs have not ended.
    fn jobs_ahead(&self, ordinal: u64) -> usize {
        self.calls.iter().filter(|call| call.is_job() && call.ordinal < ordinal && !call.ended()).count()
    }

}

impl Calls {
    /// The table; a panicked thread leaves it usable (each change is one assignment).
    fn lock(&self) -> MutexGuard<'_, CallTable> {
        self.table.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Record a received call; returns its ordinal.
    fn receive(&self, tool: &str, job_name: Option<String>, progress_token: Option<Value>, state: CallState) -> u64 {
        let mut table = self.lock();
        let ordinal = table.calls.len() as u64 + 1;
        let received = Instant::now();
        table.calls.push(ReceivedCall { ordinal, tool: tool.into(), job_name, progress_token, received, received_unix_ms: now_unix_ms(), reported_seconds: 0,
            next_report: received + PROGRESS_INTERVAL, state });
        self.changed.notify_all();
        ordinal
    }

    fn set(&self, ordinal: u64, state: CallState) {
        let mut table = self.lock();
        if let Some(call) = table.calls.iter_mut().find(|call| call.ordinal == ordinal) {
            call.state = state;
        }
        self.changed.notify_all();
    }

    fn close_input(&self) {
        self.lock().input_closed = true;
        self.changed.notify_all();
    }

    fn end_forwarding(&self) {
        self.lock().forwarding_ended = true;
        self.changed.notify_all();
    }

    /// What this server knows of the latest job call named `job_name`; `None` when it received none.
    fn job_status(&self, job_name: &str) -> Option<JobStatus> {
        let table = self.lock();
        let call = table.latest_job(job_name)?;
        Some(match &call.state {
            CallState::Answered(answer) => JobStatus::Ended(answer.clone()),
            CallState::Queued => JobStatus::Queued { ahead: table.jobs_ahead(call.ordinal) },
            CallState::Forwarded | CallState::Running | CallState::Waiting => JobStatus::Running { directory: None },
        })
    }

    /// Wait for a change, at most `timeout`; `false` once the input is closed (no one reads a later answer).
    fn wait_for_change(&self, timeout: Duration) -> bool {
        let table = self.lock();
        if table.input_closed {
            return false;
        }
        let (table, _) = self.changed.wait_timeout(table, timeout).unwrap_or_else(PoisonError::into_inner);
        !table.input_closed
    }
}

/// Serve the tools of `context_path` until `input` ends; job evidence goes under `evidence_root`.
pub fn serve(context_path: &Path, evidence_root: &Path, input: impl BufRead, output: impl Write + Send) -> Result<(), String> {
    serve_answering_within(context_path, evidence_root, input, output, ANSWER_WITHIN)
}

/// [`serve`] with `answer_within` in place of [`ANSWER_WITHIN`] (tests).
fn serve_answering_within(context_path: &Path, evidence_root: &Path, input: impl BufRead, output: impl Write + Send, answer_within: Duration) -> Result<(), String> {
    let output = Mutex::new(output);
    let context_path = context_path.canonicalize().map_err(|e| format!("{}: {e}", context_path.display()))?;
    let context: LocalToolContext = read_json(&context_path).map_err(|e| e.to_string())?;
    if context.format_version != CONTEXT_FORMAT || context.author_workspace.as_os_str().is_empty() {
        return Err("unsupported local-job context".into());
    }
    std::fs::create_dir_all(evidence_root).map_err(|e| format!("{}: {e}", evidence_root.display()))?;
    let evidence_root = evidence_root.canonicalize().map_err(|e| e.to_string())?;
    // Overwritten when the provider restarts the server within one call (as in the earlier GenDB version).
    write_json_atomic(&evidence_root.join("service.json"), &json!({"format_version":1,"status":"ready","transport":"stdio_mcp_thin_client",
        "context":context_path,"prepared_owner_opens":0,"retained_owner_service":context.session_service.service_record,
        "pid":std::process::id(),"diagnostic_only":true}))
    .map_err(|e| e.to_string())?;
    // A provider may report this server connected yet offer its tools to no turn; the methods it actually answered
    // are recorded so the trajectory audit can tell a missing handshake from an unused tool.
    let protocol_record = evidence_root.join("mcp-protocol.json");
    let mut served = BTreeMap::<String, Value>::new();
    let calls = Calls::default();
    let (context, evidence_root, calls, output) = (&context, evidence_root.as_path(), &calls, &output);
    let (jobs, queue) = channel::<(Value, Value, u64, Option<PathBuf>)>();
    let (read, forwarded) = std::thread::scope(|scope| {
        let forwarder = scope.spawn(move || forward_jobs(queue, context, evidence_root, calls, output, answer_within));
        scope.spawn(move || report_progress(calls, output));
        let read = (|| -> Result<(), String> {
            for line in input.lines() {
                let line = line.map_err(|e| e.to_string())?;
                if line.trim().is_empty() {
                    continue;
                }
                let request: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
                let id = request.get("id").cloned().unwrap_or(Value::Null);
                let method = request["method"].as_str().unwrap_or("");
                let now = now_unix_ms();
                let entry = served.entry(method.to_string()).or_insert_with(|| json!({"count":0,"first_unix_ms":now,"last_unix_ms":now}));
                entry["count"] = json!(entry["count"].as_u64().unwrap_or(0) + 1);
                entry["last_unix_ms"] = json!(now);
                if method != "tools/call" {
                    // Job records already cover tool calls; keep this write off that path.
                    write_json_atomic(&protocol_record, &json!({"format_version":1,"pid":std::process::id(),"served_methods":served,
                        "scope":"JSON-RPC methods this stdio server actually received and answered; tool call detail stays in the per-job records"}))
                    .map_err(|e| e.to_string())?;
                }
                let answer = match method {
                    "initialize" => Some(response(id, json!({"protocolVersion":request.pointer("/params/protocolVersion").and_then(Value::as_str).unwrap_or("2024-11-05"),
                        "capabilities":{"tools":{"listChanged":false}},"serverInfo":{"name":"gendb-local","version":"1"}}))),
                    "ping" => Some(response(id, json!({}))),
                    "tools/list" => Some(response(id, json!({"tools":tool_list(context)}))),
                    "tools/call" => {
                        let tool = request.pointer("/params/name").and_then(Value::as_str).unwrap_or("");
                        let token = request.pointer("/params/_meta/progressToken").cloned();
                        if tool == WAIT_TOOL {
                            let ordinal = calls.receive(tool, None, token, CallState::Waiting);
                            scope.spawn(move || {
                                let answer = wait_for_job(calls, evidence_root, &request);
                                calls.set(ordinal, CallState::Answered(answer.clone()));
                                // A failed write is not this thread's to report: the reader's and the forwarder's
                                // writes on the same output fail too.
                                let _ = send(output, &response(id, answer));
                            });
                        } else {
                            let job_name = request.pointer("/params/arguments/job_name").and_then(Value::as_str).map(String::from);
                            let ordinal = calls.receive(tool, job_name, token, CallState::Queued);
                            let received = calls.lock().calls.iter().find(|call| call.ordinal == ordinal).map_or_else(now_unix_ms, |call| call.received_unix_ms);
                            let sent = record_sent(evidence_root, ordinal, &request, received);
                            jobs.send((id, request, ordinal, sent)).map_err(|_| "the job forwarder stopped".to_string())?;
                        }
                        None
                    }
                    method if method.starts_with("notifications/") => None,
                    _ => Some(error(id, -32601, "method not found")),
                };
                if let Some(answer) = answer {
                    send(output, &answer)?;
                }
            }
            Ok(())
        })();
        // The forwarder answers the job calls received so far, then ends; waits end at once.
        drop(jobs);
        calls.close_input();
        let forwarded = forwarder.join().unwrap_or_else(|_| Err("the job forwarder panicked".into()));
        calls.end_forwarding();
        (read, forwarded)
    });
    // A forwarder that stopped (its output failed) also stops the reader: its error is the cause.
    forwarded.and(read)?;
    let table = calls.lock();
    let job_calls = table.calls.iter().filter(|call| call.is_job()).count();
    write_json_atomic(&evidence_root.join("service-finished.json"), &json!({"format_version":1,"status":"stopped","jobs":job_calls,
        "waits":table.calls.len() - job_calls,"prepared_owner_opens":0,"pid":std::process::id()}))
    .map_err(|e| e.to_string())
}

/// The forwarder: each job call in the order received, sent to the role at once; each answered by a thread of its own
/// (module documentation): with the job's answer when the job ends within `answer_within` of the call's arrival, else
/// then with the job's status, the answer kept for `wait` when the job ends. It ends when the input has ended and every
/// job has ended; a failed write of an answer is its error.
fn forward_jobs(queue: Receiver<(Value, Value, u64, Option<PathBuf>)>, context: &LocalToolContext, evidence_root: &Path, calls: &Calls, output: &Mutex<impl Write + Send>,
    answer_within: Duration) -> Result<(), String> {
    let failed: Mutex<Option<String>> = Mutex::new(None);
    std::thread::scope(|scope| {
        for (id, request, ordinal, sent_record) in queue {
            let (received, arrived) = calls.lock().calls.iter().find(|call| call.ordinal == ordinal).map_or((None, Instant::now()), |call| (Some(call.received_unix_ms), call.received));
            let sent = send_tool(context, evidence_root, &request, ordinal, received);
            calls.set(ordinal, CallState::Forwarded);
            let failed = &failed;
            scope.spawn(move || {
                let (answered, answer) = std::sync::mpsc::channel();
                std::thread::scope(|job| {
                    job.spawn(move || {
                        let answer = sent.unwrap_or_else(|answer| answer)();
                        if let Some(record) = &sent_record {
                            record_answered(record, &answer);
                        }
                        let _ = answered.send(answer);
                    });
                    let job_name = request.pointer("/params/arguments/job_name").and_then(Value::as_str).unwrap_or("-").to_string();
                    // The job's answer when it ends within the bound; its status at once when it waits behind another
                    // timing (module documentation), else at the bound.
                    let deadline = arrived + answer_within;
                    let ended = loop {
                        let left = deadline.saturating_duration_since(Instant::now());
                        match answer.recv_timeout(left.min(STATUS_POLL)) {
                            Ok(answer) => break Ok(answer),
                            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break Err(None),
                            Err(std::sync::mpsc::RecvTimeoutError::Timeout) if left <= STATUS_POLL => break Err(None),
                            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                                let status = live_status(evidence_root, &job_name, received);
                                if status.as_ref().is_some_and(job_status::waits_behind_a_timing) {
                                    break Err(status);
                                }
                            }
                        }
                    };
                    let written = match ended {
                        Ok(answer) => {
                            calls.set(ordinal, CallState::Answered(answer.clone()));
                            send(output, &response(id, answer))
                        }
                        Err(behind) => {
                            // Answered with its status now; the job's own answer is kept for `wait` when it ends.
                            calls.set(ordinal, CallState::Running);
                            let status = behind.clone().or_else(|| live_status(evidence_root, &job_name, received));
                            let written = send(output, &response(id, running_answer(&request, answer_within, behind.is_some(), status.as_ref())));
                            let ended = answer.recv().unwrap_or_else(|_| tool_result(true, "the job's answer was lost: its thread ended without one".into()));
                            calls.set(ordinal, CallState::Answered(ended));
                            written
                        }
                    };
                    if let Err(error) = written {
                        failed.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert(error);
                    }
                });
            });
        }
    });
    failed.into_inner().unwrap_or_else(PoisonError::into_inner).map_or(Ok(()), Err)
}

/// The answer of a job call whose job has not ended (module documentation): at once when it waits behind another
/// timing (`behind`), else `answer_within` after the call arrived; with what it does now (`status`, its status file).
fn running_answer(request: &Value, answer_within: Duration, behind: bool, status: Option<&Value>) -> Value {
    let tool = request.pointer("/params/name").and_then(Value::as_str).unwrap_or("job");
    let name = request.pointer("/params/arguments/job_name").and_then(Value::as_str).unwrap_or("-");
    let why = if behind { "it waits behind another timing for the host's timing slot".to_string() } else { format!("not ended {} s after its call", answer_within.as_secs()) };
    let now = status.map(|status| format!("\n{}", job_status::line(status, now_unix_ms()))).unwrap_or_default();
    tool_result(false, format!("{tool} {name}: running ({why}).{now}\nIt goes on beside your work: edit, run commands or send other jobs meanwhile. \
Its answer: call {WAIT_TOOL} with job_name {name}; it returns as soon as the job ends."))
}

/// The live status of the job named `job_name` whose call arrived at `received_unix_ms` (its `status.json`), while it
/// has no result: the newest job directory of that name under `evidence_root` whose request names that arrival.
fn live_status(evidence_root: &Path, job_name: &str, received_unix_ms: Option<u64>) -> Option<Value> {
    let (_, directory) = job_directories(evidence_root, job_name).into_iter().max_by_key(|(number, _)| *number)?;
    if directory.join("result.json").is_file() {
        return None;
    }
    if let Some(received) = received_unix_ms {
        let request: Value = read_json(&directory.join("request.json")).ok()?;
        if request["received_unix_ms"].as_u64() != Some(received) {
            return None;
        }
    }
    read_json(&directory.join(job_status::STATUS_FILE)).ok()
}

/// The job directories `<NNNN>-<job_name>` under `evidence_root`, with their numbers.
fn job_directories(evidence_root: &Path, job_name: &str) -> Vec<(u64, PathBuf)> {
    let suffix = format!("-{job_name}");
    std::fs::read_dir(evidence_root)
        .into_iter()
        .flatten()
        .flatten()
        .filter_map(|entry| {
            let name = entry.file_name().into_string().ok()?;
            let number = name.strip_suffix(&suffix).filter(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))?.parse::<u64>().ok()?;
            Some((number, entry.path()))
        })
        .collect()
}

/// The answer of a job call, once its job ends.
type PendingAnswer = Box<dyn FnOnce() -> Value + Send>;

/// One job `tools/call`: parse the arguments and send the job to the role (`received`: when the call arrived): `Ok`
/// waits for the job's answer (its text, `isError` for a refusal); a call refused here, or one whose role cannot be
/// reached, is `Err` with its answer.
fn send_tool(context: &LocalToolContext, evidence_root: &Path, request: &Value, ordinal: u64, received: Option<u64>) -> Result<PendingAnswer, PendingAnswer> {
    let name = request.pointer("/params/name").and_then(Value::as_str).unwrap_or("").to_string();
    let arguments = request.pointer("/params/arguments").cloned().unwrap_or(Value::Null);
    let parsed = serde_json::from_value::<LocalJobArguments>(arguments).map(|a| json!(a));
    let client_refusal = parsed.is_err();
    let sent = match parsed {
        Ok(arguments) => send_job(&context.session_service, evidence_root, &name, arguments, received),
        Err(error) => Err(format!("invalid tool arguments: {error}")),
    };
    let evidence_root = evidence_root.to_path_buf();
    let refused = move |error: String| -> Value {
        let class = if client_refusal { FailureClass::MissingInput } else { forwarding_error_class(&error) };
        let mut refused = json!({"format_version":1,"job_id":ordinal,"action":name,"status":"refused","failure_class":class,"stage":name,
            "error":error,"diagnostic_only":true,"official_measurement":false});
        let mut text = format!("{name}: refused ({}). {error}", class.name());
        if client_refusal {
            let path: PathBuf = evidence_root.join(format!("refused-{ordinal:04}.json"));
            refused["refusal_record"] = json!(path);
            let _ = write_new_json(&path, &refused);
            text.push_str(&format!("\nFull result: `{}`", path.display()));
        }
        tool_result(true, text)
    };
    match sent {
        Ok(stream) => Ok(Box::new(move || match read_answer(stream) {
            Ok(record) => job_result(&record),
            Err(error) => refused(error),
        })),
        Err(error) => Err(Box::new(move || refused(error))),
    }
}

/// One `wait` call (one job by `job_name`, or several by `job_names`): as soon as one of the named jobs ends, the answer of
/// every one that has ended then, and one status line for each other; else, after the call's bound (`wait_seconds`) or
/// once the input is closed, each job's status (queued, sent and not started, or running with what it does now,
/// `query::job_status::line`). A job this server did not receive is read from its newest job directory
/// (`<NNNN>-<job_name>`) under `evidence_root`, or its record of a sent call (`sent-*.json`, [`record_sent`]); a name found
/// nowhere for one poll interval is a `missing_input` refusal. Takes no lock and runs nothing.
fn wait_for_job(calls: &Calls, evidence_root: &Path, request: &Value) -> Value {
    let refusal = |error: String| tool_result(true, format!("{WAIT_TOOL}: refused ({}). {error}", FailureClass::MissingInput.name()));
    let arguments = request.pointer("/params/arguments").cloned().unwrap_or(Value::Null);
    let checked = serde_json::from_value::<WaitArguments>(arguments)
        .map_err(|e| AdmissionError::missing_input(format!("invalid tool arguments: {e}")))
        .and_then(|arguments| Ok((arguments.names()?, arguments.bound()?)));
    let (names, bound) = match checked {
        Ok(checked) => checked,
        Err(error) => return refusal(error.to_string()),
    };
    let started = Instant::now();
    let mut unknown_since: Option<Instant> = None;
    loop {
        let statuses: Vec<(&str, JobStatus)> = names.iter().map(|name| (name.as_str(), status_of(calls, evidence_root, name))).collect();
        if let Some((name, _)) = statuses.iter().find(|(_, status)| matches!(status, JobStatus::Unknown)) {
            // Its call may still be arriving: refused only when one poll interval passed without it, whatever the bound.
            let left = WAIT_POLL.saturating_sub(unknown_since.get_or_insert_with(Instant::now).elapsed());
            if left.is_zero() || !calls.wait_for_change(left) {
                return refusal(format!("no local job named {name} in this author call (its jobs are under {})", evidence_root.display()));
            }
            continue;
        }
        let ended = statuses.iter().any(|(_, status)| matches!(status, JobStatus::Ended(_)));
        let left = bound.saturating_sub(started.elapsed());
        if ended || left.is_zero() || !calls.wait_for_change(left.min(WAIT_POLL)) {
            return waited_answer(&statuses, started.elapsed());
        }
    }
}

/// What this server or the records say of the latest job named `job_name` ([`wait_for_job`]).
fn status_of(calls: &Calls, evidence_root: &Path, job_name: &str) -> JobStatus {
    match calls.job_status(job_name) {
        // Forwarded by this server: the role's job directory, once the role has started it.
        Some(JobStatus::Running { .. }) => match job_record(evidence_root, job_name) {
            JobStatus::Running { directory } => JobStatus::Running { directory },
            _ => JobStatus::Running { directory: None },
        },
        Some(status) => status,
        None => job_record(evidence_root, job_name),
    }
}

/// A `wait` call's answer from the statuses of its jobs after `waited`: one job's answer, or its status; of several,
/// the answer of each that has ended, then one line per other job.
fn waited_answer(statuses: &[(&str, JobStatus)], waited: Duration) -> Value {
    let still = |name: &str, status: &JobStatus| -> String {
        let (what, now) = match status {
            JobStatus::Queued { ahead } => (format!("not yet sent to GenDB ({ahead} earlier job{} of this author call not answered yet)", if *ahead == 1 { "" } else { "s" }), None),
            JobStatus::Running { directory: Some(directory) } => {
                let status: Option<Value> = read_json(&directory.join(job_status::STATUS_FILE)).ok();
                ("still running".to_string(), status.map(|status| job_status::line(&status, now_unix_ms())))
            }
            _ => ("sent and not started yet (it waits for this session's job on the same case, or for the job before it)".to_string(), None),
        };
        let now = now.map(|line| format!(" {line}")).unwrap_or_default();
        format!("{WAIT_TOOL} {name}: {what} after {:.0} s of waiting.{now}", waited.as_secs_f64())
    };
    let ended: Vec<&Value> = statuses.iter().filter_map(|(_, status)| match status {
        JobStatus::Ended(answer) => Some(answer),
        _ => None,
    }).collect();
    let others: Vec<String> = statuses.iter().filter(|(_, status)| !matches!(status, JobStatus::Ended(_))).map(|(name, status)| still(name, status)).collect();
    match (ended.as_slice(), others.is_empty()) {
        ([one], true) => (*one).clone(),
        ([], _) => tool_result(false, format!("{}\nCall wait again: it holds no lock.", others.join("\n"))),
        (answers, _) => {
            let texts: Vec<String> = answers.iter().map(|answer| answer["content"][0]["text"].as_str().unwrap_or_default().to_string()).collect();
            let mut text = texts.join("\n\n");
            if !others.is_empty() {
                text.push_str(&format!("\n\nNot ended yet:\n{}", others.join("\n")));
            }
            tool_result(answers.iter().all(|answer| answer["isError"] == true), text)
        }
    }
}

/// What the job records under `evidence_root` say of the newest job named `job_name` (the highest `<NNNN>` of its
/// `<NNNN>-<job_name>` directories): ended (its `result.json` holds a final status), running, sent and not started
/// (only its call's record, [`record_sent`]), or unknown.
fn job_record(evidence_root: &Path, job_name: &str) -> JobStatus {
    let newest = job_directories(evidence_root, job_name).into_iter().max_by_key(|(number, _)| *number);
    let Some((_, directory)) = newest else {
        return if sent_records(evidence_root).iter().any(|(_, sent)| sent["job_name"] == json!(job_name)) { JobStatus::Running { directory: None } } else { JobStatus::Unknown };
    };
    match read_json::<Value>(&directory.join("result.json")) {
        // Written once when the job ends (create, then write): a partial file reads as still running.
        Ok(record) if record["status"] == "completed" || record["status"] == "refused" => JobStatus::Ended(job_result(&record)),
        _ => JobStatus::Running { directory: Some(directory) },
    }
}

/// The record of a job call this server received (without it, a call answered "running" would leave no record when
/// the role never started its job): `sent-<ordinal>-<job_name>.json` under the evidence directory, written before the
/// call is forwarded, and its end added when the call's answer comes back ([`record_answered`]). A record without an end
/// whose job has no result is a lost job (`controller::trajectory::lost_jobs`).
pub const SENT_PREFIX: &str = "sent-";

/// Write the record of the job call `ordinal` ([`SENT_PREFIX`]); returns its path (`None`: not written, ignored).
fn record_sent(evidence_root: &Path, ordinal: u64, request: &Value, received_unix_ms: u64) -> Option<PathBuf> {
    let tool = request.pointer("/params/name").and_then(Value::as_str).unwrap_or("");
    let job_name = request.pointer("/params/arguments/job_name").and_then(Value::as_str).unwrap_or("-");
    let portable = job_name.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')) && job_name.len() <= 64;
    let path = evidence_root.join(format!("{SENT_PREFIX}{ordinal:04}-{}.json", if portable { job_name } else { "-" }));
    let record = json!({"format_version":1,"ordinal":ordinal,"tool":tool,"job_name":job_name,"arguments":request.pointer("/params/arguments"),"received_unix_ms":received_unix_ms,
        "meaning":"a job call this author call's tool server received and sent to GenDB; answered_unix_ms is added when its answer came back (none: the call's answer was lost, see the job's folder <NNNN>-<job_name>)"});
    write_json_atomic(&path, &record).ok().map(|()| path)
}

/// Add the end of a sent call's record ([`record_sent`]): when its answer came back, and whether it was a refusal.
fn record_answered(path: &Path, answer: &Value) {
    if let Ok(mut record) = read_json::<Value>(path) {
        record["answered_unix_ms"] = json!(now_unix_ms());
        record["refused"] = json!(answer["isError"] == true);
        let _ = write_json_atomic(path, &record);
    }
}

/// The records of the job calls sent under `evidence_root` ([`record_sent`]), with their paths.
pub fn sent_records(evidence_root: &Path) -> Vec<(PathBuf, Value)> {
    std::fs::read_dir(evidence_root)
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(SENT_PREFIX) && n.ends_with(".json")))
        .filter_map(|path| read_json::<Value>(&path).ok().map(|record| (path, record)))
        .collect()
}

/// The progress reporter (module documentation), until the input is closed and the forwarder has ended. A notification
/// is written while the table is locked, so none follows its call's answer (an answer is recorded before it is sent).
fn report_progress(calls: &Calls, output: &Mutex<impl Write>) {
    let mut table = calls.lock();
    loop {
        if table.forwarding_ended {
            return;
        }
        let now = Instant::now();
        let ahead: Vec<usize> = table.calls.iter().map(|call| table.jobs_ahead(call.ordinal)).collect();
        let mut next_due = now + PROGRESS_INTERVAL;
        for (call, ahead) in table.calls.iter_mut().zip(ahead) {
            if !call.call_open() {
                continue;
            }
            let Some(token) = call.progress_token.clone() else { continue };
            if now >= call.next_report {
                let seconds = call.received.elapsed().as_secs().max(call.reported_seconds + 1);
                call.reported_seconds = seconds;
                call.next_report = now + PROGRESS_INTERVAL;
                let message = match &call.state {
                    CallState::Queued => format!("{} job not yet sent after {seconds} s ({ahead} earlier job(s) of this author call not answered yet)", call.tool),
                    CallState::Waiting => format!("wait still waiting after {seconds} s"),
                    _ => format!("{} job still running after {seconds} s (this includes its waits for the host)", call.tool),
                };
                // A failed write is not this thread's to report: the answer's write on the same output fails too.
                let _ = send(output, &json!({"jsonrpc":"2.0","method":"notifications/progress",
                    "params":{"progressToken":token,"progress":seconds,"message":message}}));
            }
            next_due = next_due.min(call.next_report);
        }
        table = calls.changed.wait_timeout(table, next_due.saturating_duration_since(Instant::now())).unwrap_or_else(PoisonError::into_inner).0;
    }
}

/// The server command's entry: `args` are the two trailing arguments the provider appends.
pub fn main(args: &[String]) -> Result<(), String> {
    let [context, evidence] = args else { return Err(USAGE.into()) };
    let stdin = std::io::stdin();
    serve(Path::new(context), Path::new(evidence), stdin.lock(), std::io::stdout())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::records::random_uuid;
    use crate::controller::session::LocalSessionEndpoint;
    use crate::tools::{AuthorRole, MAX_WAIT_SECONDS, ToolAction};
    use std::io::{BufReader, Cursor, Read};
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::sync::Arc;

    /// A query author's tool context over a fixture role socket, in fresh scratch under `TMPDIR`: `(scratch root,
    /// context file, evidence directory, the role's listener, its socket directory)`.
    fn fixture_context() -> (PathBuf, PathBuf, PathBuf, UnixListener, PathBuf) {
        let tmp = PathBuf::from(std::env::var_os("TMPDIR").expect("TMPDIR must name a scratch directory"));
        let root = tmp.join(format!("r9-mcp-{}", random_uuid().unwrap()));
        let (author, evidence) = (root.join("author"), root.join("calls/0001/local-jobs"));
        std::fs::create_dir_all(&author).unwrap();
        // A Unix socket path must stay short: the `sockets` directory of TMPDIR.
        let sockets = tmp.join("sockets").join(random_uuid().unwrap());
        std::fs::create_dir_all(&sockets).unwrap();
        let socket = sockets.join("s");
        let listener = UnixListener::bind(&socket).unwrap();
        let endpoint = LocalSessionEndpoint { format_version: 1, socket: socket.clone(), token: "fixture-token".into(), query_root: root.clone(), service_record: root.join("service.json") };
        let context = LocalToolContext { format_version: CONTEXT_FORMAT, role: AuthorRole::Query, author_workspace: author.canonicalize().unwrap(), session_service: endpoint,
            worker_counts: vec![1, 32, 64], statements: vec![], author_contract: author.join("contract/verus/index.json"), fixed_flat: false, engine_bindings: vec![], workloads: vec![], cases: false };
        let context_path = author.join("local-tool.json");
        write_new_json(&context_path, &context).unwrap();
        (root, context_path, evidence, listener, sockets)
    }

    /// The thin client lists the tools (the job tools, then `wait`), forwards a typed call to the retained service over
    /// its socket, and refuses unknown arguments on the client with a durable record; it opens nothing else (the earlier
    /// version's `integrated_local_jobs.rs`, driven in-process instead of through the binary).
    #[test]
    fn mcp_client_lists_tools_forwards_typed_jobs_and_refuses_unknown_arguments() {
        let (root, context_path, evidence, listener, sockets) = fixture_context();
        let service = std::thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut bytes = vec![];
            stream.read_to_end(&mut bytes).unwrap();
            let request: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!((request["token"].as_str(), request["action"].as_str()), (Some("fixture-token"), Some("trial")));
            assert_eq!(request["arguments"], json!({"candidate":"verus-query.json","job_name":"t1","workers":32}));
            assert!(request["evidence_root"].as_str().unwrap().ends_with("local-jobs"));
            serde_json::to_writer(&mut stream, &json!({"ok":{"format_version":1,"job_id":1,"action":"trial","status":"completed","result":{"status":"allowed","workers":32},
                "summary_text":"trial t1: verified crate c; the given database\nFull result: `r.json`","diagnostic_only":true,"official_measurement":false}})).unwrap();
        });
        let lines = [
            json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}),
            json!({"jsonrpc":"2.0","method":"notifications/initialized"}),
            json!({"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}),
            json!({"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"trial","arguments":{"candidate":"verus-query.json","job_name":"t1","workers":32}}}),
            json!({"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"profile","arguments":{"job_name":"bad","join_build_sides":[]}}}),
        ];
        let input: String = lines.iter().map(|l| format!("{l}\n")).collect();
        let mut output = vec![];
        serve(&context_path, &evidence, Cursor::new(input), &mut output).unwrap();
        service.join().unwrap();
        let mut answers: Vec<Value> = String::from_utf8(output).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
        assert_eq!(answers.len(), 4, "a notification has no answer");
        // Job calls are answered when each ends, in any order (JSON-RPC matches answers by id).
        answers.sort_by_key(|a| a["id"].as_u64());
        assert_eq!(answers[0]["result"]["serverInfo"]["name"], "gendb-local");
        let listed = answers[1]["result"]["tools"].as_array().unwrap();
        let names: Vec<&str> = listed.iter().map(|t| t["name"].as_str().unwrap()).collect();
        assert_eq!(names, ToolAction::ALL.map(ToolAction::name).into_iter().chain([WAIT_TOOL]).collect::<Vec<_>>());
        assert_eq!(listed[9]["inputSchema"]["properties"]["workers"]["enum"], json!([1, 32, 64]));
        assert!(listed[6]["inputSchema"]["properties"]["modules"].is_object() && listed[8]["inputSchema"]["properties"]["timeout_seconds"].is_object());
        assert_eq!(listed[8]["inputSchema"]["properties"]["verification"]["enum"], json!(["whole_crate", "not_run"]));
        assert!(listed[7]["inputSchema"]["properties"].get("verification").is_none(), "compile stays the verified run");
        assert!(listed[3]["inputSchema"]["required"].as_array().unwrap().contains(&json!("storage")));
        assert!(listed[8]["inputSchema"]["properties"].get("statement").is_none(), "a query author runs its one statement");
        assert!(listed[11]["inputSchema"]["required"].is_null() && listed[11]["inputSchema"]["properties"]["job_names"]["type"] == "array", "wait takes job_name or job_names");
        assert_eq!(listed[11]["inputSchema"]["properties"]["wait_seconds"]["maximum"], json!(MAX_WAIT_SECONDS));
        // The answer is the job's text alone: no structured content (Claude Code would show that instead of the text).
        let completed = &answers[2]["result"];
        assert_eq!(completed, &json!({"content":[{"type":"text","text":"trial t1: verified crate c; the given database\nFull result: `r.json`"}],"isError":false}));
        let refused = answers[3]["result"]["content"][0]["text"].as_str().unwrap();
        assert_eq!(answers[3]["result"]["isError"].as_bool(), Some(true));
        assert!(refused.starts_with("profile: refused (missing_input). invalid tool arguments:") && refused.contains("join_build_sides"), "{refused}");
        let record = refused.rsplit_once("Full result: `").map(|(_, path)| path.trim_end_matches('`')).unwrap();
        assert!(PathBuf::from(record).is_file());
        let started: Value = read_json(&evidence.join("service.json")).unwrap();
        assert_eq!(started["prepared_owner_opens"], 0);
        let finished: Value = read_json(&evidence.join("service-finished.json")).unwrap();
        assert_eq!((finished["jobs"].as_u64(), finished["waits"].as_u64()), (Some(2), Some(0)));
        let protocol: Value = read_json(&evidence.join("mcp-protocol.json")).unwrap();
        assert_eq!(protocol["served_methods"]["initialize"]["count"], 1);
        std::fs::remove_dir_all(&root).unwrap();
        std::fs::remove_dir_all(&sockets).unwrap();
    }

    /// The server's output, read by the test while the server writes it.
    #[derive(Clone, Default)]
    struct SharedOutput(Arc<Mutex<Vec<u8>>>);

    impl Write for SharedOutput {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0.lock().unwrap().extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    impl SharedOutput {
        /// The result answering request `id`, once written within `patience`.
        fn answer(&self, id: u64, patience: Duration) -> Option<Value> {
            let started = Instant::now();
            loop {
                let text = String::from_utf8(self.0.lock().unwrap().clone()).unwrap();
                let found = text.lines().map(|l| serde_json::from_str::<Value>(l).unwrap()).find(|message| message["id"] == id);
                if found.is_some() || started.elapsed() >= patience {
                    return found.map(|message| message["result"].clone());
                }
                std::thread::sleep(Duration::from_millis(10));
            }
        }
    }

    /// `wait` is answered while this call's jobs run (it waits behind no job, and the thin client takes no
    /// lock), returns a job's own answer as soon as the job ends, answers its status (sent and not started: no job
    /// directory yet; running: its directory exists) when its bound passes first, reads the job records of a job an earlier
    /// server process received, and refuses a name found nowhere. Every job call is sent at once, in the order
    /// received; this fake role takes them one at a time.
    #[test]
    fn wait_answers_while_jobs_run_and_returns_each_job_when_it_ends() {
        let (root, context_path, evidence, listener, sockets) = fixture_context();
        // Records of an earlier server process of the same call: one ended job, one still running.
        std::fs::create_dir_all(evidence.join("0009-earlier")).unwrap();
        write_new_json(&evidence.join("0009-earlier/result.json"), &json!({"format_version":1,"job_id":9,"action":"check","status":"completed","result":{"status":"frozen"},
            "error":null,"result_record":evidence.join("0009-earlier/result.json"),"diagnostic_only":true,"official_measurement":false})).unwrap();
        std::fs::create_dir_all(evidence.join("0010-started")).unwrap();
        write_new_json(&evidence.join("0010-started/request.json"), &json!({"job_id":10})).unwrap();
        // The role: each job is answered when the test releases it.
        let (accepted_send, accepted) = std::sync::mpsc::channel::<String>();
        let (release_send, release) = std::sync::mpsc::channel::<()>();
        let service = std::thread::spawn(move || {
            for job_id in [1, 2] {
                let (mut stream, _) = listener.accept().unwrap();
                let mut bytes = vec![];
                stream.read_to_end(&mut bytes).unwrap();
                let request: Value = serde_json::from_slice(&bytes).unwrap();
                accepted_send.send(request["arguments"]["job_name"].as_str().unwrap().to_string()).unwrap();
                release.recv().unwrap();
                serde_json::to_writer(&mut stream, &json!({"ok":{"format_version":1,"job_id":job_id,"action":"trial","status":"completed","result":{"status":"allowed","workers":32},
                    "diagnostic_only":true,"official_measurement":false}})).unwrap();
            }
        });
        let (mut client, server_end) = UnixStream::pair().unwrap();
        let output = SharedOutput::default();
        let server = {
            let (context_path, evidence, output) = (context_path.clone(), evidence.clone(), output.clone());
            std::thread::spawn(move || serve(&context_path, &evidence, BufReader::new(server_end), output))
        };
        let mut request = |id: u64, method: &str, params: Value| writeln!(client, "{}", json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})).unwrap();
        let trial = |job_name: &str| json!({"name":"trial","arguments":{"candidate":"verus-query.json","job_name":job_name,"workers":32},"_meta":{"progressToken":job_name}});
        let wait = |job_name: &str, seconds: u64| json!({"name":WAIT_TOOL,"arguments":{"job_name":job_name,"wait_seconds":seconds}});
        let status = |result: &Value| (result["isError"].as_bool().unwrap(), result["content"][0]["text"].as_str().unwrap().to_string());
        let soon = Duration::from_secs(5);
        request(1, "initialize", json!({}));
        assert!(output.answer(1, soon).is_some());
        request(3, "tools/call", trial("t1"));
        assert_eq!(accepted.recv_timeout(soon).unwrap(), "t1", "the first job is forwarded at once");
        request(4, "tools/call", trial("t2"));
        // While t1 runs (its answer pending), waits are answered.
        request(5, "tools/call", wait("t1", 0));
        let running = output.answer(5, soon).expect("a wait is answered while the job runs");
        assert_eq!(status(&running), (false, "wait t1: sent and not started yet (it waits for this session's job on the same case, or for the job before it) after 0 s of waiting.\nCall wait again: it holds no lock.".to_string()), "{running}");
        assert!(running.get("structuredContent").is_none());
        request(6, "tools/call", wait("t2", 0));
        let queued = output.answer(6, soon).unwrap();
        assert!(!status(&queued).0 && status(&queued).1.starts_with("wait t2: sent and not started yet"), "{queued}");
        // The bound is respected: a 1 s wait answers the status after about 1 s.
        let started = Instant::now();
        request(7, "tools/call", wait("t2", 1));
        let bounded = output.answer(7, soon).unwrap();
        assert!(status(&bounded).1.starts_with("wait t2: sent and not started yet"), "{bounded}");
        assert!(started.elapsed() >= Duration::from_secs(1) && started.elapsed() < Duration::from_secs(4), "{:?}", started.elapsed());
        // A name found nowhere is refused after one poll interval without its call, whatever else changes meanwhile.
        let asked = Instant::now();
        request(8, "tools/call", wait("never-started", 0));
        let unknown = output.answer(8, soon).unwrap();
        assert!(status(&unknown).0 && status(&unknown).1.starts_with("wait: refused (missing_input). no local job named never-started"), "{unknown}");
        assert!(asked.elapsed() >= WAIT_POLL, "{:?}", asked.elapsed());
        request(10, "tools/call", wait("earlier", 0));
        let earlier = output.answer(10, soon).unwrap();
        assert_eq!(status(&earlier), (false, format!("check job 9: completed.\nFull result: `{}`", evidence.join("0009-earlier/result.json").display())), "{earlier}");
        request(11, "tools/call", wait("started", 0));
        let started_elsewhere = output.answer(11, soon).unwrap();
        assert!(status(&started_elsewhere).1.starts_with("wait started: still running"), "{started_elsewhere}");
        // A long wait returns the job's own answer as soon as the job ends.
        request(9, "tools/call", wait("t1", 60));
        assert!(output.answer(9, Duration::from_millis(300)).is_none(), "the wait waits while the job runs");
        assert!(output.answer(3, Duration::ZERO).is_none(), "t1 has not ended");
        let released = Instant::now();
        release_send.send(()).unwrap();
        let ended = output.answer(9, soon).expect("the wait ends with the job");
        assert!(released.elapsed() < Duration::from_secs(3), "{:?}", released.elapsed());
        assert_eq!(ended, output.answer(3, soon).unwrap(), "the job's own answer");
        assert_eq!(status(&ended), (false, "trial job 1: completed.\nFull result: `-`".to_string()));
        // The second job was sent at once; this fake role takes it after the first.
        assert_eq!(accepted.recv_timeout(soon).unwrap(), "t2");
        release_send.send(()).unwrap();
        assert!(status(&output.answer(4, soon).unwrap()).1.starts_with("trial job 2: completed."));
        drop(request);
        drop(client);
        server.join().unwrap().unwrap();
        service.join().unwrap();
        let finished: Value = read_json(&evidence.join("service-finished.json")).unwrap();
        assert_eq!((finished["jobs"].as_u64(), finished["waits"].as_u64()), (Some(2), Some(7)));
        std::fs::remove_dir_all(&root).unwrap();
        std::fs::remove_dir_all(&sockets).unwrap();
    }

    /// A job that waits behind another timing answers at once: its status file says so;
    /// the answer names what it does now and its place in the queue. Every job call leaves a record of its own before
    /// it is forwarded (`sent-*.json`; else a call answered "running" could leave none), with its answer's time
    /// added. `wait` with `job_names` returns when the first of them ends, with each other's status line.
    #[test]
    fn a_job_behind_another_timing_answers_at_once_and_wait_takes_several_jobs() {
        let (root, context_path, evidence, listener, sockets) = fixture_context();
        let (release_send, release) = std::sync::mpsc::channel::<()>();
        let job_evidence = evidence.clone();
        let service = std::thread::spawn(move || {
            let mut streams = vec![];
            for job_id in 1..=2u64 {
                let (mut stream, _) = listener.accept().unwrap();
                let mut bytes = vec![];
                stream.read_to_end(&mut bytes).unwrap();
                let request: Value = serde_json::from_slice(&bytes).unwrap();
                let name = request["arguments"]["job_name"].as_str().unwrap().to_string();
                // The job's folder as the bench writes it: its request (with the call's arrival) and its live status.
                let dir = job_evidence.join(format!("{job_id:04}-{name}"));
                std::fs::create_dir_all(&dir).unwrap();
                write_new_json(&dir.join("request.json"), &json!({"job_id":job_id,"arguments":request["arguments"],"received_unix_ms":request["received_unix_ms"]})).unwrap();
                let since = now_unix_ms() - 372_000;
                write_json_atomic(&dir.join(job_status::STATUS_FILE), &json!({"phase":"preparing","since_unix_ms":since,
                    "waiting":{"lock":"timing_window","ahead":2,"holder_runs":false,"since_unix_ms":since}})).unwrap();
                streams.push((stream, json!({"ok":{"format_version":1,"job_id":job_id,"action":"trial","status":"completed","result":{},"summary_text":format!("trial {name}: done"),
                    "diagnostic_only":true,"official_measurement":false}})));
            }
            for (mut stream, answer) in streams {
                release.recv().unwrap();
                serde_json::to_writer(&mut stream, &answer).unwrap();
            }
        });
        let (mut client, server_end) = UnixStream::pair().unwrap();
        let output = SharedOutput::default();
        let server = {
            let (context_path, evidence, output) = (context_path.clone(), evidence.clone(), output.clone());
            std::thread::spawn(move || serve_answering_within(&context_path, &evidence, BufReader::new(server_end), output, Duration::from_secs(30)))
        };
        let mut request = |id: u64, method: &str, params: Value| writeln!(client, "{}", json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})).unwrap();
        let trial = |job_name: &str| json!({"name":"trial","arguments":{"candidate":"verus-query.json","job_name":job_name,"workers":32}});
        let text = |result: &Value| result["content"][0]["text"].as_str().unwrap().to_string();
        let soon = Duration::from_secs(5);
        request(1, "initialize", json!({}));
        assert!(output.answer(1, soon).is_some());
        for (id, name) in [(2, "behind"), (3, "second")] {
            let asked = Instant::now();
            request(id, "tools/call", trial(name));
            let answer = output.answer(id, soon).expect("answered at once, long before the 30 s bound");
            assert!(asked.elapsed() < Duration::from_secs(3), "{:?}", asked.elapsed());
            assert_eq!(text(&answer), format!("trial {name}: running (it waits behind another timing for the host's timing slot).\n\
Now: waiting for the host's timing slot (one timing at a time) for 6 min 12 s; 2 requests before it, after the one that runs.\n\
It goes on beside your work: edit, run commands or send other jobs meanwhile. Its answer: call wait with job_name {name}; it returns as soon as the job ends."));
        }
        let sent = sent_records(&evidence);
        assert_eq!(sent.len(), 2, "{sent:?}");
        assert!(sent.iter().all(|(_, record)| record["answered_unix_ms"].is_null() && record["received_unix_ms"].as_u64().is_some()), "{sent:?}");
        // Both jobs at once: the first that ends returns, with the other's status.
        request(4, "tools/call", json!({"name":WAIT_TOOL,"arguments":{"job_names":["behind","second"],"wait_seconds":60}}));
        assert!(output.answer(4, Duration::from_millis(300)).is_none(), "the wait waits while both run");
        release_send.send(()).unwrap();
        let first = text(&output.answer(4, soon).expect("the wait ends with the first job"));
        assert!(first.starts_with("trial behind: done\n\nNot ended yet:\nwait second: still running after ") && first.contains("Now: waiting for the host's timing slot"), "{first}");
        request(5, "tools/call", json!({"name":WAIT_TOOL,"arguments":{"job_name":"behind","job_names":["second"]}}));
        assert!(text(&output.answer(5, soon).unwrap()).contains("wait takes job_name (one job) or job_names"));
        release_send.send(()).unwrap();
        request(6, "tools/call", json!({"name":WAIT_TOOL,"arguments":{"job_name":"second","wait_seconds":60}}));
        assert_eq!(text(&output.answer(6, soon).unwrap()), "trial second: done");
        assert!(sent_records(&evidence).iter().all(|(_, record)| record["answered_unix_ms"].as_u64().is_some() && record["refused"] == false));
        drop(request);
        drop(client);
        server.join().unwrap().unwrap();
        service.join().unwrap();
        std::fs::remove_dir_all(&root).unwrap();
        std::fs::remove_dir_all(&sockets).unwrap();
    }

    /// Long jobs answer at once: a job that ends within the bound answers its call with
    /// its own answer; one that does not answers with its status at the bound, the next call of the message reaches the
    /// role then (not after the job's end), and `wait` returns the job's own answer when it ends; its call gets no second
    /// answer.
    #[test]
    fn a_long_job_answers_its_status_and_wait_returns_its_answer() {
        let (root, context_path, evidence, listener, sockets) = fixture_context();
        let (accepted_send, accepted) = std::sync::mpsc::channel::<String>();
        let (release_send, release) = std::sync::mpsc::channel::<()>();
        let service = std::thread::spawn(move || {
            let mut streams = vec![];
            for _ in 0..3 {
                let (mut stream, _) = listener.accept().unwrap();
                let mut bytes = vec![];
                stream.read_to_end(&mut bytes).unwrap();
                let request: Value = serde_json::from_slice(&bytes).unwrap();
                let name = request["arguments"]["job_name"].as_str().unwrap().to_string();
                accepted_send.send(name.clone()).unwrap();
                let answer = json!({"ok":{"format_version":1,"job_id":1,"action":"trial","status":"completed","result":{"status":"allowed"},
                    "summary_text":format!("trial {name}: done"),"diagnostic_only":true,"official_measurement":false}});
                if name == "slow" {
                    streams.push((stream, answer));
                } else {
                    serde_json::to_writer(&mut stream, &answer).unwrap();
                }
            }
            release.recv().unwrap();
            for (mut stream, answer) in streams {
                serde_json::to_writer(&mut stream, &answer).unwrap();
            }
        });
        let (mut client, server_end) = UnixStream::pair().unwrap();
        let output = SharedOutput::default();
        let within = Duration::from_millis(400);
        let server = {
            let (context_path, evidence, output) = (context_path.clone(), evidence.clone(), output.clone());
            std::thread::spawn(move || serve_answering_within(&context_path, &evidence, BufReader::new(server_end), output, within))
        };
        let mut request = |id: u64, method: &str, params: Value| writeln!(client, "{}", json!({"jsonrpc":"2.0","id":id,"method":method,"params":params})).unwrap();
        let trial = |job_name: &str| json!({"name":"trial","arguments":{"candidate":"verus-query.json","job_name":job_name,"workers":32}});
        let text = |result: &Value| result["content"][0]["text"].as_str().unwrap().to_string();
        let soon = Duration::from_secs(5);
        request(1, "initialize", json!({}));
        assert!(output.answer(1, soon).is_some());
        request(2, "tools/call", trial("fast"));
        assert_eq!(text(&output.answer(2, soon).unwrap()), "trial fast: done", "a job that ends within the bound answers with its own answer");
        let asked = Instant::now();
        request(3, "tools/call", trial("slow"));
        let status = output.answer(3, soon).expect("a long job's call answers with its status");
        assert!(asked.elapsed() >= within && asked.elapsed() < within + Duration::from_secs(2), "{:?}", asked.elapsed());
        assert_eq!(text(&status), "trial slow: running (not ended 0 s after its call).\nIt goes on beside your work: edit, run commands or send other jobs meanwhile. \
Its answer: call wait with job_name slow; it returns as soon as the job ends.");
        assert_eq!(status["isError"], false);
        // The next call of the message is sent once the status came back; the role gets it while `slow` runs.
        request(4, "tools/call", trial("after"));
        assert_eq!(text(&output.answer(4, soon).unwrap()), "trial after: done");
        assert_eq!([accepted.recv_timeout(soon).unwrap(), accepted.recv_timeout(soon).unwrap(), accepted.recv_timeout(soon).unwrap()], ["fast", "slow", "after"]);
        request(5, "tools/call", json!({"name":WAIT_TOOL,"arguments":{"job_name":"slow","wait_seconds":60}}));
        assert!(output.answer(5, Duration::from_millis(300)).is_none(), "the wait waits while the job runs");
        release_send.send(()).unwrap();
        assert_eq!(text(&output.answer(5, soon).expect("the wait ends with the job")), "trial slow: done", "the job's own answer");
        drop(request);
        drop(client);
        server.join().unwrap().unwrap();
        service.join().unwrap();
        let answers = String::from_utf8(output.0.lock().unwrap().clone()).unwrap();
        assert_eq!(answers.lines().filter(|l| serde_json::from_str::<Value>(l).unwrap()["id"] == 3).count(), 1, "one answer per call");
        std::fs::remove_dir_all(&root).unwrap();
        std::fs::remove_dir_all(&sockets).unwrap();
    }
}
