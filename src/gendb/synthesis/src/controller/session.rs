//! One retained role owner per author session. The role (with its prepared data, compiled builds and caches) lives on
//! one owner thread, which serves both the controller's stage calls and the author's local diagnostic jobs. The
//! author's tool process is only a thin client: it forwards typed job requests over a Unix socket, each as soon as the
//! author's call reaches it.
//!
//! **Jobs at the same time**. The owner accepts every job request when it arrives, numbers it, and
//! starts it in that order on its thread ([`LocalJobs::start_local_job`]). A job whose long part touches no state of the
//! role (a Verus run, a trial's build and timing, a case check, a case build: their inputs are values; the session's
//! builds and passed tiny cases are shared under their own locks) returns that part, which then runs on a thread of its
//! own and ends the job there (its record and answer); the owner goes on with the next job at once. So a session's
//! verify, compile, trial, profile, case check or case build runs beside its other jobs, also beside a job that waits
//! for or holds a timing window. Every other job (check, case add, case release and retire, the storage and engine
//! tools) runs on the owner thread, one at a time. A phased job (`JobStart::Phased`) runs its long part on a thread
//! of its own, then hands the job back to the owner thread (`LocalJobs::resume_local_job`: work that changes the role's
//! state), which may detach another part; the job answers once, at its end (a case check: its check, then the case held
//! and prepared, then its timing). A job that names a case folder on
//! which a detached job works is started once that job has ended (`JobStart::Busy`; jobs on that folder keep their
//! order); a Verus run of crate content that another job of the session is building waits for it and reuses its result
//! (`tools::bench`). The measurements stay one at a time on the host: every timed part takes the host's timing window
//! (`query::host_locks`), and the long work of a detached job takes the long-work lease (once per job), which no timed
//! cell admits beside it. A stage call of the controller (freeze, evaluate, qualify, close, ...) runs only after every job
//! the author sent before it has ended (also those still waiting to start: an author call can end while its jobs run,
//! since a long job's call answers with its status, `tools::mcp`), so a submission's stages never run beside the
//! author's jobs, and a job never runs after a stage that followed its call. On the host's timing slot a stage's windows
//! take their turns as every other timing's do (`query::host_locks`: first come, first served by window).
//!
//! **Jobs on one case**: a job naming a case folder waits only while a job that changes that case runs, or (to
//! change it) while any job on it runs, or while an earlier job on it waits (`generalization::case_tools::BusyFolders`):
//! trials and profiles on one held case run beside each other; `case_add` holds the owner thread only while it prepares
//! and holds the case, and times it on a thread of its own.
//!
//! Protocol (`LocalJobRequest`, format 1): the client writes one JSON request and shuts down its write side; the
//! owner answers `{"ok": <job record>}` or `{"error": <message>}`. The token of this session and an evidence
//! directory under the session's `calls/` are required. A malformed or dead client is a per-job refusal (recorded as
//! `service-refused-NNNN.json` when the job was authorized), never a reason to drop the prepared role. The five-second
//! read deadline covers request framing only; an accepted job may run as long as it needs.
//!
//! The socket is a file under the configured scratch directory (`$TMPDIR/sockets/<uuid>/s`) at any depth: Linux limits
//! `sockaddr_un.sun_path` to 108 bytes, so both sides bind and connect through the short name
//! `/proc/self/fd/<fd of the socket's directory>/s` ([`short_socket_name`]), as other Linux services reach long socket
//! paths. The endpoint keeps the socket's real path.

use super::ControllerError;
use super::author::CandidateSubmission;
use super::ledger::Trial;
use super::records;
use super::role::{QualificationAttempt, SeededIncumbent, SynthesisRole};
use super::run::RunRequest;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::fs::File;
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

/// Wire format version of `LocalJobRequest` and `LocalSessionEndpoint`.
pub const LOCAL_SESSION_FORMAT: u32 = 1;
/// Bound of one framed job request (the request carries paths and arguments, never data).
const MAX_LOCAL_REQUEST_BYTES: u64 = 1024 * 1024;
const REQUEST_FRAMING_TIMEOUT: Duration = Duration::from_secs(5);
const RESPONSE_WRITE_TIMEOUT: Duration = Duration::from_secs(5);
/// Idle wait between polls of stage calls and socket connections on the owner thread.
const OWNER_POLL_INTERVAL: Duration = Duration::from_millis(2);

/// How the author's tool client reaches this session's retained role (written into the author tool context).
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct LocalSessionEndpoint {
    pub format_version: u32,
    pub socket: PathBuf,
    pub token: String,
    /// The author session's run directory.
    pub query_root: PathBuf,
    /// This owner's service record.
    pub service_record: PathBuf,
}

/// One author-local job request on the wire.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LocalJobRequest {
    pub format_version: u32,
    pub token: String,
    /// The tool client's evidence directory; must lie under the session's `calls/`.
    pub evidence_root: PathBuf,
    pub action: String,
    /// Role-defined job arguments, validated by the role.
    pub arguments: Value,
    /// When the author's tool call reached the tool client (Unix ms): the job's time in the session counts from it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub received_unix_ms: Option<u64>,
}

/// One authorized job as the owner hands it to the role: its number (the owner's count of authorized jobs, in the order
/// they arrived) and when the author's tool call reached GenDB (`None` from a client that does not say).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JobTicket {
    pub id: u64,
    pub received_unix_ms: Option<u64>,
}

/// The long part of a job that runs on a thread of its own and ends the job there: its record, or its refusal.
pub type DetachedJob = Box<dyn FnOnce() -> Result<Value, String> + Send>;

/// How a role starts one job ([`LocalJobs::start_local_job`]).
pub enum JobStart {
    /// It ran on the owner thread: its record, or its refusal.
    Done(Result<Value, String>),
    /// Its long part runs on a thread of its own and ends the job there; it touches no state of the role.
    Detached(DetachedJob),
    /// Its long part runs on a thread of its own and then either ends the job there or hands it back to the owner
    /// thread ([`PhaseEnd::Resume`]), whose next part ([`LocalJobs::resume_local_job`]) changes the role's state and may
    /// detach another part (for example `case_check` checks a case on a thread of its own, then holds and prepares it on the
    /// owner thread, then times it on a thread of its own, all one job).
    Phased(PhasedJob),
    /// It names a case folder on which a detached job works: the owner starts it again once a detached job has ended.
    Busy,
}

/// The long part of a phased job ([`JobStart::Phased`]).
pub type PhasedJob = Box<dyn FnOnce() -> PhaseEnd + Send>;

/// What the long part of a phased job ends with.
pub enum PhaseEnd {
    /// The job's record, or its refusal: the job ends.
    Answer(Result<Value, String>),
    /// What the job's next part on the owner thread needs (the role that detached the part reads it back).
    Resume(Box<dyn std::any::Any + Send>),
}

/// A role that also answers the author's local diagnostic jobs (check, verify, compile, trial, profile, …). Local
/// jobs are diagnostics only: never submissions, never official measurements.
#[allow(async_fn_in_trait)]
pub trait LocalJobs {
    /// Called once before the owner thread starts; the role passes the endpoint to its author tool context.
    fn attach_local_session(&mut self, endpoint: &LocalSessionEndpoint);

    /// Run one authorized job; `evidence_root` is canonical and under the session's `calls/`, `job.id` counts this
    /// owner's authorized jobs from 1. `Ok` is the job record returned to the client.
    async fn run_local_job(&mut self, evidence_root: &Path, action: &str, arguments: Value, job: JobTicket) -> Result<Value, String>;

    /// Start one authorized job (module documentation): a role whose jobs have long parts that touch none of its state
    /// detaches them; by default the job runs here.
    fn start_local_job(&mut self, runtime: &tokio::runtime::Runtime, evidence_root: &Path, action: &str, arguments: Value, job: JobTicket) -> JobStart {
        JobStart::Done(runtime.block_on(self.run_local_job(evidence_root, action, arguments, job)))
    }

    /// The next part of a phased job on the owner thread, with what its long part handed back ([`PhaseEnd::Resume`]); it
    /// never answers [`JobStart::Busy`] (the job started already). A role that starts no phased job refuses it.
    fn resume_local_job(&mut self, runtime: &tokio::runtime::Runtime, resume: Box<dyn std::any::Any + Send>) -> JobStart {
        let _ = (runtime, resume);
        JobStart::Done(Err("this role hands no job back to its owner thread".into()))
    }
}

type OwnerTask<R> = Box<dyn FnOnce(&mut R, &tokio::runtime::Runtime) + Send>;

/// A `SynthesisRole` whose stages run on the retained owner thread of the role it wraps.
pub struct RetainedRole<R: SynthesisRole> {
    tasks: Option<mpsc::Sender<OwnerTask<R>>>,
    owner: Option<JoinHandle<()>>,
    policy: R::Policy,
    /// This owner's fresh socket directory, removed when the owner stops.
    socket_root: PathBuf,
    /// The session's folder name: its stages' lock requests are named for it (`query::host_locks::acting_as`).
    session: String,
}

/// Each owner process writes a new service record; a restarted controller keeps earlier records immutable.
fn service_record_path(service_root: &Path) -> PathBuf {
    let first = service_root.join("service.json");
    if first.exists() {
        service_root.join(format!("service-restart-{}-{}.json", records::now_unix_ms(), std::process::id()))
    } else {
        first
    }
}

impl<R: SynthesisRole + LocalJobs + Send + 'static> RetainedRole<R> {
    /// Start the owner thread of `role` for the session in `session_root`. The socket lives in a fresh directory
    /// under `socket_dir` (configured scratch, never the system `/tmp`; any depth, see the module documentation).
    pub fn start(mut role: R, session_root: &Path, socket_dir: &Path) -> Result<Self, ControllerError> {
        let service_root = session_root.join("local-session");
        records::create_dir(&service_root)?;
        let socket_root = socket_dir.join(records::random_uuid()?);
        records::create_dir(&socket_root)?;
        let socket = socket_root.join("s");
        let endpoint = LocalSessionEndpoint {
            format_version: LOCAL_SESSION_FORMAT,
            socket,
            token: records::random_uuid()?,
            query_root: session_root.to_path_buf(),
            service_record: service_record_path(&service_root),
        };
        role.attach_local_session(&endpoint);
        let policy = role.policy();
        let (tasks, task_queue) = mpsc::channel::<OwnerTask<R>>();
        let (ready_send, ready) = mpsc::sync_channel::<Result<(), String>>(1);
        let owner = thread::spawn(move || {
            if let Err(error) = serve(&mut role, &endpoint, &service_root, &task_queue, &ready_send) {
                let _ = ready_send.try_send(Err(error.clone()));
                let path = records::next_free_record(&service_root, "service-error.json", "service-error");
                let _ = records::write_new_json(&path, &json!({"status":"failed","error":error}));
            }
        });
        ready
            .recv()
            .map_err(|_| ControllerError::Session("owner thread ended before it was ready".into()))?
            .map_err(ControllerError::Session)?;
        let session = session_root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
        Ok(Self { tasks: Some(tasks), owner: Some(owner), policy, socket_root, session })
    }

    /// Run the stage `what` (`evaluation`, `close`, ...) as `task` on the owner thread and wait for its result; its lock
    /// requests name this session's stage as their holder (`query::host_locks::acting_as`, lock protocol 7).
    fn stage<T: Send + 'static>(&self, what: &'static str, task: impl FnOnce(&mut R, &tokio::runtime::Runtime) -> T + Send + 'static) -> Result<T, String> {
        let holder = crate::query::host_locks::Holder { session: self.session.clone(), what: what.into(), job: None };
        self.on_owner(move |role, runtime| crate::query::host_locks::acting_as(holder, || task(role, runtime)))
    }

    /// Run `task` on the owner thread and wait for its result.
    fn on_owner<T: Send + 'static>(
        &self,
        task: impl FnOnce(&mut R, &tokio::runtime::Runtime) -> T + Send + 'static,
    ) -> Result<T, String> {
        let (answer, result) = mpsc::channel();
        let task: OwnerTask<R> = Box::new(move |role, runtime| {
            let _ = answer.send(task(role, runtime));
        });
        let tasks = self.tasks.as_ref().ok_or("retained role service stopped")?;
        tasks.send(task).map_err(|_| "retained role service unavailable".to_string())?;
        result.recv().map_err(|_| "retained role response unavailable".to_string())
    }
}

impl<R: SynthesisRole> Drop for RetainedRole<R> {
    fn drop(&mut self) {
        // Disconnecting the task channel stops the owner loop.
        drop(self.tasks.take());
        if let Some(owner) = self.owner.take() {
            let _ = owner.join();
        }
        // The socket and its fresh directory belong to this owner only (records stay in the session directory).
        let _ = std::fs::remove_file(self.socket_root.join("s"));
        let _ = std::fs::remove_dir(&self.socket_root);
    }
}

impl<R: SynthesisRole + LocalJobs + Send + 'static> SynthesisRole for RetainedRole<R> {
    type Policy = R::Policy;

    fn policy(&self) -> R::Policy {
        self.policy.clone()
    }

    async fn prepare(&mut self, request: &RunRequest, workspace: &Path) -> Result<Value, String> {
        let (request, workspace) = (request.clone(), workspace.to_path_buf());
        self.stage("preparation", move |role, runtime| runtime.block_on(role.prepare(&request, &workspace)))?
    }

    async fn freeze(&mut self, workspace: &Path, frozen_dir: &Path, submission: &CandidateSubmission) -> Result<Value, String> {
        let (workspace, frozen_dir, submission) = (workspace.to_path_buf(), frozen_dir.to_path_buf(), submission.clone());
        self.stage("freezing", move |role, runtime| runtime.block_on(role.freeze(&workspace, &frozen_dir, &submission)))?
    }

    async fn evaluate(&mut self, frozen_dir: &Path, candidate: &Value) -> Result<Value, String> {
        let (frozen_dir, candidate) = (frozen_dir.to_path_buf(), candidate.clone());
        self.stage("evaluation", move |role, runtime| runtime.block_on(role.evaluate(&frozen_dir, &candidate)))?
    }

    async fn qualify(&mut self, frozen_dir: &Path, evaluation: &Value) -> Result<Value, String> {
        let (frozen_dir, evaluation) = (frozen_dir.to_path_buf(), evaluation.clone());
        self.stage("qualification", move |role, runtime| runtime.block_on(role.qualify(&frozen_dir, &evaluation)))?
    }

    async fn refresh_shared_facts(&mut self) -> Result<Value, String> {
        self.on_owner(move |role, runtime| runtime.block_on(role.refresh_shared_facts()))?
    }

    async fn close(&mut self, trials: &[Trial], qualification: &[QualificationAttempt]) -> Result<Value, String> {
        let (trials, qualification) = (trials.to_vec(), qualification.to_vec());
        self.stage("close", move |role, runtime| runtime.block_on(role.close(&trials, &qualification)))?
    }

    async fn session_closed(&mut self, summary: &Value) -> Result<Value, String> {
        let summary = summary.clone();
        self.on_owner(move |role, runtime| runtime.block_on(role.session_closed(&summary)))?
    }

    async fn policy_exclusion(&mut self, evaluation: &Value) -> Result<Option<String>, String> {
        let evaluation = evaluation.clone();
        self.on_owner(move |role, runtime| runtime.block_on(role.policy_exclusion(&evaluation)))?
    }

    async fn import_frozen(&mut self, source: &Path, frozen_dir: &Path) -> Result<Value, String> {
        let (source, frozen_dir) = (source.to_path_buf(), frozen_dir.to_path_buf());
        self.on_owner(move |role, runtime| runtime.block_on(role.import_frozen(&source, &frozen_dir)))?
    }

    async fn seed_incumbent(&mut self, source: &Path, workspace: &Path) -> Result<SeededIncumbent, String> {
        let (source, workspace) = (source.to_path_buf(), workspace.to_path_buf());
        self.on_owner(move |role, runtime| runtime.block_on(role.seed_incumbent(&source, &workspace)))?
    }

    async fn incumbent_evaluated(&mut self, frozen_dir: &Path, candidate: &Value, evaluation: &Value) -> Result<(), String> {
        let (frozen_dir, candidate, evaluation) = (frozen_dir.to_path_buf(), candidate.clone(), evaluation.clone());
        self.on_owner(move |role, runtime| runtime.block_on(role.incumbent_evaluated(&frozen_dir, &candidate, &evaluation)))?
    }
}

/// The owner loop: stage calls from the controller and job connections from the author's tool client, until the
/// controller drops its `RetainedRole`.
fn serve<R: LocalJobs>(
    role: &mut R,
    endpoint: &LocalSessionEndpoint,
    service_root: &Path,
    task_queue: &mpsc::Receiver<OwnerTask<R>>,
    ready: &mpsc::SyncSender<Result<(), String>>,
) -> Result<(), String> {
    let listener = short_socket_name(&endpoint.socket)
        .and_then(|(_directory, name)| UnixListener::bind(name))
        .map_err(|e| format!("{}: {e}", endpoint.socket.display()))?;
    listener.set_nonblocking(true).map_err(|e| e.to_string())?;
    records::write_new_json(&endpoint.service_record, &json!({"format_version":LOCAL_SESSION_FORMAT,"status":"ready",
        "socket":endpoint.socket,"pid":std::process::id(),
        "owner":"one retained role for local jobs, submissions, qualification and final measurement",
        "prepared_owner_instances":1,"query_root":endpoint.query_root}))
    .map_err(|e| e.to_string())?;
    ready.send(Ok(())).map_err(|e| e.to_string())?;
    // Stage futures and compiled artifacts stay on this thread; they need not be Send.
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| e.to_string())?;
    let mut jobs = OwnerJobs::default();
    loop {
        match task_queue.try_recv() {
            Ok(task) => {
                // A stage runs after every job the author sent before it, never beside one: an author call may end while
                // its jobs run (a long job's call answers with its status, `tools::mcp`).
                jobs.finish_all(role, &runtime, &listener, endpoint)?;
                task(role, &runtime);
            }
            Err(mpsc::TryRecvError::Disconnected) => break,
            Err(mpsc::TryRecvError::Empty) => {}
        }
        jobs.collect_ended();
        jobs.accept_sent(&listener, endpoint)?;
        jobs.start_waiting(role, &runtime);
        jobs.resume_handed_back(role, &runtime);
        thread::sleep(OWNER_POLL_INTERVAL);
    }
    jobs.wait_for_detached();
    let finished = records::next_free_record(service_root, "service-finished.json", "service-finished");
    records::write_new_json(&finished, &json!({"format_version":LOCAL_SESSION_FORMAT,"status":"stopped",
        "local_jobs":jobs.authorized,"prepared_owner_instances":1}))
    .map_err(|e| e.to_string())
}

/// An authorized job request: its evidence directory (canonical, under the session's `calls/`), action, arguments and
/// ticket.
struct AcceptedJob {
    evidence: PathBuf,
    action: String,
    arguments: Value,
    ticket: JobTicket,
}

/// The owner's jobs (module documentation): those that wait to start, in the order they arrived (with whether a case
/// folder they name was busy at their last start), and the detached ones that run.
#[derive(Default)]
struct OwnerJobs {
    authorized: u64,
    waiting: std::collections::VecDeque<(UnixStream, AcceptedJob)>,
    /// Jobs that were busy: started again once a detached job has ended.
    busy: std::collections::VecDeque<(UnixStream, AcceptedJob)>,
    detached: usize,
    ended: Option<(mpsc::Sender<()>, mpsc::Receiver<()>)>,
    /// Phased jobs whose long part handed them back to the owner thread (each sent before its thread's end signal).
    handed_back: Option<(mpsc::Sender<HandedBack>, mpsc::Receiver<HandedBack>)>,
}

/// A phased job handed back to the owner thread ([`PhaseEnd::Resume`]): its client, its request and what its next part
/// needs.
type HandedBack = (UnixStream, AcceptedJob, Box<dyn std::any::Any + Send>);

impl OwnerJobs {
    fn channel(&mut self) -> &(mpsc::Sender<()>, mpsc::Receiver<()>) {
        self.ended.get_or_insert_with(mpsc::channel)
    }

    /// Count the detached jobs that have ended; when one has, the busy jobs go back to the front of the waiting ones (in
    /// their order).
    fn collect_ended(&mut self) {
        let mut ended = 0;
        if let Some((_, receiver)) = &self.ended {
            while receiver.try_recv().is_ok() {
                ended += 1;
            }
        }
        if ended > 0 {
            self.detached -= ended;
            for job in self.busy.drain(..).rev() {
                self.waiting.push_front(job);
            }
        }
    }

    /// Wait until no detached job runs.
    fn wait_for_detached(&mut self) {
        while self.detached > 0 {
            let _ = self.channel().1.recv();
            self.detached -= 1;
        }
        self.collect_ended();
    }

    /// Accept every job request that the clients have sent and the listener holds (none waits).
    fn accept_sent(&mut self, listener: &UnixListener, endpoint: &LocalSessionEndpoint) -> Result<(), String> {
        loop {
            match listener.accept() {
                Ok((mut stream, _)) => match read_local_job(&mut stream, endpoint, &mut self.authorized) {
                    Ok(job) => self.waiting.push_back((stream, job)),
                    Err(error) => respond(stream, Err(error)),
                },
                Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => return Ok(()),
                Err(error) => return Err(error.to_string()),
            }
        }
    }

    /// Run every job sent so far to its end: those waiting to start, those busy on a folder and the detached ones (a
    /// stage's barrier, module documentation).
    fn finish_all<R: LocalJobs>(&mut self, role: &mut R, runtime: &tokio::runtime::Runtime, listener: &UnixListener, endpoint: &LocalSessionEndpoint) -> Result<(), String> {
        loop {
            self.accept_sent(listener, endpoint)?;
            self.start_waiting(role, runtime);
            // A phased job's hand-back is sent before its thread's end signal: it is here once that thread has ended.
            self.resume_handed_back(role, runtime);
            if self.detached == 0 && self.busy.is_empty() {
                return Ok(());
            }
            if self.detached > 0 {
                let _ = self.channel().1.recv();
                self.detached -= 1;
            }
            for job in self.busy.drain(..).rev() {
                self.waiting.push_front(job);
            }
            self.collect_ended();
        }
    }

    /// Start every waiting job in order (module documentation).
    fn start_waiting<R: LocalJobs>(&mut self, role: &mut R, runtime: &tokio::runtime::Runtime) {
        while let Some((stream, job)) = self.waiting.pop_front() {
            let start = role.start_local_job(runtime, &job.evidence, &job.action, job.arguments.clone(), job.ticket);
            self.dispatch(stream, job, start);
        }
    }

    /// The next part of every phased job handed back to the owner thread ([`LocalJobs::resume_local_job`]).
    fn resume_handed_back<R: LocalJobs>(&mut self, role: &mut R, runtime: &tokio::runtime::Runtime) {
        loop {
            let Some(Ok((stream, job, resume))) = self.handed_back.as_ref().map(|(_, receiver)| receiver.try_recv()) else { return };
            match role.resume_local_job(runtime, resume) {
                // A started job is never set aside again: its folder is its own until it ends.
                JobStart::Busy => respond(stream, Err("a resumed job answered busy (GenDB's fault)".into())),
                start => self.dispatch(stream, job, start),
            }
        }
    }

    /// Act on how a job started: answer it, run its long part on a thread of its own, or set it aside (busy).
    fn dispatch(&mut self, stream: UnixStream, job: AcceptedJob, start: JobStart) {
        match start {
            JobStart::Done(result) => {
                record_refusal(&job, &result);
                respond(stream, result);
            }
            JobStart::Detached(run) => {
                self.detached += 1;
                // Sent when the thread ends, also by a panic (the client then reads no answer: a refused job).
                let ended = EndSignal(self.channel().0.clone());
                thread::spawn(move || {
                    let _ended = ended;
                    let result = run();
                    record_refusal(&job, &result);
                    respond(stream, result);
                });
            }
            JobStart::Phased(run) => {
                self.detached += 1;
                let ended = EndSignal(self.channel().0.clone());
                let handed_back = self.handed_back.get_or_insert_with(mpsc::channel).0.clone();
                thread::spawn(move || {
                    let _ended = ended;
                    match run() {
                        PhaseEnd::Answer(result) => {
                            record_refusal(&job, &result);
                            respond(stream, result);
                        }
                        PhaseEnd::Resume(resume) => {
                            let _ = handed_back.send((stream, job, resume));
                        }
                    }
                });
            }
            JobStart::Busy => self.busy.push_back((stream, job)),
        }
    }
}

/// Tells the owner that a detached job's thread has ended, when dropped.
struct EndSignal(mpsc::Sender<()>);

impl Drop for EndSignal {
    fn drop(&mut self) {
        let _ = self.0.send(());
    }
}

/// A refused job's service record (`service-refused-NNNN.json`).
fn record_refusal(job: &AcceptedJob, result: &Result<Value, String>) {
    if let Err(error) = result {
        let _ = records::write_new_json(
            &job.evidence.join(format!("service-refused-{:04}.json", job.ticket.id)),
            &json!({"format_version":LOCAL_SESSION_FORMAT,"job_id":job.ticket.id,"action":job.action,"status":"refused",
                "stage":"service","error":error,"diagnostic_only":true,"official_measurement":false}),
        );
    }
}

/// Answer a job's client: `{"ok": <record>}` or `{"error": <message>}`. The provider may have killed its tool client
/// after the job completed: the durable job record stays and the service continues even when this answer has no
/// reader.
fn respond(mut stream: UnixStream, result: Result<Value, String>) {
    let response = match result {
        Ok(record) => json!({"ok":record}),
        Err(error) => json!({"error":error}),
    };
    let _ = stream.set_write_timeout(Some(RESPONSE_WRITE_TIMEOUT));
    if serde_json::to_writer(&mut stream, &response).is_ok() {
        let _ = stream.flush();
    }
}

/// Read and authorize one job request: its number is the next of `authorized_jobs`.
fn read_local_job(stream: &mut UnixStream, endpoint: &LocalSessionEndpoint, authorized_jobs: &mut u64) -> Result<AcceptedJob, String> {
    stream.set_read_timeout(Some(REQUEST_FRAMING_TIMEOUT)).map_err(|e| e.to_string())?;
    let mut bytes = vec![];
    stream.take(MAX_LOCAL_REQUEST_BYTES + 1).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_LOCAL_REQUEST_BYTES {
        return Err("local-session request exceeds limit".into());
    }
    let request: LocalJobRequest = serde_json::from_slice(&bytes).map_err(|e| format!("local-session request: {e}"))?;
    if request.format_version != LOCAL_SESSION_FORMAT || request.token != endpoint.token {
        return Err("local-session authorization refused".into());
    }
    let evidence = request.evidence_root.canonicalize().map_err(|e| e.to_string())?;
    let calls = endpoint.query_root.join("calls").canonicalize().map_err(|e| e.to_string())?;
    if !evidence.starts_with(&calls) {
        return Err("local-job evidence must remain under this query's calls".into());
    }
    *authorized_jobs += 1;
    Ok(AcceptedJob { evidence, action: request.action, arguments: request.arguments, ticket: JobTicket { id: *authorized_jobs, received_unix_ms: request.received_unix_ms } })
}

/// A name for the Unix socket at `socket` that fits `sun_path` whatever the length of its directory's path:
/// `/proc/self/fd/<fd>/<file name>`, through the returned open handle of the socket's directory (Linux). Bind or connect
/// while the handle is alive; the socket itself is the file at `socket`.
fn short_socket_name(socket: &Path) -> std::io::Result<(File, PathBuf)> {
    let unnamed = || std::io::Error::new(std::io::ErrorKind::InvalidInput, format!("{}: a socket path needs a directory and a file name", socket.display()));
    let (directory, name) = (socket.parent().ok_or_else(unnamed)?, socket.file_name().ok_or_else(unnamed)?);
    let handle = File::open(directory)?;
    let short = PathBuf::from(format!("/proc/self/fd/{}", handle.as_raw_fd())).join(name);
    Ok((handle, short))
}

/// Client side: forward one job to the retained owner and wait for its answer.
pub fn forward_job(endpoint: &LocalSessionEndpoint, evidence_root: &Path, action: &str, arguments: Value) -> Result<Value, String> {
    let stream = send_job(endpoint, evidence_root, action, arguments, Some(records::now_unix_ms()))?;
    read_answer(stream)
}

/// Client side, first half: send one job to the retained owner (`received_unix_ms`: when the author's call reached the
/// client); the owner numbers jobs in the order they are sent. The stream carries the answer ([`read_answer`]).
pub fn send_job(endpoint: &LocalSessionEndpoint, evidence_root: &Path, action: &str, arguments: Value, received_unix_ms: Option<u64>) -> Result<UnixStream, String> {
    let request = LocalJobRequest {
        format_version: LOCAL_SESSION_FORMAT,
        token: endpoint.token.clone(),
        evidence_root: evidence_root.to_path_buf(),
        action: action.into(),
        arguments,
        received_unix_ms,
    };
    let mut stream = short_socket_name(&endpoint.socket)
        .and_then(|(_directory, name)| UnixStream::connect(name))
        .map_err(|e| format!("retained local-session unavailable: {e}"))?;
    serde_json::to_writer(&mut stream, &request).map_err(|e| e.to_string())?;
    stream.shutdown(std::net::Shutdown::Write).map_err(|e| e.to_string())?;
    Ok(stream)
}

/// Client side, second half: the job's answer from the stream of [`send_job`], when the job ends.
pub fn read_answer(mut stream: UnixStream) -> Result<Value, String> {
    let mut bytes = vec![];
    stream.read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    let response: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    response
        .get("ok")
        .cloned()
        .ok_or_else(|| response["error"].as_str().unwrap_or("local-session response invalid").to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::test_support::{FixturePolicy, scratch_root};

    /// A role whose local jobs echo their arguments and refuse the action "refuse".
    struct EchoRole {
        endpoint: Option<LocalSessionEndpoint>,
        prepared: u32,
        log: std::sync::Arc<std::sync::Mutex<Vec<String>>>,
        detached: std::sync::Arc<std::sync::Mutex<u32>>,
    }

    impl EchoRole {
        fn new() -> Self {
            EchoRole { endpoint: None, prepared: 0, log: Default::default(), detached: Default::default() }
        }
    }

    impl SynthesisRole for EchoRole {
        type Policy = FixturePolicy;
        fn policy(&self) -> FixturePolicy {
            FixturePolicy::default()
        }
        async fn prepare(&mut self, _: &RunRequest, _: &Path) -> Result<Value, String> {
            self.prepared += 1;
            self.log.lock().unwrap().push("prepare".into());
            Ok(json!({"prepared":self.prepared,"endpoint":self.endpoint}))
        }
        async fn freeze(&mut self, _: &Path, _: &Path, _: &CandidateSubmission) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn evaluate(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn qualify(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn close(&mut self, trials: &[Trial], _: &[QualificationAttempt]) -> Result<Value, String> {
            Ok(json!({"trials":trials.len()}))
        }
    }

    impl LocalJobs for EchoRole {
        fn attach_local_session(&mut self, endpoint: &LocalSessionEndpoint) {
            self.endpoint = Some(endpoint.clone());
        }
        async fn run_local_job(&mut self, evidence: &Path, action: &str, arguments: Value, job: JobTicket) -> Result<Value, String> {
            if action == "refuse" {
                return Err("missing_input: fixture refusal".into());
            }
            Ok(json!({"status":"completed","job_id":job.id,"action":action,"arguments":arguments,"evidence":evidence,"received":job.received_unix_ms}))
        }

        /// `sleep` runs detached for its `ms`, `hold` runs here for its `ms` (a job of the owner thread), `busy` is busy
        /// while a `sleep` runs; every job's start and end is logged.
        fn start_local_job(&mut self, runtime: &tokio::runtime::Runtime, evidence: &Path, action: &str, arguments: Value, job: JobTicket) -> JobStart {
            let ms = arguments["ms"].as_u64().unwrap_or(0);
            let log = self.log.clone();
            match action {
                "sleep" => {
                    log.lock().unwrap().push(format!("start {}", job.id));
                    *self.detached.lock().unwrap() += 1;
                    let detached = self.detached.clone();
                    JobStart::Detached(Box::new(move || {
                        thread::sleep(Duration::from_millis(ms));
                        log.lock().unwrap().push(format!("end {}", job.id));
                        *detached.lock().unwrap() -= 1;
                        Ok(json!({"job_id":job.id}))
                    }))
                }
                "busy" if *self.detached.lock().unwrap() > 0 => JobStart::Busy,
                "hold" | "busy" => {
                    log.lock().unwrap().push(format!("start {}", job.id));
                    thread::sleep(Duration::from_millis(ms));
                    log.lock().unwrap().push(format!("end {}", job.id));
                    JobStart::Done(Ok(json!({"job_id":job.id})))
                }
                // A phased job: `ms` on a thread of its own, then its next part on the owner thread (which counts the
                // owner's prepared stages, so it reads the role's state), then `ms` again detached.
                "phased" => {
                    log.lock().unwrap().push(format!("start {}", job.id));
                    JobStart::Phased(Box::new(move || {
                        thread::sleep(Duration::from_millis(ms));
                        log.lock().unwrap().push(format!("handed back {}", job.id));
                        PhaseEnd::Resume(Box::new((job.id, ms)))
                    }))
                }
                _ => JobStart::Done(runtime.block_on(self.run_local_job(evidence, action, arguments, job))),
            }
        }

        fn resume_local_job(&mut self, _: &tokio::runtime::Runtime, resume: Box<dyn std::any::Any + Send>) -> JobStart {
            let (id, ms) = *resume.downcast::<(u64, u64)>().unwrap();
            let (log, prepared) = (self.log.clone(), self.prepared);
            log.lock().unwrap().push(format!("owner {id}"));
            JobStart::Detached(Box::new(move || {
                thread::sleep(Duration::from_millis(ms));
                log.lock().unwrap().push(format!("end {id}"));
                Ok(json!({"job_id":id,"prepared_seen_on_owner":prepared}))
            }))
        }
    }

    /// A phased job runs its long part beside the owner's next job, its next part on the owner thread (with the
    /// role's state), then its last part detached; its client gets one answer at the end; a stage waits for all of it.
    #[tokio::test]
    async fn a_phased_job_hands_back_to_the_owner_and_ends_with_one_answer() {
        let root = scratch_root("retained-role-phased");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        let role = EchoRole::new();
        let log = role.log.clone();
        let mut retained = RetainedRole::start(role, &root, &scratch_root("retained-role-phased-sockets")).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let endpoint: LocalSessionEndpoint = serde_json::from_value(retained.prepare(&request, &root).await.unwrap()["endpoint"].clone()).unwrap();
        log.lock().unwrap().clear();
        let phased = send_job(&endpoint, &evidence, "phased", json!({"ms":200}), None).unwrap();
        let hold = send_job(&endpoint, &evidence, "hold", json!({"ms":20}), None).unwrap();
        assert_eq!(read_answer(hold).unwrap()["job_id"], 2, "an owner job runs while the phased job's long part runs");
        retained.prepare(&request, &root).await.unwrap();
        assert_eq!(*log.lock().unwrap(), ["start 1", "start 2", "end 2", "handed back 1", "owner 1", "end 1", "prepare"], "the stage waits for every part");
        let answer = read_answer(phased).unwrap();
        assert_eq!((answer["job_id"].as_u64(), answer["prepared_seen_on_owner"].as_u64()), (Some(1), Some(1)), "{answer}");
    }

    /// Jobs sent at once: a detached job runs beside the owner's next job; a job busy on its folder
    /// starts once the detached job has ended, and a later job does not wait for it; a stage call waits for the detached
    /// jobs.
    #[tokio::test]
    async fn detached_jobs_run_beside_the_next_ones_and_busy_jobs_wait_for_them() {
        let root = scratch_root("retained-role-detached");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        let role = EchoRole::new();
        let log = role.log.clone();
        let mut retained = RetainedRole::start(role, &root, &scratch_root("retained-role-detached-sockets")).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let endpoint: LocalSessionEndpoint = serde_json::from_value(retained.prepare(&request, &root).await.unwrap()["endpoint"].clone()).unwrap();
        log.lock().unwrap().clear();
        let sent = [("sleep", 400), ("busy", 0), ("hold", 100)].map(|(action, ms)| send_job(&endpoint, &evidence, action, json!({"ms":ms}), None).unwrap());
        let answers: Vec<u64> = sent.into_iter().map(|stream| read_answer(stream).unwrap()["job_id"].as_u64().unwrap()).collect();
        assert_eq!(answers, [1, 2, 3]);
        assert_eq!(*log.lock().unwrap(), ["start 1", "start 3", "end 3", "end 1", "start 2", "end 2"]);
        log.lock().unwrap().clear();
        let detached = send_job(&endpoint, &evidence, "sleep", json!({"ms":300}), None).unwrap();
        while !log.lock().unwrap().contains(&"start 4".to_string()) {
            thread::sleep(Duration::from_millis(5));
        }
        retained.prepare(&request, &root).await.unwrap();
        assert_eq!(*log.lock().unwrap(), ["start 4", "end 4", "prepare"], "the stage waits for the detached job");
        read_answer(detached).unwrap();
    }

    /// A stage runs after every job sent before it (an author call may end while its jobs run): a detached job,
    /// a job busy on its folder (started only after the detached one) and an owner job sent before the stage all end
    /// before it; their answers stay readable.
    #[tokio::test]
    async fn a_stage_runs_after_every_job_sent_before_it() {
        let root = scratch_root("retained-role-drain");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        let role = EchoRole::new();
        let log = role.log.clone();
        let mut retained = RetainedRole::start(role, &root, &scratch_root("retained-role-drain-sockets")).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let endpoint: LocalSessionEndpoint = serde_json::from_value(retained.prepare(&request, &root).await.unwrap()["endpoint"].clone()).unwrap();
        log.lock().unwrap().clear();
        let sent = [("sleep", 300), ("busy", 0), ("hold", 50)].map(|(action, ms)| send_job(&endpoint, &evidence, action, json!({"ms":ms}), None).unwrap());
        retained.prepare(&request, &root).await.unwrap();
        let logged = log.lock().unwrap().clone();
        assert_eq!(logged.last().map(String::as_str), Some("prepare"), "{logged:?}");
        for job in 1..=3 {
            assert!(logged.contains(&format!("end {job}")), "job {job} ended before the stage: {logged:?}");
        }
        let answers: Vec<u64> = sent.into_iter().map(|stream| read_answer(stream).unwrap()["job_id"].as_u64().unwrap()).collect();
        assert_eq!(answers, [1, 2, 3]);
    }

    /// A role whose two jobs take the host's leases as a query session's `trial` (`verification: "not_run"`) and
    /// `verify` with modules do (`tools::bench` `trial_part`, `verus_part`; `tools::builds`), on one crate content and
    /// scratch lock files, the Verus runs replaced by sleeps: the trial's long part, in one gate, checks the source under
    /// the crate's build turn, then builds under the turn again, then takes a timing; the verify, in one gate, takes the
    /// turn and verifies (the source was checked by the trial).
    struct LeasedRole {
        endpoint: Option<LocalSessionEndpoint>,
        locks: crate::query::host_locks::HostLocks,
        builds: crate::tools::builds::BuildCaches,
        source_checked: std::sync::Arc<std::sync::atomic::AtomicBool>,
    }

    impl SynthesisRole for LeasedRole {
        type Policy = FixturePolicy;
        fn policy(&self) -> FixturePolicy {
            FixturePolicy::default()
        }
        async fn prepare(&mut self, _: &RunRequest, _: &Path) -> Result<Value, String> {
            Ok(json!({"endpoint":self.endpoint}))
        }
        async fn freeze(&mut self, _: &Path, _: &Path, _: &CandidateSubmission) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn evaluate(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn qualify(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn close(&mut self, _: &[Trial], _: &[QualificationAttempt]) -> Result<Value, String> {
            Ok(json!({}))
        }
    }

    impl LocalJobs for LeasedRole {
        fn attach_local_session(&mut self, endpoint: &LocalSessionEndpoint) {
            self.endpoint = Some(endpoint.clone());
        }
        async fn run_local_job(&mut self, _: &Path, _: &str, _: Value, _: JobTicket) -> Result<Value, String> {
            Err("not used".into())
        }
        fn start_local_job(&mut self, _: &tokio::runtime::Runtime, _: &Path, action: &str, _: Value, job: JobTicket) -> JobStart {
            use crate::query::host_locks::one_gate;
            let (locks, builds, checked) = (self.locks.clone(), self.builds.clone(), self.source_checked.clone());
            let crate_content: &'static [u8] = b"one crate content";
            let fail = |e: gendb_verification::admission::AdmissionError| e.to_string();
            match action {
                "trial" => JobStart::Detached(Box::new(move || {
                    one_gate(|| -> Result<(), String> {
                        {
                            let _turn = builds.turn(crate_content).map_err(fail)?;
                            let _check = locks.long_work()?;
                            thread::sleep(Duration::from_millis(400));
                            checked.store(true, std::sync::atomic::Ordering::SeqCst);
                        }
                        // Between the source check and the build (`BuildCaches::build`), another job may take the turn.
                        thread::sleep(Duration::from_millis(100));
                        let _turn = builds.turn(crate_content).map_err(fail)?;
                        let _build = locks.long_work()?;
                        thread::sleep(Duration::from_millis(100));
                        Ok(())
                    })?;
                    drop(locks.timing()?);
                    Ok(json!({"job_id":job.id,"action":"trial"}))
                })),
                "verify" => JobStart::Detached(Box::new(move || {
                    one_gate(|| -> Result<(), String> {
                        let _turn = builds.turn(crate_content).map_err(fail)?;
                        if !checked.load(std::sync::atomic::Ordering::SeqCst) {
                            return Err("the verify took the turn before the trial checked the source".into());
                        }
                        let _verify = locks.long_work()?;
                        thread::sleep(Duration::from_millis(100));
                        Ok(())
                    })?;
                    Ok(json!({"job_id":job.id,"action":"verify"}))
                })),
                _ => JobStart::Done(Err(format!("{action}: not a job of this role"))),
            }
        }
    }

    /// No deadlock at the level of a session: a `trial` with `verification: "not_run"` and a `verify`
    /// with modules of the same crate, sent to one session one after the other, while another session's timing takes
    /// cell after cell in its window. Both jobs end, and so does the timing.
    #[tokio::test]
    async fn two_jobs_on_one_crate_beside_a_timing_end() {
        use crate::query::host_locks::HostLocks;
        use std::sync::atomic::{AtomicBool, Ordering};
        let root = scratch_root("retained-role-deadlock");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        let role = LeasedRole { endpoint: None, locks: locks.clone(), builds: Default::default(), source_checked: Default::default() };
        let mut retained = RetainedRole::start(role, &root, &scratch_root("retained-role-deadlock-sockets")).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let endpoint: LocalSessionEndpoint = serde_json::from_value(retained.prepare(&request, &root).await.unwrap()["endpoint"].clone()).unwrap();
        // Another session's timings: windows of five cells, a cell every few milliseconds, as races take them.
        let stop = std::sync::Arc::new(AtomicBool::new(false));
        let timing = {
            let (locks, stop) = (locks.clone(), stop.clone());
            thread::spawn(move || {
                while !stop.load(Ordering::SeqCst) {
                    let window = locks.timing_window().unwrap();
                    for _ in 0..5 {
                        let cell = window.cell().unwrap();
                        thread::sleep(Duration::from_millis(20));
                        drop(cell);
                    }
                }
            })
        };
        let trial = send_job(&endpoint, &evidence, "trial", json!({}), None).unwrap();
        thread::sleep(Duration::from_millis(100));
        let verify = send_job(&endpoint, &evidence, "verify", json!({}), None).unwrap();
        let (answered, answers) = mpsc::channel();
        for stream in [trial, verify] {
            let answered = answered.clone();
            thread::spawn(move || answered.send(read_answer(stream)).unwrap());
        }
        let mut ended = vec![];
        for _ in 0..2 {
            match answers.recv_timeout(Duration::from_secs(20)) {
                Ok(answer) => ended.push(answer.unwrap()["action"].as_str().unwrap().to_string()),
                Err(_) => {
                    // A cycle: the owner would wait for its detached jobs forever; leave it.
                    std::mem::forget(retained);
                    panic!("a job did not end within 20 s (a cycle through the long-work lock); ended: {ended:?}");
                }
            }
        }
        ended.sort();
        assert_eq!(ended, ["trial", "verify"]);
        stop.store(true, Ordering::SeqCst);
        timing.join().unwrap();
        drop(retained);
    }

    /// A role whose jobs use case folders as a step session's do (`generalization::case_tools::BusyFolders`, `CaseUse`):
    /// `trial` reads its case on a thread of its own and times in a window (one cell of `ms`); `add` prepares its case on
    /// the owner thread (50 ms), then times it on a thread of its own, reading it; `retire` changes its case on the owner
    /// thread; `check` names no case and runs on the owner thread; `evaluate` (a stage) times in a window. Every start and
    /// end is logged.
    struct CaseJobsRole {
        endpoint: Option<LocalSessionEndpoint>,
        locks: crate::query::host_locks::HostLocks,
        busy: crate::generalization::case_tools::BusyFolders,
        log: std::sync::Arc<std::sync::Mutex<Vec<String>>>,
    }

    impl SynthesisRole for CaseJobsRole {
        type Policy = FixturePolicy;
        fn policy(&self) -> FixturePolicy {
            FixturePolicy::default()
        }
        async fn prepare(&mut self, _: &RunRequest, _: &Path) -> Result<Value, String> {
            Ok(json!({"endpoint":self.endpoint}))
        }
        async fn freeze(&mut self, _: &Path, _: &Path, _: &CandidateSubmission) -> Result<Value, String> {
            Err("not used".into())
        }
        /// The stage times one cell in a window (as a submission's evaluation does).
        async fn evaluate(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            let window = self.locks.timing_window()?;
            self.log.lock().unwrap().push("stage window".into());
            drop(window.cell()?);
            Ok(json!({}))
        }
        async fn qualify(&mut self, _: &Path, _: &Value) -> Result<Value, String> {
            Err("not used".into())
        }
        async fn close(&mut self, _: &[Trial], _: &[QualificationAttempt]) -> Result<Value, String> {
            Ok(json!({}))
        }
    }

    impl LocalJobs for CaseJobsRole {
        fn attach_local_session(&mut self, endpoint: &LocalSessionEndpoint) {
            self.endpoint = Some(endpoint.clone());
        }
        async fn run_local_job(&mut self, _: &Path, _: &str, _: Value, _: JobTicket) -> Result<Value, String> {
            Err("not used".into())
        }
        fn start_local_job(&mut self, _: &tokio::runtime::Runtime, _: &Path, action: &str, arguments: Value, job: JobTicket) -> JobStart {
            use crate::generalization::case_tools::CaseUse;
            let case = arguments["case"].as_str().map(PathBuf::from);
            let used = if action == "trial" { CaseUse::Read } else { CaseUse::Change };
            if let Some(case) = &case
                && self.busy.must_wait(case, job.id, used)
            {
                return JobStart::Busy;
            }
            let (locks, log, ms) = (self.locks.clone(), self.log.clone(), arguments["ms"].as_u64().unwrap_or(100));
            let name = arguments["job_name"].as_str().unwrap_or("-").to_string();
            let timed = move |log: &std::sync::Arc<std::sync::Mutex<Vec<String>>>, name: &str| -> Result<(), String> {
                let window = locks.timing_window()?;
                let cell = window.cell()?;
                thread::sleep(Duration::from_millis(ms));
                drop(cell);
                log.lock().unwrap().push(format!("end {name}"));
                Ok(())
            };
            match (action, case) {
                ("trial", Some(case)) => {
                    let reading = self.busy.take(&case, CaseUse::Read);
                    log.lock().unwrap().push(format!("start {name}"));
                    JobStart::Detached(Box::new(move || {
                        let _reading = reading;
                        timed(&log, &name)?;
                        Ok(json!({"job":name}))
                    }))
                }
                ("add", Some(case)) => {
                    log.lock().unwrap().push(format!("hold {name}"));
                    thread::sleep(Duration::from_millis(50));
                    let reading = self.busy.take(&case, CaseUse::Read);
                    JobStart::Detached(Box::new(move || {
                        let _reading = reading;
                        timed(&log, &name)?;
                        Ok(json!({"job":name}))
                    }))
                }
                ("retire" | "check", _) => {
                    log.lock().unwrap().push(format!("{action} {name}"));
                    JobStart::Done(Ok(json!({"job":name})))
                }
                _ => JobStart::Done(Err(format!("{action}: not a job of this role"))),
            }
        }
    }

    /// A baselines helper (another process, `baselines/duckdb_baselines.py`) that holds a timing window until the file
    /// `release` exists, after writing `held`.
    fn helper_window(locks: &crate::query::host_locks::HostLocks, held: &Path, release: &Path) -> std::process::Child {
        let barriers = serde_json::to_string(locks).unwrap();
        let script = format!("import json, os, sys, time\nsys.dont_write_bytecode = True\nsys.path.insert(0, {:?})\nimport duckdb_baselines as h\n\
with h.TimingWindow(json.loads({barriers:?})) as window:\n    open({:?}, 'w').write('held')\n    while not os.path.exists({:?}):\n        time.sleep(0.01)\n",
            concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines"), held.display().to_string(), release.display().to_string());
        std::process::Command::new("python3").args(["-I", "-c", &script]).spawn().unwrap()
    }

    fn until(what: &str, ready: impl Fn() -> bool) {
        let started = std::time::Instant::now();
        while !ready() {
            assert!(started.elapsed() < Duration::from_secs(20), "{what}");
            thread::sleep(Duration::from_millis(5));
        }
    }

    /// Jobs on one case: while another process (a baselines helper) holds the timing
    /// slot, two trials on one case both start and wait for the slot together (readers beside each other); `case_add`'s
    /// timing of another case does not hold back a later `check`; a `retire` of the trials' case waits for both trials;
    /// a trial sent after the retire starts after it (order on a case kept). Every job ends; the queues end empty.
    #[tokio::test]
    async fn jobs_on_one_case_read_beside_each_other_and_a_change_waits_for_them() {
        let root = scratch_root("retained-role-case-jobs");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        let locks = crate::query::host_locks::HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        let role = CaseJobsRole { endpoint: None, locks: locks.clone(), busy: Default::default(), log: Default::default() };
        let log = role.log.clone();
        let mut retained = RetainedRole::start(role, &root, &scratch_root("retained-role-case-jobs-sockets")).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let endpoint: LocalSessionEndpoint = serde_json::from_value(retained.prepare(&request, &root).await.unwrap()["endpoint"].clone()).unwrap();
        let (held, release) = (root.join("helper-held"), root.join("helper-release"));
        let mut helper = helper_window(&locks, &held, &release);
        until("the helper holds the timing slot", || held.exists());
        let (case_x, case_y) = (root.join("cases/x").display().to_string(), root.join("cases/y").display().to_string());
        let send = |action: &str, name: &str, case: Option<&str>| send_job(&endpoint, &evidence, action, json!({"job_name":name,"case":case,"ms":150}), None).unwrap();
        let sent = vec![send("trial", "t1", Some(&case_x)), send("trial", "t2", Some(&case_x)), send("add", "a1", Some(&case_y)), send("check", "c1", None),
            send("retire", "r1", Some(&case_x)), send("trial", "t3", Some(&case_x))];
        let logged = |entry: &str| log.lock().unwrap().iter().position(|e| e == entry);
        until("both trials on one case start while the slot is held", || logged("start t1").is_some() && logged("start t2").is_some());
        until("the check runs while the add's timing waits for the slot", || logged("check c1").is_some());
        assert!(logged("end a1").is_none() && logged("retire r1").is_none() && logged("start t3").is_none(), "{:?}", log.lock().unwrap());
        std::fs::write(&release, "").unwrap();
        assert!(helper.wait().unwrap().success());
        let answered: Vec<String> = sent.into_iter().map(|stream| read_answer(stream).unwrap()["job"].as_str().unwrap().to_string()).collect();
        assert_eq!(answered, ["t1", "t2", "a1", "c1", "r1", "t3"]);
        let at = |entry: &str| logged(entry).unwrap_or_else(|| panic!("{entry}: {:?}", log.lock().unwrap()));
        assert!(at("retire r1") > at("end t1") && at("retire r1") > at("end t2"), "the retire waits for the trials on its case: {:?}", log.lock().unwrap());
        assert!(at("start t3") > at("retire r1"), "a later trial on the case starts after the retire: {:?}", log.lock().unwrap());
        for lock in [locks.activity_lock.clone(), locks.long_work_lock(), locks.shell_lock()] {
            assert_eq!(std::fs::read_dir(crate::query::host_locks::queue(&lock)).map(|d| d.count()).unwrap_or(0), 0, "{}", lock.display());
        }
        drop(retained);
    }

    /// The timing slot at the level of a session (first come, first served by window, lock protocol 6): while the slot is
    /// held, another session's timing (a baselines helper's window, another process) asks, then this session's stage
    /// (`evaluate`, on the owner thread): when the slot is free, the helper's window runs first, and the stage's only
    /// after it (a stage does not go first).
    #[tokio::test]
    async fn a_stage_timing_takes_its_turn_after_another_sessions_earlier_timing() {
        let root = scratch_root("retained-role-stage-in-turn");
        records::create_dir(&root.join("calls/0001/local-jobs")).unwrap();
        let locks = crate::query::host_locks::HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        let role = CaseJobsRole { endpoint: None, locks: locks.clone(), busy: Default::default(), log: Default::default() };
        let log = role.log.clone();
        let retained = RetainedRole::start(role, &root, &scratch_root("retained-role-stage-in-turn-sockets")).unwrap();
        let held_here = locks.timing_window().unwrap();
        let (held, release) = (root.join("helper-held"), root.join("helper-release"));
        let mut helper = helper_window(&locks, &held, &release);
        let activity_queue = || std::fs::read_dir(crate::query::host_locks::queue(&locks.activity_lock)).map(|d| d.count()).unwrap_or(0);
        until("the helper's window queues", || activity_queue() == 1);
        let stage = {
            let mut retained_stage = retained;
            tokio::task::spawn_blocking(move || {
                let runtime = tokio::runtime::Builder::new_current_thread().build().unwrap();
                runtime.block_on(retained_stage.evaluate(Path::new("/"), &json!({}))).map(|_| retained_stage)
            })
        };
        until("the stage's window queues", || activity_queue() == 2);
        drop(held_here);
        until("the helper's window, asked first, runs first", || held.exists());
        thread::sleep(Duration::from_millis(300));
        assert!(!log.lock().unwrap().iter().any(|e| e == "stage window"), "the stage's window waits for the helper's");
        std::fs::write(&release, "").unwrap();
        assert!(helper.wait().unwrap().success());
        let retained = stage.await.unwrap().unwrap();
        assert!(log.lock().unwrap().iter().any(|e| e == "stage window"));
        assert_eq!(activity_queue(), 0);
        drop(retained);
    }

    #[test]
    fn restarted_controller_keeps_the_earlier_service_record() {
        let root = scratch_root("session-restart");
        records::create_dir(&root).unwrap();
        let first = service_record_path(&root);
        assert_eq!(first, root.join("service.json"));
        records::write_new_json(&first, &json!({"pid":1})).unwrap();
        let bytes = std::fs::read(&first).unwrap();
        let second = service_record_path(&root);
        assert_ne!(second, first);
        assert!(second.file_name().unwrap().to_str().unwrap().starts_with("service-restart-"));
        records::write_new_json(&second, &json!({"pid":2})).unwrap();
        assert_eq!(std::fs::read(&first).unwrap(), bytes);
    }

    /// Stage calls and author jobs reach the same retained role; refused and unauthorized jobs keep the owner alive.
    #[tokio::test]
    async fn one_owner_serves_stages_and_local_jobs() {
        let root = scratch_root("retained-role");
        let evidence = root.join("calls/0001/local-jobs");
        records::create_dir(&evidence).unwrap();
        // A socket directory deeper than `sun_path` holds (108 bytes) serves: bind and connect go through
        // `/proc/self/fd/<fd>/s` while the socket file stays at its real path.
        let sockets = scratch_root("sockets-deeper-than-a-unix-socket-path-may-be-because-sun-path-holds-only-108-bytes").join("sockets");
        assert!(sockets.join("00000000-0000-0000-0000-000000000000/s").as_os_str().len() > 108, "{}", sockets.display());
        let mut retained = RetainedRole::start(EchoRole::new(), &root, &sockets).unwrap();
        let request = RunRequest { format_version: 1, task: json!({}), limits: crate::controller::limits::tests::limits(), continue_from: None };
        let context = retained.prepare(&request, &root).await.unwrap();
        assert_eq!(context["prepared"], 1);
        let endpoint: LocalSessionEndpoint = serde_json::from_value(context["endpoint"].clone()).unwrap();
        use std::os::unix::fs::FileTypeExt;
        assert!(std::fs::metadata(&endpoint.socket).unwrap().file_type().is_socket(), "the socket is the file at the endpoint's real path");
        let echoed = forward_job(&endpoint, &evidence, "trial", json!({"workers":1})).unwrap();
        assert_eq!((echoed["job_id"].as_u64(), echoed["arguments"]["workers"].as_u64()), (Some(1), Some(1)));
        assert!(echoed["received"].as_u64().is_some(), "the client says when the call reached it");
        let refused = forward_job(&endpoint, &evidence, "refuse", json!({})).unwrap_err();
        assert!(refused.contains("fixture refusal"), "{refused}");
        assert!(evidence.canonicalize().unwrap().join("service-refused-0002.json").is_file());
        let mut wrong_token = endpoint.clone();
        wrong_token.token = "other".into();
        assert!(forward_job(&wrong_token, &evidence, "trial", json!({})).unwrap_err().contains("authorization refused"));
        assert!(forward_job(&endpoint, &root, "trial", json!({})).unwrap_err().contains("under this query's calls"));
        assert_eq!(retained.prepare(&request, &root).await.unwrap()["prepared"], 2, "the same role instance answers");
        drop(retained);
        let finished: Value = records::read_json(&root.join("local-session/service-finished.json")).unwrap();
        assert_eq!(finished["local_jobs"], 2, "only authorized jobs are counted");
        assert!(root.join("local-session/service.json").is_file());
    }
}
