//! Parent side: run one request in a fresh child process and read its result. A limited job's child that the
//! watchdog stopped, or that died by a signal, is read as an unfinished result ([`spawn`]). Once read, the result file
//! is stored again under the record rule (`super::stored_answer`: each distinct answer once, in full only when small;
//! [`store_answers_once`]); the result returned keeps every answer for the caller's comparisons. A timed cell's child
//! runs under its caller's host lease from its start to the end of its calls only ([`spawn_leased`],
//! `super::calls_done`).
//!
//! The child runs under `timeout` as the leader of its own process group, owned by the controller's stop
//! (`process_stop`): the user's stop sends that group SIGTERM, and the kernel does when the controller dies (armed by
//! the worker's guard, `process_stop::guarded`: the child is started without a `fork` of the controller, whose page
//! tables grew with its memory); a child ended by the user's stop is never read as a result (the waiting thread
//! parks).

use super::calls_done::{CallsDonePipe, CallsLease, TakenLease};
use super::error::WorkerError;
use super::protocol::{UNFINISHED_EXIT_CODE, Unfinished, WorkerRequest, WorkerResult};
use super::stored_answer::{AnswerStorage, restore_answers_of_earlier_calls, stored_observations};
use gendb_storage::io::STORAGE_RESERVE_REFUSAL;
use serde::{Deserialize, Serialize};
use std::os::unix::process::CommandExt;
use std::path::Path;

/// The subcommand word of the worker executable: `<executable> worker REQUEST RESULT` (`gendb worker`, see
/// [`super::worker_main`]).
pub const WORKER_SUBCOMMAND: &str = "worker";

/// The environment variable of glibc's allocator settings.
pub const MALLOC_TUNABLES_ENV: &str = "GLIBC_TUNABLES";

/// The allocator setting of every worker child, unless the caller's own
/// environment sets `GLIBC_TUNABLES` (then that is passed on unchanged, also an empty value: the glibc defaults): glibc
/// keeps freed memory (trim threshold at its largest value: a free never returns heap memory to the kernel) and serves
/// every request below 32 MiB, the largest mmap threshold on 64-bit glibc, from its heaps (the threshold fixed there
/// instead of growing on frees; a request of 32 MiB or more is still mapped and unmapped by each allocation). With the
/// pool runtime's threads alive for the whole child, each keeps its glibc arena, so the hot calls of a cell reuse memory
/// that its warm call touched (no page faults, no `munmap`), as the baselines' servers keep theirs. Memory use: the
/// child's resident memory stays at its largest so far (the memory limit counts it, `watchdog`), never above what one
/// call needed at once plus the allocator's fragmentation. Recorded per child (`WorkerResult::malloc_tunables`).
pub const CHILD_MALLOC_TUNABLES: &str = "glibc.malloc.trim_threshold=18446744073709551615:glibc.malloc.mmap_threshold=33554432";

/// Evidence file names inside the run's work directory (unchanged from the earlier GenDB version).
const REQUEST_FILE: &str = "verus-run.request.json";
const RESULT_FILE: &str = "verus-run.result.json";
const STDERR_FILE: &str = "verus-run.stderr";

/// How a child ended without a result, exactly as the OS reported it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChildFailure {
    pub exit_code: Option<i32>,
    pub signal: Option<i32>,
    pub stderr: String,
}

impl ChildFailure {
    /// The caller's timeout ended the child: `timeout` exits 124 after SIGTERM, 137 after the SIGKILL that follows
    /// the 2-second grace period.
    pub fn timed_out(&self) -> bool {
        matches!(self.exit_code, Some(124 | 137))
    }

    /// The child refused a write at the storage free-space reserve (`gendb_storage::io::PartFilesWriter`): it exited
    /// 1 with that refusal as its last stderr line, as [`super::worker_main`] reports a refusal.
    pub fn stopped_at_storage_reserve(&self) -> bool {
        self.exit_code == Some(1)
            && self.stderr.trim_end().lines().last().is_some_and(|line| line.starts_with(STORAGE_RESERVE_REFUSAL))
    }
}

/// Write `request` into the fresh evidence directory `work`, run `<worker> worker REQUEST RESULT` there under
/// `timeout --kill-after=2s <timeout_seconds>s` (the caller's declared bound; `TMPDIR` = `work`), keep its stderr, and
/// read the result. A child that exits unsuccessfully is [`WorkerError::ChildFailed`]; request, result and stderr stay
/// in `work` as evidence. The result returned keeps every answer in full, each call with its answer digest; the result
/// file is stored again under the record rule ([`store_answers_once`]).
///
/// A limited request ([`WorkerRequest::is_limited`]) has two more outcomes, both `Ok` with
/// [`WorkerResult::unfinished`] set: exit status [`UNFINISHED_EXIT_CODE`] with the watchdog's result (the calls before
/// the stopped one and the stopped call); and a child ended by a signal ([`Unfinished::ChildFailure`]: no observation
/// survives). The caller's bound (`timeout`'s exit 124 or 137) stays a [`WorkerError::ChildFailed`] (the framework's
/// backstop, never a cell result), as do refusals and other exit statuses.
pub fn spawn(
    worker: &Path,
    work: &Path,
    request: &WorkerRequest,
    timeout_seconds: u64,
) -> Result<WorkerResult, WorkerError> {
    spawn_leased(worker, work, request, timeout_seconds, None)
}

/// [`spawn`] with the host lease `lease` held around the child's calls (`super::calls_done`): taken right before the
/// child starts, dropped when the child reports that its last call returned (or ends without reporting), so the child's
/// answer text and result file, this side's reading of it and the caller's comparison run without it. A lease that
/// cannot be taken is [`WorkerError::Lease`] (no child started). Without a lease, exactly [`spawn`].
pub fn spawn_leased(
    worker: &Path,
    work: &Path,
    request: &WorkerRequest,
    timeout_seconds: u64,
    lease: Option<&dyn CallsLease>,
) -> Result<WorkerResult, WorkerError> {
    use std::os::unix::process::ExitStatusExt;
    std::fs::create_dir_all(work).map_err(WorkerError::file(work))?;
    let request_path = work.join(REQUEST_FILE);
    let result_path = work.join(RESULT_FILE);
    let bytes = serde_json::to_vec_pretty(request).map_err(WorkerError::json(&request_path))?;
    std::fs::write(&request_path, bytes).map_err(WorkerError::file(&request_path))?;
    crate::process_stop::park_if_stopping();
    // The worker's guard becomes `timeout` (`process_stop::guarded`): no closure, so no fork of this process.
    let mut command = crate::process_stop::guarded(worker, libc::SIGTERM, "timeout");
    command
        .args(["--kill-after=2s", &format!("{timeout_seconds}s")])
        .arg(worker)
        .arg(WORKER_SUBCOMMAND)
        .arg(&request_path)
        .arg(&result_path)
        .env("TMPDIR", work)
        .env(MALLOC_TUNABLES_ENV, std::env::var_os(MALLOC_TUNABLES_ENV).unwrap_or_else(|| CHILD_MALLOC_TUNABLES.into()))
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .process_group(0);
    let pipe = match lease {
        Some(_) => {
            let mut pipe = CallsDonePipe::new().map_err(WorkerError::file(work))?;
            pipe.pass_to(&mut command);
            Some(pipe)
        }
        None => None,
    };
    let held = lease.map(TakenLease::take).transpose().map_err(WorkerError::Lease)?;
    let child = command.spawn().map_err(WorkerError::file(worker))?;
    // This process's copy of the calls-done pipe's write end leaves with the command (the pipe then ends with the child).
    drop(command);
    let owned = crate::process_stop::own_group(child.id(), libc::SIGTERM, "worker child (timeout's process group)");
    let output = match pipe {
        Some(pipe) => wait_releasing(child, pipe, held),
        None => child.wait_with_output(),
    };
    drop(owned);
    crate::process_stop::park_if_stopping();
    let output = output.map_err(WorkerError::file(worker))?;
    let stderr_path = work.join(STDERR_FILE);
    std::fs::write(&stderr_path, &output.stderr).map_err(WorkerError::file(&stderr_path))?;
    let failure = ChildFailure {
        exit_code: output.status.code(),
        signal: output.status.signal(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    };
    let stopped = request.is_limited() && failure.exit_code == Some(i32::from(UNFINISHED_EXIT_CODE));
    if request.is_limited() && failure.signal.is_some() {
        return Ok(child_failure_result(request, failure));
    }
    if !output.status.success() && !stopped {
        return Err(WorkerError::ChildFailed(failure));
    }
    let bytes = std::fs::read(&result_path).map_err(WorkerError::file(&result_path))?;
    let mut result: WorkerResult = serde_json::from_slice(&bytes).map_err(WorkerError::json(&result_path))?;
    drop(bytes);
    if stopped != result.unfinished.is_some() {
        return Err(WorkerError::Request("a stopped child writes an unfinished result, and only a stopped child does"));
    }
    restore_answers_of_earlier_calls(&mut result.observations, work)
        .map_err(|reason| WorkerError::Answer(crate::answer::AnswerError::Mismatch(format!("{}: {reason}", result_path.display()))))?;
    store_answers_once(work, &mut result, AnswerStorage::CURRENT)?;
    Ok(result)
}

/// The output of a leased child (`spawn_leased`): its stdout and stderr read on threads of their own (a child that
/// writes much to either never blocks), while this thread waits for the child's report that its calls ended, drops the
/// lease `held` there, and then waits for the child itself. The lease stays on this thread (its waits count here).
fn wait_releasing(mut child: std::process::Child, pipe: CallsDonePipe, held: Option<TakenLease<'_>>) -> std::io::Result<std::process::Output> {
    use std::io::Read;
    let read_all = |stream: Option<Box<dyn Read + Send>>| {
        let mut bytes = vec![];
        if let Some(mut stream) = stream {
            let _ = stream.read_to_end(&mut bytes);
        }
        bytes
    };
    let (stdout, stderr) = (child.stdout.take().map(|s| Box::new(s) as Box<dyn Read + Send>), child.stderr.take().map(|s| Box::new(s) as Box<dyn Read + Send>));
    std::thread::scope(|scope| {
        let stdout = scope.spawn(move || read_all(stdout));
        let stderr = scope.spawn(move || read_all(stderr));
        pipe.wait();
        drop(held);
        let status = child.wait();
        let (stdout, stderr) = (stdout.join().unwrap_or_default(), stderr.join().unwrap_or_default());
        Ok(std::process::Output { status: status?, stdout, stderr })
    })
}

/// The record rule `rule` (spawn: [`AnswerStorage::CURRENT`]) on `result`, just read from the result file of the evidence
/// directory `work` (`super::stored_answer::stored_observations`): every call with an answer gets its digest in
/// `result`, which keeps every answer in full, and the file is stored again with each distinct answer at most once and
/// in full only when its result wire is within the bound, naming the rule (`WorkerResult::answer_storage`). A result
/// without an answer (a build job) is left as the child wrote it. Written to a staged file, then renamed over the result
/// file.
pub(super) fn store_answers_once(work: &Path, result: &mut WorkerResult, rule: AnswerStorage) -> Result<(), WorkerError> {
    let Some(stored) = stored_observations(&mut result.observations, rule) else { return Ok(()) };
    result.answer_storage = Some(rule);
    let every_answer = std::mem::replace(&mut result.observations, stored);
    let bytes = serde_json::to_vec_pretty(result);
    result.observations = every_answer;
    let (result_path, staged) = (work.join(RESULT_FILE), work.join(format!("{RESULT_FILE}.stored")));
    let bytes = bytes.map_err(WorkerError::json(&staged))?;
    std::fs::write(&staged, bytes).map_err(WorkerError::file(&staged))?;
    std::fs::rename(&staged, &result_path).map_err(WorkerError::file(&result_path))
}

/// The result of a limited child that died by a signal before writing one: nothing observed, the failure as reported.
fn child_failure_result(request: &WorkerRequest, failure: ChildFailure) -> WorkerResult {
    WorkerResult {
        abi: request.abi,
        purpose: request.purpose,
        library: request.library.clone(),
        input_columns: 0,
        column_rows: vec![],
        bindings: request.bindings.clone(),
        observations: vec![],
        parts: None,
        storage_uses: vec![],
        echoes: vec![],
        unfinished: Some(Unfinished::ChildFailure(failure)),
        malloc_tunables: None,
        calling_thread: None,
        answer_storage: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, Mutex};
    use std::time::{Duration, Instant};

    /// A lease that records when it was dropped.
    struct Recorded(Arc<Mutex<Option<Instant>>>);

    impl Drop for Recorded {
        fn drop(&mut self) {
            *self.0.lock().unwrap() = Some(Instant::now());
        }
    }

    /// Run `script` in `sh` as a leased child (`wait_releasing`); returns its output, when the lease was dropped and
    /// when the child had ended.
    fn leased(script: &str) -> (std::process::Output, Instant, Instant) {
        let dropped = Arc::new(Mutex::new(None));
        let take = { let dropped = dropped.clone(); move || Ok::<_, String>(Recorded(dropped.clone())) };
        let lease = super::super::calls_done::LeaseFrom::new(&take);
        let mut pipe = CallsDonePipe::new().unwrap();
        let mut command = std::process::Command::new("sh");
        command.args(["-c", script]).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
        pipe.pass_to(&mut command);
        let held = Some(TakenLease::take(&lease).unwrap());
        let child = command.spawn().unwrap();
        drop(command);
        let output = wait_releasing(child, pipe, held).unwrap();
        let ended = Instant::now();
        let dropped = dropped.lock().unwrap().expect("the lease was dropped");
        (output, dropped, ended)
    }

    /// The lease is dropped when the child reports the end of its calls, not when it ends: the child's later work (here
    /// 400 ms and its output) runs without it; its stdout and stderr are read whole.
    #[test]
    fn a_leased_child_releases_its_lease_when_its_calls_end() {
        let (output, dropped, ended) = leased("printf d >&\"$GENDB_CALLS_DONE_FD\"; sleep 0.4; echo out; echo err >&2; exit 3");
        assert!(ended.duration_since(dropped) >= Duration::from_millis(300), "the lease was dropped {:?} before the child ended", ended.duration_since(dropped));
        assert_eq!((output.status.code(), output.stdout.as_slice(), output.stderr.as_slice()), (Some(3), &b"out\n"[..], &b"err\n"[..]));
    }

    /// A child that ends without reporting (a refusal, a crash) releases the lease by ending.
    #[test]
    fn a_child_that_never_reports_releases_its_lease_when_it_ends() {
        let started = Instant::now();
        let (output, dropped, _) = leased("sleep 0.3; exit 1");
        assert!(dropped.duration_since(started) >= Duration::from_millis(250), "{:?}", dropped.duration_since(started));
        assert_eq!(output.status.code(), Some(1));
    }
}
