//! The live status of one local job while it runs: what it does now, since when,
//! and, while it waits for the host, what it waits for and its place in that queue. The job's threads write it to
//! `<job>/status.json` at each change ([`attach`]); the author's tool client reads it for the answer of a job that has not
//! ended (`tools::mcp`: the call's "running" answer and `wait`'s "still running" answer, one line, [`line`]), and answers a
//! job's call at once when the job waits behind another timing ([`waits_behind_a_timing`]).
//!
//! What sets it, on the job's threads: its work by kind (`time_ledger::work`: a Verus build, a generator, a load, the
//! constraint tests), a timing window held (`host_locks::TimingWindow`: the children that took a timed cell so far, of
//! those the job planned, [`plan_children`]), and every wait in a host lock's queue (`host_locks`: the requests that go
//! before it and who they are, whether a holder runs, and who holds the lock since when: [`waiting_on`], lock protocol
//! 7; a wait's line names the lock, its holder and since when). Nothing here waits or takes
//! a lock; a thread with no job attached writes nothing. A failed write is ignored: the status is a view, the job's
//! record (`result.json`) is the authority, and its time line (`time_ledger`) the measurement.

use super::host_locks::{Holder, Named};
use super::time_ledger::{HostWait, Work};
use crate::controller::records::now_unix_ms;
use serde_json::{Value, json};
use std::cell::RefCell;
use std::path::{Path, PathBuf};

/// The status file in a job's directory.
pub const STATUS_FILE: &str = "status.json";

/// What the job does now (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Freezing, checks, records: no host wait, no measured work.
    Preparing,
    /// Work of one kind (`time_ledger::Work`), not a timing.
    Working(Work),
    /// A timing window held: its timed children run one after the other.
    Timing,
}

/// A wait in a host lock's queue (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Waiting {
    pub lock: HostWait,
    /// The requests in the queue that go before this one.
    pub ahead: usize,
    /// No request goes before it, and the lock's holder runs: it waits for that holder.
    pub holder_runs: bool,
}

/// Who holds the lock a job waits for, and who asked before it (`host_locks`, oldest first).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WaitingOn {
    pub holders: Vec<Named>,
    pub before: Vec<Named>,
}

/// One thread's view of the job it works for.
struct Attached {
    file: PathBuf,
    /// The job as a lock holder (its session, action and job folder: `host_locks::Holder`).
    holder: Holder,
    /// Who holds the lock it waits for now, and who asked before it.
    waiting_on: WaitingOn,
    /// The phases entered and not left, innermost last, each with when it began.
    phases: Vec<(Phase, u64)>,
    /// The wait now, with when it began (cleared once the lock is held).
    waiting: Option<(Waiting, u64)>,
    /// Timed children started in the window held now, and those the job planned there.
    children: u64,
    planned: Option<u64>,
    /// What the job does now in its own words, with when that began ([`detail`]; a case check's helpers).
    detail: Option<(String, u64)>,
}

thread_local! {
    static ATTACHED: RefCell<Option<Attached>> = const { RefCell::new(None) };
}

/// Run `work` on this thread for the job whose directory is `job` (its status file is written there); the thread's
/// earlier attachment, if any, is restored after.
pub fn attach<T>(job: &Path, work: impl FnOnce() -> T) -> T {
    let now = now_unix_ms();
    let attached = Attached { file: job.join(STATUS_FILE), holder: job_holder(job), waiting_on: WaitingOn::default(), phases: vec![(Phase::Preparing, now)], waiting: None, children: 0,
        planned: None, detail: None };
    let earlier = ATTACHED.with(|a| a.borrow_mut().replace(attached));
    write();
    struct Restore(Option<Attached>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let earlier = self.0.take();
            ATTACHED.with(|a| *a.borrow_mut() = earlier);
        }
    }
    let _restore = Restore(earlier);
    work()
}

/// The local job whose directory is `job` as a lock holder: its session (the folder `query-NNNN` above it, else the
/// folder above `calls`), its action (`request.json`) and its folder's name.
fn job_holder(job: &Path) -> Holder {
    let parts: Vec<String> = job.components().map(|c| c.as_os_str().to_string_lossy().to_string()).collect();
    let session = parts.iter().rev().find(|p| p.starts_with("query-")).cloned().or_else(|| {
        parts.iter().position(|p| p == "calls").and_then(|i| i.checked_sub(1)).map(|i| parts[i].clone())
    });
    let action = crate::controller::records::read_json::<Value>(&job.join("request.json")).ok().and_then(|r| r["action"].as_str().map(str::to_string));
    Holder { session: session.unwrap_or_default(), what: action.unwrap_or_else(|| "local job".into()), job: job.file_name().map(|n| n.to_string_lossy().to_string()) }
}

/// The job attached to this thread as a lock holder (`host_locks::this_holder`), when one is.
pub fn holder() -> Option<Holder> {
    ATTACHED.with(|a| a.borrow().as_ref().map(|a| a.holder.clone()))
}

/// Whether a job is attached to this thread (its waits are shown).
pub fn is_attached() -> bool {
    ATTACHED.with(|a| a.borrow().is_some())
}

/// Change the attached status (none: nothing) and write it.
fn change(update: impl FnOnce(&mut Attached)) {
    let changed = ATTACHED.with(|a| a.borrow_mut().as_mut().map(update).is_some());
    if changed {
        write();
    }
}

/// Write the attached status (module documentation: a failed write is ignored).
fn write() {
    let status = ATTACHED.with(|a| a.borrow().as_ref().map(|a| (a.file.clone(), view(a))));
    if let Some((file, status)) = status {
        let _ = crate::controller::records::write_json_atomic(&file, &status);
    }
}

fn phase_name(phase: Phase) -> Value {
    match phase {
        Phase::Preparing => json!("preparing"),
        Phase::Working(work) => json!(format!("working_{}", serde_json::to_value(work).ok().and_then(|w| w.as_str().map(str::to_string)).unwrap_or_default())),
        Phase::Timing => json!("timing"),
    }
}

fn view(attached: &Attached) -> Value {
    let (phase, since) = attached.phases.last().copied().unwrap_or((Phase::Preparing, 0));
    let named = |n: &Named| json!({"session":n.holder.session,"what":n.holder.what,"job":n.holder.job,"since_unix_ms":n.since_unix_ms});
    let waiting = attached.waiting.map(|(w, since)| {
        json!({"lock":w.lock,"ahead":w.ahead,"holder_runs":w.holder_runs,"since_unix_ms":since,
            "holders":attached.waiting_on.holders.iter().map(named).collect::<Vec<_>>(),"before":attached.waiting_on.before.iter().map(named).collect::<Vec<_>>()})
    });
    let (detail, detail_since) = attached.detail.clone().map_or((Value::Null, Value::Null), |(text, since)| (json!(text), json!(since)));
    json!({"format_version":1,"session":attached.holder.session,"phase":phase_name(phase),"since_unix_ms":since,"waiting":waiting,"children":attached.children,"planned_children":attached.planned,
        "detail":detail,"detail_since_unix_ms":detail_since,"updated_unix_ms":now_unix_ms(),
        "meaning":"what this job does while it runs (once its result.json exists, it has ended): its phase since when, and a wait in a host lock's queue with the requests that go before it; GenDB rewrites it at each change"})
}

/// A phase entered ([`enter`]); dropping it leaves the phase.
pub struct PhaseGuard {
    entered: bool,
}

/// Enter `phase` on this thread's job until the guard is dropped.
pub fn enter(phase: Phase) -> PhaseGuard {
    let mut entered = false;
    change(|a| {
        a.phases.push((phase, now_unix_ms()));
        if phase == Phase::Timing {
            a.children = 0;
            a.planned = a.planned.take();
        }
        entered = true;
    });
    PhaseGuard { entered }
}

impl Drop for PhaseGuard {
    fn drop(&mut self) {
        if self.entered {
            change(|a| {
                if let Some((Phase::Timing, _)) = a.phases.pop() {
                    a.planned = None;
                }
            });
        }
    }
}

/// The job plans `children` timed children in its next timing window (the line names "child k of n").
pub fn plan_children(children: u64) {
    change(|a| a.planned = Some(children));
}

/// A timed child took its cell in the window held now.
pub fn child_started() {
    change(|a| a.children += 1);
}

/// This thread's job waits in a host lock's queue as `waiting` describes (a change of its place is written).
pub fn waiting(waiting: Waiting) {
    waiting_on(waiting, WaitingOn::default());
}

/// [`waiting`], with who holds the lock and who asked before it (`host_locks`).
pub fn waiting_on(waiting: Waiting, on: WaitingOn) {
    change(|a| {
        let since = a.waiting.filter(|(w, _)| w.lock == waiting.lock).map_or_else(now_unix_ms, |(_, since)| since);
        a.waiting = Some((waiting, since));
        a.waiting_on = on;
    });
}

/// What this thread's job does now, in words the status line shows (none: its phase's words). A case check sets it from
/// its helpers' own status files (`workload_folder::case::admission`): which engine loads, answers or times.
pub fn detail(text: Option<String>) {
    change(|a| {
        a.detail = match (text, a.detail.take()) {
            (Some(text), Some((same, since))) if same == text => Some((same, since)),
            (Some(text), _) => Some((text, now_unix_ms())),
            (None, _) => None,
        }
    });
}

/// This thread's job holds the lock it waited for.
pub fn waited() {
    let waits = ATTACHED.with(|a| a.borrow().as_ref().is_some_and(|a| a.waiting.is_some()));
    if waits {
        change(|a| {
            a.waiting = None;
            a.waiting_on = WaitingOn::default();
        });
    }
}

/// Whether a job's status (`status.json`) shows it waiting behind another timing: in the queue of the timing window with a
/// request before it, or for the window that runs; at its window's turn for the long work that runs then; or, as long
/// work, behind a timing window (lock protocol 7: long work waits for the window that runs). Such a job does not end
/// within a model turn (such waits commonly last minutes): its call is answered at once (`tools::mcp`).
pub fn waits_behind_a_timing(status: &Value) -> bool {
    let waiting = &status["waiting"];
    let behind = waiting["ahead"].as_u64().unwrap_or(0) > 0 || waiting["holder_runs"] == true;
    [json!(HostWait::TimingWindow), json!(HostWait::LongWorkBeforeWindow), json!(HostWait::LongWork)].contains(&waiting["lock"]) && behind
}

/// How the waiting job of `own_session` names a lock's holder or an earlier request `named` (a status record's entry):
/// its own session's work as "your <what>", another session's as "another session's <what>", and work of no session
/// by its own words.
fn named_words(named: &Value, own_session: &str) -> String {
    let (session, what) = (named["session"].as_str().unwrap_or_default(), named["what"].as_str().unwrap_or("work"));
    match session {
        "" => what.to_string(),
        s if s == own_session => match named["job"].as_str() {
            Some(job) => format!("your {what} {job}"),
            None => format!("your {what}"),
        },
        _ => format!("another session's {what}"),
    }
}

/// The holders of a wait (`status.json` `waiting.holders`) as words: who holds the lock, each with how long, at most
/// three named.
fn holders_words(holders: &[Value], own_session: &str, now_ms: u64) -> String {
    let shown: Vec<String> = holders
        .iter()
        .take(3)
        .map(|h| match h["since_unix_ms"].as_u64() {
            Some(since) if since > 0 => format!("{} (for {})", named_words(h, own_session), minutes(now_ms.saturating_sub(since))),
            _ => named_words(h, own_session),
        })
        .collect();
    let more = holders.len().saturating_sub(3);
    let more = if more > 0 { format!(" and {more} more") } else { String::new() };
    format!("{}{more}", shown.join(", "))
}

/// A duration in whole minutes and seconds (`7 min 40 s`, `41 s`).
pub fn minutes(ms: u64) -> String {
    let seconds = ms / 1000;
    if seconds >= 60 { format!("{} min {} s", seconds / 60, seconds % 60) } else { format!("{seconds} s") }
}

/// The status line of a job that has not ended (module documentation), at `now_ms`: what it does now and for how long;
/// a wait names what it waits for and its place in that queue.
pub fn line(status: &Value, now_ms: u64) -> String {
    let since = |field: &Value| minutes(now_ms.saturating_sub(field.as_u64().unwrap_or(now_ms)));
    let waiting = &status["waiting"];
    if waiting.is_object() {
        let ahead = waiting["ahead"].as_u64().unwrap_or(0);
        let lock: Option<HostWait> = serde_json::from_value(waiting["lock"].clone()).ok();
        let what = match lock {
            Some(HostWait::TimingWindow) => "the host's timing slot (one timing at a time)",
            Some(HostWait::LongWorkBeforeWindow) => "the long work that runs since before its window's turn on the host's timing slot (later long work waits for the window)",
            Some(HostWait::Cell) => "a timed cell in its window (behind shell commands that run or asked first)",
            Some(HostWait::LongWork) => "long work to start (behind the timing window that runs or asked first)",
            Some(HostWait::Shell) => "the shell lock (behind a timed cell)",
            Some(HostWait::Quiet) => "a quiet host",
            Some(HostWait::UmbraStore) => "its Umbra store (another check in it)",
            None => "the host",
        };
        let own = status["session"].as_str().unwrap_or_default();
        let empty = vec![];
        let (holders, before) = (waiting["holders"].as_array().unwrap_or(&empty), waiting["before"].as_array().unwrap_or(&empty));
        let held = if holders.is_empty() { String::new() } else { format!(": held by {}", holders_words(holders, own, now_ms)) };
        let place = match (ahead, waiting["holder_runs"] == true) {
            (0, true) if held.is_empty() => "; the one that holds it runs, then this one".to_string(),
            (0, true) => format!("; it runs, then this one{held}"),
            (0, false) => held.clone(),
            (n, _) => {
                let who: Vec<String> = before.iter().take(3).map(|b| named_words(b, own)).collect();
                let who = if who.is_empty() { String::new() } else { format!(" ({}{})", who.join(", "), if before.len() > 3 { ", ..." } else { "" }) };
                format!("; {n} request{} before it{who}, after the one that runs{held}", if n == 1 { "" } else { "s" })
            }
        };
        let doing = status["detail"].as_str().map(|d| format!(" ({d})")).unwrap_or_default();
        return format!("Now: waiting for {what} for {}{place}{doing}.", since(&waiting["since_unix_ms"]));
    }
    if let Some(detail) = status["detail"].as_str() {
        return format!("Now: {detail}, for {}.", since(&status["detail_since_unix_ms"]));
    }
    let phase = status["phase"].as_str().unwrap_or("preparing");
    let doing = match phase {
        "timing" => {
            let children = status["children"].as_u64().unwrap_or(0);
            match status["planned_children"].as_u64() {
                Some(planned) => format!("timing (its window holds the host's timing slot): child {children} of {planned}"),
                None => format!("timing (its window holds the host's timing slot): child {children}"),
            }
        }
        "working_built" => "building (Verus)".into(),
        "working_generated" => "generating (case generator, statistics)".into(),
        "working_loaded" => "loading (DuckDB, Umbra, capture)".into(),
        "working_tested" => "running constraint tests".into(),
        _ => "preparing (freezing, checks, records; no wait for the host)".into(),
    };
    format!("Now: {doing}, for {}.", since(&status["since_unix_ms"]))
}

/// Enter the phase of `work` (`time_ledger::work`).
pub fn working(work: Work) -> PhaseGuard {
    enter(Phase::Working(work))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The job's threads write what it does now: a phase with its start, a wait with its place in the queue (cleared once
    /// held), a window's children against its plan; a thread with no job writes nothing; the line reads each.
    #[test]
    fn a_job_says_what_it_does_now_and_where_it_waits() {
        let root = crate::controller::test_support::scratch_root("job-status");
        std::fs::create_dir_all(&root).unwrap();
        let read = || -> Value { crate::controller::records::read_json(&root.join(STATUS_FILE)).unwrap() };
        waiting(Waiting { lock: HostWait::TimingWindow, ahead: 9, holder_runs: false });
        assert!(!root.join(STATUS_FILE).exists(), "no job attached: nothing written");
        attach(&root, || {
            assert_eq!(read()["phase"], "preparing");
            let build = working(Work::Built);
            assert_eq!(read()["phase"], "working_built");
            drop(build);
            waiting(Waiting { lock: HostWait::TimingWindow, ahead: 2, holder_runs: false });
            let status = read();
            assert!(waits_behind_a_timing(&status), "{status}");
            let now = status["waiting"]["since_unix_ms"].as_u64().unwrap() + 372_000;
            assert_eq!(line(&status, now), "Now: waiting for the host's timing slot (one timing at a time) for 6 min 12 s; 2 requests before it, \
after the one that runs.");
            waiting(Waiting { lock: HostWait::TimingWindow, ahead: 0, holder_runs: true });
            assert!(waits_behind_a_timing(&read()));
            waited();
            plan_children(18);
            let window = enter(Phase::Timing);
            for _ in 0..5 {
                child_started();
            }
            let status = read();
            assert!(!waits_behind_a_timing(&status) && status["waiting"].is_null(), "{status}");
            assert_eq!(line(&status, status["since_unix_ms"].as_u64().unwrap() + 41_000), "Now: timing (its window holds the host's timing slot): child 5 of 18, for 41 s.");
            drop(window);
            assert_eq!(read()["phase"], "preparing");
            assert!(read()["planned_children"].is_null(), "a plan holds for one window");
        });
        // Lock protocol 7: long work waits for the timing window that runs, and a window's turn for the long work that
        // runs then: both are waits behind a timing (their calls are answered at once); a shell wait is not.
        assert!(waits_behind_a_timing(&json!({"waiting":{"lock":"long_work","ahead":1}})));
        assert!(waits_behind_a_timing(&json!({"waiting":{"lock":"long_work_before_window","ahead":0,"holder_runs":true}})));
        assert!(!waits_behind_a_timing(&json!({"waiting":{"lock":"shell","ahead":1}})));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A case check's words say what it does (loading DuckDB, waiting for Umbra's timing slot with its
    /// place), not "preparing … no wait"; without words, the phase's.
    #[test]
    fn a_case_check_says_which_engine_loads_or_waits() {
        let root = crate::controller::test_support::scratch_root("job-status-detail");
        std::fs::create_dir_all(&root).unwrap();
        let read = || -> Value { crate::controller::records::read_json(&root.join(STATUS_FILE)).unwrap() };
        attach(&root, || {
            detail(Some("loading the case into DuckDB".into()));
            let status = read();
            assert_eq!(line(&status, status["detail_since_unix_ms"].as_u64().unwrap() + 95_000), "Now: loading the case into DuckDB, for 1 min 35 s.");
            detail(Some("Umbra: to time its baselines (9 blocks)".into()));
            waiting(Waiting { lock: HostWait::TimingWindow, ahead: 3, holder_runs: false });
            let status = read();
            assert_eq!(line(&status, status["waiting"]["since_unix_ms"].as_u64().unwrap() + 61_000),
                "Now: waiting for the host's timing slot (one timing at a time) for 1 min 1 s; 3 requests before it, after the one that runs (Umbra: to time its baselines (9 blocks)).");
            waited();
            detail(None);
            let status = read();
            assert!(line(&status, status["since_unix_ms"].as_u64().unwrap()).starts_with("Now: preparing"), "{status}");
        });
        std::fs::remove_dir_all(&root).unwrap();
    }
}
