//! Where one piece of work's wall time went, by kind, counted on the thread that does it: a local job's answer states
//! each kind apart (`tools::summary::time_line`), and the parts and the rest sum to the job's time.
//!
//! - **Waits for the host** ([`HostWait`]), each by the lock or queue it waited for: the timing window (the activity
//!   lock exclusively: the timings that hold it or asked before, `query::host_locks`), the long work that runs when the
//!   window's turn comes (the long-work lock exclusively, kept to the window's end: lock protocol 7), a timed cell inside
//!   the window (the shell lock exclusively: the shell commands that run or asked before), long work (the long-work lock
//!   shared: the timing windows that hold it or asked before; once per job's long part), a shell lease (the shell lock
//!   shared: the timed cells), the quiet-moment gate (`evaluation::quiet`: the host's other load) and the cases' Umbra
//!   store of this session (`workload_folder::case::admission`).
//! - **Work** ([`Work`]): Verus runs (`built`), case generators and data statistics (`generated`), data loads and
//!   captures (`loaded`), constraint tests (`tested`) and timing (`timed`: the time a timing window is held, less the
//!   waits for cells and for quiet inside it).
//!
//! - **The timing slot**: the whole time its timing windows were held
//!   ([`TimeLedger::slot_held`]: no other timing on the host ran meanwhile), and of it the time its timed cells were held
//!   ([`TimeLedger::cells_held`]: the children's query calls, from each child's start to the end of its calls). Both
//!   overlap the parts above (a window's time is its waits for cells and its timed work); they are shown apart.
//!
//! A helper process that took its own leases (the DuckDB and Umbra baselines of a case, the data tools) reports its
//! waits, phases and holds; the caller adds them ([`add_wait`], [`add_work`], [`add_slot`]). Every count is a measured wall time on one thread;
//! a job is sequential on its thread, so no two parts overlap and their sum is at most the job's time (the rest is the
//! job's own bookkeeping: freezing, records, answer checks outside a window).

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::time::{Duration, Instant};

/// What a piece of work waited for (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HostWait {
    TimingWindow,
    /// The long work that ran when a window's turn came (`host_locks::HostLocks::timing_window`).
    LongWorkBeforeWindow,
    Cell,
    LongWork,
    Shell,
    Quiet,
    UmbraStore,
}

impl HostWait {
    /// How an answer names the wait (what held the host meanwhile).
    pub fn words(self) -> &'static str {
        match self {
            HostWait::TimingWindow => "for a timing window (behind earlier timings)",
            HostWait::LongWorkBeforeWindow => "for long work that ran when its window's turn came",
            HostWait::Cell => "for timed cells (behind running shell commands)",
            HostWait::LongWork => "for long work to start (behind timing windows)",
            HostWait::Shell => "for the shell lock (behind a timed cell)",
            HostWait::Quiet => "for a quiet host (other load)",
            HostWait::UmbraStore => "for its Umbra store (another check in it)",
        }
    }
}

/// Work done (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Work {
    Built,
    Generated,
    Loaded,
    Tested,
    Timed,
}

impl Work {
    pub fn words(self) -> &'static str {
        match self {
            Work::Built => "built (Verus)",
            Work::Generated => "generated (case generator, statistics)",
            Work::Loaded => "loaded (DuckDB, Umbra, capture)",
            Work::Tested => "constraint tests",
            Work::Timed => "timed",
        }
    }
}

/// The times of one piece of work (module documentation).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct TimeLedger {
    /// Waits behind the session's own jobs once started (a Verus run of the same crate content, `tools::builds`).
    pub queued: Duration,
    pub waits: BTreeMap<HostWait, Duration>,
    pub work: BTreeMap<Work, Duration>,
    /// Timing windows taken (each also a lease of `timing()`), and the leases a helper reported.
    pub windows: u64,
    /// The timing windows' whole held time (module documentation, **The timing slot**).
    pub slot_held: Duration,
    /// The timed cells' held time inside them.
    pub cells_held: Duration,
}

impl TimeLedger {
    pub fn waited(&self) -> Duration {
        self.waits.values().sum()
    }

    pub fn worked(&self) -> Duration {
        self.work.values().sum()
    }

    /// Add `other`'s counts (the parts of one job done on two threads, one after the other).
    pub fn absorb(&mut self, other: &TimeLedger) {
        self.queued += other.queued;
        for (kind, d) in &other.waits {
            *self.waits.entry(*kind).or_default() += *d;
        }
        for (kind, d) in &other.work {
            *self.work.entry(*kind).or_default() += *d;
        }
        self.windows += other.windows;
        self.slot_held += other.slot_held;
        self.cells_held += other.cells_held;
    }

    /// The parts of `elapsed` (the job's time once started) and `queued` (before it started): every counted part, the
    /// job's waits behind its session's own jobs added to `queued`, and the rest of `elapsed` as `other` (a count above
    /// `elapsed` leaves no rest).
    pub fn view(&self, queued: Duration, elapsed: Duration) -> Value {
        let seconds = |d: Duration| (d.as_secs_f64() * 1000.0).round() / 1000.0;
        let other = elapsed.saturating_sub(self.waited() + self.worked() + self.queued);
        json!({"total_s":seconds(queued + elapsed),"queued_s":seconds(queued + self.queued),"elapsed_s":seconds(elapsed),"queued_inside_s":seconds(self.queued),
            "waits_s":self.waits.iter().map(|(k, d)| (serde_json::to_value(k).unwrap_or_default().as_str().unwrap_or_default().to_string(), json!(seconds(*d)))).collect::<serde_json::Map<_, _>>(),
            "work_s":self.work.iter().map(|(k, d)| (serde_json::to_value(k).unwrap_or_default().as_str().unwrap_or_default().to_string(), json!(seconds(*d)))).collect::<serde_json::Map<_, _>>(),
            "other_s":seconds(other),"timing_windows":self.windows,"slot_held_s":seconds(self.slot_held),"cells_held_s":seconds(self.cells_held),
            "meaning":"the job's wall time from its tool call: queued in the session behind its own jobs, then its waits for the host by lock, its work by kind, and the rest (freezing, records, answer checks); measured on the job's thread, no two parts overlap. slot_held_s: its timing windows' whole held time (no other timing ran meanwhile); cells_held_s: of it, its timed cells' (the children's query calls); both overlap the parts"})
    }

    /// A ledger from its record (`view`).
    pub fn from_view(view: &Value) -> (Self, Duration, Duration) {
        let duration = |v: &Value| Duration::from_secs_f64(v.as_f64().unwrap_or(0.0).max(0.0));
        let mut ledger = TimeLedger { windows: view["timing_windows"].as_u64().unwrap_or(0), slot_held: duration(&view["slot_held_s"]), cells_held: duration(&view["cells_held_s"]),
            ..TimeLedger::default() };
        for (name, d) in view["waits_s"].as_object().into_iter().flatten() {
            if let Ok(kind) = serde_json::from_value::<HostWait>(json!(name)) {
                ledger.waits.insert(kind, duration(d));
            }
        }
        for (name, d) in view["work_s"].as_object().into_iter().flatten() {
            if let Ok(kind) = serde_json::from_value::<Work>(json!(name)) {
                ledger.work.insert(kind, duration(d));
            }
        }
        ledger.queued = duration(&view["queued_inside_s"]);
        let queued = duration(&view["queued_s"]).saturating_sub(ledger.queued);
        (ledger, queued, duration(&view["elapsed_s"]))
    }
}

/// The thread's counts: the ledger, and the open timing windows (each with the waits inside it so far).
#[derive(Default)]
struct ThreadTimes {
    ledger: TimeLedger,
    /// Per open window: when it was taken and the waits counted inside it since.
    windows: Vec<(Instant, Duration)>,
}

thread_local! {
    static TIMES: RefCell<ThreadTimes> = RefCell::new(ThreadTimes::default());
}

/// Run `work` and return what it spent, by kind, on this thread (module documentation).
pub fn measure<T>(work: impl FnOnce() -> T) -> (T, TimeLedger) {
    let before = TIMES.with(|t| std::mem::take(&mut t.borrow_mut().ledger));
    let value = work();
    let spent = TIMES.with(|t| {
        let mut times = t.borrow_mut();
        let spent = std::mem::take(&mut times.ledger);
        times.ledger = before;
        times.ledger.absorb(&spent);
        spent
    });
    (value, spent)
}

/// Count `waited` for `kind` on this thread.
pub fn add_wait(kind: HostWait, waited: Duration) {
    TIMES.with(|t| {
        let mut times = t.borrow_mut();
        *times.ledger.waits.entry(kind).or_default() += waited;
        if let Some((_, inside)) = times.windows.last_mut() {
            *inside += waited;
        }
    });
}

/// Count `waited` behind the session's own jobs on this thread.
pub fn add_queued(waited: Duration) {
    TIMES.with(|t| t.borrow_mut().ledger.queued += waited);
}

/// Count `spent` of `kind` on this thread.
pub fn add_work(kind: Work, spent: Duration) {
    TIMES.with(|t| *t.borrow_mut().ledger.work.entry(kind).or_default() += spent);
}

/// Count `count` timing windows (or leases) that a helper process took.
pub fn add_windows(count: u64) {
    TIMES.with(|t| t.borrow_mut().ledger.windows += count);
}

/// Count a timed cell held on this thread for `held` (`host_locks`).
pub fn add_cell_held(held: Duration) {
    TIMES.with(|t| t.borrow_mut().ledger.cells_held += held);
}

/// Count the holds a helper process reported: its windows' whole held time and its timed cells' held time.
pub fn add_slot(slot_held: Duration, cells_held: Duration) {
    TIMES.with(|t| {
        let ledger = &mut t.borrow_mut().ledger;
        ledger.slot_held += slot_held;
        ledger.cells_held += cells_held;
    });
}

/// Run `run` and count its wall time as `kind`, less what is counted inside it (its waits for the host, its queue
/// and other work), so that no time counts twice.
pub fn work<T>(kind: Work, run: impl FnOnce() -> T) -> T {
    let counted = || TIMES.with(|t| {
        let ledger = &t.borrow().ledger;
        ledger.waited() + ledger.worked() + ledger.queued
    });
    let (started, before) = (Instant::now(), counted());
    let phase = super::job_status::working(kind);
    let value = run();
    drop(phase);
    let inside = counted().saturating_sub(before);
    add_work(kind, started.elapsed().saturating_sub(inside));
    value
}

/// A timing window held on this thread ([`window_opened`]): when dropped, its held time less the waits counted inside
/// it is `timed`, and its whole held time counts in the slot ([`TimeLedger::slot_held`]). The job's status shows it as
/// timing (`job_status`).
pub struct WindowHold {
    _phase: super::job_status::PhaseGuard,
    _not_send: std::marker::PhantomData<*const ()>,
}

/// A timing window was taken on this thread now.
pub fn window_opened() -> WindowHold {
    TIMES.with(|t| {
        let mut times = t.borrow_mut();
        times.ledger.windows += 1;
        times.windows.push((Instant::now(), Duration::ZERO));
    });
    WindowHold { _phase: super::job_status::enter(super::job_status::Phase::Timing), _not_send: std::marker::PhantomData }
}

impl Drop for WindowHold {
    fn drop(&mut self) {
        TIMES.with(|t| {
            let mut times = t.borrow_mut();
            if let Some((opened, inside)) = times.windows.pop() {
                let timed = opened.elapsed().saturating_sub(inside);
                *times.ledger.work.entry(Work::Timed).or_default() += timed;
                times.ledger.slot_held += opened.elapsed();
                // An enclosing window (none in practice) does not count this one's time again as its own.
                if let Some((_, outer)) = times.windows.last_mut() {
                    *outer += opened.elapsed();
                }
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The parts are counted on the thread that does the work; a wait inside a window is a wait, not timed; the rest of
    /// the elapsed time is `other`, and the parts and the rest sum to the job's time.
    #[test]
    fn the_parts_and_the_rest_sum_to_the_jobs_time() {
        let started = Instant::now();
        let ((), ledger) = measure(|| {
            std::thread::sleep(Duration::from_millis(30));
            add_wait(HostWait::LongWork, Duration::from_millis(30));
            work(Work::Built, || {
                std::thread::sleep(Duration::from_millis(40));
                // A wait inside a build is a wait, not build time.
                std::thread::sleep(Duration::from_millis(25));
                add_wait(HostWait::LongWork, Duration::from_millis(25));
            });
            let window = window_opened();
            std::thread::sleep(Duration::from_millis(15));
            add_wait(HostWait::Cell, Duration::from_millis(15));
            std::thread::sleep(Duration::from_millis(20));
            drop(window);
            std::thread::sleep(Duration::from_millis(10));
        });
        let elapsed = started.elapsed();
        assert_eq!(ledger.windows, 1);
        assert_eq!(ledger.waits[&HostWait::LongWork], Duration::from_millis(55));
        assert!(ledger.work[&Work::Built] >= Duration::from_millis(40) && ledger.work[&Work::Built] < Duration::from_millis(60), "{ledger:?}");
        // The window was held at least 35 ms, of which 15 ms are counted as the cell's wait.
        assert!(ledger.work[&Work::Timed] >= Duration::from_millis(20) && ledger.work[&Work::Timed] < Duration::from_millis(60), "{ledger:?}");
        let view = ledger.view(Duration::from_millis(500), elapsed);
        let parts: f64 = view["waits_s"].as_object().unwrap().values().chain(view["work_s"].as_object().unwrap().values()).map(|v| v.as_f64().unwrap()).sum::<f64>()
            + view["other_s"].as_f64().unwrap() + view["queued_s"].as_f64().unwrap();
        assert!((parts - view["total_s"].as_f64().unwrap()).abs() < 0.005, "{view}");
        let (read, queued, read_elapsed) = TimeLedger::from_view(&view);
        assert_eq!((read.windows, queued), (1, Duration::from_millis(500)));
        assert!(read_elapsed.as_secs_f64() > 0.0 && read.waits.len() == 2);
        // Nothing leaks into the next measurement on the same thread.
        let ((), none) = measure(|| ());
        assert_eq!(none, TimeLedger::default());
    }
}
