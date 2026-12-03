//! The quiet-moment gate before each timing pair of an interleaved timing. The host may be shared with other services:
//! their load can rise during a race and push a side over the call limit on cells it otherwise finishes well within it.
//!
//! Before a pair's children run, [`QuietGate::wait`] waits until the host's **other load** is below
//! [`QuietGate::threshold`] ([`QUIET_LOAD_FRACTION`] of the CPUs this process may use: 16 on a 64-CPU host). The other
//! load is the number of runnable tasks now (`/proc/loadavg`'s fourth field, less the reader itself; a reading at or
//! above the threshold confirmed by their average over [`QUIET_SAMPLE`], [`other_load`]): between two pairs the race's
//! own children have ended, so they do not count. (The 1-minute load average would still hold the race's own last
//! calls: a race would wait minutes for the decay of its own 32- and 64-worker calls, at 1 to 4 runnable tasks.) It
//! reads it again every [`QUIET_POLL`] and waits at most [`QUIET_MAX_WAIT`]; then the pair is timed anyway and the
//! record says so ([`QuietWait::timed_out`]). The wait is recorded with the pair (`super::race::RacePair`) and counted
//! as a wait for the host (`query::time_ledger`); the load average read under the timing lease is recorded too.
//!
//! A caller that holds one timing window for the whole race (the step, `generalization::measurements`) waits inside the
//! window: no long work of GenDB runs then, and authors' shell commands still run (no cell is held). A caller without a
//! window (the engine's acceptance) waits while GenDB's long work runs, which then counts as load.
//!
//! The clock is a parameter ([`Clock`]), so the wait and its timeout are tested with a fake clock and fake loads.

use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};

/// The gate's threshold as a fraction of the CPUs: 16 load units on this 64-CPU host.
pub const QUIET_LOAD_FRACTION: f64 = 0.25;
/// The longest wait before a pair is timed anyway.
pub const QUIET_MAX_WAIT: Duration = Duration::from_secs(600);
/// How often the load is read again while waiting.
pub const QUIET_POLL: Duration = Duration::from_secs(15);
/// How long one reading of the other load samples the runnable tasks ([`other_load`]) when a reading is busy, and how often.
pub const QUIET_SAMPLE: Duration = Duration::from_secs(1);
const QUIET_SAMPLE_EVERY: Duration = Duration::from_millis(50);
/// What the gate measures, as its records name it.
pub const QUIET_MEASURE: &str = "runnable tasks of the host less the reader (/proc/loadavg field 4), a reading at or above the threshold confirmed by their average over 1 s";

/// The host's other load now (module documentation): the runnable tasks less the reader; a reading at or above
/// `threshold` is confirmed by their average over [`QUIET_SAMPLE`] (a momentary burst does not hold the pair), so a
/// quiet host costs one reading. `None` when `/proc/loadavg` is unreadable.
pub fn other_load(threshold: f64) -> Option<f64> {
    let read = || parse_runnable(&std::fs::read_to_string("/proc/loadavg").ok()?);
    let first = read()?;
    if first < threshold {
        return Some(first);
    }
    let samples = (QUIET_SAMPLE.as_millis() / QUIET_SAMPLE_EVERY.as_millis()).max(1) as u32;
    let mut sum = first;
    for _ in 1..samples {
        std::thread::sleep(QUIET_SAMPLE_EVERY);
        sum += read()?;
    }
    Some(sum / f64::from(samples))
}

/// The runnable tasks of a `/proc/loadavg` line (its fourth field `runnable/total`) less the reader itself.
pub fn parse_runnable(line: &str) -> Option<f64> {
    let running: f64 = line.split_whitespace().nth(3)?.split('/').next()?.parse().ok()?;
    Some((running - 1.0).max(0.0))
}

/// Time as the gate sees it: elapsed time since the gate started, and a sleep.
pub trait Clock {
    fn elapsed(&self) -> Duration;
    fn sleep(&self, duration: Duration);
}

/// The host's monotonic clock, started when made.
pub struct HostClock(Instant);

impl HostClock {
    pub fn start() -> Self {
        Self(Instant::now())
    }
}

impl Clock for HostClock {
    fn elapsed(&self) -> Duration {
        self.0.elapsed()
    }

    fn sleep(&self, duration: Duration) {
        std::thread::sleep(duration);
    }
}

/// The gate: wait until the 1-minute load average is below `threshold`, at most `max_wait`, reading it every `poll`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QuietGate {
    /// Load units (`/proc/loadavg`'s 1-minute field).
    pub threshold: f64,
    pub max_wait: Duration,
    pub poll: Duration,
}

/// One wait of the gate before one pair, as the race records it (older records name the readings `*_one_minute`: the
/// 1-minute load average).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct QuietWait {
    /// The gate's threshold (load units) and its longest wait in ms.
    #[serde(alias = "threshold_one_minute")]
    pub threshold: f64,
    pub max_wait_ms: u64,
    /// The reading at the first and at the last look (`None`: `/proc/loadavg` unreadable, no wait).
    #[serde(alias = "first_one_minute")]
    pub first: Option<f64>,
    #[serde(alias = "last_one_minute")]
    pub last: Option<f64>,
    /// Wall time spent waiting, in ms (0 when the host was quiet at once).
    pub waited_ms: u64,
    /// The host was not quiet within `max_wait_ms`: the pair was timed anyway.
    pub timed_out: bool,
    /// What was read ([`QUIET_MEASURE`]; absent in older records: the 1-minute load average).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub measure: Option<String>,
}

impl QuietGate {
    /// The gate of this host: [`QUIET_LOAD_FRACTION`] of the CPUs this process may use (`available_parallelism`, which
    /// respects the CPU affinity; 1 when unknown), [`QUIET_MAX_WAIT`], [`QUIET_POLL`].
    pub fn for_host() -> Self {
        let cpus = std::thread::available_parallelism().map_or(1, |n| n.get());
        Self { threshold: QUIET_LOAD_FRACTION * cpus as f64, max_wait: QUIET_MAX_WAIT, poll: QUIET_POLL }
    }

    /// Wait until `load()` reports a load below the threshold, or until `max_wait` has passed on `clock` (then
    /// `timed_out`). An unreadable load ends the wait at once (nothing to wait on; recorded).
    pub fn wait(&self, load: impl Fn() -> Option<f64>, clock: &impl Clock) -> QuietWait {
        let started = clock.elapsed();
        let mut record = QuietWait {
            threshold: self.threshold,
            max_wait_ms: self.max_wait.as_millis() as u64,
            first: None,
            last: None,
            waited_ms: 0,
            timed_out: false,
            measure: Some(QUIET_MEASURE.to_string()),
        };
        loop {
            let now = load();
            record.first = record.first.or(now);
            record.last = now;
            let waited = clock.elapsed().saturating_sub(started);
            record.waited_ms = waited.as_millis() as u64;
            match now {
                None => return record,
                Some(one_minute) if one_minute < self.threshold => return record,
                Some(_) if waited >= self.max_wait => {
                    record.timed_out = true;
                    return record;
                }
                Some(_) => clock.sleep(self.poll.min(self.max_wait - waited)),
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::cell::{Cell, RefCell};

    /// A clock that only moves when slept on.
    #[derive(Default)]
    pub(crate) struct FakeClock {
        now: Cell<Duration>,
        pub(crate) sleeps: RefCell<Vec<Duration>>,
    }

    impl Clock for FakeClock {
        fn elapsed(&self) -> Duration {
            self.now.get()
        }

        fn sleep(&self, duration: Duration) {
            self.sleeps.borrow_mut().push(duration);
            self.now.set(self.now.get() + duration);
        }
    }

    const GATE: QuietGate = QuietGate { threshold: 16.0, max_wait: Duration::from_secs(600), poll: Duration::from_secs(15) };

    /// Loads read in order from `values` (the last one repeats).
    fn loads(values: &[f64]) -> impl Fn() -> Option<f64> + '_ {
        let next = Cell::new(0usize);
        move || {
            let i = next.get().min(values.len() - 1);
            next.set(next.get() + 1);
            Some(values[i])
        }
    }

    /// The other load is the runnable tasks less the reader: a race's own calls that ended do not count, whatever the
    /// 1-minute average still holds (for example 1 to 4 runnable tasks at 1-minute averages up to 62).
    #[test]
    fn the_other_load_is_the_runnable_tasks_less_the_reader() {
        assert_eq!(parse_runnable("62.54 27.77 24.94 1/37379 13379"), Some(0.0));
        assert_eq!(parse_runnable("14.76 16.85 19.12 4/37402 523335"), Some(3.0));
        assert_eq!(parse_runnable("garbage"), None);
        assert!(other_load(1e9).is_some_and(|load| load >= 0.0), "one reading below the threshold");
        assert!(other_load(0.0).is_some_and(|load| load >= 0.0), "a reading at the threshold confirmed by the average");
    }

    /// The threshold is a quarter of the CPUs: 16 on a 64-CPU host.
    #[test]
    fn the_threshold_is_a_quarter_of_the_cpus() {
        let cpus = std::thread::available_parallelism().map_or(1, |n| n.get()) as f64;
        assert_eq!(QuietGate::for_host().threshold, cpus / 4.0);
        assert_eq!((QuietGate::for_host().max_wait, QuietGate::for_host().poll), (Duration::from_secs(600), Duration::from_secs(15)));
    }

    /// A quiet host is timed at once; a busy one is read every poll until the load drops below the threshold, and the
    /// wait is recorded.
    #[test]
    fn the_gate_waits_until_the_load_drops() {
        let clock = FakeClock::default();
        let quiet = GATE.wait(loads(&[8.0]), &clock);
        assert_eq!((quiet.waited_ms, quiet.timed_out, quiet.first, quiet.last), (0, false, Some(8.0), Some(8.0)));
        assert!(clock.sleeps.borrow().is_empty());
        let clock = FakeClock::default();
        let waited = GATE.wait(loads(&[21.0, 18.5, 16.0, 15.9]), &clock);
        assert_eq!((waited.waited_ms, waited.timed_out, waited.first, waited.last), (45_000, false, Some(21.0), Some(15.9)), "16.0 is not below 16");
        assert_eq!(*clock.sleeps.borrow(), [Duration::from_secs(15); 3]);
        assert_eq!(waited.threshold, 16.0);
        // A record of the 1-minute measure reads as before.
        let old: QuietWait = serde_json::from_value(serde_json::json!({"threshold_one_minute":16.0,"max_wait_ms":600000,"first_one_minute":26.4,"last_one_minute":14.76,"waited_ms":60000,"timed_out":false})).unwrap();
        assert_eq!((old.first, old.last, old.measure), (Some(26.4), Some(14.76), None));
    }

    /// A host that stays busy is timed anyway after the longest wait, which is never overshot; an unreadable load
    /// average does not wait.
    #[test]
    fn the_gate_times_out_after_ten_minutes() {
        let clock = FakeClock::default();
        let gate = QuietGate { poll: Duration::from_secs(70), ..GATE };
        let busy = gate.wait(loads(&[30.0]), &clock);
        assert_eq!((busy.waited_ms, busy.timed_out, busy.last, busy.max_wait_ms), (600_000, true, Some(30.0), 600_000));
        let sleeps = clock.sleeps.borrow();
        assert_eq!((sleeps.len(), *sleeps.last().unwrap()), (9, Duration::from_secs(40)), "8 polls of 70 s, then the 40 s left");
        let clock = FakeClock::default();
        let unreadable = GATE.wait(|| None, &clock);
        assert_eq!((unreadable.waited_ms, unreadable.timed_out, unreadable.first), (0, false, None));
    }
}
