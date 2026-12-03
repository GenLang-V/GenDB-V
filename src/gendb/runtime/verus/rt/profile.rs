// FRAMEWORK FILE (TRUSTED): the per-call profile of the worker pool of `gendb_rt` (`runtime/verus/rt/profile.rs`).
// Performance only: nothing here changes what a task computes, which tasks run, where or when.
//
// Off unless the host turns it on (a profile run: the shim's `gendb_pool_profile`); off, each spawn, task and join pays
// one relaxed load of the flag. On, a call records one phase per `fork_join`: from a spawn while no closure was
// outstanding to the join that left none (`fork_join` spawns all its tasks, then joins all of them). Per phase: its start
// from the call's `begin_call`, its wall time, its tasks, the sum and the maximum of their run times, the delay from the
// first spawn to the first task's start, the pool threads that ran a task and the tasks the joining thread ran. The
// call's own time runs from `begin_call` to `end_call`, so the serial parts are the time between phases. A call records
// at most [`MAX_PHASES`] phases and counts the rest. The host reads the profile after the call (`take`).
// Cost when on: two clock reads and four atomic updates of one cache line per task, one lock per spawn and per join.

use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::Instant;

/// The most phases one call records; later phases are counted, not recorded.
pub const MAX_PHASES: usize = 1 << 16;

/// One phase of a profiled call (one `fork_join`). Times in ns.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Phase {
    /// From `begin_call` to the phase's first spawn.
    pub start_ns: u64,
    /// From the first spawn to the return of the join that left no closure outstanding.
    pub wall_ns: u64,
    pub tasks: u64,
    /// Sum and maximum of the closures' run times.
    pub task_ns: u64,
    pub task_max_ns: u64,
    /// From the first spawn to the first closure's start.
    pub first_start_ns: u64,
    /// Pool threads that ran a closure of the phase.
    pub pool_threads: u64,
    /// Closures that the joining thread ran.
    pub joiner_tasks: u64,
}

/// A profiled call: its phases in order, and how many were not recorded beyond [`MAX_PHASES`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CallProfile {
    /// From `begin_call` to `end_call`.
    pub call_ns: u64,
    pub phases: Vec<Phase>,
    pub phases_not_recorded: u64,
}

/// The open phase's task statistics, written by whichever thread ran a closure: one cache line for all four.
#[repr(align(128))]
#[derive(Default)]
struct TaskCounters {
    task_ns: AtomicU64,
    task_max_ns: AtomicU64,
    /// The earliest closure start, in ns from [`Profile::origin`].
    first_start: AtomicU64,
    /// Bit `k % 64`: pool thread `k` ran a closure.
    pool_threads: AtomicU64,
    joiner_tasks: AtomicU64,
}

#[derive(Default)]
struct Record {
    call_start: Option<Instant>,
    call: CallProfile,
    /// The open phase's first spawn and its closures so far.
    open: Option<(Instant, u64)>,
    /// Spawned minus joined.
    outstanding: u64,
}

/// The pool's profile of the current call.
pub struct Profile {
    on: AtomicBool,
    /// The origin of [`TaskCounters::first_start`].
    origin: Instant,
    record: Mutex<Record>,
    counters: TaskCounters,
}

/// The start of one profiled closure run.
pub struct TaskTimer(Instant);

impl Profile {
    pub fn new() -> Self {
        Profile { on: AtomicBool::new(false), origin: Instant::now(), record: Mutex::new(Record::default()), counters: TaskCounters::default() }
    }

    fn on(&self) -> bool {
        self.on.load(Ordering::Relaxed)
    }

    /// Record from the next call on, or no longer.
    pub fn set(&self, on: bool) {
        self.on.store(on, Ordering::Relaxed);
    }

    /// The last call's profile, leaving an empty one.
    pub fn take(&self) -> CallProfile {
        std::mem::take(&mut self.record().call)
    }

    fn record(&self) -> std::sync::MutexGuard<'_, Record> {
        // A panic while holding it would be a broken profile, never a wrong answer: keep what is there.
        self.record.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn since_origin(&self, at: Instant) -> u64 {
        at.duration_since(self.origin).as_nanos() as u64
    }

    pub fn begin_call(&self) {
        if self.on() {
            *self.record() = Record { call_start: Some(Instant::now()), ..Record::default() };
        }
    }

    pub fn end_call(&self) {
        if self.on() {
            let mut record = self.record();
            if let Some(start) = record.call_start {
                record.call.call_ns = start.elapsed().as_nanos() as u64;
            }
        }
    }

    /// A closure was spawned: the first while none is outstanding opens a phase.
    pub fn spawned(&self) {
        if !self.on() {
            return;
        }
        let mut record = self.record();
        if record.outstanding == 0 {
            record.open = Some((Instant::now(), 0));
            let c = &self.counters;
            for counter in [&c.task_ns, &c.task_max_ns, &c.pool_threads, &c.joiner_tasks] {
                counter.store(0, Ordering::Relaxed);
            }
            c.first_start.store(u64::MAX, Ordering::Relaxed);
        }
        record.outstanding += 1;
        if let Some((_, tasks)) = record.open.as_mut() {
            *tasks += 1;
        }
    }

    /// A closure starts on this thread (`Some` only when recording).
    pub fn task_starts(&self) -> Option<TaskTimer> {
        self.on().then(|| TaskTimer(Instant::now()))
    }

    /// The closure timed by `timer` returned, on pool thread `thread` (`None`: the joining thread).
    pub fn task_ended(&self, timer: &TaskTimer, thread: Option<usize>) {
        let ran = timer.0.elapsed().as_nanos() as u64;
        let c = &self.counters;
        c.task_ns.fetch_add(ran, Ordering::Relaxed);
        c.task_max_ns.fetch_max(ran, Ordering::Relaxed);
        c.first_start.fetch_min(self.since_origin(timer.0), Ordering::Relaxed);
        match thread {
            Some(index) => c.pool_threads.fetch_or(1u64 << (index % 64), Ordering::Relaxed),
            None => c.joiner_tasks.fetch_add(1, Ordering::Relaxed),
        };
    }

    /// A join returned: the one that leaves no closure outstanding closes the phase.
    pub fn joined(&self) {
        if !self.on() {
            return;
        }
        let end = Instant::now();
        let mut record = self.record();
        record.outstanding = record.outstanding.saturating_sub(1);
        if record.outstanding > 0 {
            return;
        }
        let (Some((start, tasks)), Some(call_start)) = (record.open.take(), record.call_start) else { return };
        if record.call.phases.len() >= MAX_PHASES {
            record.call.phases_not_recorded += 1;
            return;
        }
        let c = &self.counters;
        let phase = Phase {
            start_ns: start.duration_since(call_start).as_nanos() as u64,
            wall_ns: end.duration_since(start).as_nanos() as u64,
            tasks,
            task_ns: c.task_ns.load(Ordering::Relaxed),
            task_max_ns: c.task_max_ns.load(Ordering::Relaxed),
            first_start_ns: c.first_start.load(Ordering::Relaxed).saturating_sub(self.since_origin(start)),
            pool_threads: u64::from(c.pool_threads.load(Ordering::Relaxed).count_ones()),
            joiner_tasks: c.joiner_tasks.load(Ordering::Relaxed),
        };
        record.call.phases.push(phase);
    }
}

impl Default for Profile {
    fn default() -> Self {
        Profile::new()
    }
}
