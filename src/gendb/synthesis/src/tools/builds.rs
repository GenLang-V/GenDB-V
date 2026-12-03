//! A session's Verus runs over its frozen query crates and their results, shared by the session's jobs, which may run
//! at the same time (`controller::session`, a detached job beside the owner thread's job).
//!
//! Results by crate content (the source key of `query::candidate::FrozenCandidate`): the compiled libraries by build
//! mode, the whole-crate verifications that passed, and the source checks that passed. A crate content is built by one
//! job at a time ([`BuildCaches::turn`]): a job that asks while another job of the session runs Verus on the same content
//! waits for it (counted as queued in the session, `query::time_ledger`) and then reuses its result. Every run takes the
//! host's leases itself (`query::compile`).

use super::TrialVerification;
use super::bench::{FrozenQuery, UNVERIFIED_LABEL};
use crate::query::compile::{self, declared_functions_in_source, declared_items};
use crate::query::host_locks::{self, HostLocks};
use crate::query::time_ledger::{self, Work};
use gendb_registry::CrateKind;
use gendb_verification::admission::AdmissionError;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Instant;

#[derive(Default)]
struct BuildState {
    /// Compiled query libraries by (build mode, source key).
    libraries: BTreeMap<(TrialVerification, Vec<u8>), (PathBuf, Value)>,
    /// Whole-crate verifications that passed, by source key (a verify of identical content is not run again).
    verified: BTreeMap<Vec<u8>, Value>,
    /// Crate contents whose source check passed.
    sources_checked: BTreeSet<Vec<u8>>,
    /// Crate contents a job of the session runs Verus on now.
    building: BTreeSet<Vec<u8>>,
}

/// The session's builds (module documentation); clones share them.
#[derive(Clone, Default)]
pub struct BuildCaches {
    shared: Arc<(Mutex<BuildState>, Condvar)>,
}

/// The turn of one job to run Verus on one crate content ([`BuildCaches::turn`]); dropping it ends the turn.
pub struct BuildTurn {
    caches: BuildCaches,
    key: Vec<u8>,
}

impl Drop for BuildTurn {
    fn drop(&mut self) {
        self.caches.state().building.remove(&self.key);
        self.caches.shared.1.notify_all();
    }
}

impl BuildCaches {
    fn state(&self) -> MutexGuard<'_, BuildState> {
        self.shared.0.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Wait until no other job of the session runs Verus on the crate content `key`, then hold that turn (module
    /// documentation). A job that must wait first releases a long-work lock that only its gate keeps
    /// (`host_locks::release_before_waiting_for_another_job`): the job holding the turn may need a long-work ticket
    /// behind a timed cell, and that cell would wait for this job's lock (a deadlock). Waiting under a live long-work
    /// lease is refused (`tool_failure`).
    pub fn turn(&self, key: &[u8]) -> Result<BuildTurn, AdmissionError> {
        let asked = Instant::now();
        let mut state = self.state();
        if state.building.contains(key) {
            host_locks::release_before_waiting_for_another_job().map_err(AdmissionError::tool)?;
        }
        while state.building.contains(key) {
            state = self.shared.1.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
        state.building.insert(key.to_vec());
        drop(state);
        time_ledger::add_queued(asked.elapsed());
        Ok(BuildTurn { caches: self.clone(), key: key.to_vec() })
    }

    /// The compiled library of `key` in `mode`, when built in this session.
    pub fn library(&self, mode: TrialVerification, key: &[u8]) -> Option<(PathBuf, Value)> {
        self.state().libraries.get(&(mode, key.to_vec())).cloned()
    }

    /// The record of a passing whole-crate verification of `key` (a verify, or a whole-crate compile).
    pub fn verified(&self, key: &[u8]) -> Option<Value> {
        let state = self.state();
        state.verified.get(key).cloned().or_else(|| state.libraries.get(&(TrialVerification::WholeCrate, key.to_vec())).map(|(_, record)| record.clone()))
    }

    /// The source check of a frozen query crate before a Verus run (`compile::check_source`: rust_verify's front end
    /// with `--no-verify`, no code generation, as small work: no lease, one CPU; the job's Verus run then takes the
    /// long-work lease), so that a compile error is found before the Verus run and before any wait for the host; once
    /// per crate content in the session (evidence under `out`). The caller holds the content's turn.
    pub fn check_source(&self, locks: &HostLocks, frozen: &FrozenQuery, key: &[u8], out: &Path) -> Result<(), AdmissionError> {
        if self.state().sources_checked.contains(key) {
            return Ok(());
        }
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        time_ledger::work(Work::Built, || compile::check_source(locks, &krate, CrateKind::Query, &frozen.candidate.compiler, out))?;
        self.state().sources_checked.insert(key.to_vec());
        Ok(())
    }

    /// The whole-crate verify-and-compile run of a frozen query crate, reused for equal sources unless `fresh`:
    /// `(library, build record, reused)`. Takes the content's turn.
    pub fn compile(&self, locks: &HostLocks, frozen: &FrozenQuery, out: &Path, fresh: bool) -> Result<(PathBuf, Value, bool), AdmissionError> {
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        let key = frozen.candidate.source_key(&krate)?;
        let _turn = self.turn(&key)?;
        if !fresh && let Some((library, record)) = self.library(TrialVerification::WholeCrate, &key) {
            return Ok((library, record, true));
        }
        declared_functions_in_source(&frozen.candidate.agent_modules(), &krate, &frozen.manifest)?;
        let (run, library) = time_ledger::work(Work::Built, || compile::compile(locks, &krate, CrateKind::Query, &frozen.candidate.compiler, out))?;
        let items = declared_items(&frozen.candidate.agent_modules(), &krate, CrateKind::Query, run["stdout"].as_str().unwrap_or_default(), &frozen.manifest)?;
        let record = json!({"verification":run["verification"],"wall_ns":run["wall_ns"],"argv":run["argv"],"library":library,"items":items,"record":out.join("run.json"),
            "outcome":run["outcome"],"detail":run["detail"]});
        self.state().libraries.insert((TrialVerification::WholeCrate, key), (library.clone(), record.clone()));
        Ok((library, record, false))
    }

    /// The unverified diagnostic build (`rust_verify --no-verify`) of a frozen query crate, reused for equal sources
    /// within this mode only: `(library, build record, reused)`. No declared-item check (items are what verification
    /// reports); the record says `verification_not_run`. Takes the content's turn.
    pub fn compile_unverified(&self, locks: &HostLocks, frozen: &FrozenQuery, out: &Path) -> Result<(PathBuf, Value, bool), AdmissionError> {
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        let key = frozen.candidate.source_key(&krate)?;
        let _turn = self.turn(&key)?;
        if let Some((library, record)) = self.library(TrialVerification::NotRun, &key) {
            return Ok((library, record, true));
        }
        let (run, library) = time_ledger::work(Work::Built, || compile::compile_unverified(locks, &krate, CrateKind::Query, &frozen.candidate.compiler, out))?;
        let record = json!({"verification":UNVERIFIED_LABEL,"verus_summary":run["verification"],"wall_ns":run["wall_ns"],"argv":run["argv"],"library":library,
            "record":out.join("run.json"),"outcome":run["outcome"],"detail":run["detail"]});
        self.state().libraries.insert((TrialVerification::NotRun, key), (library.clone(), record.clone()));
        Ok((library, record, false))
    }

    /// A build in `mode` after the source check when the content has no build of that mode yet (the checks of a job's
    /// build): `(library, build record, reused)`.
    pub fn build(&self, locks: &HostLocks, frozen: &FrozenQuery, mode: TrialVerification, out: &Path, source_check: &Path) -> Result<(PathBuf, Value, bool), AdmissionError> {
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        let key = frozen.candidate.source_key(&krate)?;
        if self.library(mode, &key).is_none() {
            // A verified build's items are read in their sources first (`compile::declared_functions_in_source`).
            if mode == TrialVerification::WholeCrate {
                declared_functions_in_source(&frozen.candidate.agent_modules(), &krate, &frozen.manifest)?;
            }
            let _turn = self.turn(&key)?;
            self.check_source(locks, frozen, &key, source_check)?;
        }
        match mode {
            TrialVerification::WholeCrate => self.compile(locks, frozen, out, false),
            TrialVerification::NotRun => self.compile_unverified(locks, frozen, out),
        }
    }

    /// The whole-crate verification of a frozen query crate (no library) after its source check, not run again for a
    /// content verified whole before in this session: `(run record or the earlier record, reused)`. Takes the content's
    /// turn.
    pub fn verify(&self, locks: &HostLocks, frozen: &FrozenQuery, out: &Path, source_check: &Path) -> Result<(Value, bool), AdmissionError> {
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        let key = frozen.candidate.source_key(&krate)?;
        let _turn = self.turn(&key)?;
        if let Some(record) = self.verified(&key) {
            return Ok((record, true));
        }
        self.check_source(locks, frozen, &key, source_check)?;
        let run = time_ledger::work(Work::Built, || compile::verify(locks, &krate, CrateKind::Query, &frozen.candidate.compiler, out))?;
        self.state().verified.insert(key, json!({"verification":run["verification"],"record":out.join("run.json")}));
        Ok((run, false))
    }

    /// A module-scoped diagnostic verification after the source check (never evidence, never kept). Takes the content's
    /// turn.
    pub fn verify_modules(&self, locks: &HostLocks, frozen: &FrozenQuery, modules: &[String], out: &Path, source_check: &Path) -> Result<Value, AdmissionError> {
        let krate = frozen.candidate.crate_in(&frozen.frozen_dir);
        let key = frozen.candidate.source_key(&krate)?;
        let _turn = self.turn(&key)?;
        self.check_source(locks, frozen, &key, source_check)?;
        time_ledger::work(Work::Built, || compile::verify_modules(locks, &krate, CrateKind::Query, &frozen.candidate.compiler, modules, out))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// One job at a time runs Verus on one crate content: a job that asks during another's turn waits for it and counts
    /// the wait as queued; another content's turn does not wait.
    #[test]
    fn a_crate_content_is_built_by_one_job_at_a_time() {
        let caches = BuildCaches::default();
        let first = caches.turn(b"same").unwrap();
        let other = caches.clone();
        let waiter = std::thread::spawn(move || time_ledger::measure(|| drop(other.turn(b"same").unwrap())).1);
        let ((), free) = time_ledger::measure(|| drop(caches.turn(b"another").unwrap()));
        assert!(free.queued < Duration::from_millis(50), "{free:?}");
        std::thread::sleep(Duration::from_millis(150));
        drop(first);
        let waited = waiter.join().unwrap();
        assert!(waited.queued >= Duration::from_millis(100), "{waited:?}");
    }

    /// Scratch host locks of one test.
    fn scratch_locks(name: &str) -> (PathBuf, HostLocks) {
        let root = crate::controller::test_support::scratch_root(name);
        std::fs::create_dir_all(&root).unwrap();
        let locks = HostLocks { activity_lock: root.join("activity.lock"), build_lock: root.join("build.lock"), race_lock: root.join("race.lock") };
        (root, locks)
    }

    /// The number of tickets waiting in the long-work lock's queue.
    fn long_queue(locks: &HostLocks) -> usize {
        std::fs::read_dir(crate::query::host_locks::queue(&locks.long_work_lock())).map(|d| d.count()).unwrap_or(0)
    }

    /// Wait until `ready` holds, at most 10 s.
    fn until(ready: impl Fn() -> bool) -> bool {
        let started = std::time::Instant::now();
        while !ready() {
            if started.elapsed() > Duration::from_secs(10) {
                return false;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        true
    }

    /// The deadlock of the build turn and the long-work lock, replayed: job A (trial `t1-mg`) holds the long-work lock
    /// in its gate after its source check and asks for the build turn of the same crate content, which job B (verify
    /// `v1`) holds; B asks for the long-work lock behind a timed cell that asked meanwhile; the cell waits for A's
    /// lock. `cell` starts the cell's holder (a window and a cell, released at once) and returns a check that it has
    /// ended. Returns whether every party ended within 10 s.
    fn replay_lock_cycle(locks: &HostLocks, cell: impl FnOnce() -> Box<dyn Fn() -> bool>) -> Result<(), String> {
        use std::sync::mpsc::channel;
        let caches = BuildCaches::default();
        let (b_holds, b_held) = channel::<()>();
        let (go_b_send, go_b) = channel::<()>();
        let (b_done_send, b_done) = channel::<()>();
        let (b_caches, b_locks) = (caches.clone(), locks.clone());
        std::thread::spawn(move || {
            crate::query::host_locks::one_gate(|| {
                let _turn = b_caches.turn(b"same").unwrap();
                b_holds.send(()).unwrap();
                go_b.recv().unwrap();
                drop(b_locks.long_work().unwrap());
            });
            let _ = b_done_send.send(());
        });
        b_held.recv_timeout(Duration::from_secs(10)).map_err(|_| "B took no turn")?;
        let (a_holds, a_held) = channel::<()>();
        let (go_a_send, go_a) = channel::<()>();
        let (a_done_send, a_done) = channel::<()>();
        let (a_caches, a_locks) = (caches.clone(), locks.clone());
        std::thread::spawn(move || {
            crate::query::host_locks::one_gate(|| {
                drop(a_locks.long_work().unwrap());
                a_holds.send(()).unwrap();
                go_a.recv().unwrap();
                let _turn = a_caches.turn(b"same").unwrap();
                drop(a_locks.long_work().unwrap());
            });
            let _ = a_done_send.send(());
        });
        a_held.recv_timeout(Duration::from_secs(10)).map_err(|_| "A took no lease")?;
        let cell_ended = cell();
        if !until(|| long_queue(locks) == 1) {
            return Err("the cell did not queue for the long-work lock".into());
        }
        go_b_send.send(()).unwrap();
        if !until(|| long_queue(locks) == 2) {
            return Err("B did not queue behind the cell".into());
        }
        go_a_send.send(()).unwrap();
        let ended = |done: &std::sync::mpsc::Receiver<()>, who: &str| done.recv_timeout(Duration::from_secs(10)).map_err(|_| format!("{who} did not end within 10 s: a cycle"));
        ended(&a_done, "job A (holds the gate's lease, waits for B's build turn)")?;
        ended(&b_done, "job B (holds the turn, waits behind the cell)")?;
        if !until(|| cell_ended()) {
            return Err("the cell did not end".into());
        }
        Ok(())
    }

    /// The cycle with the cell in another thread of the process (the run's own timing).
    #[test]
    fn a_gate_and_a_build_turn_close_no_cycle_with_a_cell_of_this_process() {
        let (root, locks) = scratch_locks("builds-cycle-threads");
        let cell_locks = locks.clone();
        let outcome = replay_lock_cycle(&locks, move || {
            let ended = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
            let flag = ended.clone();
            std::thread::spawn(move || {
                drop(cell_locks.timing().unwrap());
                flag.store(true, std::sync::atomic::Ordering::SeqCst);
            });
            Box::new(move || ended.load(std::sync::atomic::Ordering::SeqCst))
        });
        assert_eq!(outcome, Ok(()));
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The cycle with the cell in another process: a baselines helper's timed block (`baselines/duckdb_baselines.py`
    /// `TimingWindow` and `Cell`, lock protocol 6), as a case check of another session takes it.
    #[test]
    fn a_gate_and_a_build_turn_close_no_cycle_with_a_cell_of_another_process() {
        let (root, locks) = scratch_locks("builds-cycle-processes");
        let barriers = serde_json::to_string(&locks).unwrap();
        let script = format!("import json, sys\nsys.dont_write_bytecode = True\nsys.path.insert(0, {:?})\nimport duckdb_baselines as h\n\
with h.TimingWindow(json.loads({barriers:?})) as window:\n    with window.cell():\n        pass\n", concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines"));
        let child = std::sync::Arc::new(std::sync::Mutex::new(None::<std::process::Child>));
        let started = child.clone();
        let outcome = replay_lock_cycle(&locks, move || {
            *started.lock().unwrap() = Some(std::process::Command::new("python3").args(["-I", "-c", &script]).spawn().unwrap());
            Box::new(move || started.lock().unwrap().as_mut().is_some_and(|c| c.try_wait().unwrap().is_some_and(|status| status.success())))
        });
        // A cell's process left waiting by a cycle is stopped and collected.
        if let Some(mut process) = child.lock().unwrap().take() {
            let _ = process.kill();
            let _ = process.wait();
        }
        assert_eq!(outcome, Ok(()));
        std::fs::remove_dir_all(&root).unwrap();
    }
}
