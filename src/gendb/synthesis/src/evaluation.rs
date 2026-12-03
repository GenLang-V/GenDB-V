//! Timing and comparison of versions, for both synthesis modes and both kinds of code under test: the engine's
//! acceptance and the step of robust code synthesis (`generalization`) time and compare versions with this one module.
//!
//! Module map:
//! - [`cell`]: a cell (a statement at one binding and one worker count on one dataset), its state and its target;
//! - [`baselines`]: the saved DuckDB and Umbra baselines of a dataset and the faster baseline of a cell or a total;
//! - [`runner`]: one cell in one fresh child through a kind's [`runner::CellRunner`], its record read back, the host's
//!   load averages, and a version's cells timed alone;
//! - [`protocol`]: the evaluation plans (calls per cell; what the engine's development and final evaluations measure);
//! - [`race`]: two versions timed interleaved in one window (ABBA pairs under one timing lease, the skips, the
//!   re-timing of suspicious pairs), and the engine's scored report;
//! - [`quiet`]: the quiet-moment gate before each pair;
//! - [`noise`]: the noise interval of an A/A race and the classification of a comparison against it;
//! - [`score`]: the score `(F, G)` under the kind's aggregate (total or geometric), groups of datasets, the combined
//!   score of several workloads.
//!
//! Dependency rule: this module imports nothing of `query`, `engine` or `generalization`; a kind gives it a cell runner
//! and its cells' targets.
//!
//! Trust: host code, nothing proved. Every timed answer is checked by the kind's runner against saved answers; the
//! scores are arithmetic over recorded cells, never a performance claim.

pub mod baselines;
pub mod cell;
pub mod noise;
pub mod protocol;
pub mod quiet;
pub mod race;
pub mod runner;
pub mod score;
