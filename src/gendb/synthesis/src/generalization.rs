//! The step of robust code synthesis (audit and generalization): one pipeline for both kinds of code under test.
//! Everything here is independent of the kind; a kind gives the step one small interface ([`subject::Subject`]) and its
//! facts as data.
//!
//! Stages of a step run, as this module runs them in a session of the kind's own author loop
//! (`controller::run`):
//! 1. **Open.** The request's `cases` and the kind's facts: the subject's view of the run's cases ([`case_set::CaseSet`]),
//!    opened by the kind (`subjects::template::open`, `subjects::engine::open`). E0 is the template kind's continuing
//!    session's incumbent (seeded, frozen, verified and measured on the given data by the kind's role), the engine
//!    kind's run root `v000` (admitted by the run's preparation). At the session's preparation, the given data's profile
//!    ([`profiles::given`], once per run).
//! 2. **Noise.** The selected version against itself in one window, an A/A race on every dataset of the score
//!    ([`measurements::measure_noise`]): E0 on the given data first; each new head again on every dataset when it
//!    replaces the head; the head on a case when the case is held.
//! 3. **Agent session.** The case tools ([`case_tools`]: `case_build`, `case_check`, `case_add`, `case_release`,
//!    `case_retire`, and `trial` / `profile` on a held case); on `case_add` E0 and the head are timed on the new case;
//!    every submission's report is read at its freeze ([`report`]) and every verified submission is raced against the
//!    head on the given data and on every held case ([`measurements`]); the noise-aware order decides whether it
//!    replaces the head, and success and the report stop the session ([`score`]).
//! 4. **Close.** The kind's role admits the selected version (the head; the engine kind admits each submission that
//!    replaces the head at its evaluation); the step's record `step.json` ([`records`]); once the session's summary is
//!    final, the readable records `REPORT.md` and `GENERALIZATION.md`, written from the JSON records
//!    (`output::generalization`).
//!
//! [`step_role::StepRole`] attaches these stages to the kind's role and [`step_role::StepPolicy`] to its policy, in every
//! session of a run with cases: the step (`generalize`), or initial synthesis with the case tools for the author's
//! information only.
//!
//! After the run, [`case_release`] (`gendb case release-assets`) releases the run's case assets and prepared data.
//!
//! Module map: [`subject`] (the kind interface, its facts, a version), [`case_set`] (the run's cases as a subject holds
//! them: registry, hold, count, retire, release, disk use), [`case_tools`], [`case_continue`] (a step session that counts
//! an earlier session's cases from its start), [`case_release`] (the release of a finished run's case assets),
//! [`measurements`] (the step's timings: races, a
//! version alone, the noise), [`score`] (the two-part score, the noise-aware order, success, stop), [`report`] (the
//! weakness report and its coverage record), [`profiles`] (the data profiles of the given data and of each case),
//! [`records`] (where the step's records are, the step record, the reader), `subjects::template` (the template kind,
//! both storage settings), `subjects::engine` (the engine kind).
//!
//! Dependency rule: this module imports `evaluation` (every timing and comparison), `controller`,
//! `workload_folder::case`, the shared tools bench and prompts, and a mode (`query`, `engine`, `workload`) only inside
//! `subjects/`, one mode each.
//!
//! Trust: host code, nothing proved. Every timed answer is checked against saved answers by the kind's cell runner;
//! robustness is measured on the agent's cases, not proved.

pub mod case_assets;
pub mod case_continue;
pub mod case_release;
pub mod case_set;
pub mod case_tools;
pub mod measurements;
pub mod profiles;
pub mod records;
pub mod report;
pub mod score;
pub mod step_role;
pub mod subject;

/// The kinds of code under test: each kind's [`subject::Subject`].
pub mod subjects {
    pub mod engine;
    pub mod template;
}

pub use step_role::{StepPolicy, StepRole};
