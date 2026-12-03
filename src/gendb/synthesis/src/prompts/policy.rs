//! The roles' decisions (`RolePolicy`): the author prompt of every call, the objective over the session's trials, and
//! the early stop of a correctness objective. [`VerifiedQueryPolicy`] decides for a query session,
//! [`StoragePolicy`] for the workload storage session.
//!
//! Every prompt is structured Markdown: the instruction sections of the session's kind that go into the prompt
//! (`prompts::assembly`), then the call's data (`prompts::data_sections`, rendered from the views prepared here): CURRENT
//! FACTS (the paths, the prepared context, the targets and every submission's official result), HANDOFF FROM EARLIER
//! CALLS (a fresh call: the record paths, the local trial log and the author's NOTES.md), LEDGER
//! (`LedgerState::author_view`) and LATEST FEEDBACK (the latest call and its evaluation). Everything else the author needs is a file mapped by
//! `files.author_contract`; nothing here is specific to a query or a dataset.

use super::assembly::{self, Kind, Subject};
use super::data_sections::{self, AuthorKind, DataViews};
use super::generalization::StepSections;
use crate::controller::benchmark_inputs::TargetSource;
use crate::controller::ledger::framework_failure;
use crate::controller::{PromptInput, RolePolicy, StopReason, Trial, qualification_order};
use gendb_verification::admission::bindings::CONCRETE_BINDING;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::Path;

/// `objective.kind` of the correctness objective: the first exact verified candidate is qualified and the run stops.
pub const CORRECTNESS_OBJECTIVE: &str = "verified_correctness";
/// `objective.kind` of the performance objective: every submission is measured until the submission guard.
pub const PERFORMANCE_OBJECTIVE: &str = "verified_performance";

/// `objective.kind` of the workload storage session: the first verified, built submission is admitted.
pub const STORAGE_OBJECTIVE: &str = "verified_storage";

/// The rule of the storage objective (context, brief and objective status).
pub const STORAGE_RULE: &str = "every submitted storage crate verifies whole with 0 errors (--no-cheating) against the fixed storage entry, its stored library builds its asset over the current prepared data with status Ok, and the checks of the run's validation policy pass (validation.json: under tests_and_references every tiny input of the statements that read its tables also builds; under formal_proofs nothing more); then every storage is admitted and the session stops";

/// How both roles are asked to treat stored data (prompts and contracts).
pub const STORAGE_CHOICE_TEXT: &str = "The stored organization of data is a first-class design choice: stored size, preparation (build) cost, read/decode cost and query execution cost trade off. Measure them with the tools (storage_build reports stored bytes, canonical column bytes and build time; trial/profile report per storage use the aggregate read requests, requested elements and requested bytes (counts, not a per-extent trace), the stored bytes and the child's device reads, and the query time), choose, and explain your choice briefly in the manifest's layout.choice and your submission's data_access_analysis. Reusing an admitted storage is a valid choice; nothing requires a new version, a particular layout or a weighting of these costs, and no performance win is promised. Storage bounds: the storage budget over all serving storage (CURRENT FACTS, Storage), the only hard limit, and the storage_policy (CURRENT FACTS, Storage; stored-data.json storage_policy); every build also keeps the filesystem's free-space reserve, a device protection and not a size limit (stored-data.json free_space_reserve)";

/// How a query author treats stored data under `fixed_flat` (contracts): the data is fixed, the data access is theirs.
pub const FIXED_FLAT_DATA_ACCESS_TEXT: &str = "The stored data is fixed and already prepared: one flat_<table> storage per table (storages.json), every column a plain typed array in source row order (storage_policy). You design, build and register no storage. Your choice is the runtime data access: which columns and row extents your readers request, in which order and at which worker count, and which transient structures (hash tables, sorted or partitioned copies, bitmaps, group tables) each call builds inside the timed call and discards. trial/profile report per storage use the aggregate read requests, requested elements and requested bytes (counts, not a per-extent trace), the stored bytes and the child's device reads, and the query time. Explain this design briefly in your submission's data_access_analysis. No particular access pattern is required and no performance win is promised";

/// Shared by both author roles: checks are repeated only when something changed or is still unresolved.
pub const CHECK_ECONOMY_TEXT: &str = "Check economy: once a check passes, repeat it only after a meaningful code or specification change, to diagnose a concrete failure, or to settle a check that is still unresolved; do not sweep solver settings (rlimit, seeds) or re-run passing proofs just to measure margin. Trials, repairs and the measurements your design or optimization needs are not limited by this";

/// Where reusable implementations come from (both roles' prompts and contract indexes).
pub const IMPLEMENTATION_PROVENANCE_TEXT: &str = "Reusable implementations are exactly the ones listed in the supplied admitted catalogs: the search index of all admitted code, proofs and general modules (files.search_index), files.library where your context names it (admitted query code, copied under prior-verus-code) and the contract's storages.json (admitted storages with their interfaces). An empty catalog means you write new code from the supplied specifications and APIs. Do not search old output runs, other libraries, scratch directories or repository history for earlier implementations. The SQLSpec library and proof helpers in your crates are always available";

/// The rule of the correctness objective (context, brief and objective status).
pub const CORRECTNESS_RULE: &str = "Verus checks the whole frozen crate with 0 errors and the compiled library meets the checks of the run's validation policy at every configured worker count (validation.json: tests_and_references compares exactly with independent references at every admission binding and runs the generated tiny cases; formal_proofs runs the benchmark bindings on the full data and requires agreement with the saved answers of other engines where given)";

/// How exact verified submissions of the execution-time objective are ranked (`query::evaluation` computes `score_ns`).
pub const SCORE_RULE: &str = "score_ns = the geometric mean of the exact hot medians on the given database (one sample of the valid databases, where GenDB measures) over the whole benchmark matrix: every benchmark binding at every configured worker count, each cell weighing equally (so every binding and every worker count weighs equally, and a given relative speedup counts the same at a fast and at a slow cell); lower is better; no score unless every cell was measured. A concrete statement has one benchmark binding";

pub const PERFORMANCE_RULE: &str = "every submission must first be an exact verified candidate (whole-crate Verus --no-cheating with 0 errors, then the checks of the run's validation policy at every configured worker count, validation.json; anything else is recorded and never promoted). The same submission is measured at every benchmark binding (a concrete statement's one binding, or the user's named bindings of a template: samples of the parameter domain, not the proof domain) and every configured worker count, on the given database (a sample of the valid databases, not the object of the optimization). Among exact verified submissions the lowest score_ns wins, where score_ns = the geometric mean of the exact hot medians over that whole matrix; one submission is selected for all cells (never a per-binding or per-worker-count winner). User-supplied runtime targets, per benchmark binding and worker count, are search guidance with their recorded provenance and timing scope, not a same-window comparison. The run continues until the user's submission or cost guard, or ends earlier by the user's early stop when one is set (early_stop, with its rule); the exact verified submission with the lowest score_ns is qualified and served, and its final hot runtime is measured again at every benchmark binding and worker count in timing windows of its own. A slower or failed submission is recorded and does not replace a faster one";

/// A user-supplied runtime target of the execution-time objective at one benchmark binding and worker count: search
/// guidance with its provenance, never a same-window comparison (no win over the system that produced it is claimed
/// from it).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimeTarget {
    /// The benchmark binding (by name) the target was measured at; absent for a concrete statement, whose one binding
    /// is `statement`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub binding: Option<String>,
    pub workers: usize,
    /// Hot median wall time, in nanoseconds, a candidate should beat at `workers`.
    pub median_ns: u64,
    /// Who measured what, where and when (system, host, data version, date).
    pub provenance: String,
    /// What the measured time includes and excludes (for example: one hot query call, output decoding excluded).
    pub timing_scope: String,
    /// The system whose measured time this target is (for example `ReferenceDB`, another synthesized engine), named in the prompt's goal and target
    /// table. Absent: the engine a GenDB baselines provenance names (`TargetSource`: the faster of DuckDB and Umbra), and
    /// the request keeps its identity.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub system: Option<String>,
}

impl RuntimeTarget {
    /// The benchmark binding the target is for.
    pub fn binding_name(&self) -> &str {
        self.binding.as_deref().unwrap_or(CONCRETE_BINDING)
    }

    /// Who set the target as the prompt names it: its `system`, else the setting engine of a GenDB baselines provenance,
    /// else `-`.
    pub fn set_by(&self) -> String {
        match &self.system {
            Some(system) => system.clone(),
            None => TargetSource::parse(&self.provenance).as_ref().map_or_else(|| "-".to_string(), TargetSource::setting_engine),
        }
    }
}

/// The one reference system every target names (`RuntimeTarget::system`), when all of them name the same one: the goal
/// then names that system instead of DuckDB and Umbra. `None` without targets, or when any target names none or another.
pub fn reference_system(targets: &[RuntimeTarget]) -> Option<&str> {
    let first = targets.first()?.system.as_deref()?;
    targets.iter().all(|t| t.system.as_deref() == Some(first)).then_some(first)
}

/// The user's optional early stop of the execution-time objective: the submission guard is a maximum, and the search
/// ends before the next author call once the submission the session would select (the first in
/// `qualification_order`: lowest score_ns) has, at every benchmark binding and configured worker count, an exact hot
/// median at least `min_speedup` times below that cell's runtime target (`median_ns * min_speedup <=
/// target.median_ns`). Tying the stop to the selected submission means the served candidate is the one that met the
/// threshold; a faster scoring submission that misses it at some cell keeps the search open. Medians of different
/// submissions never combine; the request must supply a target at every cell. Qualification, admission and
/// the final serve are unchanged: if the witness then fails qualification, the next submission in the same order is
/// qualified as usual, may not meet the threshold, and the stop is not undone (the summary records the witness and
/// every qualification attempt).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EarlyStop {
    /// The whole-number speedup over every target that ends the search (at least 1).
    pub min_speedup: u32,
}

impl EarlyStop {
    /// The rule as authors and records read it.
    pub fn rule(&self) -> String {
        format!(
            "the user's early stop: once the exact verified submission with the lowest score_ns (the one GenDB selects) has, at every benchmark binding and configured worker count, an official exact hot median at most 1/{n} of that cell's runtime target (at least {n}x faster than every target), no further candidate is requested, even below the submission guard; that submission is qualified, served and measured again as usual. Medians of different submissions do not combine, and a failed or unverified submission or a local trial never triggers it. When your own local verified trials already indicate this threshold at every benchmark binding and configured worker count, submit promptly for the official evaluation instead of polishing further in the same call",
            n = self.min_speedup
        )
    }
}

/// Which objective a prepared context declares (`objective.kind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Objective {
    Correctness,
    Performance,
}

impl Objective {
    pub fn of(context: &Value) -> Objective {
        if context["objective"]["kind"] == PERFORMANCE_OBJECTIVE { Objective::Performance } else { Objective::Correctness }
    }
}

/// The verified query role's policy. It holds no state: every decision is a function of the prepared context and
/// the ledger's trials.
#[derive(Clone, Copy, Debug, Default)]
pub struct VerifiedQueryPolicy;

impl RolePolicy for VerifiedQueryPolicy {
    fn author_prompt(&self, input: &PromptInput) -> String {
        author_prompt(input)
    }

    fn repair_revision(&self, evaluation: &Value) -> Option<&'static str> {
        framework_repair(evaluation)
    }

    fn submission_code(&self, frozen_dir: &Path, candidate: &Value, workspace: Option<&Path>) -> Value {
        crate::query::candidate::submission_code(frozen_dir, candidate, workspace)
    }

    fn objective_status(&self, context: &Value, trials: &[Trial]) -> Value {
        objective_status(context, trials)
    }

    /// The correctness objective needs one exact verified candidate; the execution-time objective stops early only by
    /// the user's `early_stop` rule. Each stops before the next author call.
    fn search_stop(&self, context: &Value, trials: &[Trial]) -> Option<StopReason> {
        match Objective::of(context) {
            Objective::Correctness => trials.iter().any(Trial::eligible).then_some(StopReason::FirstEligibleCandidate),
            Objective::Performance => early_stop_witness(context, trials).map(|_| StopReason::EarlyStopMinSpeedup),
        }
    }
}

/// Every submission's official result as the next call reads it: counted or not (a framework failure is not), the
/// status, the first line of its error, the score, an unchanged resubmission's original, and per benchmark cell of
/// `cells` the official exact median and whether it is at or below the early-stop bar (target / `factor`). A continuing
/// session's incumbent (iteration 0) also carries its provenance (`incumbent`), its directory and whether its
/// evaluation is a render-only stand-in (`render_only`).
pub fn submission_results(trials: &[Trial], cells: &[(String, u64)], targets: &[RuntimeTarget], factor: Option<u64>) -> Value {
    let results: Vec<Value> = trials
        .iter()
        .map(|trial| {
            let e = &trial.evaluation;
            let cells: Vec<Value> = cells
                .iter()
                .map(|(binding, workers)| {
                    let median = exact_median_meeting(trial, binding, *workers, |_| true);
                    let target = targets.iter().find(|t| t.binding_name() == binding && t.workers as u64 == *workers).map(|t| t.median_ns);
                    let met_bar = median.zip(target).zip(factor).map(|((m, t), f)| u128::from(m) * u128::from(f) <= u128::from(t));
                    json!({"binding":binding,"workers":workers,"median_ns":median,"met_bar":met_bar})
                })
                .collect();
            let mut result = json!({"iteration":trial.iteration,"counted":!trial.framework_failure(),"status":e["status"],"eligible":e["eligible"],
                "failure_class":e["failure_class"],"error_first_line":e["error"].as_str().map(|error| error.lines().next().unwrap_or_default()),
                "score_ns":e["score_ns"],"duplicate_of_iteration":e["duplicate_of_iteration"],"cells":cells});
            if trial.candidate.get("incumbent").is_some() {
                // The incumbent's proof and whether its answers agree in every measured cell (CURRENT FACTS, Incumbent).
                let measured = e["measurements"].as_array().filter(|m| !m.is_empty());
                result["verus"] = e["verus"].clone();
                result["answers_agree"] = json!(measured.map(|m| m.iter().all(|c| gendb_verification::admission::validation::checked_cell_status(&c["status"]))));
                // No measured cell compared with saved answers (`not_compared`: an evaluation without references, such as an
                // import's under `formal_proofs`): not a disagreement.
                result["answers_not_compared"] = json!(measured.is_some_and(|m| m.iter().all(|c| c["status"] == "not_compared")));
                // Why cells agree only partly: whose saved answer differs, and how (CURRENT FACTS, Incumbent).
                let cells: Vec<&Value> = e["real_data"]["cells"].as_array().into_iter().flatten().collect();
                result["answers_partly"] = json!(super::data_sections::partial_agreement(&cells));
                result["incumbent"] = trial.candidate["incumbent"].clone();
                result["directory"] = json!(trial.directory);
                result["render_only"] = json!(e.get(crate::controller::run::RENDER_ONLY_FIELD).is_some());
            }
            result
        })
        .collect();
    json!(results)
}

/// The complete prompt of one query author call.
pub fn author_prompt(input: &PromptInput) -> String {
    author_prompt_with(&VerifiedQueryPolicy, input, &StepSections::default())
}

/// The complete prompt of one query author call with the phase of `step` (`generalization::StepRole`; the default:
/// initial synthesis without cases): the kind's instruction sections that go into the prompt (`prompts::assembly`), then
/// the data sections; `decisions` gives the objective status the data sections show.
pub fn author_prompt_with(decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String {
    let context = input.context;
    let objective = Objective::of(context);
    let trials = evaluated_trials(input.feedback);
    let runtime_targets = runtime_targets(&context["runtime_targets"]);
    let factor = configured_early_stop(context).map(|stop| u64::from(stop.min_speedup.max(1)));
    let (targets, cells) = match objective {
        Objective::Performance => (json!({"cells":target_cells(&runtime_targets, factor),"early_stop_factor":factor}), benchmark_cells(context)),
        Objective::Correctness => (json!({"cells":[]}), vec![]),
    };
    let data = data_sections::render(&DataViews {
        author: AuthorKind::Query,
        context,
        targets: &targets,
        submissions: &submission_results(&trials, &cells, &runtime_targets, factor),
        objective: &decisions.objective_status(context, &trials),
        handoff: input.handoff,
        ledger: input.ledger,
        latest: &latest_delta(input.feedback, &trials),
    });
    let kind = Kind { phase: step.phase, ..Kind::of(context, Subject::Query) };
    format!("{}\n\n{data}", assembly::render(&kind).prompt_text())
}

/// The user's runtime targets recorded in a context (`runtime_targets`); none when absent.
fn runtime_targets(recorded: &Value) -> Vec<RuntimeTarget> {
    serde_json::from_value(recorded.clone()).unwrap_or_default()
}

/// Per runtime target, its cell as the prompt shows it: the target, the early-stop bar (target / `factor`), the engine
/// that set it and its provenance (`source` when GenDB's baselines form parses, else the text) and timing scope.
fn target_cells(targets: &[RuntimeTarget], factor: Option<u64>) -> Vec<Value> {
    targets
        .iter()
        .map(|t| {
            // A target that names its system is shown with its own provenance, never read as a baselines provenance.
            let source = if t.system.is_some() { None } else { TargetSource::parse(&t.provenance) };
            json!({"binding":t.binding_name(),"workers":t.workers,"target_ns":t.median_ns,"bar_ns":factor.map(|f| t.median_ns / f),
                "engine":t.set_by(),"system":t.system,
                "source":source.map(|s| json!({"file":s.file,"key":s.key,"remark":s.remark,
                    "engines":s.engine_ms.iter().map(|(engine, _)| engine.as_str()).collect::<Vec<_>>().join(" and ")})),
                "provenance":t.provenance,"timing_scope":t.timing_scope})
        })
        .collect()
}

/// The evaluated trials among the feedback events (serialized `Trial`s), the last record per iteration, in iteration
/// order. Call and local-job events are not trials.
pub(super) fn evaluated_trials(feedback: &[Value]) -> Vec<Trial> {
    let mut by_iteration = BTreeMap::new();
    for event in feedback.iter().filter(|event| event.get("evaluation").is_some_and(|e| !e.is_null())) {
        if let Ok(trial) = serde_json::from_value::<Trial>(event.clone()) {
            by_iteration.insert(trial.iteration, trial);
        }
    }
    by_iteration.into_values().collect()
}

/// The latest call's delta: the call, its outcome, its local jobs (with the session's so far) and, once evaluated, the
/// evaluation digest of its iteration; `incumbent` when the only event so far is a continuing session's incumbent. A call, its local jobs and its trial arrive as separate events of one iteration
/// (`controller::role::{call_event, local_jobs_event}`); the latest non-null value of each field is shown.
pub(super) fn latest_delta(feedback: &[Value], trials: &[Trial]) -> Value {
    let Some(last) = feedback.last() else { return Value::Null };
    let iteration = &last["iteration"];
    let latest = |field: &str| {
        feedback.iter().rev().filter(|event| &event["iteration"] == iteration).map(|event| &event[field]).find(|v| !v.is_null()).cloned().unwrap_or(Value::Null)
    };
    let call = latest("call");
    let jobs_of_call = feedback.iter().rev().find(|event| event["local_jobs"].is_object() && event["call"] == call);
    let session_jobs = feedback.iter().rev().find(|event| event["session_local_jobs"].is_object());
    let trial = trials.iter().rev().find(|t| iteration.as_u64() == Some(u64::from(t.iteration)));
    let evaluation = trial.map(|trial| {
        let e = &trial.evaluation;
        json!({"status":e["status"],"eligible":e["eligible"],"failure_class":e["failure_class"],"error":e["error"],"verus_record":e["verus_record"],
            "verus":e["verus"],"runs":runs_view(e),"boundary_cases":e.pointer("/boundary/cases").and_then(Value::as_array).map(Vec::len),
            "score_ns":e["score_ns"],"storage":storage_view(e),"duplicate_of_iteration":e["duplicate_of_iteration"],"record":trial.directory,
            "counted":!framework_failure(e),
            "framework_failure":framework_failure(e).then_some("the framework failed, not your candidate: this submission was NOT counted and its verdict is never reused; you may resubmit the same candidate")})
    });
    // Before the first call of a continuing session the only event is the incumbent (iteration 0, no call).
    let incumbent = trial.is_some_and(|trial| trial.candidate.get("incumbent").is_some()) && call.is_null();
    // What an interruption of that call lost (`controller::role::interruption`): of the latest call only.
    let interrupted = feedback.iter().rev().find(|event| event["call"] == call && event["author_outcome"].is_string()).map_or(Value::Null, |event| event["interrupted"].clone());
    json!({"iteration":iteration,"call":call,"author_outcome":latest("author_outcome"),"interrupted":interrupted,
        "local_jobs":jobs_of_call.map(|event| event["local_jobs"].clone()),"session_local_jobs":session_jobs.map(|event| event["session_local_jobs"].clone()),
        "evaluation":evaluation,"incumbent":incumbent})
}

/// One run per admission binding and worker count over the prepared data (`real_data.cells`; the scored
/// `measurements` are a copy of the benchmark bindings' cells): exactness, hot runtime, per-call CPU and device reads,
/// dispatch and storage requests. Each field's meaning is stated once; the full cells stay in the evaluation record.
fn runs_view(evaluation: &Value) -> Value {
    let Some(cells) = evaluation.pointer("/real_data/cells").and_then(Value::as_array) else { return Value::Null };
    let per_call = |cell: &Value, field: &str| cell["usage"].as_array().into_iter().flatten().map(|call| call[field].clone()).collect::<Vec<_>>();
    let runs: Vec<Value> = cells
        .iter()
        .map(|c| {
            json!({"binding":c["binding"],"arguments":c["arguments"],"workers":c["workers"],"status":c["status"],"comparison":c["comparison"],
                "reference_rows":c["reference_rows"],"median_hot_ns":c["median_hot_wall_ns"],
                "per_call":{"wall_ns":per_call(c, "wall_ns"),"caller_cpu_ns":per_call(c, "caller_cpu_ns"),"process_user_ns":per_call(c, "process_user_ns"),
                    "process_system_ns":per_call(c, "process_system_ns"),"device_read_bytes":c.pointer("/process_io/read_bytes_per_call")},
                "calling_thread_share_permille":c["calling_thread_share_permille"],
                "dispatch":{"spawned":c.pointer("/dispatch/spawned"),"joined":c.pointer("/dispatch/joined"),"ranges_reported":c.pointer("/dispatch/ranges_reported")},
                "storage_requests":c["storage_requests"]})
        })
        .collect();
    json!({"cells":runs,"meaning":{
        "per_call":"index 0 is the warm call, then the hot calls; median_hot_ns is the median hot wall_ns; score_ns uses median_hot_ns of every benchmark binding (evaluation measurements) at every worker count; caller_cpu_ns is the calling thread, process_user_ns and process_system_ns all threads of the child",
        "wall_ns":evaluation.pointer("/measurements/0/boundary"),"device_read_bytes":cells.first().and_then(|c| c.pointer("/process_io/meaning")),
        "storage_requests":evaluation["requested_bytes_meaning"],"dispatch":"the last call's spawned and joined workers and reported row ranges (the ranges are in the evaluation record)"}})
}

/// Per storage, the asset the evaluation read (query `storage[]`) or checked and built (workload storage
/// `storages[].asset`): its size and its recorded one-time build, and whether this evaluation reused the asset or
/// built it (and so paid the build).
fn storage_view(evaluation: &Value) -> Value {
    let read = evaluation["storage"].as_array().into_iter().flatten().map(|s| {
        json!({"name":s["name"],"package":s["package"],"asset":s["asset"],"admitted":s["admitted"],"storage_bytes":s["storage_bytes"],
            "build_wall_ns":s["build_wall_ns"],"asset_reused":s["asset_built_now"].as_bool().map(|built| !built)})
    });
    let built = evaluation["storages"].as_array().into_iter().flatten().map(|s| {
        let asset = &s["asset"];
        json!({"name":s["name"],"package":s["package"],"asset":asset["asset"],"storage_bytes":asset["storage_bytes"],
            "canonical_column_bytes":asset["canonical_column_bytes"],"build_wall_ns":asset["build_wall_ns"],"asset_reused":asset["built_now"].as_bool().map(|built| !built)})
    });
    let assets: Vec<Value> = read.chain(built).collect();
    if assets.is_empty() {
        return Value::Null;
    }
    json!({"assets":assets,"meaning":"build_wall_ns is the asset's recorded one-time build; this evaluation paid it only where asset_reused is false. storage_bytes: the stored parts"})
}

/// The given data's benchmark matrix of the submission `selected` against the user's runtime targets, without an
/// early stop (`execution_time_status`): the matrix a wrapping role's objective shows for the version it selects (the
/// step of robust code synthesis, `generalization::StepPolicy`).
pub fn selected_matrix(context: &Value, selected: Option<&Trial>) -> Value {
    let targets: Vec<RuntimeTarget> = serde_json::from_value(context["runtime_targets"].clone()).unwrap_or_default();
    execution_time_status(&benchmark_cells(context), &targets, selected, None)["matrix"].clone()
}

/// The objective over the session's trials. Correctness: met at the first eligible trial. Execution time: the
/// benchmark matrix of the submission the session selects, against the user's runtime targets when supplied
/// (`execution_time_status`).
pub fn objective_status(context: &Value, trials: &[Trial]) -> Value {
    match Objective::of(context) {
        Objective::Performance => {
            let targets: Vec<RuntimeTarget> = serde_json::from_value(context["runtime_targets"].clone()).unwrap_or_default();
            let selected = qualification_order(trials).first().copied();
            let mut objective = execution_time_status(&benchmark_cells(context), &targets, selected, configured_early_stop(context));
            objective["kind"] = json!(PERFORMANCE_OBJECTIVE);
            objective["exact_verified_iterations"] = json!(trials.iter().filter(|t| t.eligible()).map(|t| t.iteration).collect::<Vec<_>>());
            let best = trials.iter().filter(|t| t.eligible() && t.score_ns().is_finite()).min_by(|a, b| a.score_ns().total_cmp(&b.score_ns()));
            objective["current_best_score"] = json!({"score_ns":best.map(|t| t.evaluation["score_ns"].clone()),"iteration":best.map(|t| t.iteration),"selection":SCORE_RULE});
            if let Some(stop) = configured_early_stop(context) {
                let witness = early_stop_witness(context, trials);
                objective["early_stop"] = json!({"min_speedup":stop.min_speedup,"status":if witness.is_some() {"met"} else {"not_met"},
                    "witness":witness,"rule":stop.rule()});
            }
            objective
        }
        Objective::Correctness => {
            let met = trials.iter().find(|t| t.eligible());
            json!({"status":if met.is_some() {"met"} else {"unmet"},"kind":CORRECTNESS_OBJECTIVE,
                "iteration":met.map(|t| t.iteration),"rule":CORRECTNESS_RULE})
        }
    }
}

/// The benchmark matrix of the prepared context: every benchmark binding (`objective.bindings[].name`; a context
/// without them, prepared before benchmark bindings existed, has the concrete binding) at every configured worker
/// count (`hardware.threads`), bindings outer.
fn benchmark_cells(context: &Value) -> Vec<(String, u64)> {
    let named: Vec<String> = context["objective"]["bindings"].as_array().into_iter().flatten().filter_map(|b| b["name"].as_str().map(str::to_string)).collect();
    let bindings = if named.is_empty() { vec![CONCRETE_BINDING.to_string()] } else { named };
    let workers: Vec<u64> = serde_json::from_value(context["hardware"]["threads"].clone()).unwrap_or_default();
    bindings.iter().flat_map(|b| workers.iter().map(move |&w| (b.clone(), w))).collect()
}

/// The benchmark matrix of the submission the session selects (`selected`: the first in `qualification_order`, lowest
/// score_ns, or the step's selection):
/// per cell its exact hot median, and the user's target when one is supplied. Without targets the status is `open`
/// (optimize until the user's guards; an unchanged resubmission ends the search); with targets it is `met` when the
/// selected submission is exact and below the target at every targeted cell, else `unmet`. With the user's early stop,
/// each targeted cell also states its early-stop bound (`early_stop_max_ns` = target / min_speedup, the witness
/// condition `median * min_speedup <= target` in whole ns) and whether the selected median meets it
/// (`early_stop_met`), separate from the 1x `met`. Medians of different submissions never combine; historical and saved
/// medians never count; the final measurement of the served package is the recorded result.
fn execution_time_status(cells: &[(String, u64)], targets: &[RuntimeTarget], selected: Option<&Trial>, early_stop: Option<EarlyStop>) -> Value {
    let target_at = |binding: &str, workers: u64| targets.iter().find(|t| t.binding_name() == binding && t.workers as u64 == workers);
    let mut all_met = true;
    let matrix: Vec<Value> = cells
        .iter()
        .map(|(binding, workers)| {
            let median = selected.and_then(|trial| exact_median_meeting(trial, binding, *workers, |_| true));
            let target = target_at(binding, *workers).map(|t| t.median_ns);
            let met = target.map(|t| median.is_some_and(|m| m < t));
            all_met &= met.unwrap_or(true);
            let mut cell = json!({"binding":binding,"workers":workers,"selected_median_ns":median,"target_median_ns":target,"met":met,
                "target_minus_selected_ns":target.zip(median).map(|(t, m)| (i128::from(t) - i128::from(m)).to_string())});
            if let (Some(stop), Some(target)) = (early_stop.filter(|stop| stop.min_speedup >= 1), target) {
                cell["early_stop_max_ns"] = json!(target / u64::from(stop.min_speedup));
                cell["early_stop_met"] = json!(median.is_some_and(|m| u128::from(m) * u128::from(stop.min_speedup) <= u128::from(target)));
            }
            cell
        })
        .collect();
    let (status, rule) = match (targets.is_empty(), all_met) {
        (true, _) => ("open", "no runtime target: lower score_ns of candidates submitted in this run until the user's guards; the selected submission's matrix is shown"),
        (false, met) => (if met { "met" } else { "unmet" }, "the selected submission (lowest score_ns) has, at every targeted benchmark binding and worker count, an exact hot median below the user's target (per cell: met = below the 1x target; with an early stop, early_stop_met = at most early_stop_max_ns, which is what early_stop.status requires at every cell)"),
    };
    json!({"status":status,"selected_iteration":selected.map(|t| t.iteration),"matrix":matrix,"rule":rule,
        "target_source":"each target's provenance and timing_scope: runtime_targets in CURRENT FACTS and performance.json",
        "basis":"official submitted measurements in this run of one selected submission (never a combination of submissions) against user-supplied targets (search guidance with provenance); no same-window comparison with the system that produced a target is made or claimed"})
}

/// The user's early stop recorded in the prepared context (`objective.early_stop`), if any.
fn configured_early_stop(context: &Value) -> Option<EarlyStop> {
    serde_json::from_value(context["objective"]["early_stop"].clone()).ok()
}

/// The user's early stop is met by the trial selected first (`qualification_order`): at every benchmark binding and
/// configured worker count a runtime target exists, and every measurement cell of that trial there is exact with
/// `median_ns * min_speedup <= target`. Returns the witness (iteration, threshold and per cell median and target);
/// `None` without an early stop, without a complete target matrix, without an eligible trial or when the selected
/// trial misses the threshold at some cell (another trial meeting it there does not count).
fn early_stop_witness(context: &Value, trials: &[Trial]) -> Option<Value> {
    let stop = configured_early_stop(context).filter(|stop| stop.min_speedup >= 1)?;
    let targets: Vec<RuntimeTarget> = serde_json::from_value(context["runtime_targets"].clone()).ok()?;
    let target_at = |binding: &str, w: u64| targets.iter().find(|t| t.binding_name() == binding && t.workers as u64 == w).map(|t| t.median_ns);
    let target_ns: Vec<(String, u64, u64)> =
        benchmark_cells(context).into_iter().map(|(b, w)| target_at(&b, w).map(|ns| (b, w, ns))).collect::<Option<_>>()?;
    if target_ns.is_empty() {
        return None;
    }
    let selected = *qualification_order(trials).first()?;
    let cells: Vec<Value> = target_ns
        .iter()
        .map(|(binding, workers, target)| {
            let median = exact_median_meeting(selected, binding, *workers, |median| u128::from(median) * u128::from(stop.min_speedup) <= u128::from(*target))?;
            Some(json!({"binding":binding,"workers":workers,"median_ns":median,"target_median_ns":target}))
        })
        .collect::<Option<_>>()?;
    Some(json!({"iteration":selected.iteration,"min_speedup":stop.min_speedup,"cells":cells,"selection":"lowest score_ns (qualified first)"}))
}

/// The trial's largest exact hot median at benchmark binding `binding` and `workers` when it has at least one
/// measurement cell there, every such cell's result was checked (exact, or agreeing with saved answers under the
/// validation policy formal_proofs: `checked_cell_status`) and each median passes `meets`. A measurement without a binding
/// name (recorded before benchmark bindings existed) is the concrete binding's.
fn exact_median_meeting(trial: &Trial, binding: &str, workers: u64, meets: impl Fn(u64) -> bool) -> Option<u64> {
    let mut largest = None;
    let at_cell = |cell: &&Value| cell["workers"].as_u64() == Some(workers) && cell["binding"].as_str().unwrap_or(CONCRETE_BINDING) == binding;
    for cell in trial.evaluation["measurements"].as_array()?.iter().filter(at_cell) {
        let median = cell["median_ns"].as_u64().filter(|&median| gendb_verification::admission::validation::checked_cell_status(&cell["status"]) && meets(median))?;
        largest = largest.max(Some(median));
    }
    largest
}

/// The workload storage role's policy: the storage prompt, and the objective that admits the first verified, built
/// submission. It holds no state.
#[derive(Clone, Copy, Debug, Default)]
pub struct StoragePolicy;

impl RolePolicy for StoragePolicy {
    fn author_prompt(&self, input: &PromptInput) -> String {
        storage_author_prompt(input)
    }

    fn objective_status(&self, _context: &Value, trials: &[Trial]) -> Value {
        storage_objective_status(trials)
    }

    /// One verified, built submission is admitted; the session stops before the next author call.
    fn search_stop(&self, _context: &Value, trials: &[Trial]) -> Option<StopReason> {
        trials.iter().any(Trial::eligible).then_some(StopReason::FirstEligibleCandidate)
    }

    fn repair_revision(&self, evaluation: &Value) -> Option<&'static str> {
        framework_repair(evaluation)
    }
}

/// Known framework defects that judged a retained submission wrongly, with the repair revision under which the
/// framework re-evaluates it on resume (`controller::run`, no author call):
/// - `lossless-theorem-record-1`: storage publication looked for `theorem_storage_lossless` in `gendb_entry.rs`
///   (it is in the generated binding module) and refused every storage.
fn framework_repair(evaluation: &Value) -> Option<&'static str> {
    let error = evaluation["error"].as_str()?;
    error.contains("does not define theorem gendb_entry::storage::theorem_storage_lossless").then_some("lossless-theorem-record-1")
}

/// The complete prompt of one workload storage author call.
pub fn storage_author_prompt(input: &PromptInput) -> String {
    storage_author_prompt_with(&StoragePolicy, input, &StepSections::default())
}

/// The complete prompt of one workload storage author call with the phase of `step` (`generalization::StepRole`; the
/// default: initial synthesis): the kind's instruction sections that go into the prompt (`prompts::assembly`), then the
/// data sections; `decisions` gives the objective status the data sections show.
pub fn storage_author_prompt_with(decisions: &impl RolePolicy, input: &PromptInput, step: &StepSections) -> String {
    let context = input.context;
    let trials = evaluated_trials(input.feedback);
    let by_statement: Vec<Vec<Value>> = context["statements"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|statement| target_cells(&runtime_targets(&statement["objective"]["runtime_targets"]), None))
        .collect();
    let data = data_sections::render(&DataViews {
        author: AuthorKind::WorkloadStorage,
        context,
        targets: &json!({"by_statement":by_statement}),
        submissions: &submission_results(&trials, &[], &[], None),
        objective: &decisions.objective_status(context, &trials),
        handoff: input.handoff,
        ledger: input.ledger,
        latest: &latest_delta(input.feedback, &trials),
    });
    let kind = Kind { phase: step.phase, ..Kind::of(context, Subject::Storage) };
    format!("{}\n\n{data}", assembly::render(&kind).prompt_text())
}

/// The storage objective over the session's trials: met at the first eligible (verified, built) trial.
pub fn storage_objective_status(trials: &[Trial]) -> Value {
    let met = trials.iter().find(|t| t.eligible());
    json!({"status":if met.is_some() {"met"} else {"unmet"},"kind":STORAGE_OBJECTIVE,"iteration":met.map(|t| t.iteration),"rule":STORAGE_RULE})
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::controller::ledger::TrialStatus;
    use crate::controller::limits::tests::limits;
    use crate::storage::policy::PHYSICAL_ONLY;

    /// A call's saved prompt as the controller names it.
    const PROMPT: &str = "/run/queries/query-0000/calls/0002/prompt.txt";

    fn trial(iteration: u32, evaluation: Value) -> Trial {
        serde_json::from_value(json!({"iteration":iteration,"call_id":iteration,"candidate":{},"status":TrialStatus::Evaluated,"evaluation":evaluation})).unwrap()
    }

    fn targets() -> Value {
        json!([{"workers":1,"median_ns":1000,"provenance":"fixture engine, fixture host","timing_scope":"hot query call"}])
    }

    #[test]
    fn correctness_objective_is_met_and_stops_at_the_first_eligible_trial() {
        let context = json!({"objective":{"kind":CORRECTNESS_OBJECTIVE}});
        let failed = trial(1, json!({"eligible":false,"status":"proof_failure"}));
        assert_eq!(objective_status(&context, std::slice::from_ref(&failed))["status"], "unmet");
        assert_eq!(VerifiedQueryPolicy.search_stop(&context, std::slice::from_ref(&failed)), None);
        let trials = [failed, trial(2, json!({"eligible":true,"status":"verified_exact"}))];
        let status = objective_status(&context, &trials);
        assert_eq!((status["status"].as_str(), status["iteration"].as_u64()), (Some("met"), Some(2)));
        assert_eq!(VerifiedQueryPolicy.search_stop(&context, &trials), Some(StopReason::FirstEligibleCandidate));
    }

    #[test]
    fn execution_time_objective_compares_the_selected_submission_with_user_targets_or_stays_open() {
        let context = json!({"objective":{"kind":PERFORMANCE_OBJECTIVE},"hardware":{"threads":[1]},"runtime_targets":targets()});
        let slow = trial(1, json!({"eligible":true,"measurements":[{"workers":1,"status":"exact","median_ns":1500}]}));
        let status = objective_status(&context, std::slice::from_ref(&slow));
        assert_eq!((status["status"].as_str(), status["kind"].as_str()), (Some("unmet"), Some(PERFORMANCE_OBJECTIVE)));
        assert_eq!(status["matrix"][0]["target_minus_selected_ns"], "-500");
        assert_eq!(status["matrix"][0]["binding"], CONCRETE_BINDING, "a measurement recorded without a binding is the concrete binding's");
        assert!(status["matrix"][0].get("provenance").is_none(), "provenance is stated once, in the facts");
        assert_eq!(VerifiedQueryPolicy.search_stop(&context, std::slice::from_ref(&slow)), None, "execution time runs to the user's guards");
        let trials = [slow, trial(2, json!({"eligible":true,"score_ns":900,"measurements":[{"workers":1,"status":"exact","median_ns":900}]}))];
        let status = objective_status(&context, &trials);
        assert_eq!((status["current_best_score"]["score_ns"].as_u64(), status["current_best_score"]["iteration"].as_u64()), (Some(900), Some(2)));
        assert_eq!((status["status"].as_str(), status["matrix"][0]["met"].as_bool()), (Some("met"), Some(true)));
        assert_eq!(status["selected_iteration"], 2);
        assert_eq!(status["exact_verified_iterations"], json!([1, 2]));
        let without_targets = json!({"objective":{"kind":PERFORMANCE_OBJECTIVE},"hardware":{"threads":[1]},"runtime_targets":[]});
        let open = objective_status(&without_targets, &trials);
        assert_eq!((open["status"].as_str(), open["matrix"][0]["selected_median_ns"].as_u64()), (Some("open"), Some(900)));
        assert_eq!(VerifiedQueryPolicy.search_stop(&without_targets, &trials), None);
        // Per-cell bests of different submissions never make the objective met.
        let two = json!({"objective":{"kind":PERFORMANCE_OBJECTIVE},"hardware":{"threads":[1, 4]},
            "runtime_targets":[{"workers":1,"median_ns":1000,"provenance":"p","timing_scope":"s"},{"workers":4,"median_ns":1000,"provenance":"p","timing_scope":"s"}]});
        let cells = |one: u64, four: u64| json!([{"workers":1,"status":"exact","median_ns":one},{"workers":4,"status":"exact","median_ns":four}]);
        let split = [trial(1, json!({"eligible":true,"score_ns":100,"measurements":cells(10, 2000)})), trial(2, json!({"eligible":true,"score_ns":200,"measurements":cells(2000, 10)}))];
        assert_eq!(objective_status(&two, &split)["status"], "unmet");
    }

    /// A template's matrix: the selected submission must meet the factor at every benchmark binding and worker count;
    /// a cell measured at another binding never stands in.
    #[test]
    fn template_early_stop_needs_every_binding_and_worker_cell_of_the_selected_submission() {
        let target = |binding: &str, workers: u64| json!({"binding":binding,"workers":workers,"median_ns":1000,"provenance":"fixture engine","timing_scope":"hot query call"});
        let context = json!({"objective":{"kind":PERFORMANCE_OBJECTIVE,"early_stop":{"min_speedup":5},
                "bindings":[{"name":"qgen","origin":"benchmark","arguments":["15"]},{"name":"wide","origin":"benchmark","arguments":["49"]}]},
            "hardware":{"threads":[1, 4]},"runtime_targets":[target("qgen", 1), target("qgen", 4), target("wide", 1), target("wide", 4)]});
        let cell = |binding: &str, workers: u64, median: u64| json!({"binding":binding,"workers":workers,"status":"exact","median_ns":median});
        let all = trial(1, json!({"eligible":true,"score_ns":100,"measurements":[cell("qgen", 1, 200), cell("qgen", 4, 100), cell("wide", 1, 150), cell("wide", 4, 50)]}));
        assert_eq!(VerifiedQueryPolicy.search_stop(&context, std::slice::from_ref(&all)), Some(StopReason::EarlyStopMinSpeedup));
        let witness = &objective_status(&context, std::slice::from_ref(&all))["early_stop"]["witness"];
        assert_eq!(witness["cells"].as_array().map(Vec::len), Some(4));
        assert_eq!(witness["cells"][3], json!({"binding":"wide","workers":4,"median_ns":50,"target_median_ns":1000}));
        let one_binding = trial(1, json!({"eligible":true,"score_ns":100,"measurements":[cell("qgen", 1, 200), cell("qgen", 4, 100)]}));
        assert_eq!(VerifiedQueryPolicy.search_stop(&context, &[one_binding]), None, "a binding without cells never meets the threshold");
        let slow_wide = trial(1, json!({"eligible":true,"score_ns":100,"measurements":[cell("qgen", 1, 200), cell("qgen", 4, 100), cell("wide", 1, 150), cell("wide", 4, 201)]}));
        let status = objective_status(&context, &[slow_wide]);
        assert_eq!(status["early_stop"]["status"], "not_met");
        assert_eq!((status["status"].as_str(), status["matrix"].as_array().map(Vec::len)), (Some("met"), Some(4)), "below every target, not 5x everywhere");
        let slowest = &status["matrix"][3];
        assert_eq!((slowest["met"].as_bool(), slowest["early_stop_max_ns"].as_u64(), slowest["early_stop_met"].as_bool()), (Some(true), Some(200), Some(false)), "1x met, 5x not: {slowest}");
        assert_eq!(status["matrix"][2]["early_stop_met"], true);
    }

    #[test]
    fn early_stop_needs_one_exact_verified_trial_beating_every_target_by_the_factor() {
        let target = |workers: u64, median_ns: u64| json!({"workers":workers,"median_ns":median_ns,"provenance":"fixture engine","timing_scope":"hot query call"});
        let context = |targets: Value| json!({"objective":{"kind":PERFORMANCE_OBJECTIVE,"early_stop":{"min_speedup":5}},"hardware":{"threads":[1, 4]},"runtime_targets":targets});
        let measured = |iteration: u32, eligible: bool, one: u64, four: u64| {
            trial(iteration, json!({"eligible":eligible,"status":if eligible {"verified_exact"} else {"proof_failure"},"score_ns":one.min(four),
                "measurements":[{"workers":1,"status":"exact","median_ns":one},{"workers":4,"status":"exact","median_ns":four}]}))
        };
        let full = context(json!([target(1, 1000), target(4, 500)]));
        let fast = measured(1, true, 200, 100);
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, std::slice::from_ref(&fast)), Some(StopReason::EarlyStopMinSpeedup), "5x exactly at both counts");
        let status = objective_status(&full, std::slice::from_ref(&fast));
        assert_eq!((status["early_stop"]["status"].as_str(), status["early_stop"]["witness"]["iteration"].as_u64()), (Some("met"), Some(1)));
        assert_eq!(status["early_stop"]["witness"]["cells"][1], json!({"binding":"statement","workers":4,"median_ns":100,"target_median_ns":500}));

        let short = measured(1, true, 200, 101);
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, std::slice::from_ref(&short)), None, "just under 5x at one count");
        assert_eq!(objective_status(&full, std::slice::from_ref(&short))["early_stop"]["status"], "not_met");
        let unverified = measured(1, false, 1, 1);
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, std::slice::from_ref(&unverified)), None, "a failed submission never stops early");
        let mixed = [measured(1, true, 200, 400), measured(2, true, 900, 100)];
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, &mixed), None, "per-count wins of different submissions do not combine");
        // The witness must be the submission selection picks: a lower-scoring submission that misses 5x at 4 workers
        // keeps the search open although a later one meets 5x everywhere; once the selected one meets it, it stops.
        let mut winner_misses = measured(1, true, 10, 150);
        winner_misses.evaluation["score_ns"] = json!(39);
        let mut witness_only = measured(2, true, 200, 100);
        witness_only.evaluation["score_ns"] = json!(141);
        let unselected = [winner_misses, witness_only.clone()];
        assert_eq!(qualification_order(&unselected)[0].iteration, 1);
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, &unselected), None, "the selected submission misses the threshold at 4 workers");
        let mut slower = measured(1, true, 900, 900);
        slower.evaluation["score_ns"] = json!(900);
        let selected = [slower, witness_only];
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, &selected), Some(StopReason::EarlyStopMinSpeedup));
        assert_eq!(objective_status(&full, &selected)["early_stop"]["witness"]["iteration"], 2);
        let mut inexact = fast.clone();
        inexact.evaluation["measurements"][1]["status"] = json!("mismatch");
        assert_eq!(VerifiedQueryPolicy.search_stop(&full, &[inexact]), None);

        let incomplete = context(json!([target(1, 1000)]));
        assert_eq!(VerifiedQueryPolicy.search_stop(&incomplete, std::slice::from_ref(&fast)), None, "a missing target never establishes the stop");
        let mut legacy = full.clone();
        legacy["objective"].as_object_mut().unwrap().remove("early_stop");
        assert_eq!(VerifiedQueryPolicy.search_stop(&legacy, std::slice::from_ref(&fast)), None, "without early_stop the search runs to the guards");
        assert!(objective_status(&legacy, std::slice::from_ref(&fast)).get("early_stop").is_none());
        assert!(objective_status(&legacy, std::slice::from_ref(&fast))["matrix"][0].get("early_stop_max_ns").is_none(), "no early stop, no per-cell bound");

        let limits = limits();
        let prompt = author_prompt(&PromptInput { context: &full, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({}), prompt_file: Path::new(PROMPT), handoff: &Value::Null });
        assert!(prompt.contains("4. **Early stop.** When the selected submission is at least 5x faster than the target in every cell"), "{prompt}");
        assert!(prompt.contains("| Binding | Workers | Target | 5x bar |") && prompt.contains("| statement | 1 | 0.001 | 0 |"), "the early-stop bar per cell is a current fact: {prompt}");
    }

    #[test]
    fn storage_objective_stops_at_the_first_verified_built_submission() {
        let failed = trial(1, json!({"eligible":false,"status":"proof_failure"}));
        assert_eq!(StoragePolicy.search_stop(&json!({}), std::slice::from_ref(&failed)), None);
        let trials = [failed, trial(2, json!({"eligible":true,"status":"verified_built"}))];
        assert_eq!(StoragePolicy.search_stop(&json!({}), &trials), Some(StopReason::FirstEligibleCandidate));
        assert_eq!(storage_objective_status(&trials)["iteration"], 2);
    }

    #[test]
    fn feedback_shows_each_run_once_and_storage_assets_from_the_v4_record() {
        let io = json!({"meaning":"device reads","read_bytes":0,"read_bytes_per_call":[4096,0,0,0]});
        let requests = json!([{"name":"lineitem_q6_cube","use_index":0,"requests":6,"elements":6946356,"bytes":61127925,"stored_bytes":61127925}]);
        let usage = |wall: u64| json!({"wall_ns":wall,"caller_cpu_ns":wall - 1000,"process_user_ns":wall - 2000,"process_system_ns":0});
        let cell = json!({"binding":"statement","arguments":[],"workers":32,"status":"exact","comparison":"multiset equal (no ORDER BY)","reference_rows":1,"calls":4,
            "warm_wall_ns":1064621,"hot_wall_ns":[535546,504617,480842],"median_hot_wall_ns":504617,"calling_thread_share_permille":996,"parallel_dispatch_observed":false,
            "dispatch":{"spawned":0,"joined":0,"ranges":[],"ranges_reported":0},"usage":[usage(1064621),usage(535546),usage(504617),usage(480842)],
            "process_io":io,"storage_requests":requests});
        let evaluation = json!({"eligible":true,"status":"verified_exact","score_ns":504617,"requested_bytes_meaning":"extent requests, not device reads",
            "measurements":[{"workers":32,"status":"exact","binding":"statement","median_ns":504617,"samples_ns":[535546,504617,480842],"warm_ns":1064621,
                "calling_thread_share_permille":996,"storage_requests":requests,"process_io":io,"boundary":"one hot library call"}],
            "real_data":{"cells":[cell]},
            "storage":[{"name":"lineitem_q6_cube","package":"p1","admitted":false,"asset":"a1","storage_bytes":61127925,"build_wall_ns":43458461606_u64,"asset_built_now":false}]});
        let feedback = [json!(trial(1, evaluation))];
        let latest = latest_delta(&feedback, &evaluated_trials(&feedback));
        let shown = &latest["evaluation"];
        for gone in ["measurements", "real_data", "asset_bytes", "asset_build_wall_ns", "storages"] {
            assert!(shown.get(gone).is_none(), "{gone} is not repeated in the feedback: {shown}");
        }
        let run = &shown["runs"]["cells"][0];
        assert_eq!((run["status"].as_str(), run["median_hot_ns"].as_u64(), run["workers"].as_u64()), (Some("exact"), Some(504617), Some(32)));
        assert_eq!((run["per_call"]["wall_ns"][0].as_u64(), run["per_call"]["device_read_bytes"][0].as_u64()), (Some(1064621), Some(4096)));
        assert_eq!(run["storage_requests"], requests);
        assert_eq!((shown["runs"]["meaning"]["wall_ns"].as_str(), shown["runs"]["meaning"]["device_read_bytes"].as_str()), (Some("one hot library call"), Some("device reads")));
        let asset = &shown["storage"]["assets"][0];
        assert_eq!((asset["name"].as_str(), asset["asset"].as_str(), asset["storage_bytes"].as_u64()), (Some("lineitem_q6_cube"), Some("a1"), Some(61127925)));
        assert_eq!((asset["build_wall_ns"].as_u64(), asset["asset_reused"].as_bool()), (Some(43458461606), Some(true)));
    }

    /// A given data's profile as the step's facts show it (`generalization::profiles::facts_view`), for the renders: a
    /// few tables, keys and foreign keys of a TPC-H-shaped database, and `columns` (the query session's).
    pub(crate) fn render_profile(columns: Value) -> Value {
        let table = |t: &str, rows: u64, share: f64| json!({"table":t,"rows":rows,"rows_over_largest":share});
        let key = |t: &str, c: &str, rows: u64, density: f64| json!({"table":t,"columns":[c],"primary":true,"rows":rows,"range_density":density,"rows_in_key_order":true,"ascending_pair_share":1.0,"ascending_runs":1});
        json!({"given":{"file":"/run/generalization/profiles/given-tpch.json","dataset":"given",
            "tables":[table("lineitem", 600_037_902, 1.0), table("orders", 150_000_000, 0.25), table("customer", 15_000_000, 0.025)],
            "keys":[key("orders", "o_orderkey", 150_000_000, 0.25), key("customer", "c_custkey", 15_000_000, 1.0),
                {"table":"lineitem","columns":["l_orderkey","l_linenumber"],"primary":true,"rows":600_037_902u64,"range_density":null,"rows_in_key_order":true,"ascending_pair_share":1.0,"ascending_runs":1}],
            "foreign_keys":[{"child":"lineitem","columns":["l_orderkey"],"parent":"orders","rows_ratio":4.0,"null_share":0.0,"children_per_parent":{"min":1,"median":4.0,"max":7},
                    "parents_without_child_share":0.0,"top_parent_share":1.17e-8,"value_runs_over_distinct":1.0},
                {"child":"orders","columns":["o_custkey"],"parent":"customer","rows_ratio":10.0,"null_share":0.0,"children_per_parent":{"min":0,"median":9.0,"max":41},
                    "parents_without_child_share":0.333,"top_parent_share":2.73e-7,"value_runs_over_distinct":10.0}],
            "columns":columns,"top_values":{"computed":true},"column_facts":{"file":"/capture/data-facts.json","format_version":1}}})
    }

    /// One render of a session kind: its name, its prompt, and the kind (its reference files: `assembly::render`).
    pub(crate) struct KindRender {
        pub name: &'static str,
        pub prompt: String,
        pub kind: Kind,
    }

    /// The prompts of every template session kind over representative contexts (initial synthesis of a query over
    /// designed storage, its second author call with a handoff, over plain arrays under both objectives and with the case
    /// tools; the storage author; the step's query session over plain arrays, its second author call, over designed
    /// storage, and the step's storage session).
    pub(crate) fn kind_renders() -> Vec<KindRender> {
        let mut out: Vec<KindRender> = vec![];
        let mut push = |name: &'static str, prompt: String, context: &Value, subject: Subject| out.push(KindRender { name, prompt, kind: Kind::of(context, subject) });
        let ws = "/run/queries/query-0004/author";
        let target = |binding: &str, workers: u64, ns: u64| json!({"binding":binding,"workers":workers,"median_ns":ns,
            "provenance":"output/tpch-sf100/baselines/targets.json Q05 v0: the faster of DuckDB and Umbra","timing_scope":"median of 3 hot runs after 1 warm run"});
        let mut targets = vec![];
        for b in ["v0", "v1", "v2"] { for (w, ns) in [(1, 9_000_000_000u64), (32, 420_000_000), (64, 380_000_000)] { targets.push(target(b, w, ns)); } }
        let files = json!({"workspace":ws,"author_contract":format!("{ws}/contract/verus/index.json"),"crate":format!("{ws}/verus"),"agent_module_root":format!("{ws}/verus/src/agent/mod.rs"),
            "notes":format!("{ws}/NOTES.md"),"search_index":format!("{ws}/search-index.json"),"storages":format!("{ws}/contract/verus/storages.json"),
            "performance":format!("{ws}/contract/verus/performance.json"),"toolchain":format!("{ws}/contract/verus/toolchain.json"),"manifest_example":format!("{ws}/verus-query-example.json"),
            "new_storages":format!("{ws}/new-storages"),"library":format!("{ws}/verus-library.json"),"full_context":"/run/queries/query-0004/context.json"});
        let query_context = json!({"scope":"verus_query_over_stored_data","sql":"SELECT n_name, SUM(l_extendedprice * (1 - l_discount)) AS revenue FROM ... WHERE r_name = $1 AND o_orderdate >= $2 ...",
            "parameters":[{"index":1,"type":"text","binding":{"free":{}}},{"index":2,"type":"date","binding":{"free":{}}}],"statement_key":"<key>",
            "objective":{"kind":PERFORMANCE_OBJECTIVE,"bindings":[{"name":"v0","origin":"benchmark","arguments":["ASIA","1994-01-01"]},{"name":"v1","origin":"benchmark","arguments":["EUROPE","1995-01-01"]},{"name":"v2","origin":"benchmark","arguments":["AMERICA","1993-01-01"]}],"early_stop":{"min_speedup":5}},
            "hardware":{"threads":[1, 32, 64]},"observed_hardware":{"logical_cpus":128,"crash_dumps":"coredump_filter 0"},"files":files,
            "local_tools":{"actions":["storage_check","storage_verify","storage_compile","storage_build","storage_register","check","verify","compile","trial","profile"]},
            "output":"Return CandidateSubmission whose candidate_manifest is a verus-query.json inside this workspace; files.author_contract maps every input",
            "storage_policy":{"kind":PHYSICAL_ONLY},"runtime_targets":targets,"validation":{"kind":"formal_proofs"},
            "storage_budget":{"budget_bytes":100_000_000_000u64,"used_bytes":61_000_000_000u64,"left_bytes":39_000_000_000u64,"used_by":[{"name":"lineitem_by_order","storage_bytes":41_000_000_000u64}]},
            "performance":{"free_bytes_at_prepare":300_000_000_000u64,"evaluation_timing":"1 warm + 3 hot ...","worker_counts":[1, 32, 64],"worker_count_meaning":"the maximum a call may use, not a requirement"},
            "integrity_constraints":{"trust":"user_declared","declarations":[{"table":"orders","sql":"PRIMARY KEY (o_orderkey)"}],"details":"integrity-constraints.json"}});
        let limits = crate::controller::Limits { max_iterations: 3, ..limits() };
        let prompt_file = Path::new("/run/queries/query-0004/calls/0001/prompt.txt");
        let first = author_prompt(&PromptInput { context: &query_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":3}}), prompt_file, handoff: &Value::Null });
        push("init_query_designed", first, &query_context, Subject::Query);
        let cells = |m: u64| json!([{"binding":"v0","workers":1,"status":"exact","median_ns":m},{"binding":"v0","workers":32,"status":"exact","median_ns":m / 20},{"binding":"v0","workers":64,"status":"exact","median_ns":m / 22}]);
        let evaluated = json!(trial(1, json!({"eligible":true,"status":"verified_exact","score_ns":400_000_000u64,"measurements":cells(2_400_000_000)})));
        let handoff = json!({"local_trials":[{"call":"0001","job_id":7,"job":"0007-t7","action":"trial","status":"completed","crate_version":"3fa2c19be0d1","verified":false,
            "cells":[{"binding":"v0","workers":1,"status":"exact","median_hot_ns":2_600_000_000u64}],"record":"/run/queries/query-0004/calls/0001/local-jobs/0007-t7/result.json"}],
            "submission_code":[{"iteration":1,"code":{"crate_version":"3fa2c19be0d1","frozen_crate":"/run/queries/query-0004/iterations/0001/frozen/crate","workspace":"same"}}],
            "notes":{"file":format!("{ws}/NOTES.md"),"text":"# Notes\nDesign: hash join of ... Tried: ... Untried: ... Proof difficulties: rlimit in the row link, solved by hiding eval_expr."},
            "paths":{"workspace":ws,"earlier_prompts":"/run/queries/query-0004/calls","submission_records":"/run/queries/query-0004/iterations"}});
        let second = author_prompt(&PromptInput { context: &query_context, feedback: &[evaluated], iteration: 2, submission: 2, limits: &limits, ledger: &json!({"submissions":{"used":1,"limit":3}}),
            prompt_file: Path::new("/run/queries/query-0004/calls/0002/prompt.txt"), handoff: &handoff });
        push("init_query_designed-second-call", second, &query_context, Subject::Query);
        // The same query under storage_policy fixed_flat: the author's inputs as the brief writes them (flat storages
        // only, no storage tools, no new-storages directory).
        let mut flat_context = query_context.clone();
        flat_context["storage_policy"] = crate::storage::flat::author_view();
        flat_context["local_tools"]["actions"] = json!(crate::tools::offered_actions(true, false).iter().map(|a| a.name()).collect::<Vec<_>>());
        flat_context["files"]["new_storages"] = Value::Null;
        flat_context["storage_budget"] = json!({"budget_bytes":null,"used_bytes":158_618_806_633u64,"left_bytes":null,
            "used_by":[{"name":"flat_lineitem","storage_bytes":115_678_477_059u64}]});
        let flat = author_prompt(&PromptInput { context: &flat_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":3}}), prompt_file, handoff: &Value::Null });
        push("init_query_flat", flat, &flat_context, Subject::Query);
        // The same flat query under the correctness objective: no targets and no performance.json.
        let mut correctness_context = flat_context.clone();
        correctness_context["objective"] = json!({"kind":CORRECTNESS_OBJECTIVE});
        correctness_context["runtime_targets"] = json!([]);
        correctness_context["files"]["performance"] = Value::Null;
        let correctness = author_prompt(&PromptInput { context: &correctness_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":3}}), prompt_file, handoff: &Value::Null });
        push("init_query_flat-correctness", correctness, &correctness_context, Subject::Query);
        let mut workload_context = query_context.clone();
        workload_context["scope"] = json!("verus_workload_storage");
        workload_context["statements"] = json!([{"index":0,"sql":"SELECT ... (Q1)","parameters":[],"objective":{"kind":PERFORMANCE_OBJECTIVE,"runtime_targets":"..."}}]);
        workload_context["files"] = json!({"workspace":"/run/workload-storage/session/author","author_contract":"/run/workload-storage/session/author/contract/storage/index.json","notes":"/run/workload-storage/session/author/NOTES.md","search_index":"/run/workload-storage/session/author/search-index.json"});
        let workload = storage_author_prompt(&PromptInput { context: &workload_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({}), prompt_file, handoff: &Value::Null });
        push("init_storage", workload, &workload_context, Subject::Storage);
        // The step of robust code synthesis on the flat query (Q18 of a plain-array run): the incumbent E0 evaluated and
        // timed on one held case, the noise measured, no report yet.
        let mut step_context = flat_context.clone();
        step_context["objective"].as_object_mut().unwrap().remove("early_stop");
        step_context["files"]["cases"] = json!(format!("{ws}/cases"));
        step_context["files"]["weakness_report"] = json!(format!("{ws}/REPORT.json"));
        let case_cell = |workers: u64, median_ns: u64, target_ns: u64| json!({"template":"Q18","binding":"c0","workers":workers,"cell":{"status":"finished","median_ns":median_ns},"target_ns":target_ns});
        let case_cells = |m: [u64; 3]| json!([case_cell(1, m[0], 1_800_000_000), case_cell(32, m[1], 150_000_000), case_cell(64, m[2], 160_000_000)]);
        step_context["cases"] = json!({"step":true,"scored":true,"subject":"Q18","statements":["Q18"],"aggregate":"geometric","limits":{"data_bytes":9_500_000_000u64,"disk_bytes":60_000_000_000u64,"call_limit_seconds":60},
            "disk":{"cases_root":"/run/generalization/cases","used_bytes":13_100_000_000u64,"assets_bytes":0,"limit_bytes":60_000_000_000u64},
            "noise":{"interval":{"low":0.97,"high":1.031},"observed_ratio":1.004,"cells":9,"record":"/run/queries/query-0000/generalization/noise.json"},
            "members":[{"name":"sparse_keys","folder":"/run/generalization/cases/q18-sparse_keys","note":{"weakness":"order keys sparse and lines unsorted","where":["agent/lookup.rs:40"],"why":"keys and file order are a load's facts"},
                "data_bytes":9_100_000_000u64,"generator":{"wall_seconds":171.2,"peak_group_rss_bytes":9_800_000_000u64,"output_file_bytes":3_400_000_000u64},
                "cells":[{"binding":"c0","workers":1,"duckdb_ns":4_100_000_000u64,"umbra_ns":1_800_000_000u64,"target_ns":1_800_000_000u64},
                    {"binding":"c0","workers":32,"duckdb_ns":230_000_000,"umbra_ns":150_000_000,"target_ns":150_000_000},{"binding":"c0","workers":64,"duckdb_ns":190_000_000,"umbra_ns":160_000_000,"target_ns":160_000_000}],
                "timings":{"0":{"status":"timed","cells":case_cells([5_200_000_000, 410_000_000, 380_000_000])}}}],
            "other_cases":[{"name":"skewed_parts","own":true,"folder":"/run/generalization/cases/q18-skewed_parts","trial":"reproducible","built":false,"check_trial":"admitted","check_case":null,"released":false,"retired":false,"held_by":[]}],
            "versions":[{"number":0,"label":"0000","iteration":0,"name":"the incumbent","column":"Incumbent","step":null}],
            "reports":{},"run_reports":[],"paths":{"schema":format!("{ws}/cases/schema.sql"),"tables":format!("{ws}/cases/tables.json")}});
        // E0's cells on the given data from its race against itself (its measurement there, `measurements`).
        let given_cell = |binding: &str, workers: u64, median_ns: u64, target_ns: u64| json!({"template":"Q18","binding":binding,"workers":workers,"cell":{"status":"finished","median_ns":median_ns},"target_ns":target_ns});
        let e0_given: Vec<Value> = ["v0", "v1", "v2"].iter().flat_map(|b| [given_cell(b, 1, 2_400_000_000, 9_000_000_000), given_cell(b, 32, 120_000_000, 420_000_000), given_cell(b, 64, 109_000_000, 380_000_000)]).collect();
        step_context["cases"]["versions"][0]["given"] = json!([{"dataset":"given","status":"timed","cells":e0_given,"race":"/run/queries/query-0000/generalization/noise-timing/race.json",
            "window":{"start_unix_ms":1_794_600_000_000u64,"end_unix_ms":1_794_600_090_000u64}}]);
        step_context["cases"]["members"][0]["data_profile"] = json!("/run/generalization/cases/q18-sparse_keys/data-profile.json");
        step_context["cases"]["data_profile"] = render_profile(json!([
            {"table":"orders","column":"o_orderkey","nulls":0,"distinct_estimate":149_000_000u64,"min":"1","max":"600000000","top_value_share":6.7e-9,"sorted":"ascending","ascending_runs":1,"value_runs":null},
            {"table":"orders","column":"o_totalprice","nulls":0,"distinct_estimate":34_000_000u64,"min":"811.73","max":"591036.15","top_value_share":2.0e-7,"sorted":"unsorted","ascending_runs":75_000_000u64,"value_runs":null},
            {"table":"lineitem","column":"l_quantity","nulls":0,"distinct_estimate":50,"min":"1.00","max":"50.00","top_value_share":0.02,"sorted":"unsorted","ascending_runs":294_000_000u64,"value_runs":null}]));
        let step_incumbent = {
            let mut incumbent = trial(0, json!({"eligible":true,"status":"verified","score_ns":400_000_000u64,"measurements":cells(2_400_000_000)}));
            incumbent.call_id = 0;
            incumbent.directory = Some("/run/queries/query-0000/iterations/0000".into());
            incumbent.candidate = json!({"candidate_manifest":"verus-query.json","rationale":"r","data_access_analysis":"d",
                "incumbent":{"record":"/run/queries/query-0000/iterations/0000/incumbent.json","source_session":"/earlier/runs/q-all/queries/query-0017",
                    "provenance":{"source_iteration":1,"manifest":"/run/queries/query-0000/author/verus-query.json","source_notes":"/run/queries/query-0000/iterations/0000/NOTES.md"}}});
            json!(incumbent)
        };
        let step = crate::generalization::StepPolicy::new(VerifiedQueryPolicy).author_prompt(&PromptInput { context: &step_context, feedback: &[step_incumbent.clone()], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":"unset"}}), prompt_file, handoff: &Value::Null });
        push("step_query_flat", step, &step_context, Subject::Query);
        let submitted = json!(trial(1, json!({"eligible":true,"status":"verified_exact","score_ns":380_000_000u64,"measurements":cells(2_300_000_000)})));
        let step_second = crate::generalization::StepPolicy::new(VerifiedQueryPolicy).author_prompt(&PromptInput { context: &step_context, feedback: &[step_incumbent.clone(), submitted],
            iteration: 2, submission: 2, limits: &limits, ledger: &json!({"submissions":{"used":1,"limit":"unset"}}), prompt_file: Path::new("/run/queries/query-0000/calls/0002/prompt.txt"), handoff: &handoff });
        push("step_query_flat-second-call", step_second, &step_context, Subject::Query);
        // Initial synthesis with the case tools (information only).
        let mut informed_context = flat_context.clone();
        informed_context["files"]["cases"] = json!(format!("{ws}/cases"));
        informed_context["cases"] = json!({"step":false,"scored":true,"subject":"Q05","statements":["Q05"],"aggregate":"geometric","limits":step_context["cases"]["limits"],
            "disk":{"cases_root":"/run/generalization/cases","used_bytes":0,"assets_bytes":0},"members":[],"other_cases":[],"reports":{},"run_reports":[],"noise":null});
        let informed = crate::generalization::StepPolicy::new(VerifiedQueryPolicy).author_prompt(&PromptInput { context: &informed_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":3}}), prompt_file, handoff: &Value::Null });
        push("init_query_flat-case-tools", informed, &informed_context, Subject::Query);
        // The step over designed storage: first the workload storage session of the step (no timed score; one case held
        // with every statement's baselines), then a query session that sees the storage session's case and its report.
        let mut storage_step_context = workload_context.clone();
        storage_step_context["statements"] = json!([{"index":0,"sql":"SELECT ... (Q18)","parameters":[],"objective":{"kind":PERFORMANCE_OBJECTIVE,"runtime_targets":"..."}},
            {"index":1,"sql":"SELECT ... (Q3)","parameters":[],"objective":{"kind":PERFORMANCE_OBJECTIVE,"runtime_targets":"..."}}]);
        storage_step_context["files"]["cases"] = json!("/run/workload-storage/session/author/cases");
        storage_step_context["files"]["weakness_report"] = json!("/run/workload-storage/session/author/REPORT.json");
        let shared_case = "/run/generalization/cases/workload-storage-wide_orders";
        let storage_cell = |query: &str, workers: u64, umbra: u64| json!({"query":query,"binding":"c0","workers":workers,"duckdb_ns":umbra * 2,"umbra_ns":umbra,"umbra_status":"timed","target_ns":umbra});
        storage_step_context["cases"] = json!({"step":true,"scored":false,"subject":"workload storage","statements":["Q18","Q3"],"aggregate":"geometric","limits":step_context["cases"]["limits"],
            "disk":{"cases_root":"/run/generalization/cases","used_bytes":31_000_000_000u64,"assets_bytes":8_200_000_000u64,"limit_bytes":60_000_000_000u64},"noise":null,
            "members":[{"name":"wide_orders","folder":shared_case,"note":{"weakness":"orders with thousands of lines and unclustered keys","where":["storages/orders_by_key/crate/src/builder/mod.rs:88"],"why":"fan-out and file order are a load's facts"},
                "data_bytes":9_000_000_000u64,"generator":{"wall_seconds":150.0,"peak_group_rss_bytes":8_000_000_000u64,"output_file_bytes":3_300_000_000u64},
                "cells":[storage_cell("Q18", 1, 1_700_000_000), storage_cell("Q18", 64, 150_000_000), storage_cell("Q3", 1, 900_000_000), storage_cell("Q3", 64, 80_000_000)],"timings":{}}],
            "other_cases":[],"reports":{},"run_reports":[],"paths":{"schema":"/run/workload-storage/session/author/cases/schema.sql","tables":"/run/workload-storage/session/author/cases/tables.json"},
            "data_profile":render_profile(json!([]))});
        let storage_step = crate::generalization::StepPolicy::new(StoragePolicy).author_prompt(&PromptInput { context: &storage_step_context, feedback: &[], iteration: 1, submission: 1, limits: &limits, ledger: &json!({}), prompt_file, handoff: &Value::Null });
        push("step_storage", storage_step, &storage_step_context, Subject::Storage);
        let mut designed_step_context = step_context.clone();
        designed_step_context["storage_policy"] = query_context["storage_policy"].clone();
        designed_step_context["local_tools"] = query_context["local_tools"].clone();
        designed_step_context["files"]["new_storages"] = query_context["files"]["new_storages"].clone();
        designed_step_context["storage_budget"] = query_context["storage_budget"].clone();
        designed_step_context["cases"]["disk"]["assets_bytes"] = json!(8_200_000_000u64);
        designed_step_context["cases"]["other_cases"] = json!([{"name":"workload-storage-wide_orders","own":false,"folder":shared_case,"trial":"reproducible","built":true,"check_trial":"admitted",
            "check_case":"admitted","released":true,"retired":false,"held_by":["workload-storage/session"],"note":storage_step_context["cases"]["members"][0]["note"],"statements":["Q18","Q3"],
            "cells":[storage_cell("Q18", 1, 1_700_000_000), storage_cell("Q18", 64, 150_000_000)]}]);
        designed_step_context["cases"]["run_reports"] = json!([{"session":"workload-storage/session","iteration":1,"status":"valid","open":2,"fixed":1,"beyond_cases":0,"file":"/run/workload-storage/session/iterations/0001/weakness-report.json"}]);
        let designed_step = crate::generalization::StepPolicy::new(VerifiedQueryPolicy).author_prompt(&PromptInput { context: &designed_step_context, feedback: &[step_incumbent], iteration: 1, submission: 1, limits: &limits, ledger: &json!({"submissions":{"used":0,"limit":"unset"}}), prompt_file, handoff: &Value::Null });
        push("step_query_designed", designed_step, &designed_step_context, Subject::Query);
        drop(push);
        out
    }

    /// The instruction part of a prompt: everything before CURRENT FACTS.
    fn instructions_of(prompt: &str) -> &str {
        &prompt[..prompt.find("\n# CURRENT FACTS").unwrap_or(prompt.len())]
    }

    /// The slots left in a text (`@NAME@`, `@=NAME@`).
    fn unfilled(text: &str) -> Vec<String> {
        let mut left = vec![];
        for (i, _) in text.match_indices('@') {
            let rest = text[i + 1..].trim_start_matches('=');
            let len = rest.find(|c: char| !(c.is_ascii_uppercase() || c == '_')).unwrap_or(rest.len());
            if len > 0 && rest[len..].starts_with('@') {
                left.push(rest[..len].to_string());
            }
        }
        left
    }

    /// Every kind renders complete (no slot left in its prompt or in a reference file) and holds only text that is true
    /// for it: no storage tool or budget over plain arrays, no incumbent, case or report of the step in initial
    /// synthesis, no early stop in the step, no word "attempt".
    #[test]
    fn every_kind_renders_complete_and_true() {
        for render in kind_renders() {
            let rendered = assembly::render(&render.kind);
            for (name, text) in [("prompt".to_string(), render.prompt.clone())].into_iter().chain(rendered.references.clone()) {
                assert!(unfilled(&text).is_empty(), "{} {name}: {:?}", render.name, unfilled(&text));
                assert!(!text.to_lowercase().contains("attempt"), "{} {name} says attempt", render.name);
            }
            let instructions = instructions_of(&render.prompt);
            if render.kind.storage_policy == crate::storage::flat::FIXED_FLAT {
                for word in ["storage budget", "`storage_build`", "storage.md", "storage-policy.md"] {
                    assert!(!render.prompt.contains(word), "{}: {word}", render.name);
                }
            }
            if render.kind.phase != assembly::Phase::Step {
                for word in ["**incumbent**", "weakness_report", "# Method", "REPORT.json"] {
                    assert!(!render.prompt.contains(word), "{}: {word}", render.name);
                }
            } else {
                assert!(!instructions.contains("Early stop") && !instructions.contains("early stop"), "{}", render.name);
            }
            if render.kind.phase == assembly::Phase::Initial {
                assert!(!render.prompt.contains("case_add") && !rendered.references.iter().any(|(file, _)| file == "cases.md"), "{}", render.name);
            }
        }
    }

    /// The contract files that a template kind's brief writes, and the files outside the contract that a text names.
    const KNOWN_FILES: [&str; 46] = ["index.json", "task.json", "validation.json", "final-claim.json", "sql-meaning.json", "annotated-ast.txt", "demand.json", "storages.json",
        "stored-data.json", "data.json", "obligations.json", "parameters.json", "domains.json", "output.json", "tests.json", "tools.json", "toolchain.json", "rules.json",
        "registry.json", "parallel.json", "failure-classes.json", "accounting.json", "performance.json", "integrity-constraints.json", "storage-budget.json", "workload.json",
        "union-demand.json", "NOTES.md", "TREE.md", "FINDINGS.md", "ENGINE_MAP.md", "REPORT.json", "verus-query.json", "verus-engine.json", "verus-storages.json",
        "verus-storage.json", "schema.sql", "tables.json", "evaluation.json", "bindings.json", "case.json", "main.py", "mod.rs", "direct-verus.sh", "lib.rs", "storage-authoring.md"];

    /// Cross references: every file that a prompt or a reference file names is a reference file of that kind or a known
    /// file; every section that a prompt names is a section of it; every `CURRENT FACTS, X` of the instructions names a
    /// facts section of the render.
    #[test]
    fn every_named_section_and_file_exists_for_the_kind() {
        let named_file = |text: &str| -> Vec<String> {
            text.split('`').skip(1).step_by(2).filter(|w| (w.ends_with(".md") || w.ends_with(".json")) && w.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.')).map(str::to_string).collect()
        };
        for render in kind_renders() {
            let rendered = assembly::render(&render.kind);
            let references: Vec<&str> = rendered.references.iter().map(|(file, _)| file.as_str()).collect();
            for (name, text) in [("prompt".to_string(), render.prompt.clone())].into_iter().chain(rendered.references.clone()) {
                for file in named_file(&text) {
                    assert!(references.contains(&file.as_str()) || KNOWN_FILES.contains(&file.as_str()), "{} {name} names `{file}`", render.name);
                }
            }
            let instructions = instructions_of(&render.prompt);
            for section in ["How GenDB decides", "Method", "Goal", "Limits", "Where to read"] {
                if instructions.contains(&format!("({section})")) || instructions.contains(&format!("(the prompt, {section})")) {
                    assert!(instructions.contains(&format!("\n# {section}\n")) || instructions.starts_with(&format!("# {section}\n")), "{} names section {section}", render.name);
                }
            }
            let facts = &render.prompt[instructions.len()..];
            for pointer in instructions.split("CURRENT FACTS, ").skip(1) {
                let name: String = pointer.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == ' ').collect();
                let name = name.trim();
                assert!(facts.lines().any(|line| line.strip_prefix("## ").is_some_and(|heading| heading.starts_with(name))), "{} names CURRENT FACTS, {name}", render.name);
            }
        }
    }

    /// The recorded size of each kind's prompt layer (instructions, tokens = UTF-8 bytes / 4), and of its reference layer.
    const RECORDED_SIZES: [(&str, usize, usize); 12] = [
        ("step_engine", 4477, 10444), ("init_engine", 2305, 7444),
        ("init_query_designed", 2104, 4339), ("init_query_designed-second-call", 2104, 4339), ("init_query_flat", 2080, 2596), ("init_query_flat-correctness", 1522, 2596),
        ("init_storage", 2220, 4118), ("step_query_flat", 4247, 5829), ("step_query_flat-second-call", 4247, 5829), ("init_query_flat-case-tools", 2114, 4328),
        ("step_storage", 3999, 6631), ("step_query_designed", 4270, 7600),
    ];

    /// Size: a kind's prompt layer and reference layer may grow at most 5% over their recorded sizes; a change that
    /// adds more raises the recorded size on purpose.
    #[test]
    fn the_prompt_layer_of_each_kind_stays_within_its_recorded_size() {
        let tokens = |text: &str| text.len().div_ceil(4);
        let mut measured: Vec<(&str, usize, usize)> = kind_renders().iter()
            .map(|render| (render.name, tokens(instructions_of(&render.prompt)), assembly::render(&render.kind).references.iter().map(|(_, text)| tokens(text)).sum()))
            .collect();
        // The engine's kinds, from their sections alone (their facts come from the engine's records).
        for (name, phase) in [("step_engine", assembly::Phase::Step), ("init_engine", assembly::Phase::Initial)] {
            let kind = Kind { phase, session_line: "This is session 1 at scale sf1, seeded from v000.".into(), ..Kind::of(&json!({"general":{}}), Subject::Engine) };
            let rendered = assembly::render(&kind);
            measured.push((name, tokens(&rendered.prompt_text()), rendered.references.iter().map(|(_, text)| tokens(text)).sum()));
        }
        let shown: Vec<String> = measured.iter().map(|(name, prompt, reference)| format!("(\"{name}\", {prompt}, {reference})")).collect();
        for (name, prompt, reference) in &measured {
            let (_, recorded_prompt, recorded_reference) = RECORDED_SIZES.iter().find(|(recorded, _, _)| recorded == name).copied().unwrap_or_else(|| panic!("no recorded size for {name}"));
            assert!(prompt * 100 <= recorded_prompt * 105 && reference * 100 <= recorded_reference * 105, "{name} grew; measured: {}", shown.join(", "));
        }
    }

    /// Writes every render of [`kind_renders`] with its reference files into `$GENDB_RENDER_PROMPTS/<name>.md` and
    /// `<name>/<file>` for review. Writes files only.
    #[test]
    #[ignore = "renders the prompts for review: GENDB_RENDER_PROMPTS=<dir>; -- --ignored"]
    fn render_prompts_for_review() {
        let dir = std::path::PathBuf::from(std::env::var("GENDB_RENDER_PROMPTS").expect("GENDB_RENDER_PROMPTS"));
        for render in kind_renders() {
            std::fs::create_dir_all(dir.join(render.name)).unwrap();
            std::fs::write(dir.join(format!("{}.md", render.name)), &render.prompt).unwrap();
            for (file, text) in assembly::render(&render.kind).references {
                std::fs::write(dir.join(render.name).join(file), text + "\n").unwrap();
            }
        }
        // The engine's kinds: their instruction part and reference files (the whole prompt: the engine's render tests).
        for (name, phase) in [("step_engine", assembly::Phase::Step), ("init_engine", assembly::Phase::Initial)] {
            let kind = Kind { phase, session_line: "This is session 1 at scale sf1, seeded from v000.".into(), ..Kind::of(&json!({"general":{}}), Subject::Engine) };
            let rendered = assembly::render(&kind);
            std::fs::write(dir.join(format!("{name}-instructions.md")), rendered.prompt_text() + "\n").unwrap();
            std::fs::create_dir_all(dir.join(name)).unwrap();
            for (file, text) in rendered.references {
                std::fs::write(dir.join(name).join(file), text + "\n").unwrap();
            }
        }
    }
}
