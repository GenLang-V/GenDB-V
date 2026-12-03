//! The instruction layer and the reference layer of every session kind: the prompt's sections (Your job, Goal, Method
//! in the step, How GenDB decides, Limits, Where to read) and the reference files of the author's contract folder, each
//! built from the text parts (`prompts::texts`) by the tables of `prompts::layout` (one place for where each part
//! goes).
//!
//! A [`Kind`] is what decides the texts: the subject (a template query, the workload storage, the engine), the phase
//! (initial synthesis, initial synthesis with the case tools, the step of robust code synthesis) and the settings of
//! the session. [`Kind::design_kind`] names the layout of the design; the slots of the layout are filled with the
//! kind's static values (`layout::slots`), and the slots that depend on the session (the session line, the bar, the
//! target source, the validation and storage policies, the scale ladder, a continued session's earlier work) with
//! [`Kind::slot_values`]. A continued step session (`generalization::case_continue`) also gets the row `EARLIER` of
//! Where to read, after the first row.
//!
//! Three settings keep their own texts in the same structure: the correctness objective of a query author
//! ([`CORRECTNESS_GOAL`], [`CORRECTNESS_DECIDES`]), initial synthesis with the case tools on (the row of the case tools
//! and `cases.md`, for information), and the engine's runs of several workloads (`prompts::engine_policy` adds their
//! own sections to the prompt).
//!
//! [`APPROVED_GOAL_AND_METHOD`] selects the approved Goal and Method in place of the proposed ones (the approved words
//! are `prompts::generalization`'s and `prompts::texts`'s `METHOD_APPROVED_*`).

use super::generalization::{APPROVED_CASES_RULES, APPROVED_GOAL_STEP, STEP_METHOD_POINTER};
use super::layout;
use super::policy::{Objective, RuntimeTarget, reference_system};
use super::texts;
use crate::storage::flat::FIXED_FLAT;
use crate::storage::policy::{PHYSICAL_ONLY, UNRESTRICTED, storage_choices};
use serde_json::{Value, json};
use std::path::Path;

/// The switch of the Goal and Method (module documentation): `false` renders the proposed Goal and Method, `true` the
/// approved texts.
pub const APPROVED_GOAL_AND_METHOD: bool = false;

/// Whose session it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Subject {
    /// One template query.
    Query,
    /// The shared storage of one workload.
    Storage,
    /// The general engine.
    Engine,
}

impl Subject {
    /// The subject of a prepared context: the engine line's (`general`), the workload storage's (its scope), else a query.
    pub fn of(context: &Value) -> Subject {
        if context["general"].is_object() {
            Subject::Engine
        } else if context["scope"] == "verus_workload_storage" {
            Subject::Storage
        } else {
            Subject::Query
        }
    }
}

/// Which phase of synthesis the session is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Phase {
    /// Initial synthesis without the case tools.
    #[default]
    Initial,
    /// Initial synthesis with the case tools: the cases are for information.
    Informed,
    /// The step of robust code synthesis.
    Step,
}

impl Phase {
    /// The phase of a prepared context (`context["cases"]`: absent, `step` false, or `step` true).
    pub fn of(context: &Value) -> Phase {
        match &context["cases"] {
            cases if !cases.is_object() => Phase::Initial,
            cases if cases["step"] == true => Phase::Step,
            _ => Phase::Informed,
        }
    }
}

/// What decides the texts of one session (module documentation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kind {
    pub subject: Subject,
    pub phase: Phase,
    /// The storage policy's kind (`physical_only`, `unrestricted`, `fixed_flat`: the query reads plain arrays).
    pub storage_policy: String,
    /// The query session's objective (the other subjects state the execution-time texts).
    pub objective: Objective,
    /// The validation policy is `tests_and_references`, else `formal_proofs` (`context["validation"]["kind"]`; a
    /// context without it: `tests_and_references`, the request's default).
    pub tests_and_references: bool,
    /// The one reference system every target names, if any (else the faster of DuckDB and Umbra).
    pub reference_system: Option<String>,
    /// The factor of the early-stop bar of initial synthesis (5 when none is set).
    pub bar: u64,
    /// The engine's session line (`This is session N at scale S, seeded from V.`).
    pub session_line: String,
    /// The engine's run moves along a scale ladder (a run of one workload); a run of several workloads stays.
    pub scale_ladder: bool,
    /// A step session that continues an earlier session (`generalization::case_continue`): the facts name the earlier
    /// session's final report or the operator's findings (`files.earlier_report`, `files.findings`). Its prompt then
    /// says so (slot `EARLIER_WORK`, row `EARLIER`).
    pub earlier_work: bool,
}

impl Kind {
    /// The kind of a prepared context for `subject`.
    pub fn of(context: &Value, subject: Subject) -> Kind {
        let storage_policy = context["storage_policy"]["kind"].as_str().unwrap_or(UNRESTRICTED).to_string();
        let targets: Vec<RuntimeTarget> = match subject {
            Subject::Storage => context["statements"].as_array().into_iter().flatten()
                .flat_map(|s| serde_json::from_value::<Vec<RuntimeTarget>>(s["objective"]["runtime_targets"].clone()).unwrap_or_default()).collect(),
            _ => serde_json::from_value(context["runtime_targets"].clone()).unwrap_or_default(),
        };
        let of = |objective: &Value| objective["early_stop"]["min_speedup"].as_u64();
        let bar = of(&context["objective"]).or_else(|| context["statements"].as_array().into_iter().flatten().find_map(|s| of(&s["objective"]))).unwrap_or(5).max(1);
        let several = super::engine_general_sections::workloads_of(context).is_some() || super::engine_general_sections::stage_of(context).is_some();
        Kind {
            subject,
            phase: Phase::of(context),
            storage_policy: if subject == Subject::Engine { PHYSICAL_ONLY.to_string() } else { storage_policy },
            objective: if subject == Subject::Query { Objective::of(context) } else { Objective::Performance },
            tests_and_references: context["validation"]["kind"] != "formal_proofs",
            reference_system: reference_system(&targets).map(str::to_string),
            bar,
            session_line: String::new(),
            scale_ladder: !several,
            earlier_work: ["earlier_report", "findings"].iter().any(|name| context["files"][*name].is_string()),
        }
    }

    fn step(&self) -> bool {
        self.phase == Phase::Step
    }

    fn flat(&self) -> bool {
        self.storage_policy == FIXED_FLAT
    }

    /// The layout of the design that this kind renders (`layout::KINDS`).
    pub fn design_kind(&self) -> &'static str {
        match (self.subject, self.step(), self.flat()) {
            (Subject::Query, true, true) => "step_query_flat",
            (Subject::Query, true, false) => "step_query_designed",
            (Subject::Query, false, true) => "init_query_flat",
            (Subject::Query, false, false) => "init_query_designed",
            (Subject::Storage, true, _) => "step_storage",
            (Subject::Storage, false, _) => "init_storage",
            (Subject::Engine, true, _) => "step_engine",
            (Subject::Engine, false, _) => "init_engine",
        }
    }

    /// The values of the slots that depend on the session, in place of the layout's (module documentation).
    fn slot_values(&self) -> Vec<(&'static str, String)> {
        let source = self.reference_system.clone().unwrap_or_else(|| "the faster of DuckDB and Umbra".to_string());
        let speed = self.reference_system.as_ref().map_or_else(|| "significantly faster than the state-of-the-art engines".to_string(), |system| format!("faster than {system}"));
        let mut values = vec![
            ("BAR", format!("{}x", self.bar)),
            ("TARGET_SOURCE", source),
            ("HEADLINE_SPEED", speed),
            ("ONCE_RULE", if self.storage_policy == PHYSICAL_ONLY { " (under `physical_only`: exactly one time)".to_string() } else { String::new() }),
        ];
        if self.tests_and_references {
            values.push(("ANSWER_SOURCE", TESTS_AND_REFERENCES_ANSWERS.to_string()));
            values.push(("VALIDATION_STORAGE", TESTS_AND_REFERENCES_BUILD.to_string()));
        }
        if self.subject != Subject::Engine && !self.flat() && self.storage_policy != PHYSICAL_ONLY {
            values.push(("LIMITS_KIND", String::new()));
        }
        if self.earlier_work && self.step() {
            values.push(("EARLIER_WORK", "=EARLIER_WORK".to_string()));
        }
        if self.subject == Subject::Engine {
            values.push(("SESSION_LINE", self.session_line.clone()));
            if !self.scale_ladder {
                values.extend([("NEXT_SCALE", String::new()), ("NEXT_SCALE_REF", String::new())]);
            }
        }
        values
    }
}

/// The answers a query submission must match under the validation policy `tests_and_references` (slot
/// `ANSWER_SOURCE`; the design's text is for `formal_proofs`).
const TESTS_AND_REFERENCES_ANSWERS: &str = "the exact reference answers at every admission binding, and the generated tiny cases must pass,";
/// What a storage's build must also pass under `tests_and_references` (slot `VALIDATION_STORAGE`).
const TESTS_AND_REFERENCES_BUILD: &str = " It also builds over every tiny input of the statements that read its tables (`validation.json`).";

/// The Goal of a query author under the correctness objective (its own words).
pub const CORRECTNESS_GOAL: &str = "# Goal

Write the **simplest correct implementation**: straightforward code and proofs a reader can follow. Do no performance work: no parallelism and no extra structures unless the query or its proof needs them. The first exact verified submission (How GenDB decides) is admitted and ends the run; times are recorded but select nothing.";

/// How GenDB decides under the correctness objective (its own words).
pub const CORRECTNESS_DECIDES: &str = "# How GenDB decides

- **Correctness gate.** Verus checks the whole frozen crate (framework files plus your `src/agent`) with `--no-cheating` against the fixed final SQL claim, for every valid input, every allowed parameter binding and every worker count. The compiled library of that same directory must then pass the checks of the run's validation policy at every configured worker count (`validation.json`). A submission that fails is recorded and never promoted.
- **Admission.** The first submission that passes the gate is qualified and served, and the run ends: no further submission is requested, even below the submission limit.
- **Times.** The gate's runs at the benchmark bindings are timed (CURRENT FACTS, Host). The times are recorded but select nothing: there are no runtime targets, no ranking and no early stop.
- **Submissions.** You may submit up to the LEDGER limit. A rejected submission counts; local jobs never count. A submission whose evaluation failed in the framework (LATEST FEEDBACK says so) is not counted, and its verdict is never reused. A second unchanged resubmission in a row ends the run.";

/// The row of Where to read and the purpose of the cases' reference file in initial synthesis with the case tools on
/// (the cases are for information; the score stays on the given database).
const INFORMED_CASE_ADD: &str = "prepares the data of the case for your trials (`trial` with `case`). In initial synthesis your cases are for your information: your score stays on the given database.";

/// The value of `slot` for `kind`: the session's value, the layout's, or the default.
fn slot<'a>(kind: &str, values: &'a [(&'static str, String)], name: &str) -> Option<std::borrow::Cow<'a, str>> {
    if let Some((_, value)) = values.iter().find(|(slot, _)| *slot == name) {
        return Some(std::borrow::Cow::Borrowed(value.as_str()));
    }
    layout::slots(kind).iter().chain(layout::DEFAULTS).find(|(slot, _)| *slot == name).map(|(_, value)| std::borrow::Cow::Borrowed(*value))
}

/// `text` with every slot filled for `kind` (`@NAME@`: the slot's value; a value `=PART` and `@=PART@`: the part's
/// text, filled in turn). A slot without a value stays as it is (the tests find it).
fn fill(text: &str, kind: &str, values: &[(&'static str, String)]) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) = rest.find('@') {
        out.push_str(&rest[..start]);
        let after = &rest[start + 1..];
        let (direct, name_start) = if after.starts_with('=') { (true, &after[1..]) } else { (false, after) };
        let len = name_start.find(|c: char| !(c.is_ascii_uppercase() || c == '_')).unwrap_or(name_start.len());
        if len == 0 || !name_start[len..].starts_with('@') {
            out.push('@');
            rest = after;
            continue;
        }
        let name = &name_start[..len];
        let replacement = if direct {
            texts::part(name).map(|part| fill(part, kind, values))
        } else {
            slot(kind, values, name).map(|value| match value.strip_prefix('=') {
                Some(part) => texts::part(part).map_or_else(|| format!("@={part}@"), |part| fill(part, kind, values)),
                None => fill(&value, kind, values),
            })
        };
        match replacement {
            Some(text) => out.push_str(&text),
            None => out.push_str(&rest[start..start + 1 + usize::from(direct) + len + 1]),
        }
        rest = &name_start[len + 1..];
    }
    out.push_str(rest);
    out
}

/// One instruction section of the prompt, or one reference file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rendered {
    /// The prompt's instruction sections, in order: (heading, text).
    pub prompt: Vec<(String, String)>,
    /// The reference files: (file, text).
    pub references: Vec<(String, String)>,
}

impl Rendered {
    /// The prompt's instruction part, its sections joined.
    pub fn prompt_text(&self) -> String {
        self.prompt.iter().map(|(_, text)| text.as_str()).collect::<Vec<_>>().join("\n\n")
    }
}

/// The method of the step for `kind` (proposed, or approved: [`APPROVED_GOAL_AND_METHOD`]).
fn method(kind: &Kind, design: &str, values: &[(&'static str, String)]) -> String {
    let text = match (APPROVED_GOAL_AND_METHOD, kind.subject) {
        (false, _) => texts::METHOD,
        (true, Subject::Query) => texts::METHOD_APPROVED_TEMPLATE,
        (true, Subject::Storage) => texts::METHOD_APPROVED_STORAGE,
        (true, Subject::Engine) => texts::METHOD_APPROVED_ENGINE,
    };
    fill(text, design, values)
}

/// The step's Goal with the approved words (decision O1's fallback): the approved merged Goal, its pointer to the
/// Method, the storage session's subject, and the approved rules of a case.
fn approved_goal(kind: &Kind, design: &str, values: &[(&'static str, String)]) -> String {
    let subject = if kind.subject == Subject::Storage { format!("\n{}\n\n", fill(texts::GOAL_STORAGE_SUBJECT, design, values)) } else { "\n".to_string() };
    let engineered = match kind.subject {
        Subject::Engine => "the engine",
        Subject::Storage => "the storage",
        Subject::Query => "the code",
    };
    APPROVED_GOAL_STEP
        .replace("@SUPPORTED_QUERIES@", if kind.subject == Subject::Engine { " or of every supported query" } else { "" })
        .replace("@GOAL_ROBUST@", &fill(texts::GOAL_ROBUST, design, values))
        .replace("@NO_TRICKS@", texts::NO_TRICKS)
        .replace("@STEP_METHOD_POINTER@", STEP_METHOD_POINTER)
        .replace("@GOAL_STEP_SUBJECT@\n", &subject)
        .replace("@GOAL_STEP_CLOSE@", &APPROVED_CASES_RULES.replace("@ENGINEERED@", engineered))
}

/// The instruction sections and the reference files of `kind` (module documentation).
pub fn render(kind: &Kind) -> Rendered {
    let design = kind.design_kind();
    let layout = layout::layout(design).expect("every kind has a layout");
    let values = kind.slot_values();
    let correctness = kind.subject == Subject::Query && kind.objective == Objective::Correctness;
    let mut prompt: Vec<(String, String)> = vec![];
    for (heading, parts) in layout.prompt {
        let text = match *heading {
            "Goal" if correctness => CORRECTNESS_GOAL.to_string(),
            "Goal" if kind.step() && APPROVED_GOAL_AND_METHOD => approved_goal(kind, design, &values),
            "Method" => method(kind, design, &values),
            "How GenDB decides" if correctness => CORRECTNESS_DECIDES.to_string(),
            _ => parts.iter().map(|part: &&str| fill(texts::part(part).unwrap_or_default(), design, &values)).collect::<Vec<_>>().join("\n\n"),
        };
        prompt.push((heading.to_string(), text));
    }
    let mut rows: Vec<&str> = layout.rows.to_vec();
    let mut references: Vec<(String, String)> = layout.reference.iter()
        .map(|(file, parts): &(&str, &[&str])| (file.to_string(), parts.iter().map(|part| fill(texts::part(part).unwrap_or_default(), design, &values)).collect::<Vec<_>>().join("\n\n")))
        .collect();
    // Initial synthesis with the case tools on: the cases' row and file, for information (module documentation).
    if kind.phase == Phase::Informed && !rows.contains(&"CASES") {
        rows.insert(1, "CASES");
        let mut informed = values.clone();
        informed.push(("CASE_ADD_MEANING", INFORMED_CASE_ADD.to_string()));
        let case_kind = match kind.subject {
            Subject::Query if kind.flat() => "step_query_flat",
            Subject::Query => "step_query_designed",
            Subject::Storage => "step_storage",
            Subject::Engine => "step_engine",
        };
        references.insert(0, ("cases.md".to_string(), fill(texts::REF_CASES, case_kind, &informed)));
    }
    // A storage policy other than `physical_only`: its file states that policy (its own words).
    if kind.storage_policy != PHYSICAL_ONLY {
        if let Some((_, text)) = references.iter_mut().find(|(file, _)| file == "storage-policy.md") {
            *text = format!("# Storage policy: {}\n\nYou may choose {}; every choice must be proved against the fixed storage obligation.", kind.storage_policy, storage_choices(&kind.storage_policy));
        }
    }
    // A continued step session: where its earlier work is, right after where to start (module documentation).
    if kind.earlier_work && kind.step() && !rows.contains(&"EARLIER") {
        rows.insert(1.min(rows.len()), "EARLIER");
    }
    let table: Vec<String> = rows.iter().filter_map(|row| layout::ROWS.iter().find(|(name, _, _)| name == row)).map(|(_, when, read)| format!("| {when} | {read} |")).collect();
    prompt.push(("Where to read".to_string(), format!("{}\n{}", texts::WHERE_HEAD, table.join("\n"))));
    Rendered { prompt, references }
}

/// The description of the tool `name` that the model sees (`layout::TOOLS`), for the template kinds; the engine's tools
/// keep their own descriptions (`tools::tool_list`).
pub fn tool_description(name: &str) -> Option<&'static str> {
    layout::TOOLS.iter().find(|(tool, _, _, _)| *tool == name).and_then(|(_, _, description, _)| texts::part(description))
}

/// The redesigned refusal or error message `text` (`prompts::texts::MSG_*`) with its placeholders filled (`<name>` ->
/// value) and without its leading class (`refusal: `, `missing_input: `, and a refusal's code), which the error type
/// prints itself.
pub fn message(text: &str, values: &[(&str, &str)]) -> String {
    let mut text = text.to_string();
    for (placeholder, value) in values {
        text = text.replace(placeholder, value);
    }
    for class in ["refusal: case_trial_required: ", "refusal: case_disk_limit: ", "refusal: ", "missing_input: "] {
        if let Some(rest) = text.strip_prefix(class) {
            return rest.to_string();
        }
    }
    text
}

/// Writes the reference files of `kind` into the contract folder `contract` and returns the contract index's `guides`:
/// one entry per file, its path and its purpose (`layout::PURPOSE`).
pub fn write_guides(contract: &Path, kind: &Kind) -> std::io::Result<Value> {
    let mut guides = vec![];
    for (file, text) in render(kind).references {
        let path = contract.join(&file);
        std::fs::write(&path, format!("{text}\n"))?;
        let purpose = layout::PURPOSE.iter().find(|(name, _)| *name == file).map_or("", |(_, purpose)| purpose);
        guides.push(json!({"file":path,"purpose":purpose}));
    }
    Ok(Value::Array(guides))
}

/// Writes the reference files of the session of a prepared context (its kind: [`Kind::of`]) into its contract folder
/// (`files.author_contract`'s) and records them as `guides` in that index. For a role whose contract writer does not
/// know the session's phase (the step's engine session); a missing or unreadable index is left as it is.
pub fn refresh_guides(context: &Value, kind: &Kind) -> std::io::Result<()> {
    let Some(index_file) = context["files"]["author_contract"].as_str().map(Path::new) else { return Ok(()) };
    let Some(contract) = index_file.parent() else { return Ok(()) };
    let guides = write_guides(contract, kind)?;
    let Ok(mut index) = std::fs::read(index_file).map_err(drop).and_then(|bytes| serde_json::from_slice::<Value>(&bytes).map_err(drop)) else { return Ok(()) };
    index["guides"] = guides;
    std::fs::write(index_file, serde_json::to_vec_pretty(&index).unwrap_or_default())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// One kind per subject, phase and setting.
    pub(crate) fn every_kind() -> Vec<Kind> {
        let mut kinds = vec![];
        for subject in [Subject::Query, Subject::Storage, Subject::Engine] {
            for phase in [Phase::Initial, Phase::Informed, Phase::Step] {
                for policy in [FIXED_FLAT, PHYSICAL_ONLY, UNRESTRICTED] {
                    for objective in [Objective::Performance, Objective::Correctness] {
                        for tests_and_references in [false, true] {
                            if (subject != Subject::Query && (policy == FIXED_FLAT || objective == Objective::Correctness)) || (subject == Subject::Engine && policy != PHYSICAL_ONLY) {
                                continue;
                            }
                            kinds.push(Kind { subject, phase, storage_policy: policy.to_string(), objective, tests_and_references, reference_system: None, bar: 5,
                                session_line: "This is session 1 at scale sf1, seeded from v000.".into(), scale_ladder: true, earlier_work: false });
                        }
                    }
                }
            }
        }
        kinds
    }

    /// A continued step session (its facts name the earlier report or the findings): Your job names the earlier work right
    /// after What exists, and Where to read has the row of the earlier report after where to start; any other session, and
    /// initial synthesis, has neither. The two parts of robust (no cliff, then fast) are in the step's Goal only.
    #[test]
    fn a_continued_session_names_its_earlier_work_and_its_row() {
        let context = json!({"objective":{"kind":super::super::policy::PERFORMANCE_OBJECTIVE},"cases":{"step":true},"storage_policy":{"kind":FIXED_FLAT},"files":{"earlier_report":"/c/earlier-report.md","findings":"/c/findings.md"}});
        let continued = render(&Kind::of(&context, Subject::Query)).prompt_text();
        let exists = continued.find("- **What exists.**").unwrap();
        let earlier = continued.find("- **Earlier work.** An earlier session attacked this code and fixed it; the incumbent is its result.").expect(&continued);
        let makes = continued.find("- **What you make.**").unwrap();
        assert!(exists < earlier && earlier < makes, "{continued}");
        assert!(continued.contains("| start an author call | `files.notes`; the incumbent's notes (CURRENT FACTS, Incumbent); then the code |\n| continue an earlier session's work | `files.earlier_report` (its final report)"), "{continued}");
        assert!(continued.contains("Robust has two parts, in this order.") && continued.contains("1. **No cliff.**"), "{continued}");
        let fresh = render(&Kind::of(&json!({"objective":{"kind":super::super::policy::PERFORMANCE_OBJECTIVE},"cases":{"step":true},"storage_policy":{"kind":FIXED_FLAT},"files":{}}), Subject::Query)).prompt_text();
        assert!(!fresh.contains("Earlier work") && !fresh.contains("continue an earlier session's work") && fresh.contains("Robust has two parts"), "{fresh}");
        let initial = render(&Kind::of(&json!({"objective":{"kind":super::super::policy::PERFORMANCE_OBJECTIVE},"storage_policy":{"kind":FIXED_FLAT},"files":{"findings":"/c/findings.md"}}), Subject::Query)).prompt_text();
        assert!(!initial.contains("Earlier work") && !initial.contains("continue an earlier session's work") && !initial.contains("Robust has two parts"), "{initial}");
    }

    /// Every slot of every kind is filled, in the prompt and in each reference file (also for a continued step session).
    #[test]
    fn every_kind_renders_without_an_unfilled_slot() {
        for kind in every_kind().into_iter().flat_map(|kind| [Kind { earlier_work: true, ..kind.clone() }, kind]) {
            let rendered = render(&kind);
            for (name, text) in rendered.prompt.iter().chain(&rendered.references) {
                let left: Vec<&str> = text.match_indices('@').map(|(i, _)| &text[i..(i + 30).min(text.len())]).filter(|s| s[1..].starts_with(|c: char| c.is_ascii_uppercase() || c == '=')).collect();
                assert!(left.is_empty(), "{:?} {name}: {left:?}", kind.design_kind());
            }
        }
    }
}
