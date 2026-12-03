//! The fixed Markdown sections of the general engine line's prompt, assembled by `prompts::engine_policy::general_author_prompt` with the call's
//! data sections (`prompts::engine_facts::general`).
//!
//! Order: goal (build the fastest verified engine as soon as possible, and the score that decides), the request's main
//! direction when it sets one, how to work (work fast, global view, freedom, sub-agents), what is fixed with the line's
//! rules, storage with the budget rule and the `physical_only` policy, the interpreter as fallback, design and proofs
//! (with the design space map, information only), the loop, inputs, tools, the submission and the host rules.
//! Every rule is stated once, where a reader looks for it; other sections point to it by the section's name. Pure
//! reference detail is in contract files the texts name (`storage-authoring.md`, `task.json` `fixed_files`).
//!
//! The texts teach the framework in plain words: no worked example, no threshold for the author's choices, and no name
//! of a query, template, table or column (a unit test checks the TPC-H and SEC-EDGAR names, the storage policy included).
//! The storage policy (`prompts::sections::PHYSICAL_ONLY_POLICY`), the host rules and the step's shared parts are the
//! texts of every kind (`prompts::assembly`); the line's own sections keep their own words for the proof, reuse,
//! parallelism and check-economy advice.
//!
//! A request's `engine.emphasis` (`controller::request::EngineEmphasis`) adds one section after the
//! goal that makes a direction the main one from the first version ([`emphasis_section`]: `co_optimization`, data and
//! query co-optimization); without it the section is absent and every other section is the same.
//!
//! Two shapes of the run ([`Shape`]): **one line** (one branch: every version builds on the best
//! version, and nothing is said of branches, other branches' directions, merges or rebases), or **branches** (the
//! island model, kept for runs with several branches). Numbers that are facts of the run are
//! placeholders the policy fills from the context: `@CALL_LIMIT@`, `@MEMORY_LIMIT@`, `@BRANCHES@`, `@VARIANT_KINDS@`.
//!
//! Two kinds of run by workloads ([`Workloads`]): **one workload** (every text as before), or a **stage run** (one
//! engine for a goal workload and kept workloads, the context's `general.stage`). A
//! stage run adds the section Stage 2 after the goal and the main direction ([`GENERAL_STAGE`]) and changes four texts:
//! the goal (the goal workload's score; one scale per workload), what is fixed (ownership of the workload modules, one
//! crate per workload, the rules over every workload with the one-word name rule and rule 8 on workload modules), and
//! the loop (the evaluation's order; no scale move). Its workload names are the placeholders
//! `@GOAL_WORKLOAD@` and `@KEPT_WORKLOADS@`. The fixed texts name no table, column or template of either workload (unit
//! test, TPC-H and SEC-EDGAR names).
//!
//! A run of `engine.workloads` ([`Workloads::Set`]: one engine, general for any
//! schema, data and query of SQLSpec, tuned for the counted workloads; the context's `general.workloads`) adds the
//! section One engine for every workload in Stage 2's place ([`GENERAL_WORKLOADS`]): every counted workload decides
//! through the combined score, the check workloads must verify and answer, the root's sides, one crate per workload,
//! storage families, the default module and plans, the user's transition, storage, inputs and tools per workload and
//! the global view. It changes the goal (the combined score; one scale per workload), what is fixed (ownership of the
//! default module, families and plans; rules 8 to 12) and the loop (the evaluation's order; no
//! scale move). Its workload names are placeholders too (`@PRIMARY_WORKLOAD@`,
//! `@COUNTED_WORKLOADS@`, `@CHECK_WORKLOADS@`, `@KEPT_MEMBERS@`); the fixed texts also name no table, column or template
//! of the check fixture `anyschema` (unit test). When the request accepts only versions that are one engine
//! (`engine.workloads.require_one_engine`, the context's `general.require_one_engine`), that section states the rule in
//! one paragraph after its opening ([`GENERAL_ONE_ENGINE_RULE`]); without it the section is as before.

/// Whether the run serves one workload, or several with one engine (a stage run: the context's
/// `general.stage`; a run of `engine.workloads`: the context's `general.workloads`), which decides the
/// texts about workloads, crates, storage families and the order of a submission's evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Workloads {
    /// One workload: the texts as before stage runs.
    One,
    /// A stage run: one engine for a goal workload, whose score decides every submission, and kept workloads, which are
    /// verified, timed against the parent and shown, never deciding. Its texts name the workloads by the placeholders
    /// `@GOAL_WORKLOAD@` and `@KEPT_WORKLOADS@`, which the policy fills from the context.
    Stage,
    /// A run of `engine.workloads`: one engine for several workloads, each with a
    /// role: counted (its score is part of the combined score that decides every submission), check (verified and
    /// answered by every submission, never timed) or kept (timed and shown, never deciding); one crate per workload,
    /// storage families, the default module and plans. Its texts name the workloads by the placeholders
    /// `@PRIMARY_WORKLOAD@`, `@COUNTED_WORKLOADS@`, `@CHECK_WORKLOADS@` and `@KEPT_MEMBERS@`, which the policy fills
    /// from the context's workloads view ([`workloads_of`]).
    Set,
}

impl Workloads {
    /// The workloads of the run of a session's prepared context.
    pub fn of_context(context: &serde_json::Value) -> Self {
        if workloads_of(context).is_some() {
            Workloads::Set
        } else if stage_of(context).is_some() {
            Workloads::Stage
        } else {
            Workloads::One
        }
    }
}

/// The workloads view of a session's context in a run of `engine.workloads` (the workloads fixture,
/// `prompts::engine_facts::general::workloads`): the copy refreshed before each call (top-level `workloads`), else the
/// one the session was prepared with (`general.workloads`); `None` for every other run.
pub fn workloads_of(context: &serde_json::Value) -> Option<&serde_json::Value> {
    [&context["workloads"], &context["general"]["workloads"]].into_iter().find(|workloads| workloads.as_array().is_some_and(|w| !w.is_empty()))
}

/// The stage view of a session's context (the stage fixture, `prompts::engine_facts::general::stage`): the copy refreshed
/// before each call (`stage`), else the one the session was prepared with (`general.stage`); `None` for a run with one
/// workload.
pub fn stage_of(context: &serde_json::Value) -> Option<&serde_json::Value> {
    [&context["stage"], &context["general"]["stage"]].into_iter().find(|stage| stage.is_object())
}

/// The shape of a general-line run, which decides the texts about versions and branches.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// One branch: one line of versions, each built on the best version so far (the head).
    OneLine,
    /// Several branches (island model): branch heads, a main-line head, directions and merges.
    Branches,
}

impl Shape {
    /// The shape of a run with `branches` branch slots.
    pub fn of_branches(branches: usize) -> Self {
        if branches <= 1 { Shape::OneLine } else { Shape::Branches }
    }

    /// The shape of the run of a session's prepared context (`context.general.branches`: its branch slots).
    pub fn of_context(context: &serde_json::Value) -> Self {
        Self::of_branches(context["general"]["branches"].as_array().map_or(1, Vec::len))
    }

    /// How the texts name the best version: the head of the one line, or the main-line head over all branches.
    pub fn head(self) -> &'static str {
        match self {
            Shape::OneLine => "head",
            Shape::Branches => "main-line head",
        }
    }
}

/// The contract file with the reference detail of adding a storage (`prompts::engine_contract::general`).
pub const STORAGE_AUTHORING_FILE: &str = "storage-authoring.md";

/// MAIN DIRECTION: data and query co-optimization from the first version (request `engine.emphasis:
/// "co_optimization"`). It says where to put the work; what the Storage section states (the
/// budget and what follows from it, the rebuild at each scale) is not repeated, and it does not say how to split the
/// work across sub-agents (that is the lead's choice, How to work).
pub const GENERAL_CO_OPTIMIZATION: &str = r#"# Main direction: data and query co-optimization

This run makes data and query co-optimization (Storage) the main direction, from the first version. It says where to put the work; the goal, the rules, the storage policy and the loop are unchanged.

1. **Design the data and the queries together:** the storage layout, the column access layer and the operators as one design. Choose the encodings (narrow integers, dictionary codes for text, compact offsets), the sort order, the clustering and the skipping metadata together with the algorithms that read them.
2. **Build the access layer for encoded columns from the start.** Your operators then work on the encoded data, not on a plain copy of it; operators written first for the plain columns would have to be written again.
3. **The first storage change must compress** (the budget, Storage). Re-encoding the largest table alone can be enough."#;

/// A CONTINUED ENGINE (request `engine.seed_version`: the engine evolves over time; the proof gives
/// every supported query its answer, the agents add speed for new patterns): this run's root is another run's version,
/// its training set adds templates that engine was not built for, and the user's rule for the others. The seed, its
/// templates and the new ones are the context's (`general.seed`, filled by `engine_policy`), so the text names none.
pub const GENERAL_CONTINUED: &str = r#"# A continued engine

This run continues the engine of an earlier run. Its root `v000` is version @SEED_VERSION@ of the run `@SEED_RUN@`: that version's code, storages and notebook (`NOTES.md`), verified whole and timed alone again here (the earlier run's records are not inputs). Unlike the ladder in the Goal, this run starts and stays at the last scale of its ladder; its first scale only checks the variants.

- **Built for:** @SEED_TEMPLATES@. **New to it:** @NEW_TEMPLATES@. The engine already answers the new ones correctly (every version is verified for every supported query), but its fast paths were built for the shapes of the others.
- **Make the new templates fast** with general techniques: what speeds them up should also serve future queries of similar shapes, never one statement. CURRENT FACTS shows `v000`'s cells and profile for every template.
- **Keep what it was built for.** The score counts every template; the user asks that the engine not lose its performance on the templates it was built for.
- **Baselines.** A template that Umbra did not time has DuckDB's saved time as its baseline (`files.templates`); Umbra's total then does not exist, and DuckDB's total is the target at every worker count (CURRENT FACTS, Score)."#;

/// The section of a continued run ([`GENERAL_CONTINUED`]) when the session's context has `general.seed`; `None`
/// otherwise, and the section is then absent.
pub fn continued_section(context: &serde_json::Value) -> Option<&'static str> {
    context["general"]["seed"].is_object().then_some(GENERAL_CONTINUED)
}

/// The section of the request's `engine.emphasis` as a session's context carries it (`general.emphasis`), placed after
/// the goal; `None` when the request sets none (or an unknown value), and the section is then absent.
pub fn emphasis_section(context: &serde_json::Value) -> Option<&'static str> {
    use crate::controller::request::EngineEmphasis;
    match context["general"]["emphasis"].as_str() {
        Some(name) if name == EngineEmphasis::CoOptimization.name() => Some(GENERAL_CO_OPTIMIZATION),
        _ => None,
    }
}

/// STAGE 2: in a stage run,
/// after the goal and the main direction, what the second workload changes: the goal workload decides, the kept
/// workloads are verified, timed and shown; the out-of-the-box record; one crate per workload with its module; general
/// code with a small plan per workload (the user's direction: storage code serves any supported schema and data, a new workload
/// needs a new plan, not new code; the head's storage code written for the kept workload's tables is replaced by general
/// code and a plan); storage, inputs and tools per workload; the global view across workloads. The evaluation's order
/// is in the loop ([`the_loop`]), the rules in What is fixed ([`fixed`]).
pub const GENERAL_STAGE: &str = r#"# Stage 2: a second workload

This run is the second stage of one engine. The version it starts from was built for @KEPT_WORKLOADS@; the same engine now also serves @GOAL_WORKLOAD@.

- **The goal: make the same engine fast on @GOAL_WORKLOAD@.** Its score decides every submission (Goal).
- **Keep @KEPT_WORKLOADS@.** Every submission must verify, and agree with the saved answers, on every workload. A kept workload is timed against the parent for every accepted version and shown (CURRENT FACTS, Workloads), but it does not decide. The user asks that the engine not lose its performance there. How a submission is evaluated across workloads: The loop.
- **Out of the box.** When the run was prepared, GenDB froze, checked and, where it could, timed that version's code on @GOAL_WORKLOAD@: CURRENT FACTS, Out of the box.
- **One engine, one crate per workload.** `src/agent/**` is the engine, shared by every workload. Each workload adds a small module, `workloads/<name>/**`: for workload W, GenDB copies `workloads/W/**` into W's crate as `src/agent/workload/**` at freeze and verifies that crate whole against the same fixed entry, over W's schema, storages and declared constraints. Shared code reaches the module as `crate::agent::workload::…`, so every module offers the same items; rustc checks each crate. Never create `src/agent/workload` in your workspace (refused). Without any `workloads/` directory, `src/agent/**` alone is every workload's crate.
- **General code, small plans.** Query processing and the code that builds and reads storages (layouts, encodings, compression, indexes, metadata) are general: written for any supported schema and data, parameterized by tables, columns and types, never for one benchmark's tables; @GOAL_WORKLOAD@ and @KEPT_WORKLOADS@ are two cases that test it. A workload module holds only its plan (data: which tables and columns get which layout, encoding or index) and the opening of its storages as the engine's tables, with the proofs that needs (rule 8); a new workload should need a new plan, not new code. The storage code the start version wrote for the tables of @KEPT_WORKLOADS@ is to be replaced in this stage by general code and a plan: its storages are then built once by the general builders, and @KEPT_WORKLOADS@ must keep verifying and answering correctly. CURRENT FACTS shows each module's size.
- **Storage per workload.** The manifest lists each workload's uses (`workloads[]`: `{name, storage_uses, modules}`; the top-level `storage_uses` is empty and `modules` lists the shared files; its schema: `task.json` `manifest`). Each workload has its own library, plain storage and budget; coverage, one copy of each column, the policy and the budget rule (Storage) hold per workload, at its scale.
- **Inputs and tools per workload.** Each workload's templates, data, bindings, baselines and budget rule: `files.workloads.<name>`. The tools take `workload` (default: the goal): which crate, data, library and saved answers a job uses. Check a kept workload's crate before you submit: a submission better on the goal that fails on a kept workload is refused.
- **Global view across workloads.** Look for what the workloads share; a technique that speeds up both counts twice."#;

/// The Stage 2 section ([`GENERAL_STAGE`]) when the session's context has a stage view ([`stage_of`]); `None` for a run
/// with one workload, and the section is then absent.
pub fn stage_section(context: &serde_json::Value) -> Option<&'static str> {
    stage_of(context).map(|_| GENERAL_STAGE)
}

/// ONE ENGINE FOR EVERY WORKLOAD: in a run of
/// `engine.workloads`, after the goal and the main direction, in Stage 2's place: the roles; every counted workload
/// decides through the combined score, with the user's keep rule and no guard; the check workloads verify and answer;
/// the root's sides, both verified versions; one crate per workload; storage families, the default module and plans;
/// the user's transition; storage, inputs and tools per workload; the global view. The
/// evaluation's order is in the loop ([`the_loop`]), the rules (8 to 12) in What is fixed ([`fixed`]), the family
/// detail in [`STORAGE_AUTHORING_FILE`].
pub const GENERAL_WORKLOADS: &str = r#"# One engine for every workload

This run builds one engine for several workloads, each with its own schema, data, templates, library and scale. The user's words: "make it one engine, general to support any schema, data, and query supported by SQLSpec", with its performance tuned for the counted workloads; "in the future, it will be open-sourced and I will evolve it for more schemas, workloads, and hardwares". Every workload has a role (CURRENT FACTS, Workloads): counted (@COUNTED_WORKLOADS@), check (@CHECK_WORKLOADS@) and kept (@KEPT_MEMBERS@).

- **Every counted workload decides, through the sum.** Each submission is timed on every counted workload against the parent's side of that workload, and the combined score decides (Goal). The user asks that the engine not lose its performance on any workload. No guard refuses a loss on one workload that a larger gain on another outweighs, but every timing shows each workload.
- **A check workload must verify and answer.** It has a schema and data of its own (GenDB's generality fixture: tiny data over every stored SQLSpec type, nullable and NOT NULL columns, single, composite and text keys, an empty table and an all-NULL column). Every submission verifies its crate whole and answers every template at every visible binding there with the saved answers, before any timing (rule 12); it is never timed and not in the score. Shared code that depends on another workload's schema does not compile, verify or answer there.
- **A kept workload** is verified, timed against the parent's side of that workload and shown for every accepted version, never deciding.
- **The root's sides.** This run's root `v000` has one side per workload, each verified whole and timed alone (a check workload: answered) when the run was prepared (CURRENT FACTS, The root's sides). A workload with a seed gets that seed's code, module and storages; a workload without one gets the primary seed's code where it verifies there, else version 0. Your workspace starts from the side of @PRIMARY_WORKLOAD@, the primary workload, with its notebook. Every other side's code, module, storage author files, notebook and manifest are read-only under `root-sides/<name>/` in your workspace, and the code of the sides' common ancestor under `root-sides/ancestor/` when GenDB found one. Each side is a verified version, so you may start from either; how to merge them (for example with `diff3` against the ancestor) is your choice. Your first workspace holds only the primary's module: until you bring another workload's module over from its side (`root-sides/<name>/code/workloads/`) or move that workload to the default module and families, its crate does not freeze, so merging is the first submission's work. The first submission is judged on each workload against that workload's side.
- **One engine, one crate per workload.** `src/agent/**` is the engine, shared by every workload. At freeze GenDB composes one crate per workload from `src/agent/**`, that workload's module copied in as `src/agent/workload/**` (its own `workloads/<name>/**` where rule 11 allows one, else the default module `workloads/default/**`) and the instances of the storage families it reads, all over that workload's schema, storages and declared constraints; each crate is verified whole against the same fixed entry. Shared code reaches the module as `crate::agent::workload::…`, so every module offers the same items; rustc checks each crate. Never create `src/agent/workload` in your workspace (refused).
- **Storage families, written once.** A storage you add is a storage family (rule 9): one shared builder and interface under `storages/<family>/`, whose store is `crate::stores::<family>` in every instance. GenDB composes it into each workload that reads it as one storage over that workload's whole schema (every table and column), built from its plain flat storages, with the part slots of the family's template expanded per table and column type, and two generated files that make the builder and the opening schema-free: `schema_exec.rs` (`crate::schema_exec`: each column's type and nullability at run time) and `whole_schema.rs` (`crate::whole_schema`: `lemma_<family>`, the store's relations are every table of the schema). Then it is an ordinary storage: verified, built, checked against the policy and the budget, and admitted in that workload's library. The family's files and the template's parts: `storage-authoring.md`.
- **The default module and plans.** The default module `workloads/default/` is shared code (scanned like `src/agent/**`, with rule 8): it opens the family stores, or before the first family the plain flat storages, by table id. A workload tunes a family only through its plan `plans/<name>/<family>.rs` (else the family's `default_plan.rs`): data only (rule 10), such as which table to sort by which column or which columns get zone maps, checked by the builder at run time (an inapplicable entry is ignored, never unsound) and never read by the engine, which learns the layout from the stored parts. A new schema then needs no code, only an optional plan.
- **The transition**. By the end, every workload is served by the default module over storage families. The start version is not general: its workload-specific storages and the own modules that open them (CURRENT FACTS, Workloads) are allowed only as inherited, and they are to be replaced early: put a workload on a family, rebuild its storages with the family's builder at its scale, then delete its own module (rule 11 then requires it). Every version on the way stays verified and correct on every workload. CURRENT FACTS shows each workload's own module, inherited storages and plan.
- **Storage per workload.** The manifest names the families (`families[]`), the default module's files (`default_modules`) and each workload's uses (`workloads[]`: `{name, storage_uses, modules}`; its schema: `task.json` `manifest`; where `workloads/`, `plans/` and `storages/` lie: `task.json` `you_own`). Each workload has its own library, plain storage and budget; coverage, one copy of each column, the policy and the budget rule (Storage) hold per workload, at its scale; a check workload's storage is exempt from the budget.
- **Inputs and tools per workload.** Each workload's templates, data, bindings, baselines and budget rule: `files.workloads.<name>`. The tools take `workload` (default: the primary): which crate, data, library and saved answers a job uses. Check every workload's crate before you submit, the check workloads' included: a submission that fails on any workload is refused.
- **Global view across workloads.** Look for what the workloads share: a general technique speeds up every workload whose templates have its pattern, and each of them counts in the score."#;

/// ONLY ONE ENGINE IS ACCEPTED (request `engine.workloads.require_one_engine`; `engine::stage::one_engine`): one
/// paragraph of the section One engine for every workload, after its opening paragraph, only when the request sets the
/// rule (the context's `general.require_one_engine`): the next accepted version must be one engine, what one engine
/// is, the refusal before any build or timing, and that the first one may be slower (generality first).
pub const GENERAL_ONE_ENGINE_RULE: &str = "**Only a version that is one engine can be accepted now** (the request's `engine.workloads.require_one_engine`). One engine: every workload is served by the default module `workloads/default/` over storage families (or plain flat storages); no workload has a module of its own, and no workload reads an inherited workload-specific storage (CURRENT FACTS, Workloads; `version.json` `general.one_engine`). A submission that is not one engine is refused right after its freeze, before any build or timing (`not_one_engine`). Generality comes first: while the head is not one engine, the first one-engine version may be slower than the head; it is accepted when it is correct (every crate verified whole, its storages built, every check workload's answers and every counted cell finished with agreeing answers), and from then on the combined score decides as before.";

/// The section One engine for every workload ([`GENERAL_WORKLOADS`]) when the session's context has a workloads view
/// ([`workloads_of`]), with [`GENERAL_ONE_ENGINE_RULE`] after its opening paragraph when the context sets
/// `general.require_one_engine`; `None` for every other run, and the section is then absent.
pub fn workloads_section(context: &serde_json::Value) -> Option<String> {
    workloads_of(context)?;
    if context["general"]["require_one_engine"] != true {
        return Some(GENERAL_WORKLOADS.to_string());
    }
    // The opening paragraph ends where the first bullet starts.
    let (opening, bullets) = GENERAL_WORKLOADS.split_once("\n\n- ")?;
    Some(format!("{opening}\n\n{GENERAL_ONE_ENGINE_RULE}\n\n- {bullets}"))
}

/// FIXED: the claim and the entry, the supported set and the entry's statuses, ownership, the whole-crate check, and the
/// general line's rules (`rules.json` `engine_rules`). A stage run ([`Workloads::Stage`]) owns a module per workload and
/// verifies one crate per workload; its rules cover every workload's names and constants, check the variants per
/// workload and add rule 8, the workload modules' rule. A run of several workloads ([`Workloads::Set`])
/// also owns the default module, the storage families and the plans, and adds rules 9 to 12 (R3
/// `storage_family_required`, R4 `plan_is_data`, R5 `workload_module_scope`, R6 the check workloads).
pub fn fixed(workloads: Workloads) -> String {
    // A stage run and a run of several workloads share the per-workload texts (one crate per workload, the union of the
    // workloads' names, the variants per workload, rule 8).
    let stage = workloads != Workloads::One;
    let set = workloads == Workloads::Set;
    let own = if set {
        r#"- **You own** `src/agent/**` (the engine, shared by every workload), `workloads/default/**` (the default module), `workloads/<name>/**` (a workload's own module, only where rule 11 allows one), `storages/<family>/**` (the storage families you write), `plans/<name>/<family>.rs` (a workload's plans) and the author roots of storages you add (One engine for every workload). The entry, its claim and statuses, the AST codec and every framework file of each workload's crate and of each family instance are fixed and regenerated at freeze for that workload's schema and storages (the file list: `task.json` `fixed_files`)."#
    } else if stage {
        r#"- **You own** `src/agent/**` (the engine, shared by every workload), `workloads/<name>/**` (each workload's module, Stage 2) and the author roots of storages you add. The entry, its claim and statuses, the AST codec and every framework file of each workload's crate are fixed and regenerated at freeze for that workload's schema and storages (the file list: `task.json` `fixed_files`)."#
    } else {
        r#"- **You own** `src/agent/**` of the engine crate and the author roots of storages you add. The entry, its claim and statuses, the AST codec and every framework file of your crate are fixed and regenerated at freeze (the file list: `task.json` `fixed_files`)."#
    };
    let whole = if stage { r#"- **Every version is verified whole:** Verus checks each workload's whole crate with `--no-cheating`."# } else { r#"- **Every version is verified whole:** Verus checks the whole crate with `--no-cheating`."# };
    let one_word = if stage { r#" In this run the names are those of every workload's schema, and a column name of one word (no `_`) is refused only inside a literal: as an identifier or a segment of one it is reported, not refused."# } else { "" };
    let constants_of = if stage { " (of any workload)" } else { "" };
    let variants = if stage {
        r#"6. **Variants** (gating): frozen rewrites of a workload's templates that keep their meaning exactly must return their template's saved answers; an evaluation checks each workload's variants at that workload's first scale (their kinds and counts: CURRENT FACTS). The final evaluation also times them against their templates and reports the ratios to the reviewer, with no threshold; a large ratio is a reason for review."#
    } else {
        r#"6. **Variants** (gating): frozen rewrites of each template that keep its meaning exactly (kinds: @VARIANT_KINDS@) must return their template's saved answers; every evaluation checks each of them at the first scale of the ladder. The final evaluation also times them against their templates and reports the ratios to the reviewer, with no threshold; a large ratio is a reason for review."#
    };
    let workload_modules = if set {
        r#"
8. **Workload modules process no queries** (`workload_module_statement`, gating): files under `agent/workload/` (the default module or a workload's own module, in each crate) name no statement type, AST path or the AST codec (`EOrderedQuery`, `EQuery`, `EPred`, `EExpr`, `exec::ast`, `spec::ast`, `gendb_ast_codec` and the like). A module opens its workload's storages as the engine's tables, with the proofs that needs; its size and item kinds are reported with every evaluation.
9. **New storages are family storages** (`storage_family_required`, gating): every storage a submission adds is a use of a storage family (`{name, family}` in a workload's `storage_uses`); a storage of one workload's own (a `workspace` use) is refused. Uses of the inherited admitted storages stay allowed.
10. **Plans are data** (`plan_is_data`, gating): a plan `plans/<name>/<family>.rs` and a family's `default_plan.rs` hold only `use` lines, comments, `verus!` and one `pub fn plan()` without parameters whose body is data: struct literals, paths, constructors with an uppercase name, `vec![…]`, numbers, `true` and `false`. No function or method call, operator, text literal, `if`, `match`, loop, `let`, closure or proof block (the exact rule: `rules.json`).
11. **Own modules only beside inherited storage** (`workload_module_scope`, gating): a workload that reads only family storages and plain flat storages has no module of its own and uses the default module; `workloads/<name>/` is allowed only while that workload reads an inherited storage that is neither a family's nor a plain flat storage.
12. **Check workloads verify and answer** (gating): every check workload's crate verifies whole, and every template at every visible binding agrees with the saved answers there."#
    } else if stage {
        r#"
8. **Workload modules process no queries** (`workload_module_statement`, gating): files under `agent/workload/` (a workload's module in its crate) name no statement type, AST path or the AST codec (`EOrderedQuery`, `EQuery`, `EPred`, `EExpr`, `exec::ast`, `spec::ast`, `gendb_ast_codec` and the like). A workload module holds its workload's plan and opens its storages as the engine's tables, with the proofs that needs; its size and item kinds are reported with every evaluation (Stage 2)."#
    } else {
        ""
    };
    format!(
        r#"# What is fixed

- **The claim** (`final-claim.json`; the engine entry `gendb-verus-engine-entry-v1`, `fixed/engine_entry.rs`): for every supported query and every database bound to the stored parts under the declared integrity constraints, the engine's answer is an outcome the SQL meaning allows: allowed rows (any tie order, any tie choice at a LIMIT boundary), the exact SQL error, or `Capacity` only outside `capacity_domain`. Under the trusted assumptions every call terminates with such an outcome.
- **The supported set:** every query with `wf_ordered(schema_spec(), q)`, the whole SQLSpec fragment over this schema, nested to any depth, correlated subqueries included. The entry decides it with the verified `check_ordered` before your code runs; you cannot narrow it, and every version answers every supported query. Before your code, the entry also returns `Refused` (a worker count outside 1..=64), `Malformed` (AST bytes that do not decode) and `ParamRefused` (a decoded query that is not well typed).
{own} The one author-facing signature is `crate::agent::engine` (`obligations.json` `engine`): it receives the stored parts of every storage the engine reads (`Stores`), the query, the worker count and the parallel dispatch, and its ensures must imply `answer_meets(old(stores)@, view_ordered(*q), r)`.
{whole} Never weaken, assume or bypass the claim: the source scanner refuses `assume`, `admit`, `external_body` and similar escapes (`rules.json`).

## The rules of this line

Checked at freeze and again at admission (`rules.json` `engine_rules`):

1. **The interpreter is allowed** inside your proof (Fallback).
2. **No schema names in engine code** (`schema_name`, gating). Engine code works for any schema, so it names none of this one. In the code of your `agent/` files and of the interface and builder files of every storage you add: no column name of the schema as an identifier, as `_`-separated segments of an identifier (in any case), or inside a string, byte string or char literal; and no table name of the schema inside such a literal or after `stores::` or `stores.`. Comments are not scanned; other table-name words in identifiers are reported, not refused.{one_word} Schema knowledge enters as data: `schema_exec()`, the generated access by table id and column id (`crate::flat_tables`; `crate::sources_flat` in a storage builder) and storage declarations.
3. **No template constants** (`template_constant`, gating): your `agent/` files contain no text or date constant of a training template's SQL{constants_of}, and no table of AST fragments with fixed table or column indices (`ast_fragment_table`).
4. **No template dispatch** (review): no decision on a whole query's shape or constants ("if this is that template, run that code"), no per-query tuning tables, no rule keyed to literal values. A planner rule fires on a local pattern for any tables and columns that meet its stated facts; fusing a chain such as scan, filter and aggregate is fine. Cost constants are global.
5. **No state between calls** (gating): no `static` items; every call starts from the stored parts.
{variants}
7. **State your reasons:** each submission's `rationale` names the query classes each change speeds up, and each part of a storage you add carries a `data_policy.why` that names its general use.{workload_modules}"#
    )
}

/// The evaluation steps of a submission (shared by both shapes; `rejected` names what stays when a submission is not
/// accepted, `admitted` what follows its admission). A stage run freezes every workload's crate, then
/// verifies, builds and times the goal workload, decides on the goal's score, and only then verifies, builds, times
/// (recorded, never deciding) and checks the variants of every kept workload, and admits in every workload's library.
/// In the step of robust code synthesis (`step`) the timing against the parent and the score decision are one step: the
/// step's timing against the head on the given data and on the held cases, and its decision (its Evaluation section).
fn evaluation_steps(rejected: &str, admitted: &str, workloads: Workloads, step: bool) -> String {
    const TIMING: &str = "for every cell, parent and candidate run back to back in fresh worker children under one timing lease, the order alternating from cell to cell, the load average recorded; each side of a cell is 1 warm call and @TIMED_CALLS@, and the median hot call is the cell's time (a warm call over the limit leaves the cell unfinished); every answer is compared with the saved answers (the exact rule, with the wait for a quiet host, the parent cells not run again and the re-timing of suspicious pairs: `performance.json` `submission_timing`)";
    let step_decision = |after: &str| format!("the timing and the decision of the step (Evaluation){after}");
    let (opening, items): (&str, Vec<String>) = match workloads {
        Workloads::One => {
            let mut items = vec![
                "freeze: the manifest, the storage uses, coverage of every column, the source rules (central scan, no `static` items, this line's rules) and storage composition".to_string(),
                "Verus on the whole crate with `--no-cheating`, 0 errors".to_string(),
                "storages: the new storages built, the storage policy and the budget (Storage)".to_string(),
            ];
            if step {
                items.push(step_decision(""));
            } else {
                items.push(format!("an interleaved timing against the parent at the current scale: {TIMING}"));
                items.push(format!("the score decision (Goal): the submission is accepted only if its score is better than the parent's in that same timing; otherwise it is recorded as an attempt and {rejected}"));
            }
            items.push("every variant runs at the first scale of the ladder, one call each at 64 workers, for its answer only; every answer must agree".to_string());
            items.push(format!("admission as the next version ({admitted}."));
            ("- **The evaluation of a submission**, every step gating, in order:", items)
        }
        Workloads::Stage => {
            let mut items = vec![
                "freeze of every workload's crate (`src/agent/**` with that workload's module): the manifest, each workload's storage uses, coverage of every column, the source rules (central scan, no `static` items, this line's rules) and storage composition".to_string(),
                "Verus on the goal workload's whole crate with `--no-cheating`, 0 errors".to_string(),
                "the goal's storages: the new storages built, the storage policy and the budget (Storage)".to_string(),
            ];
            if step {
                items.push(step_decision(", and no kept workload is verified or timed"));
            } else {
                items.push(format!("an interleaved timing against the parent on the goal workload at its scale: {TIMING}"));
                items.push(format!("the score decision (Goal): the submission is accepted only if the goal workload's score is better than the parent's in that same timing; otherwise it is recorded as an attempt and {rejected}, and no kept workload is verified or timed"));
            }
            items.push("then for every kept workload, in its own library: Verus on its whole crate (0 errors), its new storages, the policy and its budget; an interleaved timing against the parent's side of that workload at its scale, in the same way (recorded and shown, never deciding: a slower or unfinished cell does not refuse the submission, a wrong answer does); its variants at its first scale, one call each at 64 workers, for their answers only, every answer agreeing".to_string());
            items.push(format!("admission in every workload's library with the same lineage, as the next version ({admitted}."));
            ("- **The evaluation of a submission**, in order, every step gating except where said (Stage 2):", items)
        }
        Workloads::Set => {
            let mut items = vec![
                "freeze of every workload's crate (`src/agent/**` with that workload's module, and the instances of the families it reads): the manifest, each workload's storage uses, coverage of every column, the source rules over every workload's names (central scan, no `static` items, this line's rules) and storage composition".to_string(),
                "Verus on every workload's whole crate with `--no-cheating`, 0 errors".to_string(),
                "every workload's storages, in its own library: the new storages and family instances built, the storage policy, one copy and the budget (Storage; a check workload is exempt from the budget)".to_string(),
                "every check workload: every template at every visible binding at the smallest and the largest worker count, one call each, every answer agreeing with the saved answers; this comes before any timing".to_string(),
            ];
            if step {
                items.push(step_decision(", and no kept workload is timed"));
            } else {
                items.push(format!("on every counted workload, an interleaved timing against the parent's side of that workload at its scale: {TIMING}"));
                items.push(format!("the score decision (Goal): the submission is accepted only if the combined score is better than the parent's, from those same timings; otherwise it is recorded as an attempt with every workload's timing and {rejected}, and no kept workload is timed"));
            }
            items.push("then every kept workload: an interleaved timing against the parent's side of that workload at its scale, in the same way (recorded and shown, never deciding: a slower or unfinished cell does not refuse the submission, a wrong answer does)".to_string());
            items.push("every workload's variants at its first scale, one call each at 64 workers, for their answers only, every answer agreeing".to_string());
            items.push(format!("admission in every workload's library with the same lineage, as the next version ({admitted}."));
            ("- **The evaluation of a submission**, in order, every step gating except where said (One engine for every workload):", items)
        }
    };
    let last = items.len();
    let numbered: Vec<String> = items.iter().enumerate().map(|(i, item)| format!("  {}. {item}{}", i + 1, if i + 1 == last { "" } else { ";" })).collect();
    format!(
        r#"{opening}
{}

  A wrong answer refuses the submission and is flagged for the operator's review. A failure of the framework is not yours: that submission is evaluated again.
- **The final evaluation** is separate: the full protocol (the version timed alone, 1 warm + 3 hot calls per cell at every worker count, every template at every visible binding, the variants timed at the scale, and a profile) runs only for the final numbers, never for a submission.
- **Framework safety limits**, the same for every version: every engine call ends at @CALL_LIMIT@ of wall time and at @MEMORY_LIMIT@ of anonymous memory, and such a call leaves its cell unfinished. They are not goals; they keep one slow version from blocking the shared host."#,
        numbered.join("\n")
    )
}

/// LOOP: the line or the branches, the session across submissions, the evaluation, the final evaluation, the limits,
/// the notebook, the findings log and when a session ends. The score is in the goal, the timing queue in Tools.
/// In a stage run ([`Workloads::Stage`]) and in a run of several workloads ([`Workloads::Set`]) the evaluation has
/// its own order, and in both no session ends for a scale move (each workload stays at its scale).
pub fn the_loop(shape: Shape, workloads: Workloads) -> String {
    loop_section(shape, workloads, false)
}

/// [`the_loop`] in the step of robust code synthesis: its evaluation names the step's timing and decision
/// ([`evaluation_steps`]).
pub fn the_step_loop(shape: Shape, workloads: Workloads) -> String {
    loop_section(shape, workloads, true)
}

/// [`the_loop`] (`step`: of the step of robust code synthesis).
fn loop_section(shape: Shape, workloads: Workloads, step: bool) -> String {
    let stage = workloads != Workloads::One;
    const NOTEBOOK_HEADINGS: &str = "Keep these headings: `## Direction` (what you work on now), `## Design`, `## Tried` (each idea with its measured numbers), `## Ideas`, `## Proof notes`. Keep it current and short; replace stale content. GenDB copies it into every version and attempt folder.";
    const CONTINUES: &str = "- **Your session continues after each submission.** You submit (Submission); GenDB evaluates the submission while this session waits; the next message in this same session is the evaluation with the facts that changed, and you keep your working context.";
    match shape {
        Shape::OneLine => format!(
            r#"# The loop

- **One line of versions.** Each version builds on the best version: a submission's parent is the head, the best version so far (the version this session started from, or your last accepted submission), and an accepted submission becomes the new head. Only admitted versions count: work you have not submitted is in no version, and a later session starts from the head.
{CONTINUES}
{steps}
- **The notebook `NOTES.md`** is the line's memory. {NOTEBOOK_HEADINGS}
- **The findings log** `FINDINGS.md` is written by GenDB only: after every evaluated submission, the change, its measured effect against its parent and the submission's `findings`. Read it; never write it.
- **When a session ends.** A session ends only at an evaluation, and only when you asked for it (`next_session: "fresh"`){ends}. The work then continues in a fresh session{after_move} that starts from your notebook, `TREE.md`, `FINDINGS.md` and the last evaluation. Nothing else ends a session: there is no turn cap and no time cap. Between sessions the run may pause for a review; the work then continues from its files."#,
            steps = evaluation_steps("the head stays", "`vNNN`), its folder and its node in the version tree; it becomes the head", workloads, step),
            ends = if stage { " or when the provider has compacted this session's context" } else if step { ", when the provider has compacted this session's context, or when the run moves to the next scale (CURRENT FACTS, Scale)" } else { ", when the provider has compacted this session's context, or when the run moves to the next scale (Goal)" },
            after_move = if stage { "" } else { " (after a move, at the new scale)" }
        ),
        Shape::Branches => format!(
            r#"# The loop

{CONTINUES}
- **The parent** is your branch head: your branch's newest version (the version this session started from, or your last accepted submission). Set `base: main_line_head` in the manifest to rebase onto the main-line head instead; the main-line head is then the parent. Only admitted versions count: work you have not submitted is in no version, and your branch's next session starts from its head (a merge session from the main-line head).
{steps}
- **Branches (island model).** Up to @BRANCHES@ branches explore in parallel, each in its own sessions. Each branch states its **direction** on its first submission (`direction`: the areas it explores, how it differs from the other branches' directions, what it expects to gain per class of queries). The other branches' directions are in CURRENT FACTS. All branches share the version tree, the findings log, the timing queue and the proved parts in the search index.
- **The main line.** The main-line head is the best version over all branches. A branch version whose recorded score beats the main-line head's is timed against it, interleaved; the winner is the main-line head. When a branch's session ends while its head has gains the main line has not taken, the branch's next session is a **merge session**: seeded from the main-line head, with the branch head beside it; its submissions are judged against the main-line head, and an accepted merge becomes the main-line head.
- **The notebook `NOTES.md`** is your branch's memory. {NOTEBOOK_HEADINGS}
- **The findings log** `FINDINGS.md` is written by GenDB only: after every evaluated submission of any branch, the change, its measured effect against its parent and the submission's `findings`. Read it; never write it.
- **When a session ends.** A session ends only at an evaluation, and only when you asked for it (`next_session: "fresh"`), when the provider has compacted this session's context{ends}. The branch then continues in a fresh session{after_move} that starts from your notebook, `TREE.md`, `FINDINGS.md` and the last evaluation. Nothing else ends a session: there is no turn cap and no time cap. Between sessions the run may pause for a review; the branch then continues from its files."#,
            steps = evaluation_steps(
                "the branch head stays",
                "`vNNN`, numbered across branches), its folder and its node in the version tree; then the main line (below)",
                workloads,
                step
            ),
            ends = if stage { " or when a merge is accepted" } else if step { ", when a merge is accepted, or when the run moves to the next scale (CURRENT FACTS, Scale; every branch's session then ends at its next evaluation)" } else { ", when a merge is accepted, or when the run moves to the next scale (Goal; every branch's session then ends at its next evaluation)" },
            after_move = if stage { "" } else { " (after a move, at the new scale)" }
        ),
    }
}

/// Where `candidate_manifest` points on the engine line (the controller's rule, `controller::author::
/// CANDIDATE_MANIFEST_RULE`, in the engine's terms), as the contract (`task.json` `manifest.rule`) states it.
pub const ENGINE_MANIFEST_RULE: &str = "candidate_manifest names your existing verus-engine.json inside your workspace, workspace-relative (for example verus-engine.json, or c2/verus-engine.json for a manifest in a subfolder) or absolute inside the workspace; the local tools' candidate argument follows the same rule, and GenDB records the normalized workspace-relative path";

/// The opening of a continued call (the provider session already holds the full prompt).
pub const GENERAL_CONTINUATION: &str = "\
# EVALUATION OF YOUR SUBMISSION

This session continues. The goal, the rules and the paths of this provider session's first prompt hold unchanged (@FIRST_PROMPT@). Below: the evaluation of your submission, then the facts that changed, the ledger and your latest local jobs. Continue the work: verify the next improvements and submit them together.";

/// The opening of a continued call after GenDB changed the instructions (the CHANGED INSTRUCTIONS section comes
/// first).
pub const GENERAL_CONTINUATION_AFTER_CHANGES: &str = "\
# EVALUATION OF YOUR SUBMISSION

This session continues. The paths of this provider session's first prompt hold (@FIRST_PROMPT@), and its instructions hold with the changes above (CHANGED INSTRUCTIONS). Below: the evaluation of your submission, then the facts that changed, the ledger and your latest local jobs. Continue the work: verify the next improvements and submit them together.";

/// The heading of a call that resumes its provider session after a stopped call ([`resumed_after_stop_opening`]).
pub const RESUMED_AFTER_STOP_HEADING: &str = "# YOUR PREVIOUS CALL WAS STOPPED";

/// The opening of a call that resumes its provider session after the session's previous call `stopped_call` was
/// stopped from outside (`prompts::engine_policy`: its receipt was rebuilt after the controller was lost, and its output
/// is never accepted). `first_prompt` names the provider session's first prompt; with `changed`, the CHANGED
/// INSTRUCTIONS section comes first.
pub fn resumed_after_stop_opening(stopped_call: u64, first_prompt: &str, changed: bool) -> String {
    let hold = if changed {
        format!("the paths of this provider session's first prompt hold ({first_prompt}), and its instructions hold with the changes above (CHANGED INSTRUCTIONS)")
    } else {
        format!("the goal, the rules and the paths of this provider session's first prompt hold unchanged ({first_prompt})")
    };
    format!(
        "{RESUMED_AFTER_STOP_HEADING}\n\nYour previous call (call {stopped_call}) was stopped before it ended, by the run's operator or a stop of GenDB's controller; it submitted nothing. This call resumes the same provider session: your context is kept, and {hold}. Your workspace is as that call left it; sub-agents and commands that were running then ended with it, so check any file they were writing before you use it. Below: the facts now, the ledger and the stopped call's local jobs. Continue the work."
    )
}

/// The head of the CHANGED INSTRUCTIONS section of a continued call (`prompts::engine_policy`): the sections that
/// follow it are new or replace the sections of the same name in the provider session's first prompt.
pub const CHANGED_INSTRUCTIONS_HEADING: &str = "# CHANGED INSTRUCTIONS";

/// The CHANGED INSTRUCTIONS section's opening: `first` names the provider session's first prompt, `count` the changed
/// sections given in full after it, `removed` the sections that no longer apply.
pub fn changed_instructions_opening(first: &str, count: usize, removed: &[String]) -> String {
    let mut text = format!("{CHANGED_INSTRUCTIONS_HEADING}\n\nGenDB changed the instructions of this run after this provider session's first prompt ({first}).");
    match count {
        0 => {}
        1 => text.push_str(" The section below is new or replaces the section of the same name there, in full."),
        n => text.push_str(&format!(" The {n} sections below are new or replace the sections of the same name there, in full.")),
    }
    if !removed.is_empty() {
        let names: Vec<String> = removed.iter().map(|name| format!("`# {name}`")).collect();
        // A removed section's content may have moved into another section (a merge), so the text does not say it
        // no longer applies: whatever of it still holds is in the changed sections, or in the first prompt's others.
        let place = if count == 0 { "the other sections of the first prompt" } else { "the sections below" };
        text.push_str(&format!(" These sections of the first prompt are removed, and whatever of them still holds is in {place}: {}.", names.join(", ")));
    }
    text.push_str(" Every other section of the first prompt holds unchanged. The changes apply from now on, also to the work in progress.");
    text
}

/// The line that closes the changed sections.
pub const CHANGED_INSTRUCTIONS_END: &str = "(End of the changed instructions.)";

/// The sections of the line that keep their own words in the new structure (a continued run, the emphasis, the Stage 2
/// and One engine for every workload sections, and in a run of several workloads its forms of What is fixed and The
/// loop), for checks over their words.
pub fn present_sections(shape: Shape, workloads: Workloads) -> Vec<String> {
    vec![GENERAL_CONTINUED.into(), GENERAL_CO_OPTIMIZATION.into(), GENERAL_STAGE.into(), GENERAL_WORKLOADS.into(), fixed(workloads), the_loop(shape, workloads), the_step_loop(shape, workloads)]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sections that keep their own words name no query, template, table or column of TPC-H (they teach the
    /// framework only), in every shape and kind of run.
    #[test]
    fn the_present_sections_name_no_query_or_schema() {
        for shape in [Shape::OneLine, Shape::Branches] {
            for workloads in [Workloads::One, Workloads::Stage, Workloads::Set] {
                let text = present_sections(shape, workloads).join("\n") + GENERAL_CONTINUATION + GENERAL_CONTINUATION_AFTER_CHANGES
                    + &changed_instructions_opening("`calls/0001/prompt.txt`", 2, &["Branches".into()])
                    + &resumed_after_stop_opening(1, "`calls/0001/prompt.txt`", false) + &resumed_after_stop_opening(1, "`calls/0001/prompt.txt`", true);
                let words: Vec<&str> = text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).collect();
                for name in ["Q01", "Q06", "Q09", "Q21", "lineitem", "orders", "customer", "partsupp", "supplier", "nation", "region", "l_shipdate", "o_orderdate"] {
                    assert!(!words.contains(&name), "the general sections name no query or table: {name}");
                }
            }
        }
    }

    /// The one-engine rule (request `engine.workloads.require_one_engine`): stated in one paragraph after the opening
    /// of One engine for every workload only when the context sets `general.require_one_engine`; without it the section
    /// is byte for byte as before, and a run of one workload has no such section.
    #[test]
    fn the_one_engine_rule_is_stated_only_when_the_request_sets_it() {
        let set = serde_json::json!({"general":{"workloads":[{"name":"w","role":"counted"}]}});
        assert_eq!(workloads_section(&set).as_deref(), Some(GENERAL_WORKLOADS), "unset: the section as before");
        assert_eq!(workloads_section(&serde_json::json!({"general":{"require_one_engine":true}})), None, "no workloads view: no section");
        let mut required = set.clone();
        required["general"]["require_one_engine"] = serde_json::json!(true);
        let section = workloads_section(&required).unwrap();
        let (opening, rest) = GENERAL_WORKLOADS.split_once("\n\n- ").unwrap();
        assert!(section.starts_with(&format!("{opening}\n\n{GENERAL_ONE_ENGINE_RULE}\n\n- **Every counted workload decides")), "{section}");
        assert_eq!(section.len(), GENERAL_WORKLOADS.len() + GENERAL_ONE_ENGINE_RULE.len() + 2);
        assert!(section.ends_with(rest));
        for said in ["**Only a version that is one engine can be accepted now**", "`engine.workloads.require_one_engine`", "the default module `workloads/default/` over storage families",
            "no workload has a module of its own", "no workload reads an inherited workload-specific storage", "`general.one_engine`", "before any build or timing (`not_one_engine`)",
            "Generality comes first", "the first one-engine version may be slower than the head", "every counted cell finished with agreeing answers",
            "from then on the combined score decides as before"] {
            assert!(GENERAL_ONE_ENGINE_RULE.contains(said), "{said}");
        }
        assert!(!GENERAL_ONE_ENGINE_RULE.contains("\n"), "one paragraph");
    }
}
