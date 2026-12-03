//! Verus runs over a frozen crate of either kind (a query crate `gendb_query` or a storage crate `gendb_store`): the
//! whole-crate verification (local `verify`), the one verify-and-compile run whose record is evidence (`compile`), the
//! module-scoped diagnostic verification, the unverified diagnostic build of a query crate (`compile_unverified`,
//! authors' `verification: "not_run"` trials) and the source check before a local job's run (`check_source`); the last
//! three are never evidence. Each run but the source check holds the host's long-work lease (`HostLocks::long_work`:
//! it waits for the timing window that runs or asked before, once per job's long part); the source check is small work
//! (no lease, one CPU). Each writes `<out>/run.json` (`VerusRun::record`). After a compiling run, every declared item must be one of the functions
//! Verus reported; before a run whose items count ([`declared_functions_in_source`]), an item that is no function of
//! its file is refused at once, so a stale manifest costs no Verus run.

use super::candidate::CompilerChoice;
use super::host_locks::HostLocks;
use super::source_items::{ItemSource, describe_item, not_a_function, spec_clauses};
use crate::controller::records::write_new_json;
use gendb_artifacts::verus::VerusItemV1;
use gendb_registry::CrateKind;
use gendb_verification::admission::qualification::CandidateModule;
use gendb_verification::admission::{AdmissionError, FailureClass};
use gendb_verification::obligations::{CANDIDATE_CRATE_NAME, ENGINE_CRATE_NAME, STORAGE_CRATE_NAME};
use gendb_verification::verus::{self, CodegenOptions, FrozenCrate, VerusMode, VerusOptions, VerusRun, VerusToolchain};
use serde_json::{Value, json};
use std::fs;
use std::path::{Path, PathBuf};

/// Verus solver threads of every author crate run (verification speed only).
const VERUS_THREADS: u32 = 8;

/// The failure class named `name` (Verus and toolchain errors report the author-contract names).
fn class_named(name: &str) -> FailureClass {
    FailureClass::ALL.into_iter().find(|class| class.name() == name).unwrap_or(FailureClass::ToolFailure)
}

/// The Verus `--crate-name` of a crate kind.
pub fn crate_name(kind: CrateKind) -> &'static str {
    match kind {
        CrateKind::Query => CANDIDATE_CRATE_NAME,
        CrateKind::Storage => STORAGE_CRATE_NAME,
        CrateKind::Engine => ENGINE_CRATE_NAME,
    }
}

/// The Verus options of an author crate with the author's code generation choice.
pub fn crate_options(kind: CrateKind, choice: &CompilerChoice) -> VerusOptions {
    VerusOptions {
        crate_name: crate_name(kind).into(),
        codegen: CodegenOptions { opt_level: choice.opt_level, target_cpu: choice.target_cpu.clone() },
        num_threads: Some(VERUS_THREADS),
    }
}

fn toolchain() -> Result<VerusToolchain, AdmissionError> {
    VerusToolchain::from_env().map_err(|e| AdmissionError::new(class_named(e.failure_class()), e))
}

/// Write the run record; a run that did not verify (or compile) is an error of its outcome's class carrying the
/// verbatim diagnostics.
fn settle(run: VerusRun, out: &Path, scope: Option<&[String]>) -> Result<(Value, VerusRun), AdmissionError> {
    let mut record = run.record();
    if let Some(modules) = scope {
        record["scope"] = json!(modules);
    }
    write_new_json(&out.join("run.json"), &record).map_err(AdmissionError::tool)?;
    if let Some(class) = run.outcome.failure_class() {
        let scope = scope.map(|modules| format!(" (modules {modules:?})")).unwrap_or_default();
        return Err(AdmissionError::new(class_named(class), format!("Verus {}{scope}: {}\n{}", json!(run.outcome), run.detail, run.rendered_errors())));
    }
    Ok((record, run))
}

/// One whole-crate verification (no library).
pub fn verify(locks: &HostLocks, krate: &FrozenCrate, kind: CrateKind, choice: &CompilerChoice, out: &Path) -> Result<Value, AdmissionError> {
    let toolchain = toolchain()?;
    let _lease = locks.long_work().map_err(AdmissionError::tool)?;
    let run = verus::run_verus(&toolchain, krate, &crate_options(kind, choice), VerusMode::Verify, out).map_err(|e| AdmissionError::new(class_named(e.failure_class()), e))?;
    settle(run, out, None).map(|(record, _)| record)
}

/// The one whole-crate verify-and-compile run: its record and the compiled library of that same directory.
pub fn compile(locks: &HostLocks, krate: &FrozenCrate, kind: CrateKind, choice: &CompilerChoice, out: &Path) -> Result<(Value, PathBuf), AdmissionError> {
    let toolchain = toolchain()?;
    let _lease = locks.long_work().map_err(AdmissionError::tool)?;
    let run = verus::run_verus(&toolchain, krate, &crate_options(kind, choice), VerusMode::VerifyAndCompile, out)
        .map_err(|e| AdmissionError::new(class_named(e.failure_class()), e))?;
    let (record, run) = settle(run, out, None)?;
    let library = run.artifact.ok_or_else(|| AdmissionError::tool("Verus compiled without a library"))?;
    Ok((record, library))
}

/// Diagnostic build of the whole crate without proof checking (`rust_verify --no-verify`): its record and library.
/// Never evidence; the caller labels every result of this library `diagnostic_unverified`.
pub fn compile_unverified(locks: &HostLocks, krate: &FrozenCrate, kind: CrateKind, choice: &CompilerChoice, out: &Path) -> Result<(Value, PathBuf), AdmissionError> {
    let toolchain = toolchain()?;
    let _lease = locks.long_work().map_err(AdmissionError::tool)?;
    let run = verus::compile_unverified(&toolchain, krate, &crate_options(kind, choice), out).map_err(|e| AdmissionError::new(class_named(e.failure_class()), e))?;
    let (record, run) = settle(run, out, None)?;
    let library = run.artifact.ok_or_else(|| AdmissionError::tool("unverified build without a library"))?;
    Ok((record, library))
}

/// The source check of a whole crate before a Verus run that needs the host (`verus::check_unverified`: Verus's front
/// end with `--no-verify`, no proof, no library; never evidence): a compile error is a refusal with its first errors
/// verbatim. It is small work (`host_locks::as_small_work`: no lease, confined to the small-work CPU), so a compile error
/// comes back without waiting for the host; where the CPU set cannot be set it holds the
/// long-work lease. A job's gate (`host_locks::one_gate`) takes its long-work lease after it, for the Verus run. Its
/// record is `<out>/run.json`.
pub fn check_source(locks: &HostLocks, krate: &FrozenCrate, kind: CrateKind, choice: &CompilerChoice, out: &Path) -> Result<Value, AdmissionError> {
    let toolchain = toolchain()?;
    let check = || verus::check_unverified(&toolchain, krate, &crate_options(kind, choice), out).map_err(|e| AdmissionError::new(class_named(e.failure_class()), e));
    let run = match super::host_locks::as_small_work(check) {
        Some(run) => run?,
        None => {
            let _lease = locks.long_work().map_err(AdmissionError::tool)?;
            check()?
        }
    };
    settle(run, out, None).map(|(record, _)| record)
}

/// Diagnostic verification of only `modules` and their descendants (never evidence).
pub fn verify_modules(locks: &HostLocks, krate: &FrozenCrate, kind: CrateKind, choice: &CompilerChoice, modules: &[String], out: &Path) -> Result<Value, AdmissionError> {
    let toolchain = toolchain()?;
    let _lease = locks.long_work().map_err(AdmissionError::tool)?;
    // An invalid scope is missing_input (the request names it); an output-directory failure is the tool's.
    let run = verus::verify_modules(&toolchain, krate, &crate_options(kind, choice), modules, out)
        .map_err(|e| AdmissionError::new(class_named(e.failure_class()), e))?;
    settle(run, out, Some(modules)).map(|(record, _)| record)
}

/// One declared author module of a frozen crate.
#[derive(Clone, Debug)]
pub struct DeclaredModule {
    /// Relative to the crate's `src/` (`agent/mod.rs`, `stores/x/interface/mod.rs`, `builder/mod.rs`).
    pub file: String,
    pub role: String,
    pub items: Vec<String>,
}

/// Crate module path of a file relative to `src/` (`agent/mod.rs` -> `agent`, `stores/x/interface/zone.rs` ->
/// `stores::x::interface::zone`).
pub fn module_path(file: &str) -> Result<String, AdmissionError> {
    let stem = file.strip_suffix(".rs").ok_or_else(|| AdmissionError::refusal(format!("module {file} is not a .rs file")))?;
    let mut parts: Vec<&str> = stem.split('/').collect();
    if parts.len() > 1 && parts.last() == Some(&"mod") {
        parts.pop();
    }
    Ok(parts.join("::"))
}

/// Every source of a frozen crate, for contract resolution.
fn frozen_sources(krate: &FrozenCrate) -> Result<Vec<ItemSource>, AdmissionError> {
    krate
        .framework_files
        .iter()
        .chain(&krate.author_files)
        .map(|path| {
            let file = krate.root.join("src").join(path);
            let text = fs::read_to_string(&file).map_err(|e| AdmissionError::tool(format!("{}: {e}", file.display())))?;
            Ok(ItemSource { provenance: json!({"path":path,"file":file}), path: path.clone(), text })
        })
        .collect()
}

/// The declared items of `modules` read in their sources before any Verus run (lexical, `source_items::not_a_function`):
/// an item whose file declares that name as another kind (a struct, a type, ...), or has no such name at all, is
/// refused at once by the manifest's name `manifest` and with the fix; any other item is left to [`declared_items`]
/// (Verus decides).
pub fn declared_functions_in_source(modules: &[DeclaredModule], krate: &FrozenCrate, manifest: &str) -> Result<(), AdmissionError> {
    let sources = frozen_sources(krate)?;
    for module in modules {
        let Some(source) = sources.iter().find(|s| s.path == module.file) else { continue };
        for item in &module.items {
            let name = item.rsplit("::").next().unwrap_or(item);
            let what = match not_a_function(&source.text, name) {
                None => continue,
                Some("absent") => "no such name in the code of that file".to_string(),
                Some(kind) => format!("a {kind} there, not a function"),
            };
            return Err(AdmissionError::refusal(format!("refusal: `{manifest}` declares the item `{item}` in `{}`: {what}. `items` lists the functions of a module that Verus checks: remove it from `items` of that module (or restore the function). GenDB read the module's source before any Verus run.",
                module.file)));
        }
    }
    Ok(())
}

/// Every declared item must be one of the functions Verus reported for this crate (`func-details` of the run's
/// `--output-json` stdout); a refusal names the manifest by `manifest`. The records carry each item's own clause text
/// and its effective checked contract.
pub fn declared_items(modules: &[DeclaredModule], krate: &FrozenCrate, kind: CrateKind, verus_stdout: &str, manifest: &str) -> Result<Vec<Value>, AdmissionError> {
    let output: Value = serde_json::from_str(verus_stdout.trim()).map_err(AdmissionError::tool)?;
    let reported = output["func-details"].as_object().ok_or_else(|| AdmissionError::tool("Verus output lacks func-details"))?;
    let sources = frozen_sources(krate)?;
    let crate_name = crate_name(kind);
    let mut items = vec![];
    for module in modules {
        let source = &sources.iter().find(|s| s.path == module.file).ok_or_else(|| AdmissionError::tool(format!("{} absent from the frozen crate", module.file)))?.text;
        let module_path = module_path(&module.file)?;
        for item in &module.items {
            let full = format!("{crate_name}::{module_path}::{item}");
            if !reported.contains_key(&full) {
                return Err(AdmissionError::refusal(crate::prompts::assembly::message(crate::prompts::texts::MSG_DECLARED_ITEM_MISSING,
                    &[("<manifest>", manifest), ("<item>", &full), ("<file>", &module.file)])));
            }
            let name = item.rsplit("::").next().unwrap_or(item);
            let clauses = spec_clauses(source, name);
            let described = describe_item(&sources, &module.file, &module.role, &full);
            items.push(json!({"path":full,"module":module.file,"module_role":module.role,"item_role":described["item_role"],
                "checked_by_verus":true,"requires":clauses.as_ref().map(|c| c.1.clone()),"ensures":clauses.as_ref().map(|c| c.2.clone()),
                "signature":clauses.as_ref().map(|c| c.0.clone()),
                "text_extraction":if clauses.is_some() {"lexical, unique `fn NAME` in the file (the item's own clauses only)"} else {"not unique in the file; see the stored source"},
                "effective_contract":described["contract"]}));
        }
    }
    Ok(items)
}

/// The recorded item of a declared-item record.
pub fn item_record(item: &Value) -> VerusItemV1 {
    VerusItemV1 {
        path: item["path"].as_str().unwrap_or_default().into(),
        requires: serde_json::from_value(item["requires"].clone()).unwrap_or_default(),
        ensures: serde_json::from_value(item["ensures"].clone()).unwrap_or_default(),
    }
}

/// The query crate's `agent/` modules with their declared item records, as qualification records them (`file`
/// relative to `src/agent/`).
pub fn agent_modules(modules: &[DeclaredModule], items: &[Value]) -> Vec<CandidateModule> {
    modules
        .iter()
        .filter_map(|module| {
            let file = module.file.strip_prefix("agent/")?;
            Some(CandidateModule {
                file: file.to_string(),
                role: module.role.clone(),
                items: items.iter().filter(|item| item["module"] == json!(module.file)).map(item_record).collect(),
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A manifest item that its file declares as a struct, or does not name at all, is refused before any Verus run, by
    /// the manifest's name and with the fix (not after minutes of Verus, as a struct listed as an item would otherwise
    /// be); a function, a method, a const, a name that a macro may make and a module without its file pass
    /// to Verus.
    #[test]
    fn a_manifest_item_that_is_no_function_is_refused_before_verus() {
        let root = crate::controller::test_support::scratch_root("declared-functions");
        std::fs::create_dir_all(root.join("src/agent")).unwrap();
        std::fs::write(root.join("src/agent/model.rs"), "verus! {\npub const LIMIT: u64 = 3;\n/// A fitted model.\npub struct Model { a: u64 }\nimpl Model {\n    pub fn predict(&self) -> u64 { self.a }\n}\n\
pub fn fit(k: u64) -> Model { Model { a: k } }\nmake_fn!(guess);\n// fn gone() is a comment\n}\n").unwrap();
        let krate = FrozenCrate::from_recorded_author_files(root.clone(), vec!["agent/model.rs".into()], vec![]);
        let module = |items: &[&str]| vec![DeclaredModule { file: "agent/model.rs".into(), role: "model".into(), items: items.iter().map(|i| i.to_string()).collect() }];
        assert!(declared_functions_in_source(&module(&["LIMIT", "fit", "Model::predict", "guess"]), &krate, "verus-query.json").is_ok(), "a const is Verus's to judge (it reports consts)");
        let structure = declared_functions_in_source(&module(&["LIMIT", "fit", "Model"]), &krate, "c2/verus-query.json").unwrap_err();
        assert_eq!(structure.message, "refusal: `c2/verus-query.json` declares the item `Model` in `agent/model.rs`: a struct there, not a function. `items` lists the functions of a module that Verus checks: \
remove it from `items` of that module (or restore the function). GenDB read the module's source before any Verus run.");
        let gone = declared_functions_in_source(&module(&["gone"]), &krate, "verus-query.json").unwrap_err();
        assert!(gone.message.contains("declares the item `gone` in `agent/model.rs`: no such name in the code of that file."), "{}", gone.message);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Review render (not a check): the item check before Verus of a real job's frozen query crate (`GENDB_RENDER_JOB`: a
    /// local job directory with `frozen/candidate.json` and `frozen/crate`; `GENDB_RENDER_MANIFEST`: the manifest as the
    /// author named it), its outcome written to `GENDB_RENDER_OUT`.
    #[test]
    #[ignore = "review render: GENDB_RENDER_JOB, GENDB_RENDER_MANIFEST, GENDB_RENDER_OUT; -- --ignored"]
    fn render_item_check_of_a_job() {
        let env = |name: &str| std::env::var(name).unwrap_or_else(|_| panic!("{name}"));
        let frozen = PathBuf::from(env("GENDB_RENDER_JOB")).join("frozen");
        let candidate: super::super::candidate::FrozenCandidate = serde_json::from_slice(&fs::read(frozen.join("candidate.json")).unwrap()).unwrap();
        let outcome = declared_functions_in_source(&candidate.agent_modules(), &candidate.crate_in(&frozen), &env("GENDB_RENDER_MANIFEST"));
        fs::write(env("GENDB_RENDER_OUT"), outcome.map_or_else(|e| e.message, |()| "passed".to_string()) + "\n").unwrap();
    }

    #[test]
    fn module_paths_of_every_author_root() {
        assert_eq!(module_path("agent/mod.rs").unwrap(), "agent");
        assert_eq!(module_path("agent/kernels/sum.rs").unwrap(), "agent::kernels::sum");
        assert_eq!(module_path("stores/by_day/interface/mod.rs").unwrap(), "stores::by_day::interface");
        assert_eq!(module_path("builder/mod.rs").unwrap(), "builder");
        assert_eq!(module_path("notes.txt").unwrap_err().class, FailureClass::Refusal);
    }
}
