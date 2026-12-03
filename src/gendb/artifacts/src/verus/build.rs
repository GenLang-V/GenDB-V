//! Build records: what one Verus invocation verified and compiled, and whether that evidence is admissible.

use super::{RecordError, read_record, rejected};
use crate::canonical_json::sha256;
use crate::content_id::ContentId;
use crate::object_store::ObjectStore;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const VERUS_TCB_KIND: &str = "gendb.verus.tcb.v1";
pub const VERUS_BUILD_KIND: &str = "gendb.verus.build.v1";
pub const VERUS_IMPLEMENTATION_KIND: &str = "gendb.verus.implementation.v1";

/// Options of the pinned Verus release (`rust_verify/src/config.rs`) that restrict or skip verification or checks,
/// or replace the pinned vstd. The toolchain wrapper never passes them; admission refuses a stored argv naming any,
/// except the one import of the runtime crate by a crate on the pool runtime ([`runtime_import`]: exactly
/// `--import gendb_rt=<dir>/gendb_rt.vir` and `--extern gendb_rt=<dir>/libgendb_rt.rlib`).
pub const VERUS_PARTIAL_OPTIONS: &[&str] = &[
    "--no-verify", "--verify-only-module", "--verify-module", "--verify-function", "--verify-root",
    "--no-lifetime", "--no-erasure-check", "--no-trait-conflicts", "--no-external-by-default",
    "--no-vstd", "--is-vstd", "--is-core", "--is-stdlib-outside-of-core", "--import", "--export",
];

/// Flags an admissible build invocation must pass: full checking, compilation, machine-readable results.
const REQUIRED_BUILD_FLAGS: [&str; 3] = ["--no-cheating", "--compile", "--output-json"];

/// The trusted runtime crate a crate on the pool runtime imports (query entries v6 and v7).
pub const RUNTIME_CRATE: &str = "gendb_rt";
/// The TCB item that names the runtime crate of a build on the pool runtime, with its identity (`<file> sha256 <hex>`
/// for both files the build imports).
pub const PARALLEL_RUNTIME_ITEM: &str = "parallel_runtime";
/// The runtime crate's two files, as a build imports them.
const RUNTIME_FILES: [(&str, &str); 2] = [("--import", "gendb_rt.vir"), ("--extern", "libgendb_rt.rlib")];

/// The runtime crate an argv imports: `Some((positions of its four arguments, its two files))` for exactly one
/// `--import gendb_rt=<dir>/gendb_rt.vir` and one `--extern gendb_rt=<dir>/libgendb_rt.rlib` of the same directory,
/// `None` for an argv with neither option. Any other `--import` or `--extern` (another crate such as `vstd`, another
/// file, two directories, a repetition, a missing value) is refused.
pub fn runtime_import(argv: &[String]) -> Result<Option<(Vec<usize>, [PathBuf; 2])>, RecordError> {
    let refuse = |why: String| Err(RecordError::BuildEvidence(format!("verus build imports a crate it may not: {why}")));
    let mut positions = Vec::new();
    let mut files: [Option<PathBuf>; 2] = [None, None];
    for (i, arg) in argv.iter().enumerate() {
        let Some(k) = RUNTIME_FILES.iter().position(|(option, _)| arg == option) else {
            if arg.starts_with("--import=") || arg.starts_with("--extern=") {
                return refuse(arg.clone());
            }
            continue;
        };
        let (option, file) = RUNTIME_FILES[k];
        let value = argv.get(i + 1).map(String::as_str).unwrap_or_default();
        let path = match value.strip_prefix(&format!("{RUNTIME_CRATE}=")) {
            Some(path) if Path::new(path).file_name().is_some_and(|name| name == file) => PathBuf::from(path),
            _ => return refuse(format!("{option} {value}")),
        };
        if files[k].replace(path).is_some() {
            return refuse(format!("{option} given twice"));
        }
        positions.extend([i, i + 1]);
    }
    match files {
        [None, None] => Ok(None),
        [Some(vir), Some(rlib)] if vir.parent() == rlib.parent() => Ok(Some((positions, [vir, rlib]))),
        _ => refuse("the runtime crate's two files are not given together from one directory".into()),
    }
}

/// A build on the pool runtime imports exactly the runtime crate its TCB record names: both imported files have the
/// SHA-256 the TCB item [`PARALLEL_RUNTIME_ITEM`] records. A build without the import has no such item.
fn check_runtime_files(store: &ObjectStore, build: &VerusBuildV1, files: Option<&[PathBuf; 2]>) -> Result<(), RecordError> {
    let tcb: VerusTcbV1 = read_record(store, build.tcb, VERUS_TCB_KIND)?;
    let item = tcb.items.iter().find(|item| item.id == PARALLEL_RUNTIME_ITEM);
    match (files, item) {
        (None, None) => Ok(()),
        (None, Some(_)) => Err(RecordError::BuildEvidence("the TCB names a runtime crate that the verus build does not import".into())),
        (Some(_), None) => Err(RecordError::BuildEvidence("the verus build imports the runtime crate, and its TCB names none".into())),
        (Some(files), Some(item)) => {
            for file in files {
                let name = file.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
                let bytes = std::fs::read(file).map_err(|error| RecordError::io(file, error))?;
                let recorded = format!("{name} sha256 {}", sha256(&bytes).to_hex());
                if !item.identity.contains(&recorded) {
                    return Err(RecordError::BuildEvidence(format!("the imported {name} is not the runtime crate the TCB names ({})", item.identity)));
                }
            }
            Ok(())
        }
    }
}

/// One trusted component of the claim (its stated reason for being trusted).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusTrustedItemV1 {
    pub id: String,
    pub item: String,
    pub identity: String,
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusTcbV1 {
    pub items: Vec<VerusTrustedItemV1>,
    /// The toolchain refusal list exactly as enforced when the build ran.
    pub refusal_rules: serde_json::Value,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerusBuildPurposeV1 {
    Candidate,
    /// Framework ABI fixture whose entry is not a checked query theorem. Never admitted.
    AbiFixtureUnproved,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerusSourceOwnerV1 {
    Framework,
    Agent,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusSourceFileV1 {
    /// Relative to the frozen crate's `src/`.
    pub path: String,
    pub owner: VerusSourceOwnerV1,
    pub blob: ContentId,
    pub bytes: u64,
}

/// One Verus invocation that verified and then compiled one frozen crate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusBuildV1 {
    pub purpose: VerusBuildPurposeV1,
    /// `rust_verify --version --output-json` of the pinned installation, as checked.
    pub provider_identity: String,
    pub argv: Vec<String>,
    pub environment: BTreeMap<String, String>,
    pub exit_code: Option<i32>,
    pub frozen_directory: PathBuf,
    /// Every source of the frozen crate, stored as it was verified and compiled.
    pub sources: Vec<VerusSourceFileV1>,
    /// Raw stdout of the invocation (`--output-json`).
    pub verus_output: ContentId,
    /// The compiled `cdylib`.
    pub library: ContentId,
    pub library_bytes: u64,
    pub wall_ns: u64,
    pub tcb: ContentId,
}

impl VerusBuildV1 {
    /// The stored bytes of framework file `path` (relative to `src/`).
    pub fn framework_bytes(&self, store: &ObjectStore, path: &str) -> Result<Vec<u8>, RecordError> {
        let source = self
            .sources
            .iter()
            .find(|s| s.path == path && s.owner == VerusSourceOwnerV1::Framework)
            .ok_or_else(|| rejected(format!("build lacks framework file {path}")))?;
        Ok(store.read_blob(source.blob, Some(source.bytes))?)
    }

    /// The stored text of framework file `path` (relative to `src/`).
    pub fn framework_text(&self, store: &ObjectStore, path: &str) -> Result<String, RecordError> {
        String::from_utf8(self.framework_bytes(store, path)?)
            .map_err(|error| rejected(format!("framework file {path} is not UTF-8: {error}")))
    }

    /// Every stored source of the build, framework and author, as `(path, owner, text)` in record order: the crate
    /// exactly as it was verified and compiled (for composition checks over two builds).
    pub fn source_texts(&self, store: &ObjectStore) -> Result<Vec<(String, VerusSourceOwnerV1, String)>, RecordError> {
        self.sources
            .iter()
            .map(|source| {
                let bytes = store.read_blob(source.blob, Some(source.bytes))?;
                let text = String::from_utf8(bytes).map_err(|error| rejected(format!("source {} is not UTF-8: {error}", source.path)))?;
                Ok((source.path.clone(), source.owner, text))
            })
            .collect()
    }

    /// The check configuration of the build ([`VerusCheckConfigurationV1::of_build`]).
    pub fn check_configuration(&self) -> Result<VerusCheckConfigurationV1, RecordError> {
        VerusCheckConfigurationV1::of_build(self)
    }
}

/// What decides the meaning of a crate's text when Verus checks it, beyond the text: the pinned toolchain (its
/// `rust_verify --version` identity, which names Verus, vstd and rustc), the verification-relevant options and the
/// toolchain environment (vstd kind, Z3, rustc library path, `PATH`). Two builds whose shared files denote the same
/// propositions must have equal configurations.
///
/// Derived from the stored argv, whose only admissible shape is the one `gendb_verification::verus::verus_args`
/// writes: the crate root, `--edition=2021`, `--crate-type=cdylib`, `--crate-name=<name>`, `--no-cheating`,
/// `--output-json`, `--error-format=json`, `-C opt-level=<n>`, optionally `-C target-cpu=<cpu>` and `--num-threads <n>`,
/// `--compile -o <library>`, and for a crate on the pool runtime the import of the runtime crate ([`runtime_import`]).
/// Any other argument (for example `--cfg`, another `--extern`, `-Z`, `--edition=2018`) refuses the build. Excluded from
/// the comparison, with the reason: the import of the runtime crate (its items live in the namespace `gendb_rt`, which
/// no closure file names and author files may not name (refusal rule `direct_thread`), and it implements no trait for a
/// type it does not define, so it cannot change what closure text means; its identity is checked against the build's
/// TCB record instead); the crate root, library and temporary paths and the crate
/// name (locations and the per-kind name; checked text cannot observe them: author code may invoke only the audited
/// macros of the refusal list's allowlist, which excludes `module_path!`, `file!`, `env!` and `cfg!`, and framework text
/// uses none); `--num-threads` (verifier parallelism); and the codegen options `opt-level`/`target-cpu`, which act after
/// verification on the ghost-erased crate and cannot reach checked text because `cfg`/`cfg_attr` attributes and `cfg!`
/// are refused in author code and absent from framework text (target features are visible to source only through
/// `cfg`). The target triple is the host's for both builds (no `--target` is admitted).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusCheckConfigurationV1 {
    pub provider_identity: String,
    /// The verification-relevant options in argv order.
    pub options: Vec<String>,
    /// The build environment without `TMPDIR` (a per-run scratch path).
    pub environment: BTreeMap<String, String>,
}

impl VerusCheckConfigurationV1 {
    /// The configuration of `build`, refusing any argument outside the admissible argv shape.
    pub fn of_build(build: &VerusBuildV1) -> Result<Self, RecordError> {
        let mut options = Vec::new();
        let imported = runtime_import(&build.argv)?.map(|(positions, _)| positions).unwrap_or_default();
        let mut args = build.argv.iter().enumerate().skip(1).filter(|(i, _)| !imported.contains(i)).map(|(_, arg)| arg);
        while let Some(arg) = args.next() {
            let arg = arg.as_str();
            match arg {
                "--edition=2021" | "--crate-type=cdylib" | "--no-cheating" | "--output-json" | "--error-format=json" | "--compile" => {
                    options.push(arg.to_string())
                }
                "-C" => match args.next().map(String::as_str) {
                    Some(value) if value.starts_with("opt-level=") || value.starts_with("target-cpu=") => {}
                    other => return Err(RecordError::BuildEvidence(format!("verus build uses an unsupported codegen option -C {other:?}"))),
                },
                "--num-threads" | "-o" if args.next().is_some() => {}
                _ if arg.starts_with("--crate-name=") => {}
                _ => return Err(RecordError::BuildEvidence(format!("verus build uses an unsupported option {arg}"))),
            }
        }
        let environment = build.environment.iter().filter(|(key, _)| *key != "TMPDIR").map(|(k, v)| (k.clone(), v.clone())).collect();
        Ok(Self { provider_identity: build.provider_identity.clone(), options, environment })
    }
}

/// A verified module usable by later authors (reused copies are re-verified in their crate).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusImplementationV1 {
    pub build: ContentId,
    /// Module inside the frozen crate: `agent/<file> (<role>)` or a framework module such as `gendb_entry`.
    pub module: String,
    /// Operation names a checked contract bridge established for this module.
    pub operations: Vec<String>,
    /// Exported exec items with the `requires`/`ensures` text Verus checked.
    pub items: Vec<VerusItemV1>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerusItemV1 {
    pub path: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
}

/// What the caller's toolchain run produced, for [`publish_build`].
pub struct VerusBuildInput<'a> {
    pub purpose: VerusBuildPurposeV1,
    pub provider_identity: String,
    pub argv: Vec<String>,
    pub environment: BTreeMap<String, String>,
    pub exit_code: Option<i32>,
    pub stdout: &'a str,
    pub frozen_directory: &'a Path,
    /// Paths relative to `<frozen>/src/`.
    pub sources: Vec<(String, VerusSourceOwnerV1)>,
    pub library_path: &'a Path,
    pub wall_ns: u64,
    pub tcb: ContentId,
}

/// Store the frozen sources, the raw Verus output and the library, then the build record. This records what
/// happened; [`check_build_evidence`] decides whether it counts.
pub fn publish_build(store: &ObjectStore, input: VerusBuildInput<'_>) -> Result<ContentId, RecordError> {
    read_record::<VerusTcbV1>(store, input.tcb, VERUS_TCB_KIND)?;
    let mut sources = Vec::with_capacity(input.sources.len());
    for (path, owner) in input.sources {
        let file = input.frozen_directory.join("src").join(&path);
        let bytes = std::fs::read(&file).map_err(|error| RecordError::io(&file, error))?;
        sources.push(VerusSourceFileV1 { blob: store.put_blob(&bytes)?, bytes: bytes.len() as u64, path, owner });
    }
    let library = std::fs::read(input.library_path).map_err(|error| RecordError::io(input.library_path, error))?;
    let record = VerusBuildV1 {
        purpose: input.purpose,
        provider_identity: input.provider_identity,
        argv: input.argv,
        environment: input.environment,
        exit_code: input.exit_code,
        frozen_directory: input.frozen_directory.to_owned(),
        sources,
        verus_output: store.put_blob(input.stdout.as_bytes())?,
        library_bytes: library.len() as u64,
        library: store.put_blob(&library)?,
        wall_ns: input.wall_ns,
        tcb: input.tcb,
    };
    Ok(store.put(1, VERUS_BUILD_KIND, &record)?)
}

/// Check the stored evidence of one build: a candidate build; one invocation with `--no-cheating`, `--compile` and
/// `--output-json`, no partial-verification option (the runtime crate's import aside, [`runtime_import`], whose files
/// must be the ones the build's TCB record names), exit 0; the stored raw output reporting success with zero errors,
/// a non-zero verified count, the entire crate verified and no encountered (VIR) error; the library stored whole.
pub fn check_build_evidence(store: &ObjectStore, id: ContentId) -> Result<VerusBuildV1, RecordError> {
    let build: VerusBuildV1 = read_record(store, id, VERUS_BUILD_KIND)?;
    if build.purpose != VerusBuildPurposeV1::Candidate {
        return Err(RecordError::BuildEvidence("an unproved ABI fixture build is never admitted".into()));
    }
    for flag in REQUIRED_BUILD_FLAGS {
        if !build.argv.iter().any(|a| a == flag) {
            return Err(RecordError::BuildEvidence(format!("verus build lacks {flag}")));
        }
    }
    let imported = runtime_import(&build.argv)?;
    let positions = imported.as_ref().map(|(positions, _)| positions.as_slice()).unwrap_or_default();
    for (_, arg) in build.argv.iter().enumerate().filter(|(i, _)| !positions.contains(i)) {
        let name = arg.split('=').next().unwrap_or(arg);
        if VERUS_PARTIAL_OPTIONS.contains(&name) {
            return Err(RecordError::BuildEvidence(format!("verus build used partial-verification option {name}")));
        }
    }
    check_runtime_files(store, &build, imported.as_ref().map(|(_, files)| files))?;
    if build.exit_code != Some(0) {
        return Err(RecordError::BuildEvidence("verus build did not exit 0".into()));
    }
    let output = store.read_blob(build.verus_output, None)?;
    let output: serde_json::Value =
        serde_json::from_slice(&output).map_err(|error| RecordError::BuildEvidence(format!("verus output: {error}")))?;
    let results = &output["verification-results"];
    let complete_success = results["success"] == true
        && results["errors"].as_u64() == Some(0)
        && results["verified"].as_u64().unwrap_or(0) != 0
        && results["is-verifying-entire-crate"] == true
        && results["encountered-error"] == false
        && results["encountered-vir-error"] == false;
    if !complete_success {
        return Err(RecordError::BuildEvidence(format!(
            "verus output does not report a complete successful verification of the entire crate: {results}"
        )));
    }
    library_path(store, &build)?;
    Ok(build)
}

/// Stored library file for the worker to load. Only its length is checked: no copy and no re-hash of the library.
pub fn library_path(store: &ObjectStore, build: &VerusBuildV1) -> Result<PathBuf, RecordError> {
    let path = store.object_path(build.library);
    let length = std::fs::metadata(&path).map_err(|error| RecordError::io(&path, error))?.len();
    if length != build.library_bytes {
        return Err(RecordError::BuildEvidence("stored verus library extent differs".into()));
    }
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn argv(extra: &[&str]) -> Vec<String> {
        let base = ["/f/src/lib.rs", "--edition=2021", "--crate-type=cdylib", "--crate-name=gendb_query", "--no-cheating", "--output-json", "--error-format=json", "-C", "opt-level=3", "--num-threads", "8"];
        base.iter().chain(extra).map(|a| a.to_string()).chain(["--compile".into(), "-o".into(), "/o/libgendb_query.so".into()]).collect()
    }

    const IMPORT: [&str; 4] = ["--import", "gendb_rt=/rt/d/gendb_rt.vir", "--extern", "gendb_rt=/rt/d/libgendb_rt.rlib"];

    /// Exactly one import of the runtime crate's two files of one directory is admitted, and it is left out of the check
    /// configuration; every other `--import`/`--extern` is refused.
    #[test]
    fn only_the_runtime_crate_may_be_imported() {
        assert_eq!(runtime_import(&argv(&[])).unwrap(), None);
        let (positions, files) = runtime_import(&argv(&IMPORT)).unwrap().unwrap();
        assert_eq!((positions, files), (vec![11, 12, 13, 14], [PathBuf::from("/rt/d/gendb_rt.vir"), PathBuf::from("/rt/d/libgendb_rt.rlib")]));
        for refused in [
            &["--import", "vstd=/x/vstd.vir"][..],
            &["--import", "gendb_rt=/rt/d/gendb_rt.vir"],
            &["--import", "gendb_rt=/rt/d/gendb_rt.vir", "--extern", "gendb_rt=/rt/e/libgendb_rt.rlib"],
            &["--import", "gendb_rt=/rt/d/other.vir", "--extern", "gendb_rt=/rt/d/libgendb_rt.rlib"],
            &["--import", "gendb_rt=/rt/d/gendb_rt.vir", "--extern", "gendb_rt=/rt/d/libgendb_rt.rlib", "--extern", "gendb_rt=/rt/d/libgendb_rt.rlib"],
            &["--extern", "other=/rt/d/libgendb_rt.rlib", "--import", "gendb_rt=/rt/d/gendb_rt.vir"],
            &["--import=gendb_rt=/rt/d/gendb_rt.vir"],
            &["--import"],
        ] {
            assert!(runtime_import(&argv(refused)).is_err(), "{refused:?}");
        }
        let build = |argv: Vec<String>| VerusBuildV1 {
            purpose: VerusBuildPurposeV1::Candidate,
            provider_identity: "verus".into(),
            argv,
            environment: BTreeMap::new(),
            exit_code: Some(0),
            frozen_directory: "/f".into(),
            sources: vec![],
            verus_output: crate::canonical_json::sha256(b"o"),
            library: crate::canonical_json::sha256(b"l"),
            library_bytes: 0,
            wall_ns: 0,
            tcb: crate::canonical_json::sha256(b"t"),
        };
        let (with, without) = (VerusCheckConfigurationV1::of_build(&build(argv(&IMPORT))).unwrap(), VerusCheckConfigurationV1::of_build(&build(argv(&[]))).unwrap());
        assert_eq!(with, without, "a storage build and a query build on the pool compare equal");
        assert!(VerusCheckConfigurationV1::of_build(&build(argv(&["--extern", "x=/y/libx.rlib"]))).is_err());
    }

    /// A build on the pool imports exactly the runtime crate its TCB names: both files hash to the item's identity; a
    /// changed file, a TCB without the item, or the item without an import is refused.
    #[test]
    fn the_imported_runtime_crate_is_the_one_the_tcb_names() {
        let tmpdir = PathBuf::from(std::env::var_os("TMPDIR").expect("a scratch TMPDIR"));
        let root = tmpdir.join(format!("gendb-artifacts-runtime-import-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let store = ObjectStore::open(root.join("library")).unwrap();
        let dir = root.join("rt");
        std::fs::create_dir_all(&dir).unwrap();
        let (vir, rlib) = (dir.join("gendb_rt.vir"), dir.join("libgendb_rt.rlib"));
        std::fs::write(&vir, b"vir").unwrap();
        std::fs::write(&rlib, b"rlib").unwrap();
        let hash = |bytes: &[u8]| sha256(bytes).to_hex();
        let item = VerusTrustedItemV1 { id: PARALLEL_RUNTIME_ITEM.into(), item: "gendb_rt".into(),
            identity: format!("sources sha256 x; gendb_rt.vir sha256 {}; libgendb_rt.rlib sha256 {}", hash(b"vir"), hash(b"rlib")), reason: "r".into() };
        let tcb = |items: Vec<VerusTrustedItemV1>| store.put(1, VERUS_TCB_KIND, &VerusTcbV1 { items, refusal_rules: serde_json::json!([]) }).unwrap();
        let build = |tcb| VerusBuildV1 {
            purpose: VerusBuildPurposeV1::Candidate, provider_identity: "v".into(), argv: vec![], environment: BTreeMap::new(), exit_code: Some(0),
            frozen_directory: "/f".into(), sources: vec![], verus_output: sha256(b"o"), library: sha256(b"l"), library_bytes: 0, wall_ns: 0, tcb,
        };
        let files = [vir.clone(), rlib.clone()];
        let (with_item, without_item) = (build(tcb(vec![item])), build(tcb(vec![])));
        assert!(check_runtime_files(&store, &with_item, Some(&files)).is_ok());
        assert!(check_runtime_files(&store, &without_item, None).is_ok());
        assert!(check_runtime_files(&store, &without_item, Some(&files)).is_err(), "an import the TCB does not name");
        assert!(check_runtime_files(&store, &with_item, None).is_err(), "a TCB item without the import");
        std::fs::write(&rlib, b"other").unwrap();
        assert!(check_runtime_files(&store, &with_item, Some(&files)).is_err(), "a changed file");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
