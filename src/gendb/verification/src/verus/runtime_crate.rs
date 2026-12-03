//! The parallel runtime of a crate, and the runtime crate `gendb_rt` built for the pinned toolchain.
//!
//! A crate runs its `fork_join` tasks on one of two runtimes, fixed by its framework file `gendb_entry/parallel.rs`
//! ([`ParallelRuntime`]): one new OS thread per task (vstd's `spawn`, every crate kind and entry before the query
//! entries v6 and v7), or the process's worker pool of the trusted runtime crate `gendb_rt`
//! (`gendb_runtime::parallel_runtime`; query entries v6 and v7). A crate on the pool imports that crate: its Verus argv
//! carries exactly `--import gendb_rt=<directory>/gendb_rt.vir --extern gendb_rt=<directory>/libgendb_rt.rlib`
//! ([`runtime_import_args`]); every other crate's argv is unchanged.
//!
//! The runtime crate is built once per pinned toolchain and source text ([`ensure_runtime_crate`]): `rust_verify` (the
//! pinned one, its own environment) checks it WITHOUT `--no-cheating` (its four trusted items are private), exports its
//! Verus items and compiles its rlib, in `<home>/gendb_rt-<16 hex of the sources' SHA-256>-verus-<12 hex of the Verus
//! commit>/` ([`runtime_crate_directory`]; `<home>` is `$GENDB_RT_HOME`, else `toolchains/gendb-rt` at the repository
//! root of this source tree, in the pinned toolchain's default home, whose own files are never written). `identity.json`, written
//! last, records the sources' hash, the argv and the SHA-256 of both outputs; a later use checks the outputs against
//! it. The TCB record of every package on the pool names that identity (`parallel_runtime`), and admission checks the
//! imported files against it (`gendb_artifacts::verus::check_build_evidence`).

use super::toolchain::{verus_pin, VerusToolchain};
use gendb_runtime::parallel_runtime::{RUNTIME_CRATE_NAME, RUNTIME_CRATE_SOURCES};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

/// Where a crate's `fork_join` runs its tasks (module documentation).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParallelRuntime {
    /// One new OS thread per task, joined before `fork_join` returns (vstd `spawn`/`join`).
    #[default]
    ThreadsPerCall,
    /// The process's worker pool of the runtime crate `gendb_rt`: threads started once and kept for the next calls.
    Pool,
}

impl ParallelRuntime {
    /// The runtime of a crate whose `gendb_entry/parallel.rs` has the text `parallel` (`None`: the crate has no such
    /// file): the pool exactly when that file imports the runtime crate.
    pub fn of_parallel_file(parallel: Option<&str>) -> Self {
        let imports = |text: &str| text.lines().any(|line| line.trim_start().starts_with(&format!("use {RUNTIME_CRATE_NAME}::")));
        if parallel.is_some_and(imports) { Self::Pool } else { Self::ThreadsPerCall }
    }

    /// Its name in records: `threads_per_call` or `pool`.
    pub fn name(self) -> &'static str {
        match self {
            Self::ThreadsPerCall => "threads_per_call",
            Self::Pool => "pool",
        }
    }
}

/// The logical path of the framework file that fixes a crate's runtime.
pub const PARALLEL_FILE: &str = "gendb_entry/parallel.rs";
/// The environment variable that names the runtime crates' home.
pub const RUNTIME_HOME_ENV: &str = "GENDB_RT_HOME";
/// The exported Verus items of the runtime crate, in its directory.
pub const RUNTIME_VIR_FILE: &str = "gendb_rt.vir";
/// The compiled runtime crate, in its directory.
pub const RUNTIME_RLIB_FILE: &str = "libgendb_rt.rlib";
/// The record of one built runtime crate, written last.
const IDENTITY_FILE: &str = "identity.json";

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// SHA-256 of the runtime crate's sources: each file's name, a NUL, its text and a NUL, in build order.
pub fn runtime_source_sha256() -> String {
    let mut hasher = Sha256::new();
    for (name, text) in RUNTIME_CRATE_SOURCES {
        hasher.update(name.as_bytes());
        hasher.update([0]);
        hasher.update(text.as_bytes());
        hasher.update([0]);
    }
    hasher.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// The home of the runtime crates: `$GENDB_RT_HOME`, else `toolchains/gendb-rt` at the repository root of this source tree.
fn runtime_home() -> PathBuf {
    std::env::var_os(RUNTIME_HOME_ENV)
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap_or(Path::new("/")).join("toolchains").join("gendb-rt"))
}

/// The directory of the runtime crate of these sources for the pinned Verus (it need not exist yet).
pub fn runtime_crate_directory() -> PathBuf {
    let commit = verus_pin().verus.commit;
    runtime_home().join(format!("{RUNTIME_CRATE_NAME}-{}-verus-{}", &runtime_source_sha256()[..16], &commit[..12.min(commit.len())]))
}

/// The four arguments that import the runtime crate of `directory` into a crate on the pool.
pub fn runtime_import_args(directory: &Path) -> Vec<String> {
    vec![
        "--import".into(),
        format!("{RUNTIME_CRATE_NAME}={}", directory.join(RUNTIME_VIR_FILE).display()),
        "--extern".into(),
        format!("{RUNTIME_CRATE_NAME}={}", directory.join(RUNTIME_RLIB_FILE).display()),
    ]
}

/// One built runtime crate (`identity.json`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeCrate {
    pub directory: PathBuf,
    /// [`runtime_source_sha256`] of the sources it was built from.
    pub source_sha256: String,
    /// The pinned Verus release that built it (`version (commit)`).
    pub verus: String,
    pub argv: Vec<String>,
    pub vir_sha256: String,
    pub rlib_sha256: String,
}

impl RuntimeCrate {
    /// Its identity as the TCB records it: the sources' hash, the Verus release and the outputs' hashes.
    pub fn identity(&self) -> String {
        format!("sources sha256 {}; built by Verus {}; {RUNTIME_VIR_FILE} sha256 {}; {RUNTIME_RLIB_FILE} sha256 {}", self.source_sha256, self.verus, self.vir_sha256, self.rlib_sha256)
    }
}

/// Why the runtime crate cannot be used (a tool failure: no candidate is implicated).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeCrateError(pub String);

impl fmt::Display for RuntimeCrateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the runtime crate {RUNTIME_CRATE_NAME}: {}", self.0)
    }
}

impl std::error::Error for RuntimeCrateError {}

/// The runtime crate of these sources for `toolchain`: the recorded build when its outputs still have their recorded
/// hashes, else built now (module documentation). Builds of several processes take turns under `<directory>.lock`.
pub fn ensure_runtime_crate(toolchain: &VerusToolchain) -> Result<RuntimeCrate, RuntimeCrateError> {
    static BUILT: OnceLock<RuntimeCrate> = OnceLock::new();
    if let Some(built) = BUILT.get() {
        return Ok(built.clone());
    }
    let error = |what: &str, e: &dyn fmt::Display| RuntimeCrateError(format!("{what}: {e}"));
    let directory = runtime_crate_directory();
    let home = directory.parent().ok_or_else(|| RuntimeCrateError("no home directory".into()))?;
    fs::create_dir_all(home).map_err(|e| error(&home.display().to_string(), &e))?;
    let lock_path = directory.with_extension("lock");
    let lock = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock_path).map_err(|e| error(&lock_path.display().to_string(), &e))?;
    lock.lock().map_err(|e| error(&lock_path.display().to_string(), &e))?;
    let built = match recorded(&directory) {
        Some(recorded) => recorded,
        None => build(toolchain, &directory)?,
    };
    drop(lock);
    Ok(BUILT.get_or_init(|| built).clone())
}

/// The recorded build in `directory` when its sources' hash is today's and its outputs have their recorded hashes.
fn recorded(directory: &Path) -> Option<RuntimeCrate> {
    let recorded: RuntimeCrate = serde_json::from_slice(&fs::read(directory.join(IDENTITY_FILE)).ok()?).ok()?;
    let hash = |file: &str| fs::read(directory.join(file)).ok().map(|bytes| sha256_hex(&bytes));
    let current = recorded.source_sha256 == runtime_source_sha256()
        && hash(RUNTIME_VIR_FILE).as_deref() == Some(recorded.vir_sha256.as_str())
        && hash(RUNTIME_RLIB_FILE).as_deref() == Some(recorded.rlib_sha256.as_str())
        && recorded.directory == directory;
    current.then_some(recorded)
}

/// Build the runtime crate into `directory` (removed first: a build that did not finish leaves no identity).
fn build(toolchain: &VerusToolchain, directory: &Path) -> Result<RuntimeCrate, RuntimeCrateError> {
    let error = |what: &str, e: &dyn fmt::Display| RuntimeCrateError(format!("{what}: {e}"));
    if directory.exists() {
        fs::remove_dir_all(directory).map_err(|e| error(&directory.display().to_string(), &e))?;
    }
    let src = directory.join("src");
    fs::create_dir_all(&src).map_err(|e| error(&src.display().to_string(), &e))?;
    for (name, text) in RUNTIME_CRATE_SOURCES {
        fs::write(src.join(name), text).map_err(|e| error(name, &e))?;
    }
    let version = toolchain.version().map_err(|e| error("the pinned Verus", &e))?;
    let argv = vec![
        src.join(RUNTIME_CRATE_SOURCES[0].0).display().to_string(),
        "--edition=2021".into(),
        "--crate-type=lib".into(),
        format!("--crate-name={RUNTIME_CRATE_NAME}"),
        "--export".into(),
        directory.join(RUNTIME_VIR_FILE).display().to_string(),
        "--compile".into(),
        "-o".into(),
        directory.join(RUNTIME_RLIB_FILE).display().to_string(),
        "-C".into(),
        "opt-level=3".into(),
    ];
    let output = Command::new(&toolchain.rust_verify)
        .args(&argv)
        .env_clear()
        .envs(toolchain.environment(directory))
        .current_dir(directory)
        .output()
        .map_err(|e| error("cannot start rust_verify", &e))?;
    let read = |file: &str| fs::read(directory.join(file)).map_err(|e| error(file, &e));
    if !output.status.success() {
        return Err(RuntimeCrateError(format!(
            "rust_verify exited with {}: {}{}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    let built = RuntimeCrate {
        directory: directory.to_path_buf(),
        source_sha256: runtime_source_sha256(),
        verus: format!("{} ({})", version["verus"]["version"].as_str().unwrap_or("?"), version["verus"]["commit"].as_str().unwrap_or("?")),
        argv,
        vir_sha256: sha256_hex(&read(RUNTIME_VIR_FILE)?),
        rlib_sha256: sha256_hex(&read(RUNTIME_RLIB_FILE)?),
    };
    let record = serde_json::to_vec_pretty(&built).map_err(|e| error(IDENTITY_FILE, &e))?;
    fs::write(directory.join(IDENTITY_FILE), record).map_err(|e| error(IDENTITY_FILE, &e))?;
    Ok(built)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The runtime is read from `gendb_entry/parallel.rs`: the pool exactly when it imports `gendb_rt`; the import
    /// arguments name the runtime crate twice, with its two files of one directory.
    #[test]
    fn the_runtime_follows_the_parallel_file_and_the_import_names_one_directory() {
        assert_eq!(ParallelRuntime::of_parallel_file(None), ParallelRuntime::ThreadsPerCall);
        assert_eq!(ParallelRuntime::of_parallel_file(Some("use vstd::prelude::*;\nuse vstd::thread::{spawn, JoinHandle};\n")), ParallelRuntime::ThreadsPerCall);
        assert_eq!(ParallelRuntime::of_parallel_file(Some("use vstd::prelude::*;\nuse gendb_rt::{spawn, Handle};\n")), ParallelRuntime::Pool);
        assert_eq!(ParallelRuntime::of_parallel_file(Some("// a comment that names use gendb_rt::spawn\n")), ParallelRuntime::ThreadsPerCall);
        let directory = runtime_crate_directory();
        let name = directory.file_name().unwrap().to_string_lossy().into_owned();
        assert!(name.starts_with("gendb_rt-") && name.contains(&runtime_source_sha256()[..16]) && name.ends_with(&verus_pin().verus.commit[..12]), "{name}");
        let args = runtime_import_args(Path::new("/rt"));
        assert_eq!(args, ["--import", "gendb_rt=/rt/gendb_rt.vir", "--extern", "gendb_rt=/rt/libgendb_rt.rlib"]);
    }

    /// The runtime crate builds with the pinned Verus (its wrapper verified, its items exported, its rlib compiled) in its
    /// directory, records its identity there, and a later use takes the recorded build after checking both outputs.
    #[test]
    #[ignore = "runs the pinned Verus once per source text (GENDB_RT_HOME, else toolchains/gendb-rt); -- --ignored"]
    fn the_runtime_crate_builds_once_and_is_reused() {
        let toolchain = VerusToolchain::from_env().unwrap();
        let built = ensure_runtime_crate(&toolchain).unwrap();
        assert_eq!(built.directory, runtime_crate_directory());
        assert!(built.directory.join(RUNTIME_VIR_FILE).is_file() && built.directory.join(RUNTIME_RLIB_FILE).is_file());
        assert_eq!(recorded(&built.directory), Some(built.clone()), "the recorded identity matches its outputs");
        assert!(built.identity().contains(&built.vir_sha256) && built.identity().contains(&runtime_source_sha256()));
        eprintln!("{}: {}", built.directory.display(), built.identity());
    }
}
