//! Cases for robust code synthesis:
//! a valid database of a workload's schema that an agent's own generator makes, with statements and
//! bindings. GenDB runs the generator in a sandbox, checks facts only (never whether a case is "good") and measures.
//!
//! A case folder (anywhere; every folder beside it shares one disk limit, see [`Limits`]):
//!
//! ```text
//! <case>/
//!   case.json         its author's: {"format": "gendb.case.v1", "seed": N, "trial_bytes": N, "data_bytes": N (optional,
//!                     default the size limit), "note": {"weakness": "..", "where": ["file:line", ..], "why": ".."}}
//!   generator/        the generator's source: GenDB runs generator/main.py (its Python, with duckdb and pyarrow) or the
//!                     executable generator/main
//!   bindings.json     the bindings of its statements (`WorkloadFolder::visible_bindings`' form)
//!   queries/          optional, its statements (`admission` checks them); absent: the workload's, copied at the first build
//!   schema.sql        GenDB's copy of the workload's
//!   data/trial/       the trial data (two runs at trial_bytes, compared), removed when the case-size data is built
//!   data/case/        the case data and its MANIFEST.json (the measured data size)
//!   determinism.json  the trial's record; build.json the case-size build's record (the reference of every rebuild)
//!   runs/NNNN-<kind>.json   every generator run's record (kind trial, case or rebuild), with its log runs/NNNN-<kind>.log
//!   check.json, baselines/  the admission record and the baselines (`admission`)
//!   released.json, retired.json   disk upkeep
//!   prepared/               a held case's capture and its holders' requests (`generalization::case_set`)
//!   prepared-released.json  after the run: its prepared data and storage assets released (`generalization::case_release`)
//!   stores/<identity>/      the baselines' loaded stores kept while its session lives ([`stores_dir`]: DuckDB's
//!                           `duckdb/`, Umbra's `umbra/`), by the identity of the data they hold
//!   replaced/<n>/           the records of a counted build that a rebuild under the same name replaced ([`archive_build`])
//! <case>~next/              beside it: a rebuild of a counted case under the same name, staged until its check admits it
//!                           ([`stage_bindings`], [`adopt_staged`])
//! ```
//!
//! So a case folder is a workload folder: `gendb run`, an engine run's member and the DuckDB baselines read it unchanged.
//!
//! **The generator's interface** (fixed and small): in, the seed and the size (`GENDB_CASE_SEED`,
//! `GENDB_CASE_DATA_BYTES`); out, one Parquet file per table in `GENDB_CASE_OUT` (`<table>.parquet` or
//! `<table>/*.parquet`); also `GENDB_CASE_SCHEMA` (schema.sql), `GENDB_CASE_TABLES` (the declared columns as JSON) and
//! `GENDB_CASE_THREADS`. A Python generator imports `gendb_case` (`baselines/gendb_case.py`), whose `write_table`
//! writes a table from DuckDB SQL or Arrow data with the declared types and nullability. It runs in the sandbox
//! (`sandbox`: no network, writes only in its run directory, the disk limit); its wall time, peak memory and output
//! size are recorded and returned with every run. There is no time limit.
//!
//! **Sizes.** The size of a case is its data size: the rows as `|`-delimited text (`statistics`), the measure of
//! `original_data_bytes`. The size limit is `case_data_bytes` (default a tenth of the workload's target scale's data
//! size); the disk limit `case_disk_bytes` (required) bounds every byte under the cases' directory while a generator
//! runs. An output above the size limit is refused (`case_over_size`).
//!
//! **Determinism** ([`build`]): the trial runs the generator twice at `trial_bytes` and compares the two outputs by their
//! statistics (rows, data size, per column count, minimum, maximum and an order-sensitive digest; `statistics`);
//! the files' bytes are compared too and recorded (equal bytes are not required). A case-size build needs a passed
//! trial of the same source and seed and runs once; its statistics are the reference (`build.json`). A rebuild (after
//! [`release`]) must give the same statistics (`case_rebuild_differs`). The trial shows determinism only at its own
//! size: a generator whose output depends on parallelism that only larger sizes reach is caught at its first rebuild.
//! After a reproducible trial, the author's `case_build` also runs each binding once in DuckDB on the trial data
//! ([`trial_bindings`]): what `case_check` would refuse at any size shows before the case-size build.
//!
//! **Which case** ([`build`]): the reference names the case by its generator's source, its seed and its requested size
//! (`data_bytes_requested`). A build with another generator or seed, or a case-size build with another `data_bytes`, is
//! a new case in the same folder: the old data, reference and checks go. Not so for a case that a session prepared
//! (`prepared/`, `generalization::case_set`: its capture and the storage assets over it are labelled by the reference,
//! `generalization::case_assets::content_labels`): it keeps its generator, seed and size, so such a build is refused
//! (`case_held`) before the generator runs. A held case is rebuilt from GenDB's copy of its sources, which never
//! differs.
//!
//! **A built case is not generated again**: a case-size build of the same generator, seed and size
//! whose data is present and is the recorded build's (its files' footers as `MANIFEST.json` records them) runs no
//! generator: the data stands (`status` `kept`). A rebuild runs only for data that is gone (after [`release`]).
//!
//! **Kept stores**: a case check at the case size may keep the DuckDB and Umbra
//! stores it loaded in [`stores_dir`] (named by [`data_identity`]: the generator's source, the seed and the requested
//! size, which name the data), so a later check of the same data (new bindings) loads nothing again. They are
//! rebuildable and removed by [`release`], [`retire`], a build of other data in the folder, and the session's end.
//!
//! **A rebuild of a counted case**: a counted case (held by its session since its check) keeps
//! counting until a rebuild under its name is admitted. The rebuild is staged beside it (`<case>~next`): a change of
//! only its bindings ([`stage_bindings`]: the data's files linked, the answers and timed blocks of unchanged bindings
//! linked for reuse, no generator run) or a new generator, seed or size (a fresh build there). Once the staged check is
//! admitted, the counted build's records move to `replaced/<n>/` ([`archive_build`]) and the staged build takes its
//! place ([`adopt_staged`]).
//!
//! **Disk upkeep**: [`release`] removes a case's data (it is rebuildable); [`retire`] removes its data and
//! its baseline stores and ends its use, keeping the generator, the note and every record. Nothing outside the case
//! folder is removed. The disk limit also covers the storage assets built at the cases' captures elsewhere (`assets`).
//!
//! Trust: host code, nothing proved. The sandbox is `sandbox`'s; DuckDB computes the statistics.

pub mod admission;
pub mod assets;
pub mod disk;
pub mod sandbox;
pub mod statistics;
pub mod trial_bindings;

use super::data::duckdb::DuckdbHelper;
use super::data::{FileFacts, MANIFEST_FILE, check_files, locations};
use super::settings::Mode;
use super::{FolderError, SCHEMA_FILE, WorkloadFolder, write_text};
use crate::controller::records::now_unix_ms;
use gendb_artifacts::ContentId;
use sandbox::{Exit, Measured, Sandboxed};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use statistics::Statistics;
use std::path::{Path, PathBuf};

/// The case definition file of a case folder.
pub const CASE_FILE: &str = "case.json";
/// Its format.
pub const CASE_FORMAT: &str = "gendb.case.v1";
/// The generator's source directory.
pub const GENERATOR_DIRECTORY: &str = "generator";
/// The scale names of a case folder's data: the trial and the case size.
pub const TRIAL_SCALE: &str = "trial";
pub const CASE_SCALE: &str = "case";
/// The records of a case folder.
pub const DETERMINISM_FILE: &str = "determinism.json";
pub const BUILD_FILE: &str = "build.json";
pub const RELEASED_FILE: &str = "released.json";
pub const RETIRED_FILE: &str = "retired.json";
pub const PREPARED_RELEASED_FILE: &str = "prepared-released.json";
/// A held case's prepared data (`generalization::case_set`): its capture and each holder's request.
pub const PREPARED_DIRECTORY: &str = "prepared";
/// The run records' directory.
pub const RUNS_DIRECTORY: &str = "runs";
/// The baselines' kept stores ([`stores_dir`]), the replaced builds' records ([`archive_build`]), and the suffix of a
/// staged rebuild's folder beside its case ([`staged_dir`]) with its record.
pub const STORES_DIRECTORY: &str = "stores";
pub const REPLACED_DIRECTORY: &str = "replaced";
pub const STAGED_SUFFIX: &str = "~next";
pub const STAGED_FILE: &str = "staged.json";
/// GenDB's Python side of the data tools, on every Python generator's path (`gendb_case.py`).
pub const HELPER_DIRECTORY: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines");

/// `case.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CaseDefinition {
    pub format: String,
    pub seed: u64,
    /// The trial's size (data bytes).
    pub trial_bytes: u64,
    /// The case size asked for; absent, the size limit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub data_bytes: Option<u64>,
    pub note: Note,
}

/// Which weakness a case shows, where in the code, and why such a database can occur.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Note {
    pub weakness: String,
    #[serde(rename = "where")]
    pub location: Vec<String>,
    pub why: String,
}

/// A case folder as read.
#[derive(Clone, Debug)]
pub struct Case {
    /// The folder (absolute).
    pub root: PathBuf,
    pub definition: CaseDefinition,
}

/// The limits every case of a workload is built under: `case_data_bytes` and `case_disk_bytes`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Limits {
    /// The size limit of one case (data bytes).
    pub data_bytes: u64,
    /// How it was set: `setting_case_data_bytes`, or `tenth_of_<scale>` (the target scale's data size over 10).
    pub data_bytes_from: String,
    /// The disk limit of every case together.
    pub disk_bytes: u64,
}

impl Limits {
    /// The limits of `workload`'s cases: `case_data_bytes`, else a tenth of its target scale's data size (templates:
    /// its scale; engine: the last of its ladder); `case_disk_bytes`, which has no default (`case_disk_limit_unset`).
    pub fn of(workload: &WorkloadFolder) -> Result<Limits, FolderError> {
        let disk_bytes = workload.settings.case_disk_bytes.ok_or_else(|| {
            FolderError::new("case_disk_limit_unset", format!("{}: set case_disk_bytes (the disk limit of every case together) in gendb.toml or --config", workload.root.display()))
        })?;
        if let Some(bytes) = workload.settings.case_data_bytes {
            return Ok(Limits { data_bytes: bytes, data_bytes_from: "setting_case_data_bytes".into(), disk_bytes });
        }
        let scales = workload.run_scales()?;
        let target = match workload.settings.mode() {
            Mode::Templates => scales.first(),
            Mode::Engine => scales.last(),
        };
        let target = target.ok_or_else(|| FolderError::new("scale_invalid", "the workload has no target scale"))?;
        let size = workload.data_size(target).map_err(|e| FolderError::new("case_size_limit_unknown", format!("{e} (the default size limit is a tenth of scale {target}'s data size; set case_data_bytes)")))?;
        Ok(Limits { data_bytes: (size.original_data_bytes / 10).max(1), data_bytes_from: format!("tenth_of_{target}"), disk_bytes })
    }
}

/// The generator's source: every file under `generator/` with its SHA-256, and the digest over them all.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Source {
    pub sha256: String,
    pub files: Vec<(String, String)>,
}

/// The size a build makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Size {
    /// Twice at `trial_bytes`, compared.
    Trial,
    /// Once at the case size (a first build, or a rebuild compared with `build.json`).
    Case,
}

impl Case {
    /// The case folder at `root` (its `case.json` read and checked).
    pub fn open(root: &Path) -> Result<Case, FolderError> {
        let root = std::path::absolute(root).map_err(|e| FolderError::new("case_invalid", format!("{}: {e}", root.display())))?;
        let file = root.join(CASE_FILE);
        let text = std::fs::read_to_string(&file).map_err(|e| FolderError::new("case_invalid", format!("{}: {e} (a case folder holds case.json)", file.display())))?;
        let definition: CaseDefinition = serde_json::from_str(&text).map_err(|e| FolderError::new("case_invalid", format!("{}: {e}", file.display())))?;
        if definition.format != CASE_FORMAT {
            return Err(FolderError::new("case_invalid", format!("{}: format {:?}, expected {CASE_FORMAT:?}", file.display(), definition.format)));
        }
        if definition.trial_bytes == 0 || definition.data_bytes == Some(0) {
            return Err(FolderError::new("case_invalid", format!("{}: trial_bytes and data_bytes are positive", file.display())));
        }
        Ok(Case { root, definition })
    }

    /// The case's name: its folder's name.
    pub fn name(&self) -> String {
        self.root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default()
    }

    /// The directory of every case that shares its disk limit: the case folder's parent.
    pub fn cases_root(&self) -> PathBuf {
        self.root.parent().map(Path::to_path_buf).unwrap_or_else(|| self.root.clone())
    }

    pub fn data_dir(&self, scale: &str) -> PathBuf {
        self.root.join("data").join(scale)
    }

    /// The record `retired.json`, when the case was retired.
    pub fn retired(&self) -> Option<Value> {
        read_record(&self.root.join(RETIRED_FILE))
    }

    /// The generator's source ([`Source`]).
    pub fn source(&self) -> Result<Source, FolderError> {
        let dir = self.root.join(GENERATOR_DIRECTORY);
        let mut files = vec![];
        let mut pending = vec![dir.clone()];
        while let Some(next) = pending.pop() {
            let entries = std::fs::read_dir(&next).map_err(|e| FolderError::new("case_generator_missing", format!("{}: {e} (the generator's source is in generator/)", next.display())))?;
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    pending.push(path);
                } else {
                    let bytes = std::fs::read(&path).map_err(|e| FolderError::new("case_generator_missing", format!("{}: {e}", path.display())))?;
                    let relative = path.strip_prefix(&self.root).unwrap_or(&path).display().to_string();
                    files.push((relative, ContentId::from_bytes(Sha256::digest(&bytes).into()).to_hex()));
                }
            }
        }
        files.sort();
        let mut all = Sha256::new();
        for (path, digest) in &files {
            all.update(format!("{path}\0{digest}\n").as_bytes());
        }
        Ok(Source { sha256: ContentId::from_bytes(all.finalize().into()).to_hex(), files })
    }

    /// The program and arguments that run the generator: `<python> generator/main.py`, else `generator/main`.
    fn generator_command(&self, python: &Path) -> Result<(PathBuf, Vec<String>), FolderError> {
        use std::os::unix::fs::PermissionsExt;
        let script = self.root.join(GENERATOR_DIRECTORY).join("main.py");
        if script.is_file() {
            return Ok((python.to_path_buf(), vec![script.display().to_string()]));
        }
        let program = self.root.join(GENERATOR_DIRECTORY).join("main");
        match std::fs::metadata(&program) {
            Ok(meta) if meta.is_file() && meta.permissions().mode() & 0o111 != 0 => Ok((program, vec![])),
            _ => Err(FolderError::new("case_generator_missing", format!("{}: write generator/main.py (run by GenDB's Python) or an executable generator/main", self.root.display()))),
        }
    }

    /// The next run record's number (`runs/NNNN-<kind>.json`).
    fn next_run(&self) -> usize {
        std::fs::read_dir(self.root.join(RUNS_DIRECTORY)).into_iter().flatten().flatten().filter(|e| e.path().extension().is_some_and(|x| x == "json")).count() + 1
    }

    /// Make the folder a workload folder of `workload`: `schema.sql` copied (an existing one must be the same), and
    /// without `queries/` the workload's query files.
    fn adopt_workload_files(&self, workload: &WorkloadFolder) -> Result<(), FolderError> {
        let schema = std::fs::read(workload.root.join(SCHEMA_FILE)).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", workload.root.display())))?;
        let own = self.root.join(SCHEMA_FILE);
        match std::fs::read(&own) {
            Ok(existing) if existing == schema => {}
            Ok(_) => return Err(FolderError::new("case_schema_differs", format!("{} differs from the workload's schema.sql: a case is a database of the workload's schema; remove it (GenDB copies it)", own.display()))),
            Err(_) => std::fs::write(&own, &schema).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", own.display())))?,
        }
        let queries = self.root.join("queries");
        if !queries.exists() {
            for query in &workload.queries {
                let to = queries.join(query.file.file_name().expect("a query file"));
                std::fs::create_dir_all(&queries).and_then(|()| std::fs::copy(&query.file, &to).map(|_| ())).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", to.display())))?;
            }
        }
        Ok(())
    }

    /// The disk use of every case under this case's cases root (allocated blocks), with the storage assets built at the
    /// cases' captures outside it (`assets`), each file once (`disk::run_bytes`).
    pub fn cases_disk_bytes(&self) -> u64 {
        disk::run_bytes(&self.cases_root())
    }
}

/// A record file's JSON, when it exists and parses.
fn read_record(path: &Path) -> Option<Value> {
    std::fs::read_to_string(path).ok().and_then(|t| serde_json::from_str(&t).ok())
}

fn write_record(path: &Path, value: &Value) -> Result<(), FolderError> {
    write_text(path, &(serde_json::to_string_pretty(value).expect("JSON values serialize") + "\n"))
}

/// One generator run's facts: its record (also `runs/NNNN-<kind>.json`), and its output directory and statistics when
/// it produced a dataset of the schema.
struct RunOutcome {
    record: Value,
    output: Option<(PathBuf, Statistics)>,
}

/// What one build needs: the workload, the case, its source and limits, the session that writes it (its disk share;
/// none for the operator's commands, `disk`), and the DuckDB helper.
struct Builder<'a> {
    workload: &'a WorkloadFolder,
    case: &'a Case,
    source: Source,
    limits: Limits,
    share: Option<&'a disk::DiskShare>,
    helper: &'a DuckdbHelper,
}

impl Builder<'_> {
    /// Run the generator once at `bytes` as run `kind` (module documentation): the sandboxed run, then the output's
    /// schema check and statistics. A run that fails, passes a limit or writes no dataset of the schema is recorded and
    /// its output removed.
    fn run(&self, kind: &str, bytes: u64) -> Result<RunOutcome, FolderError> {
        let case = self.case;
        let number = case.next_run();
        let stem = format!("{number:04}-{kind}");
        let dir = case.root.join(RUNS_DIRECTORY).join(&stem);
        let out = dir.join("out");
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("tmp")).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", dir.display())))?;
        let tables = dir.join("tables.json");
        write_record(&tables, &declared_tables(self.workload))?;
        // The cases' disk rule (`disk`): the requested data size must fit the writer's room, which also bounds the run.
        let allowance = match disk::check_room(&case.cases_root(), self.limits.disk_bytes, self.share, &format!("the generator's {kind} run"), bytes, None) {
            Ok(disk) => disk.room(),
            Err(refusal) => {
                let _ = std::fs::remove_dir_all(&dir);
                return Err(refusal);
            }
        };
        let (program, arguments) = case.generator_command(self.helper.python())?;
        let python_path = std::env::var("PYTHONPATH").ok().filter(|p| !p.is_empty()).map_or_else(|| HELPER_DIRECTORY.to_string(), |p| format!("{HELPER_DIRECTORY}:{p}"));
        let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
        let environment = [
            ("GENDB_CASE_SEED", case.definition.seed.to_string()),
            ("GENDB_CASE_DATA_BYTES", bytes.to_string()),
            ("GENDB_CASE_OUT", out.display().to_string()),
            ("GENDB_CASE_SCHEMA", case.root.join(SCHEMA_FILE).display().to_string()),
            ("GENDB_CASE_TABLES", tables.display().to_string()),
            ("GENDB_CASE_THREADS", threads.to_string()),
            ("PYTHONPATH", python_path),
            ("PYTHONDONTWRITEBYTECODE", "1".to_string()),
            ("TMPDIR", dir.join("tmp").display().to_string()),
        ];
        let command = Sandboxed {
            program,
            arguments,
            environment: environment.into_iter().map(|(k, v)| (k.to_string(), v)).collect(),
            working_directory: dir.clone(),
            writable: dir.clone(),
            disk_limit_bytes: allowance,
            log: case.root.join(RUNS_DIRECTORY).join(format!("{stem}.log")),
            cpu: self.helper.cpu(),
        };
        let asked = std::time::Instant::now();
        let (measured, waited) = {
            // Generation is heavy host work: no timed cell runs beside it (the long-work lease, once per job's gate; small
            // work's helper has no locks and confines the generator to one CPU, `query::host_locks`).
            let _lease = self.helper.locks().map(|l| l.long_work().map_err(|e| FolderError::new("machine_invalid", e))).transpose()?;
            let waited = asked.elapsed();
            (sandbox::run(&command)?, waited)
        };
        let generated = asked.elapsed();
        let mut record = json!({"run": number, "kind": kind, "at_unix_ms": now_unix_ms(), "source_sha256": self.source.sha256, "seed": case.definition.seed,
            "requested_bytes": bytes, "limits": self.limits, "disk_allowance_bytes": allowance, "log": command.log, "measured": measured_view(&measured)});
        let statistics_started = std::time::Instant::now();
        let failure = self.output_failure(&measured, &out, &command.log);
        let output = match failure {
            Some(failure) => {
                record["status"] = json!("refused");
                record["refusal"] = json!(failure.to_string());
                None
            }
            None => {
                let files = FileFacts::of_dataset(&self.workload.schema.dataset(&locations(&self.workload.schema, &out)?))?;
                let (statistics, tools) = Statistics::compute(&self.workload.schema, &files, self.helper, &dir.join("statistics"))?;
                record["tools"] = json!(tools);
                record["data_bytes"] = json!(statistics.text_bytes);
                record["rows"] = json!(statistics.tables.iter().map(|(t, s)| (t.clone(), s.rows)).collect::<std::collections::BTreeMap<_, _>>());
                record["files"] = json!(files);
                if statistics.text_bytes > self.limits.data_bytes {
                    record["status"] = json!("refused");
                    record["refusal"] = json!(format!("case_over_size: {} data bytes, above the size limit {} ({})", statistics.text_bytes, self.limits.data_bytes, self.limits.data_bytes_from));
                    None
                } else {
                    record["status"] = json!("built");
                    record["statistics"] = json!(statistics);
                    Some((out.clone(), statistics))
                }
            }
        };
        if output.is_none() {
            let _ = std::fs::remove_dir_all(&out);
        }
        // Where the run's time went: the wait for the host before the generator, the generator, the statistics (with the
        // DuckDB helper's own wait for the host).
        record["phases_seconds"] = json!({"waited_for_the_host": waited.as_secs_f64(), "generator": generated.saturating_sub(waited).as_secs_f64(),
            "statistics": statistics_started.elapsed().as_secs_f64()});
        let _ = std::fs::remove_dir_all(dir.join("tmp"));
        write_record(&case.root.join(RUNS_DIRECTORY).join(format!("{stem}.json")), &record)?;
        Ok(RunOutcome { record, output })
    }

    /// Why a finished run gave no dataset of the schema (`None`: it did).
    fn output_failure(&self, measured: &Measured, out: &Path, log: &Path) -> Option<FolderError> {
        match &measured.exit {
            Exit::DiskLimit { used_bytes, limit_bytes } => Some(FolderError::new("case_disk_limit", format!("the generator was stopped: its directory held {used_bytes} bytes, above the disk allowance of {limit_bytes} bytes (the room left by the cases' disk limit {}: case_disk_bytes, a session's share of it)", self.limits.disk_bytes))),
            Exit::Code { code: 0 } => {
                let dataset = locations(&self.workload.schema, out).map(|l| self.workload.schema.dataset(&l));
                dataset.and_then(|d| check_files(&d)).err()
            }
            other => Some(FolderError::new("case_generator_failed", format!("the generator ended with {other:?} (its log: {})", log.display()))),
        }
    }
}

/// The measurements of a run as records show them.
fn measured_view(measured: &Measured) -> Value {
    json!({"exit": measured.exit, "wall_seconds": measured.wall_seconds, "peak_group_rss_bytes": measured.peak_group_rss_bytes,
        "max_process_rss_bytes": measured.max_process_rss_bytes, "output_disk_bytes": measured.disk_bytes, "output_file_bytes": measured.file_bytes})
}

/// The refusal a run record holds, as a named refusal.
fn refusal_of(record: &Value) -> FolderError {
    let text = record["refusal"].as_str().unwrap_or("case_generator_failed: no reason recorded");
    let (reason, detail) = text.split_once(": ").unwrap_or(("case_generator_failed", text));
    let reason: &'static str = match reason {
        "case_over_size" => "case_over_size",
        "case_disk_limit" => "case_disk_limit",
        "data_schema" => "data_schema",
        "data_missing" => "data_missing",
        _ => "case_generator_failed",
    };
    FolderError::new(reason, format!("{detail} (run record {})", record["run"]))
}

/// Replace `to` with the directory `from` (same file system: a rename).
fn move_dir(from: &Path, to: &Path) -> Result<(), FolderError> {
    let _ = std::fs::remove_dir_all(to);
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", parent.display())))?;
    }
    std::fs::rename(from, to).map_err(|e| FolderError::new("folder_invalid", format!("{} -> {}: {e}", from.display(), to.display())))
}

/// Whether two output directories hold files of the same names and bytes.
fn identical_files(a: &Path, b: &Path) -> bool {
    let list = |dir: &Path| -> Vec<(PathBuf, u64)> {
        let mut out = vec![];
        let mut pending = vec![dir.to_path_buf()];
        while let Some(next) = pending.pop() {
            for entry in std::fs::read_dir(&next).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    pending.push(path);
                } else {
                    out.push((path.strip_prefix(dir).unwrap_or(&path).to_path_buf(), entry.metadata().map(|m| m.len()).unwrap_or(0)));
                }
            }
        }
        out.sort();
        out
    };
    let (x, y) = (list(a), list(b));
    x == y && x.iter().all(|(file, _)| std::fs::read(a.join(file)).ok() == std::fs::read(b.join(file)).ok())
}

/// The declared columns of `workload`'s schema as a generator receives them (`GENDB_CASE_TABLES`): per table, in schema
/// order, its name and fields.
pub fn declared_tables(workload: &WorkloadFolder) -> Value {
    json!(workload.schema.tables.iter().map(|t| json!({"name": t.name, "fields": t.fields})).collect::<Vec<_>>())
}

/// Build `case` of `workload` at `size` (module documentation) for the session `share` (none: an operator's command); returns
/// the record (`determinism.json` for the trial, the run record of a case-size build or rebuild). Every outcome is
/// recorded; a refusal names the fact that failed.
pub fn build(workload: &WorkloadFolder, case: &Case, size: Size, helper: &DuckdbHelper, share: Option<&disk::DiskShare>) -> Result<Value, FolderError> {
    if case.retired().is_some() {
        return Err(FolderError::new("case_retired", format!("{} was retired ({})", case.root.display(), case.root.join(RETIRED_FILE).display())));
    }
    case.adopt_workload_files(workload)?;
    let builder = Builder { workload, case, source: case.source()?, limits: Limits::of(workload)?, share, helper };
    // A case size above the limit is refused before anything of the case goes.
    let requested = case.definition.data_bytes.unwrap_or(builder.limits.data_bytes);
    if size == Size::Case && requested > builder.limits.data_bytes {
        return Err(FolderError::new("case_over_size", format!("data_bytes {requested} is above the size limit {} ({})", builder.limits.data_bytes, builder.limits.data_bytes_from)));
    }
    // Which case (module documentation): a changed generator, seed or (at the case size) requested size makes a new case;
    // the data, the reference and the checks of the old one go (its run records stay in runs/). A case that a session
    // prepared keeps its reference.
    if let Some(reference) = read_record(&case.root.join(BUILD_FILE)) {
        let mut changed = vec![];
        if reference["source"]["sha256"] != json!(builder.source.sha256) {
            changed.push("its generator".to_string());
        }
        if reference["seed"] != json!(case.definition.seed) {
            changed.push(format!("its seed ({} recorded, {} now)", reference["seed"], case.definition.seed));
        }
        if size == Size::Case && reference["data_bytes_requested"] != json!(requested) {
            changed.push(format!("its data_bytes ({} recorded, {requested} now)", reference["data_bytes_requested"]));
        }
        if !changed.is_empty() {
            if case.root.join(PREPARED_DIRECTORY).exists() {
                return Err(FolderError::new("case_held", format!("{}: a session prepared this case (prepared/): its capture and the storage assets over it are labelled by its build record, so it keeps its generator, seed and data_bytes, and {} changed. A counted case is rebuilt beside itself (case_build stages it).",
                    case.root.display(), changed.join(" and "))));
            }
            let _ = std::fs::remove_dir_all(case.data_dir(CASE_SCALE));
            clear_checks(case, CASE_SCALE);
            remove_stores(&case.root);
            write_record(&case.root.join(RUNS_DIRECTORY).join(format!("{:04}-superseded-build.json", case.next_run())), &reference)?;
            let _ = std::fs::remove_file(case.root.join(BUILD_FILE));
        } else if size == Size::Case && built_data_present(workload, case) {
            // The same generator, seed and size, its data present as built (module documentation): not generated again.
            let mut record = json!({"status":"kept","reason":"the data is built already from the same generator, seed and data_bytes (its files as MANIFEST.json records them): it was not generated again",
                "data":case.data_dir(CASE_SCALE),"data_bytes":reference["data_bytes"],"run":reference["run"],"measured":reference["measured"]});
            record["disk"] = disk_view(case, &builder.limits);
            return Ok(record);
        }
    }
    match size {
        Size::Trial => build_trial(&builder),
        Size::Case => build_case(&builder),
    }
}

/// Twice at `trial_bytes`, compared (`determinism.json`); the first output becomes `data/trial/`.
fn build_trial(builder: &Builder<'_>) -> Result<Value, FolderError> {
    let case = builder.case;
    let bytes = case.definition.trial_bytes;
    if bytes > builder.limits.data_bytes {
        return Err(FolderError::new("case_over_size", format!("trial_bytes {bytes} is above the size limit {} ({})", builder.limits.data_bytes, builder.limits.data_bytes_from)));
    }
    let first = builder.run("trial", bytes)?;
    let Some((first_out, first_stats)) = first.output else { return Err(refusal_of(&first.record)) };
    let second = builder.run("trial", bytes)?;
    let Some((second_out, second_stats)) = second.output else {
        let _ = std::fs::remove_dir_all(&first_out);
        return Err(refusal_of(&second.record));
    };
    let differences = first_stats.differences(&second_stats);
    let identical_bytes = identical_files(&first_out, &second_out);
    let _ = std::fs::remove_dir_all(&second_out);
    let reproducible = differences.is_empty();
    let record = json!({"format": "gendb.case_determinism.v1", "status": if reproducible { "reproducible" } else { "not_reproducible" },
        "meaning": "the generator ran twice at trial_bytes with the same source and seed; the two outputs are the same data when every table has the same rows and data size and every column the same count, minimum, maximum and order-sensitive digest (DuckDB's statistics pass). Equal bytes are recorded, not required. This shows determinism at the trial size only",
        "source": builder.source, "seed": case.definition.seed, "trial_bytes": bytes, "runs": [first.record, second.record],
        "differences": differences, "identical_bytes": identical_bytes, "at_unix_ms": now_unix_ms()});
    write_record(&case.root.join(DETERMINISM_FILE), &record)?;
    if !reproducible {
        let _ = std::fs::remove_dir_all(&first_out);
        return Err(FolderError::new("case_not_reproducible", format!("two runs with the same source and seed gave different data: {} ({})", differences.join("; "), case.root.join(DETERMINISM_FILE).display())));
    }
    move_dir(&first_out, &case.data_dir(TRIAL_SCALE))?;
    clear_checks(case, TRIAL_SCALE);
    write_manifest(builder.workload, case, TRIAL_SCALE, &first_stats, DETERMINISM_FILE)?;
    Ok(record)
}

/// Once at the case size: a first build becomes the reference `build.json`; a rebuild must match it. Needs a
/// reproducible trial of the same source and seed (`case_trial_required`).
fn build_case(builder: &Builder<'_>) -> Result<Value, FolderError> {
    let case = builder.case;
    // At most the size limit (checked by `build` before the case's identity).
    let bytes = case.definition.data_bytes.unwrap_or(builder.limits.data_bytes);
    let trial = read_record(&case.root.join(DETERMINISM_FILE));
    let trial_passed = trial.as_ref().is_some_and(|t| t["status"] == "reproducible" && t["source"]["sha256"] == json!(builder.source.sha256) && t["seed"] == json!(case.definition.seed));
    if !trial_passed {
        let name = case.root.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        return Err(FolderError::new("case_trial_required", crate::prompts::assembly::message(crate::prompts::texts::MSG_CASE_TRIAL_REQUIRED, &[("<name>", &name)])));
    }
    let reference = read_record(&case.root.join(BUILD_FILE));
    let kind = if reference.is_some() { "rebuild" } else { "case" };
    let outcome = builder.run(kind, bytes)?;
    let Some((out, stats)) = outcome.output else { return Err(refusal_of(&outcome.record)) };
    let mut record = outcome.record;
    match reference {
        Some(reference) => {
            let recorded: Statistics = serde_json::from_value(reference["statistics"].clone()).map_err(|e| FolderError::new("case_invalid", format!("{}: {e}", case.root.join(BUILD_FILE).display())))?;
            let differences = recorded.differences(&stats);
            record["compared_with"] = json!(case.root.join(BUILD_FILE));
            record["differences"] = json!(differences);
            write_record(&case.root.join(RUNS_DIRECTORY).join(format!("{:04}-rebuild.json", record["run"].as_u64().unwrap_or(0))), &record)?;
            if !differences.is_empty() {
                let _ = std::fs::remove_dir_all(&out);
                return Err(FolderError::new("case_rebuild_differs", format!("the rebuilt data differs from its record: {} (run {})", differences.join("; "), record["run"])));
            }
        }
        None => {
            let build = json!({"format": "gendb.case_build.v1",
                "meaning": "the case-size build: the generator's source and seed, the run's measurements and the data's statistics, which every rebuild must give again",
                "source": builder.source, "seed": case.definition.seed, "data_bytes_requested": bytes, "limits": builder.limits, "run": record["run"], "measured": record["measured"],
                "tools": record["tools"], "data_bytes": stats.text_bytes, "statistics": stats, "note": case.definition.note, "at_unix_ms": now_unix_ms()});
            write_record(&case.root.join(BUILD_FILE), &build)?;
            clear_checks(case, CASE_SCALE);
        }
    }
    move_dir(&out, &case.data_dir(CASE_SCALE))?;
    write_manifest(builder.workload, case, CASE_SCALE, &stats, BUILD_FILE)?;
    let _ = std::fs::remove_dir_all(case.data_dir(TRIAL_SCALE));
    let _ = std::fs::remove_file(case.root.join(RELEASED_FILE));
    record["data"] = json!(case.data_dir(CASE_SCALE));
    record["disk"] = disk_view(case, &builder.limits);
    Ok(record)
}

/// Remove the check records and baselines of `scale` (`admission`): they belong to data that a build replaced (the
/// DuckDB helper keeps finished answers and blocks, which would otherwise describe the old data). A rebuild that gives
/// the recorded statistics keeps them.
fn clear_checks(case: &Case, scale: &str) {
    let _ = std::fs::remove_dir_all(case.root.join(admission::BASELINES_DIRECTORY).join(scale));
    let _ = std::fs::remove_file(admission::check_file(case, scale));
    let _ = std::fs::remove_file(case.root.join(format!("constraints-{scale}.json")));
}

/// `data/<scale>/MANIFEST.json`: the measured data size (the default storage budget of any run over the case) and the
/// built files' footer facts ([`built_files`]), which `admission` compares with the files it finds.
fn write_manifest(workload: &WorkloadFolder, case: &Case, scale: &str, stats: &Statistics, record: &str) -> Result<(), FolderError> {
    let files = built_files(workload, &case.data_dir(scale))?;
    write_record(&case.data_dir(scale).join(MANIFEST_FILE), &json!({"original_data_bytes": stats.text_bytes.max(1),
        "measure": "the rows as '|'-delimited text, every value as DuckDB casts it to VARCHAR (a NULL as an empty field, every line ending in '|' and a newline), measured by GenDB's statistics pass",
        "record": format!("../../{record}"), "files": files}))
}

/// Every data file under `dir` as `(path relative to dir, size, rows, footer SHA-256)`, from the footers only.
pub fn built_files(workload: &WorkloadFolder, dir: &Path) -> Result<Vec<Value>, FolderError> {
    let facts = FileFacts::of_dataset(&workload.schema.dataset(&locations(&workload.schema, dir)?))?;
    Ok(facts
        .values()
        .flatten()
        .map(|f| json!({"file": f.path.strip_prefix(dir).unwrap_or(&f.path), "bytes": f.bytes, "rows": f.rows, "footer_sha256": f.footer_sha256}))
        .collect())
}

/// The disk use of every case beside `case` against the limit.
pub fn disk_view(case: &Case, limits: &Limits) -> Value {
    json!({"cases_root": case.cases_root(), "used_bytes": case.cases_disk_bytes(), "limit_bytes": limits.disk_bytes, "this_case_bytes": sandbox::disk_use(&case.root).0})
}

/// Remove the case's data (it is rebuildable from its generator: `gendb case build` compares a rebuild with
/// `build.json`); `released.json` records it with the allocated bytes freed. Refused without a case-size build record.
pub fn release(case: &Case, reason: &str) -> Result<Value, FolderError> {
    if !case.root.join(BUILD_FILE).is_file() {
        return Err(FolderError::new("case_not_built", format!("{}: no build.json, so the data could not be rebuilt and is kept", case.root.display())));
    }
    // Its data, its kept baseline stores and a staged rebuild beside it: all rebuildable (module documentation).
    let freed = remove_data(case) + remove_stores(&case.root) + remove_staged(&case.root);
    let record = json!({"format": "gendb.case_release.v1", "reason": reason, "freed_bytes": freed, "at_unix_ms": now_unix_ms(),
        "meaning": "the case's data, its kept baseline stores and a staged rebuild beside it were removed; gendb case build rebuilds the data from the generator and compares it with build.json; freed_bytes: their allocated blocks that are gone"});
    write_record(&case.root.join(RELEASED_FILE), &record)?;
    Ok(record)
}

/// End the case's use: its data and its baseline stores are removed; the generator, the note and every
/// record stay; `retired.json` records why, with the allocated bytes freed (`freed_bytes`: the data's and the stores'
/// blocks that are gone; the caller's prepared data is counted by the caller). Later builds and checks are refused
/// (`case_retired`).
pub fn retire(case: &Case, reason: &str) -> Result<Value, FolderError> {
    let mut freed = remove_data(case) + remove_stores(&case.root) + remove_staged(&case.root);
    for scale in [TRIAL_SCALE, CASE_SCALE] {
        let dir = case.root.join(admission::BASELINES_DIRECTORY).join(scale);
        for store in ["duckdb.db", "duckdb.db.wal", "load.json"] {
            freed += remove_file_counted(&dir.join(store));
        }
    }
    let record = json!({"format": "gendb.case_retirement.v1", "reason": reason, "freed_bytes": freed, "at_unix_ms": now_unix_ms(),
        "meaning": "the case leaves every score; its generator, note and records stay, its data and stores are removed; freed_bytes: their allocated blocks that are gone"});
    write_record(&case.root.join(RETIRED_FILE), &record)?;
    Ok(record)
}

/// Remove `data/` of the case (only that directory of the case folder); returns its allocated bytes that are gone (its
/// blocks before less after: a removal that fails part way counts what it removed).
fn remove_data(case: &Case) -> u64 {
    let data = case.root.join("data");
    let before = sandbox::disk_use(&data).0;
    let _ = std::fs::remove_dir_all(&data);
    before.saturating_sub(sandbox::disk_use(&data).0)
}

/// Remove the file `path` (absent: nothing); returns its allocated bytes when it was removed.
fn remove_file_counted(path: &Path) -> u64 {
    use std::os::unix::fs::MetadataExt;
    let blocks = std::fs::symlink_metadata(path).map_or(0, |m| m.blocks() * 512);
    if std::fs::remove_file(path).is_ok() { blocks } else { 0 }
}

/// Remove the directory `dir` (absent: nothing); returns its allocated bytes that are gone.
fn remove_dir_counted(dir: &Path) -> u64 {
    let before = sandbox::disk_use(dir).0;
    let _ = std::fs::remove_dir_all(dir);
    before.saturating_sub(sandbox::disk_use(dir).0)
}

/// Whether the case-size data of `case` is present as its build made it: its `MANIFEST.json` and files whose footers are
/// the recorded ones (the check's first fact, `admission`; footers only, no data is read).
pub fn built_data_present(workload: &WorkloadFolder, case: &Case) -> bool {
    let Some(manifest) = read_record(&case.data_dir(CASE_SCALE).join(MANIFEST_FILE)) else { return false };
    matches!(built_files(workload, &case.data_dir(CASE_SCALE)), Ok(files) if json!(files) == manifest["files"])
}

/// The identity of the case-size data of the case folder `root` (module documentation, kept stores): its build record's
/// generator source, seed and requested size, as 16 hex digits; `None` without a build record.
pub fn data_identity(root: &Path) -> Option<String> {
    let build = read_record(&root.join(BUILD_FILE))?;
    let named = json!({"source": build["source"]["sha256"], "seed": build["seed"], "data_bytes_requested": build["data_bytes_requested"]}).to_string();
    Some(ContentId::from_bytes(Sha256::digest(named.as_bytes()).into()).to_hex()[..16].to_string())
}

/// The case folder of the case folder or staged rebuild `root` ([`staged_dir`]).
pub fn primary_root(root: &Path) -> PathBuf {
    match root.file_name().and_then(|n| n.to_str()).and_then(|n| n.strip_suffix(STAGED_SUFFIX)) {
        Some(primary) => root.with_file_name(primary),
        None => root.to_path_buf(),
    }
}

/// The staged rebuild beside the case folder `root` (module documentation).
pub fn staged_dir(root: &Path) -> PathBuf {
    let name = root.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    root.with_file_name(format!("{name}{STAGED_SUFFIX}"))
}

/// Where the baselines' stores of `case`'s case-size data are kept (module documentation): in its case folder (a staged
/// rebuild's in the case it rebuilds), named by its [`data_identity`]; `None` without a build record.
pub fn stores_dir(case: &Case) -> Option<PathBuf> {
    Some(primary_root(&case.root).join(STORES_DIRECTORY).join(data_identity(&case.root)?))
}

/// Remove every kept store of the case folder `root` (module documentation); returns the allocated bytes that are gone.
pub fn remove_stores(root: &Path) -> u64 {
    remove_dir_counted(&root.join(STORES_DIRECTORY))
}

/// Remove the kept stores of the case folder `root` of every data identity but `keep`; returns the bytes gone.
pub fn remove_other_stores(root: &Path, keep: &str) -> u64 {
    let dirs = std::fs::read_dir(root.join(STORES_DIRECTORY)).into_iter().flatten().flatten().filter(|e| e.file_name().to_str() != Some(keep));
    dirs.map(|e| remove_dir_counted(&e.path())).sum()
}

/// Remove the staged rebuild beside the case folder `root`, if any; returns the bytes gone (its data's linked files count
/// only where the case does not hold them too).
pub fn remove_staged(root: &Path) -> u64 {
    remove_dir_counted(&staged_dir(root))
}

/// What a staged rebuild changes (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StagedKind {
    /// Only the bindings: the same data.
    Bindings,
    /// The generator, its seed, the case size or the statements: new data.
    Data,
}

impl StagedKind {
    pub fn words(self) -> &'static str {
        match self {
            StagedKind::Bindings => "its bindings changed (the same data)",
            StagedKind::Data => "its generator, seed, size or statements changed (new data)",
        }
    }
}

/// The record of the staged rebuild `staged` (`staged.json`), when there is one.
pub fn staged_kind(staged: &Path) -> Option<StagedKind> {
    read_record(&staged.join(STAGED_FILE)).and_then(|r| serde_json::from_value(r["kind"].clone()).ok())
}

/// Copy the file or directory `from` to `to` (a directory's files copied, or with `link` hard-linked), replacing `to`.
fn copy_into(from: &Path, to: &Path, link: bool) -> Result<(), FolderError> {
    let error = |e: std::io::Error| FolderError::new("folder_invalid", format!("{} -> {}: {e}", from.display(), to.display()));
    if to.is_dir() {
        std::fs::remove_dir_all(to).map_err(error)?;
    }
    if from.is_dir() {
        std::fs::create_dir_all(to).map_err(error)?;
        for entry in std::fs::read_dir(from).map_err(error)?.flatten() {
            copy_into(&entry.path(), &to.join(entry.file_name()), link)?;
        }
        return Ok(());
    }
    if let Some(parent) = to.parent() {
        std::fs::create_dir_all(parent).map_err(error)?;
    }
    let _ = std::fs::remove_file(to);
    if link { std::fs::hard_link(from, to).map_err(error) } else { std::fs::copy(from, to).map(drop).map_err(error) }
}

/// A staged rebuild beside the case folder of `case` made anew (an earlier one removed), with its record.
fn new_staged(case: &Case, kind: StagedKind) -> Result<PathBuf, FolderError> {
    let staged = staged_dir(&case.root);
    let _ = std::fs::remove_dir_all(&staged);
    std::fs::create_dir_all(&staged).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", staged.display())))?;
    write_record(&staged.join(STAGED_FILE), &json!({"format":"gendb.case_staged.v1","kind":kind,"case":case.root,"from_data":data_identity(&case.root),"at_unix_ms":now_unix_ms(),
        "meaning":"a rebuild of a counted case under its name, staged beside it; the counted build counts until this one's case check admits it, then this one replaces it (its records go to replaced/)"}))?;
    Ok(staged)
}

/// Stage a change of only the bindings of the counted case `case` to those of the file `bindings` (module
/// documentation): its GenDB copy of the definition, generator, statements and build records, the new bindings, its
/// data's files linked, and its check's answers and timed blocks linked for reuse (a helper reuses a binding's record
/// only for the same statement and arguments). No generator runs. Returns the staged folder.
pub fn stage_bindings(case: &Case, bindings: &Path) -> Result<PathBuf, FolderError> {
    let staged = new_staged(case, StagedKind::Bindings)?;
    for part in [CASE_FILE, SCHEMA_FILE, BUILD_FILE, DETERMINISM_FILE, GENERATOR_DIRECTORY, "queries"] {
        if case.root.join(part).exists() {
            copy_into(&case.root.join(part), &staged.join(part), false)?;
        }
    }
    copy_into(bindings, &staged.join("bindings.json"), false)?;
    copy_into(&case.data_dir(CASE_SCALE), &staged.join("data").join(CASE_SCALE), true)?;
    let baselines = case.root.join(admission::BASELINES_DIRECTORY).join(CASE_SCALE);
    for kept in ["answers", "blocks"] {
        if baselines.join(kept).is_dir() {
            copy_into(&baselines.join(kept), &staged.join(admission::BASELINES_DIRECTORY).join(CASE_SCALE).join(kept), true)?;
        }
    }
    Ok(staged)
}

/// Stage new data for the counted case `case` from the case sources in `source` (`case.json`, `generator/`,
/// `bindings.json`, and `queries/` when it has its own; module documentation): the staged folder made anew with them,
/// to be built there like any new case. Returns the staged folder.
pub fn stage_data(case: &Case, source: &Path) -> Result<PathBuf, FolderError> {
    let staged = new_staged(case, StagedKind::Data)?;
    for part in [CASE_FILE, GENERATOR_DIRECTORY, "bindings.json", "queries"] {
        if source.join(part).exists() {
            copy_into(&source.join(part), &staged.join(part), false)?;
        }
    }
    Ok(staged)
}

/// The records of a counted build that `kind` replaces in the case folder `root` (module documentation).
fn replaced_parts(root: &Path, kind: StagedKind) -> Vec<String> {
    match kind {
        StagedKind::Bindings => ["bindings.json", "check-case.json", "constraints-case.json"].iter().map(|s| s.to_string()).chain([format!("{}/{CASE_SCALE}", admission::BASELINES_DIRECTORY)]).collect(),
        StagedKind::Data => {
            let kept = [REPLACED_DIRECTORY, STORES_DIRECTORY, PREPARED_DIRECTORY, "data"];
            std::fs::read_dir(root).into_iter().flatten().flatten().filter_map(|e| e.file_name().to_str().map(str::to_string)).filter(|n| !kept.contains(&n.as_str())).collect()
        }
    }
}

/// Move the records of the counted build of the case folder `root` that a staged rebuild of `kind` replaces to
/// `replaced/<n>/` (module documentation; renames, nothing copied but the small records that let the archive read as a
/// case folder: for a change of bindings, a copy of its definition, build record and data profile). For new data the
/// caller removes the case's data and prepared data first. Returns the archive.
pub fn archive_build(root: &Path, n: u32, kind: StagedKind) -> Result<PathBuf, FolderError> {
    let archive = root.join(REPLACED_DIRECTORY).join(n.to_string());
    let error = |path: &Path, e: std::io::Error| FolderError::new("folder_invalid", format!("{}: {e}", path.display()));
    std::fs::create_dir_all(&archive).map_err(|e| error(&archive, e))?;
    for part in replaced_parts(root, kind) {
        let (from, to) = (root.join(&part), archive.join(&part));
        if from.exists() {
            if let Some(parent) = to.parent() {
                std::fs::create_dir_all(parent).map_err(|e| error(parent, e))?;
            }
            std::fs::rename(&from, &to).map_err(|e| error(&from, e))?;
        }
    }
    if kind == StagedKind::Bindings {
        for part in [CASE_FILE, BUILD_FILE, super::data::data_profile::PROFILE_FILE] {
            if root.join(part).is_file() {
                copy_into(&root.join(part), &archive.join(part), false)?;
            }
        }
    }
    Ok(archive)
}

/// Move the staged rebuild beside the case folder `root` into it (module documentation): for a change of bindings its
/// bindings, check, constraint tests and baselines; for new data every part. Its check record then names `root`. The
/// staged folder is removed.
pub fn adopt_staged(root: &Path, kind: StagedKind) -> Result<(), FolderError> {
    let staged = staged_dir(root);
    let error = |path: &Path, e: std::io::Error| FolderError::new("folder_invalid", format!("{}: {e}", path.display()));
    let parts: Vec<String> = match kind {
        StagedKind::Bindings => replaced_parts(root, kind),
        StagedKind::Data => std::fs::read_dir(&staged).map_err(|e| error(&staged, e))?.flatten().filter_map(|e| e.file_name().to_str().map(str::to_string)).filter(|n| n != STAGED_FILE).collect(),
    };
    for part in parts {
        let (from, to) = (staged.join(&part), root.join(&part));
        if from.exists() {
            if to.is_dir() {
                std::fs::remove_dir_all(&to).map_err(|e| error(&to, e))?;
            }
            if let Some(parent) = to.parent() {
                std::fs::create_dir_all(parent).map_err(|e| error(parent, e))?;
            }
            std::fs::rename(&from, &to).map_err(|e| error(&from, e))?;
        }
    }
    let check = admission::check_file(&Case::open(root)?, CASE_SCALE);
    if let Some(mut record) = read_record(&check) {
        record["folder"] = json!(root);
        record["case"] = json!(root.file_name().map(|n| n.to_string_lossy().to_string()));
        write_record(&check, &record)?;
    }
    let _ = std::fs::remove_dir_all(&staged);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn case_json_is_read_with_its_rules() {
        let dir = std::env::temp_dir().join(format!("gendb-case-json-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("generator")).unwrap();
        let write = |text: &str| std::fs::write(dir.join(CASE_FILE), text).unwrap();
        write(r#"{"format":"gendb.case.v1","seed":7,"trial_bytes":1000,"note":{"weakness":"w","where":["a.rs:1"],"why":"y"}}"#);
        let case = Case::open(&dir).unwrap();
        assert_eq!((case.definition.seed, case.definition.data_bytes, case.definition.note.location.clone()), (7, None, vec!["a.rs:1".to_string()]));
        write(r#"{"format":"gendb.case.v1","seed":7,"trial_bytes":0,"note":{"weakness":"w","where":[],"why":"y"}}"#);
        assert_eq!(Case::open(&dir).unwrap_err().reason, "case_invalid");
        write(r#"{"format":"gendb.case.v1","seed":7,"trial_bytes":5,"size":1,"note":{"weakness":"w","where":[],"why":"y"}}"#);
        assert!(Case::open(&dir).unwrap_err().detail.contains("unknown field"));
        // The source digest covers every file under generator/ and changes with any of them.
        std::fs::write(dir.join("generator/main.py"), "print(1)\n").unwrap();
        let first = case.source().unwrap();
        std::fs::write(dir.join("generator/lib.py"), "x = 1\n").unwrap();
        let second = case.source().unwrap();
        assert_ne!(first.sha256, second.sha256);
        assert_eq!(second.files.iter().map(|(p, _)| p.as_str()).collect::<Vec<_>>(), ["generator/lib.py", "generator/main.py"]);
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A change of only the bindings of a counted case is staged beside it on the same data (its files and its
    /// check's answers and blocks linked, its stores' identity the same), and once admitted the counted build's
    /// bindings, check and baselines move to `replaced/1/` (with copies that let it read as a case folder) and the staged
    /// ones move in; the check record names the case folder; the staged folder is gone.
    #[test]
    fn a_bindings_rebuild_is_staged_beside_the_case_and_replaces_it() {
        use std::os::unix::fs::MetadataExt;
        let cases = std::env::temp_dir().join(format!("gendb-case-staged-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&cases);
        let root = cases.join("q1-skew");
        let write = |path: &str, text: &str| {
            std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
            std::fs::write(root.join(path), text).unwrap();
        };
        write(CASE_FILE, r#"{"format":"gendb.case.v1","seed":7,"trial_bytes":1000,"note":{"weakness":"w","where":[],"why":"y"}}"#);
        write("generator/main.py", "print(1)\n");
        write("bindings.json", r#"{"queries":{"Q1":[{"binding_id":"c0","arguments":["1"]}]}}"#);
        write(BUILD_FILE, r#"{"source":{"sha256":"s"},"seed":7,"data_bytes_requested":100}"#);
        write("data/case/t.parquet", "rows");
        write("check-case.json", r#"{"status":"admitted","folder":"/old"}"#);
        write("baselines/case/answers/duckdb/Q1/c0.json", "{}");
        write("baselines/case/targets.json", "{}");
        write("stores/x/duckdb/duckdb.db", "store");
        let case = Case::open(&root).unwrap();
        let new_bindings = cases.join("bindings.json");
        std::fs::write(&new_bindings, r#"{"queries":{"Q1":[{"binding_id":"c0","arguments":["1"]},{"binding_id":"c1","arguments":["2"]}]}}"#).unwrap();
        let staged = stage_bindings(&case, &new_bindings).unwrap();
        assert_eq!((staged.clone(), primary_root(&staged), staged_kind(&staged)), (cases.join("q1-skew~next"), root.clone(), Some(StagedKind::Bindings)));
        let ino = |path: &Path| std::fs::metadata(path).unwrap().ino();
        assert_eq!(ino(&staged.join("data/case/t.parquet")), ino(&root.join("data/case/t.parquet")), "the data's files linked, not copied");
        assert_eq!(ino(&staged.join("baselines/case/answers/duckdb/Q1/c0.json")), ino(&root.join("baselines/case/answers/duckdb/Q1/c0.json")), "the answers linked for reuse");
        assert!(!staged.join("check-case.json").exists() && !staged.join("baselines/case/targets.json").exists(), "the staged build is checked anew");
        assert_eq!(stores_dir(&Case::open(&staged).unwrap()), stores_dir(&case), "the same data: the same kept stores");
        // Its check (a stand-in record), then the replacement.
        std::fs::write(staged.join("check-case.json"), r#"{"status":"admitted","folder":"/staged"}"#).unwrap();
        std::fs::create_dir_all(staged.join("baselines/case")).unwrap();
        std::fs::write(staged.join("baselines/case/targets.json"), r#"{"new":true}"#).unwrap();
        let archive = archive_build(&root, 1, StagedKind::Bindings).unwrap();
        adopt_staged(&root, StagedKind::Bindings).unwrap();
        assert!(archive.join("bindings.json").is_file() && archive.join("check-case.json").is_file() && archive.join(CASE_FILE).is_file() && archive.join(BUILD_FILE).is_file()
            && archive.join("baselines/case/targets.json").is_file(), "the replaced build's records");
        assert!(std::fs::read_to_string(root.join("bindings.json")).unwrap().contains("c1") && std::fs::read_to_string(root.join("baselines/case/targets.json")).unwrap().contains("new"));
        let check: Value = read_record(&root.join("check-case.json")).unwrap();
        assert_eq!(check["folder"], json!(root), "the check names the case folder");
        assert!(!staged.exists() && root.join("data/case/t.parquet").is_file() && root.join("stores/x/duckdb/duckdb.db").is_file(), "the data and the stores stay");
        assert!(remove_stores(&root) > 0 && !root.join(STORES_DIRECTORY).exists());
        std::fs::remove_dir_all(&cases).unwrap();
    }

    #[test]
    fn a_refusal_in_a_run_record_keeps_its_name() {
        let record = json!({"run": 3, "refusal": "case_over_size: 10 data bytes, above the size limit 5"});
        let refusal = refusal_of(&record);
        assert_eq!((refusal.reason, refusal.detail.as_str()), ("case_over_size", "10 data bytes, above the size limit 5 (run record 3)"));
        assert_eq!(refusal_of(&json!({"run": 1, "refusal": "data_schema: x"})).reason, "data_schema");
        assert_eq!(refusal_of(&json!({"run": 1, "refusal": "odd"})).reason, "case_generator_failed");
    }
}
