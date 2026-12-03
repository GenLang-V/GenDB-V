//! The DuckDB helper of the data tools (`baselines/duckdb_data.py`): one [`Job`] runs in one in-memory DuckDB session at
//! DuckDB's default settings, started with the frontend's Python interpreter (the one that runs the DuckDB baselines:
//! the packages duckdb 1.5.6 and pyarrow). A job is SQL text written here and by the modules that use it: statements
//! (views and small tables), queries whose rows come back as text, and outputs (a relation written as one Parquet file
//! in the order of its row ordinal [`ROW`], with the declared column types and nullability). With the host's lock files
//! the helper holds the long-work lease while it runs (`query::host_locks`), so no timed cell runs beside it; a job
//! started by a thread that holds that lease already (a job's long part, `host_locks::one_gate`) takes none of its own.
//! The helper of small work ([`DuckdbHelper::small_work`]) takes no lease and runs on one CPU.
//!
//! Also the SQL text every job shares: quoted identifiers and text literals, and the input views of a dataset, where
//! [`ROW`] is a row's position in the table (its files in name order, rows in file order; the offsets come from the
//! footers' row counts).

use super::FileFacts;
use crate::query::host_locks::HostLocks;
use crate::workload_folder::FolderError;
use crate::workload_folder::schema::Schema;
use gendb_artifacts::ColumnSpec;
use gendb_frontend::parser::SqlParser;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The helper script, in this source tree.
pub const HELPER: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../baselines/duckdb_data.py");
/// The row ordinal column of every relation a job builds over a dataset: unique per table; outputs are written in its
/// order. No declared column may have this name.
pub const ROW: &str = "gendb__row";

/// One job of the helper (`duckdb_data.py` documents each field).
#[derive(Clone, Debug, Default, Serialize)]
pub struct Job {
    pub statements: Vec<String>,
    pub queries: Vec<String>,
    pub outputs: Vec<Output>,
}

/// A relation written as one Parquet file, ordered by [`ROW`].
#[derive(Clone, Debug, Serialize)]
pub struct Output {
    pub relation: String,
    pub fields: Vec<ColumnSpec>,
    pub path: PathBuf,
}

/// What the helper reports.
#[derive(Clone, Debug, Deserialize)]
pub struct JobResult {
    pub duckdb: String,
    pub pyarrow: String,
    /// The interpreter's version.
    #[serde(default)]
    pub python: String,
    pub queries: Vec<QueryRows>,
    pub outputs: Vec<Written>,
    pub seconds: f64,
    /// The helper's wait for the host's long-work lease before the job (0 from an older helper, or when it took none).
    #[serde(default)]
    pub lease_waited_seconds: f64,
}

/// The rows of one query, each value as its text.
#[derive(Clone, Debug, Deserialize)]
pub struct QueryRows {
    pub columns: Vec<String>,
    pub rows: Vec<Vec<Option<String>>>,
    pub seconds: f64,
}

/// One written output.
#[derive(Clone, Debug, Deserialize)]
pub struct Written {
    pub path: PathBuf,
    pub rows: u64,
    pub seconds: f64,
}

/// Where jobs run: the interpreter, the host's lock files (none: no lease, for tests and small work) and the one CPU
/// that small work runs on (none: every CPU).
#[derive(Clone, Debug)]
pub struct DuckdbHelper {
    python: PathBuf,
    locks: Option<HostLocks>,
    cpu: Option<usize>,
}

impl DuckdbHelper {
    /// The frontend's interpreter (`SqlParser::from_environment`), which must have duckdb 1.5.6 and pyarrow.
    pub fn from_environment(locks: Option<HostLocks>) -> Result<DuckdbHelper, FolderError> {
        let parser = SqlParser::from_environment().map_err(|e| FolderError::new("duckdb_missing", format!("SQL frontend: {e}")))?;
        Ok(DuckdbHelper { python: parser.python().to_path_buf(), locks, cpu: None })
    }

    /// This helper for small work (`query::host_locks`, module documentation): no lease, and every process it starts
    /// (its jobs, and a case generator run with it) confined to the CPU `cpu`.
    pub fn small_work(&self, cpu: usize) -> DuckdbHelper {
        DuckdbHelper { python: self.python.clone(), locks: None, cpu: Some(cpu) }
    }

    /// The one CPU of small work, when this is its helper.
    pub fn cpu(&self) -> Option<usize> {
        self.cpu
    }

    /// The interpreter jobs run with (it has duckdb 1.5.6 and pyarrow).
    pub fn python(&self) -> &Path {
        &self.python
    }

    /// The host's lock files jobs lease (`None`: no lease, for tests).
    pub fn locks(&self) -> Option<&HostLocks> {
        self.locks.as_ref()
    }

    /// Run `job` with `work` as its directory (`job.json`, `result.json` and DuckDB's spill directory `spill/`, which is
    /// removed afterwards). A refusal by DuckDB or by the data is `duckdb_refused`, a missing package `duckdb_missing`.
    pub fn run(&self, job: &Job, work: &Path) -> Result<JobResult, FolderError> {
        let io = |path: &Path, e: std::io::Error| FolderError::new("duckdb_failure", format!("{}: {e}", path.display()));
        std::fs::create_dir_all(work).map_err(|e| io(work, e))?;
        let (job_file, result_file, spill) = (work.join("job.json"), work.join("result.json"), work.join("spill"));
        // A thread that holds the long-work lease (a job's gate) gives the helper no lock files: the lease covers it.
        let barriers = self.locks.as_ref().filter(|_| !crate::query::host_locks::holds_long_work());
        let text = serde_json::json!({"spill": spill, "barriers": barriers, "lock_protocol": crate::query::host_locks::LOCK_PROTOCOL, "statements": job.statements, "queries": job.queries,
            "outputs": job.outputs.iter().map(|o| serde_json::json!({"relation": o.relation, "order_by": ROW, "fields": o.fields, "path": o.path})).collect::<Vec<_>>()});
        std::fs::write(&job_file, serde_json::to_string_pretty(&text).expect("JSON values serialize") + "\n").map_err(|e| io(&job_file, e))?;
        let _ = std::fs::remove_file(&result_file);
        let mut command = Command::new(&self.python);
        command.arg(HELPER).arg(&job_file).arg(&result_file);
        // Its lease names this thread's work as its holder (`query::host_locks::HOLDER_ENV`, lock protocol 7).
        command.env(crate::query::host_locks::HOLDER_ENV, serde_json::to_string(&crate::query::host_locks::this_holder()).unwrap_or_default());
        if let Some(cpu) = self.cpu {
            confine_to_cpu(&mut command, cpu);
        }
        let out = command.output().map_err(|e| io(&self.python, e))?;
        let _ = std::fs::remove_dir_all(&spill);
        let stderr = String::from_utf8_lossy(&out.stderr).trim().to_string();
        match out.status.code() {
            Some(0) => {}
            Some(1) => return Err(FolderError::new("duckdb_refused", format!("{stderr} (job {})", job_file.display()))),
            Some(2) => return Err(FolderError::new("duckdb_missing", stderr)),
            _ => return Err(FolderError::new("duckdb_failure", format!("{} {HELPER} exited with {}: {stderr}", self.python.display(), out.status))),
        }
        let text = std::fs::read_to_string(&result_file).map_err(|e| io(&result_file, e))?;
        let result: JobResult = serde_json::from_str(&text).map_err(|e| FolderError::new("duckdb_failure", format!("{}: {e}", result_file.display())))?;
        // The helper's wait for the long-work lease is this thread's wait for long work to start (`query::time_ledger`).
        crate::query::time_ledger::add_wait(crate::query::time_ledger::HostWait::LongWork, std::time::Duration::from_secs_f64(result.lease_waited_seconds.max(0.0)));
        Ok(result)
    }
}

/// Confine `command`'s process, and every process and thread it starts, to the CPU `cpu` (small work, `query::host_locks`).
pub fn confine_to_cpu(command: &mut Command, cpu: usize) {
    use std::os::unix::process::CommandExt;
    // SAFETY: the closure runs in the forked child before exec; it fills a set on its stack and calls sched_setaffinity,
    // which is async-signal-safe; it allocates nothing.
    unsafe {
        command.pre_exec(move || {
            let mut set: libc::cpu_set_t = std::mem::zeroed();
            libc::CPU_SET(cpu, &mut set);
            if libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
}

/// A DuckDB identifier, always quoted (a declared name may be a DuckDB keyword).
pub fn ident(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

/// A DuckDB text literal.
pub fn text_literal(text: &str) -> String {
    format!("'{}'", text.replace('\'', "''"))
}

/// The quoted names of a table's declared columns, comma separated, each prefixed with `alias.` when given.
pub fn column_list(fields: &[ColumnSpec], alias: Option<&str>) -> String {
    let prefix = alias.map(|a| format!("{a}.")).unwrap_or_default();
    fields.iter().map(|f| format!("{prefix}{}", ident(&f.name))).collect::<Vec<_>>().join(", ")
}

/// `CREATE VIEW` statements that make table `i` of `schema` the relation `name(i)`: its declared columns read from its
/// files (`files[table]`, in order, with their footers' facts) and [`ROW`], the row's position in the table. Refused
/// (`reserved_name`) when a declared column is named [`ROW`].
pub fn input_views(schema: &Schema, files: &BTreeMap<String, Vec<FileFacts>>, name: impl Fn(usize) -> String) -> Result<Vec<String>, FolderError> {
    let mut statements = vec![];
    for (i, table) in schema.tables.iter().enumerate() {
        if table.fields.iter().any(|f| f.name == ROW) {
            return Err(FolderError::new("reserved_name", format!("{}.{ROW}: the data tools use this column name; rename the column", table.name)));
        }
        let parts = files.get(&table.name).ok_or_else(|| FolderError::new("data_missing", format!("table {}: no files", table.name)))?;
        let columns = column_list(&table.fields, None);
        let mut offset: u64 = 0;
        let mut selects = vec![];
        for part in parts {
            let path = text_literal(&part.path.to_string_lossy());
            selects.push(format!("SELECT {columns}, file_row_number + {offset} AS {ROW} FROM read_parquet({path}, file_row_number = true)"));
            offset += part.rows;
        }
        statements.push(format!("CREATE VIEW {} AS {}", name(i), selects.join(" UNION ALL ")));
    }
    Ok(statements)
}
