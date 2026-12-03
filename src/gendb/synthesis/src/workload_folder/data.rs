//! The data of a workload folder at one scale (`data/<scale>/`): each table's Parquet files, their check against
//! `schema.sql` (file footers only, no data read), and the data size that is the storage budget.
//!
//! A table's files are `data/<scale>/<table>.parquet`, or every `*.parquet` file of `data/<scale>/<table>/` in name
//! order (the table's rows are the files' rows in that order). The importer refuses any file whose Arrow schema is not
//! the declared one (names, types and nullability, in order); [`check_files`] lists every difference first, each with
//! its fix.
//!
//! The data size ([`DataSize`]), in this order: the `storage_budget_bytes` setting (the user's explicit budget), else
//! `data/<scale>/MANIFEST.json` `original_data_bytes` (the data as `|` text, the measure of the benchmarks), else the
//! Parquet files' uncompressed size from their footers (a different measure; the record names which one was used).
//!
//! [`FileFacts`] is a file's identity without a data scan: its size, its footer's row count and uncompressed size, and
//! the SHA-256 of the footer bytes. The data tools over DuckDB are the submodules: the declared constraints as they use
//! them (`constraints`), their test on the data (`constraint_validation`), the data variants (`variant`) and the data
//! profile (`data_profile`), each a job of the DuckDB helper (`duckdb`).

pub mod constraint_validation;
pub mod constraints;
pub mod data_profile;
pub mod duckdb;
pub mod variant;

use super::FolderError;
use super::schema::Schema;
use arrow::datatypes::DataType;
use gendb_artifacts::{ColType, ContentId};
use gendb_storage::import::DatasetSpec;
use parquet::arrow::arrow_reader::ParquetRecordBatchReaderBuilder;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

/// The optional record of a scale's original data size.
pub const MANIFEST_FILE: &str = "MANIFEST.json";

/// The data size of one scale and where it comes from.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DataSize {
    /// Bytes.
    pub original_data_bytes: u64,
    /// `manifest_original_data_bytes`, `setting_storage_budget_bytes` or `parquet_uncompressed_bytes`.
    pub measure: &'static str,
    /// The file that states it (the manifest, the settings file's folder, or the data directory).
    pub source: PathBuf,
}

/// The source files of every table of `schema` under `dir` (`data/<scale>`).
pub fn locations(schema: &Schema, dir: &Path) -> Result<BTreeMap<String, Vec<PathBuf>>, FolderError> {
    if !dir.is_dir() {
        return Err(FolderError::new("data_missing", format!("{} does not exist: write the data there (or add setup_data.sh SCALE, which writes it)", dir.display())));
    }
    let mut out = BTreeMap::new();
    for table in &schema.tables {
        let single = dir.join(format!("{}.parquet", table.name));
        let parts = dir.join(&table.name);
        let files = if single.is_file() {
            vec![single.clone()]
        } else if parts.is_dir() {
            let mut files: Vec<PathBuf> = std::fs::read_dir(&parts)
                .map_err(|e| FolderError::new("data_missing", format!("{}: {e}", parts.display())))?
                .filter_map(|e| e.ok().map(|e| e.path()))
                .filter(|p| p.extension().is_some_and(|x| x == "parquet"))
                .collect();
            files.sort();
            files
        } else {
            vec![]
        };
        if files.is_empty() {
            return Err(FolderError::new("data_missing", format!("table {}: no {} and no {}/*.parquet", table.name, single.display(), parts.display())));
        }
        out.insert(table.name.clone(), files);
    }
    Ok(out)
}

/// The Arrow type the importer requires for a declared column type.
fn arrow_type(ty: ColType) -> DataType {
    match ty {
        ColType::Decimal { p, s } => DataType::Decimal128(p, s),
        ColType::Date32 => DataType::Date32,
        ColType::Bool => DataType::Boolean,
        ColType::I32 => DataType::Int32,
        ColType::I64 => DataType::Int64,
        ColType::U32 => DataType::UInt32,
        ColType::U64 => DataType::UInt64,
        ColType::Utf8 => DataType::Utf8,
        ColType::Binary => DataType::Binary,
    }
}

/// Check every file of `dataset` against its declared columns (footers only); the refusal lists every difference.
pub fn check_files(dataset: &DatasetSpec) -> Result<(), FolderError> {
    let mut differences = vec![];
    for table in &dataset.tables {
        for path in &table.locations {
            let file = std::fs::File::open(path).map_err(|e| FolderError::new("data_missing", format!("{}: {e}", path.display())))?;
            let builder = ParquetRecordBatchReaderBuilder::try_new(file).map_err(|e| FolderError::new("data_schema", format!("{}: not a readable Parquet file: {e}", path.display())))?;
            let found = builder.schema().fields().clone();
            let at = path.display();
            if found.len() != table.fields.len() {
                let names: Vec<&str> = found.iter().map(|f| f.name().as_str()).collect();
                differences.push(format!("{at}: {} columns {names:?}, but table {} declares {}: write exactly the declared columns, in order", found.len(), table.name, table.fields.len()));
                continue;
            }
            for (declared, field) in table.fields.iter().zip(found.iter()) {
                let want = arrow_type(declared.ty);
                if field.name() != &declared.name {
                    differences.push(format!("{at}: column {:?} where {}.{} is declared: write the declared name, in the declared order", field.name(), table.name, declared.name));
                    continue;
                }
                if field.data_type() != &want {
                    let fix = match (field.data_type(), &want) {
                        (DataType::LargeUtf8 | DataType::Utf8View, DataType::Utf8) => "write it as Arrow string (pyarrow pa.string())".to_string(),
                        _ => format!("write it as Arrow {want:?}"),
                    };
                    differences.push(format!("{at}: {}.{} is {:?}; the declared type needs {want:?}: {fix}", table.name, declared.name, field.data_type()));
                }
                if field.is_nullable() != declared.nullable {
                    let fix = if declared.nullable { "add NOT NULL to the column, or write the field as nullable" } else { "remove NOT NULL from the column, or write the field as not nullable" };
                    differences.push(format!("{at}: {}.{} is {} in the file but {} in schema.sql: {fix}", table.name, declared.name, nullability(field.is_nullable()), nullability(declared.nullable)));
                }
            }
        }
    }
    if differences.is_empty() { Ok(()) } else { Err(FolderError::new("data_schema", differences.join("\n"))) }
}

fn nullability(nullable: bool) -> &'static str {
    if nullable { "nullable" } else { "NOT NULL" }
}

/// The data size of the scale at `dir` with source files `dataset` (see the module documentation).
pub fn data_size(dir: &Path, dataset: &DatasetSpec, budget_setting: Option<(u64, &Path)>) -> Result<DataSize, FolderError> {
    if let Some((bytes, folder)) = budget_setting {
        return Ok(DataSize { original_data_bytes: bytes, measure: "setting_storage_budget_bytes", source: folder.to_path_buf() });
    }
    let manifest = dir.join(MANIFEST_FILE);
    if manifest.is_file() {
        let text = std::fs::read_to_string(&manifest).map_err(|e| FolderError::new("data_size", format!("{}: {e}", manifest.display())))?;
        let value: serde_json::Value = serde_json::from_str(&text).map_err(|e| FolderError::new("data_size", format!("{}: {e}", manifest.display())))?;
        // A manifest without the field (an older data script's) states no size: the footers below give it.
        if let Some(field) = value.get("original_data_bytes") {
            let bytes = field.as_u64().filter(|b| *b > 0);
            let bytes = bytes.ok_or_else(|| FolderError::new("data_size", format!("{}: original_data_bytes must be a positive integer", manifest.display())))?;
            return Ok(DataSize { original_data_bytes: bytes, measure: "manifest_original_data_bytes", source: manifest });
        }
    }
    let mut bytes: u64 = 0;
    for path in dataset.tables.iter().flat_map(|t| &t.locations) {
        bytes += FileFacts::read(path)?.uncompressed_bytes;
    }
    if bytes == 0 {
        return Err(FolderError::new("data_size", format!("{}: the Parquet files are empty; set storage_budget_bytes", dir.display())));
    }
    Ok(DataSize { original_data_bytes: bytes, measure: "parquet_uncompressed_bytes", source: dir.to_path_buf() })
}

/// A Parquet file's identity without reading its data.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FileFacts {
    pub path: PathBuf,
    /// The file's size.
    pub bytes: u64,
    /// The footer's row count.
    pub rows: u64,
    /// The footer's uncompressed size of the row groups.
    pub uncompressed_bytes: u64,
    /// SHA-256 of the footer (its metadata bytes), hex.
    pub footer_sha256: String,
}

impl FileFacts {
    /// The facts of the Parquet file at `path` (its footer only).
    pub fn read(path: &Path) -> Result<FileFacts, FolderError> {
        let io = |e: std::io::Error| FolderError::new("data_missing", format!("{}: {e}", path.display()));
        let mut file = std::fs::File::open(path).map_err(io)?;
        let bytes = file.metadata().map_err(io)?.len();
        // The file ends with the footer, its 4-byte little-endian length and the magic `PAR1`.
        let mut tail = [0u8; 8];
        let not_parquet = || FolderError::new("data_schema", format!("{}: not a Parquet file", path.display()));
        if bytes < 12 {
            return Err(not_parquet());
        }
        file.seek(SeekFrom::End(-8)).map_err(io)?;
        file.read_exact(&mut tail).map_err(io)?;
        let length = u64::from(u32::from_le_bytes(tail[..4].try_into().expect("4 bytes")));
        if &tail[4..] != b"PAR1" || length + 8 > bytes {
            return Err(not_parquet());
        }
        let mut footer = vec![0u8; length as usize];
        file.seek(SeekFrom::End(-8 - length as i64)).map_err(io)?;
        file.read_exact(&mut footer).map_err(io)?;
        file.rewind().map_err(io)?;
        let builder = ParquetRecordBatchReaderBuilder::try_new(file).map_err(|e| FolderError::new("data_schema", format!("{}: {e}", path.display())))?;
        let metadata = builder.metadata();
        let uncompressed_bytes = metadata.row_groups().iter().map(|g| g.total_byte_size().max(0) as u64).sum();
        let rows = metadata.file_metadata().num_rows().max(0) as u64;
        let footer_sha256 = ContentId::from_bytes(Sha256::digest(&footer).into()).to_hex();
        Ok(FileFacts { path: path.to_path_buf(), bytes, rows, uncompressed_bytes, footer_sha256 })
    }

    /// The facts of every file of every table of `dataset`, by table name.
    pub fn of_dataset(dataset: &DatasetSpec) -> Result<BTreeMap<String, Vec<FileFacts>>, FolderError> {
        let mut out = BTreeMap::new();
        for table in &dataset.tables {
            let facts = table.locations.iter().map(|p| FileFacts::read(p)).collect::<Result<Vec<_>, _>>()?;
            out.insert(table.name.clone(), facts);
        }
        Ok(out)
    }
}
