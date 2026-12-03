//! The storage assets built at the cases' captures outside the cases' directory: a designed storage's asset over a
//! case is built into the run's library or a session's trial or diagnostic directory, not under the case folder, yet
//! the cases' disk limit (`case_disk_bytes`) covers it. Each such build is recorded in `library-assets.json` beside
//! the cases' directory (`<run>/generalization/library-assets.json` for `<run>/generalization/cases/`), and the cases'
//! disk use is every byte under the cases' directory plus the bytes of the recorded assets that still exist
//! ([`recorded_bytes`]: measured on disk, so a released or removed asset counts nothing). Writers hold the record's lock.
//!
//! Trust: host code. The bytes are allocated blocks (`sandbox::disk_use`); a part shared by hard links with another
//! recorded asset or with a case's capture is counted again, so the sum can only overstate.

use super::FolderError;
use crate::controller::records::{now_unix_ms, read_json, write_json_atomic};
use crate::file_lock::FileLock;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// The record of the assets built at the cases' captures, beside the cases' directory, and its lock.
pub const ASSETS_FILE: &str = "library-assets.json";
const ASSETS_LOCK: &str = "library-assets.lock";

/// One asset built at a case's capture.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaseAsset {
    /// The case folder's name.
    pub case: String,
    /// The case's capture (its prepared root).
    pub capture: PathBuf,
    pub storage: String,
    pub package: String,
    pub asset: String,
    /// Its parts directory.
    pub directory: PathBuf,
    /// The asset's stored parts when built.
    pub storage_bytes: u64,
    /// `library`, `trial` or `diagnostic`.
    pub kind: String,
    pub built_unix_ms: u64,
}

#[derive(Debug, Default, Serialize, Deserialize)]
struct Record {
    format_version: u32,
    assets: Vec<CaseAsset>,
}

/// The record's place for the cases' directory `cases_root`.
pub fn record_file(cases_root: &Path) -> PathBuf {
    cases_root.parent().unwrap_or(cases_root).join(ASSETS_FILE)
}

/// Every recorded asset (none without a record).
pub fn recorded(cases_root: &Path) -> Vec<CaseAsset> {
    read_json::<Record>(&record_file(cases_root)).map(|r| r.assets).unwrap_or_default()
}

/// The bytes on disk of the recorded assets that still exist, each file once (`disk::blocks_once`: an extension's
/// parts are hard links of its base's).
pub fn recorded_bytes(cases_root: &Path) -> u64 {
    let directories: BTreeSet<PathBuf> = recorded(cases_root).into_iter().map(|a| a.directory).collect();
    super::disk::blocks_once(&directories.into_iter().collect::<Vec<_>>())
}

/// Record `asset` (under the record's lock).
pub fn record(cases_root: &Path, mut asset: CaseAsset) -> Result<(), FolderError> {
    let file = record_file(cases_root);
    let dir = file.parent().unwrap_or(cases_root).to_path_buf();
    let invalid = |e: String| FolderError::new("folder_invalid", format!("{}: {e}", file.display()));
    std::fs::create_dir_all(&dir).map_err(|e| invalid(e.to_string()))?;
    let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(dir.join(ASSETS_LOCK)).map_err(|e| invalid(e.to_string()))?;
    let _lock = FileLock::acquire(lock, libc::LOCK_EX).map_err(|e| invalid(e.to_string()))?;
    let mut record = if file.is_file() { read_json::<Record>(&file).map_err(|e| invalid(e.to_string()))? } else { Record::default() };
    asset.built_unix_ms = if asset.built_unix_ms == 0 { now_unix_ms() } else { asset.built_unix_ms };
    record.format_version = 1;
    record.assets.push(asset);
    write_json_atomic(&file, &record).map_err(|e| invalid(e.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Recorded assets count while their directories exist, each once; the record sits beside the cases' directory.
    #[test]
    fn recorded_assets_count_while_they_exist() {
        let root = crate::controller::test_support::scratch_root("case-assets");
        let cases = root.join("generalization/cases");
        std::fs::create_dir_all(&cases).unwrap();
        assert_eq!((recorded(&cases).len(), recorded_bytes(&cases)), (0, 0));
        let parts = root.join("library/assets/a");
        std::fs::create_dir_all(&parts).unwrap();
        std::fs::write(parts.join("part-0000.bin"), vec![7u8; 10_000]).unwrap();
        let asset = |directory: &Path| CaseAsset { case: "q1-skew".into(), capture: cases.join("q1-skew/prepared/capture"), storage: "s".into(), package: "p".into(), asset: "a".into(),
            directory: directory.to_path_buf(), storage_bytes: 10_000, kind: "library".into(), built_unix_ms: 0 };
        record(&cases, asset(&parts)).unwrap();
        record(&cases, asset(&parts)).unwrap();
        record(&cases, asset(&root.join("gone"))).unwrap();
        assert_eq!(record_file(&cases), root.join("generalization").join(ASSETS_FILE));
        assert_eq!(recorded(&cases).len(), 3);
        let bytes = recorded_bytes(&cases);
        assert!(bytes >= 10_000 && bytes < 20_000, "one directory once, a missing one not at all: {bytes}");
        std::fs::remove_dir_all(&parts).unwrap();
        assert_eq!(recorded_bytes(&cases), 0, "a removed asset counts nothing");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
