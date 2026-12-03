//! Where the bytes of a storage asset that a session's bench builds are counted. Every build of synthesis and serving
//! counts in the library's storage budget (`budget`, the user's `data_allowance`). A build at the capture of a case of
//! robust code synthesis counts in the cases' disk limit instead (`generalization::case_assets` keeps that disk): its
//! estimate is checked against the limit before the build starts, and its bytes are recorded after it, whether the
//! asset is built into the library (an admitted storage's asset for that capture), into the session's trial assets (a
//! submission's new storage) or as an unverified diagnostic build. The storage budget does not count these builds.
//!
//! The build paths call [`AssetHome::check_before_build`] and [`AssetHome::record_built`] (`build`, `diagnostic`); the
//! bench names the home while it views a capture (`tools::bench::Workbench::at_case`).

use crate::query::assets::SpaceNeed;
use gendb_artifacts::ContentId;
use gendb_verification::admission::AdmissionError;
use serde_json::Value;
use std::path::Path;
use std::sync::Arc;

/// One asset built outside the library's storage budget.
pub struct BuiltAsset<'a> {
    pub storage: &'a str,
    pub package: ContentId,
    pub asset: ContentId,
    /// Its parts directory (library, trial or diagnostic build directory).
    pub directory: &'a Path,
    pub storage_bytes: u64,
    /// `library`, `trial` or `diagnostic`.
    pub kind: &'static str,
}

/// A disk limit of its own for the assets built at one capture (module documentation).
pub trait AssetDisk: Send + Sync {
    /// Refuse, with a named refusal, a build of storage `storage` whose estimate `need` does not fit; else the facts of
    /// the check.
    fn check_before_build(&self, storage: &str, need: &SpaceNeed) -> Result<Value, AdmissionError>;
    /// Record an asset just built.
    fn record_built(&self, built: &BuiltAsset<'_>) -> Result<(), AdmissionError>;
}

/// Where a bench's asset builds are counted (module documentation).
#[derive(Clone, Default)]
pub enum AssetHome {
    /// The library's storage budget.
    #[default]
    Library,
    /// The cases' disk: a build at a case's capture.
    Cases(Arc<dyn AssetDisk>),
}

impl AssetHome {
    /// The storage budget's allowance for builds in this home: `library` (the user's) in the library; none at a case's
    /// capture, whose builds the cases' disk limit bounds.
    pub fn allowance(&self, library: Option<u64>) -> Option<u64> {
        match self {
            AssetHome::Library => library,
            AssetHome::Cases(_) => None,
        }
    }

    /// The home's check before a build of `storage` with estimate `need`: nothing in the library (its budget is checked
    /// by the build path itself), the cases' disk limit at a case's capture.
    pub fn check_before_build(&self, storage: &str, need: &SpaceNeed) -> Result<Value, AdmissionError> {
        match self {
            AssetHome::Library => Ok(Value::Null),
            AssetHome::Cases(disk) => disk.check_before_build(storage, need),
        }
    }

    /// Record an asset just built: nothing in the library (the budget counts the library's assets itself).
    pub fn record_built(&self, built: &BuiltAsset<'_>) -> Result<(), AdmissionError> {
        match self {
            AssetHome::Library => Ok(()),
            AssetHome::Cases(disk) => disk.record_built(built),
        }
    }
}
