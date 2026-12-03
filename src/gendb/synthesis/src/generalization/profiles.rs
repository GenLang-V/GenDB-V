//! The data profiles of the step (`workload_folder::data::data_profile`): facts of the given data, and the same facts
//! of every case, so the agent sees what the given data fixes (Method, step 2) and what its generator moved.
//!
//! - **The given data** ([`given`]): computed once per run, at a step session's preparation (`step_role::StepRole::
//!   prepare`, before the incumbent's timings), from the subject's given data (`subject::GivenData`: its files and its
//!   capture's column facts), and reused by every later session of the run while its files' small identity is the same.
//!   Every column's top value share is computed ([`GIVEN_TOP_VALUES`]).
//! - **A case** ([`of_case`]): computed at every `case_build` on the data the build keeps (the trial's or the case
//!   size's, the record's `scale`), reused for a rebuild of the same files; its column part is added at `case_add`
//!   from the case's capture ([`complete_case`]).
//! - **The facts** ([`facts_view`]): the given data's tables, unique keys and foreign keys, and the columns the subject's
//!   statements read where the kind shows them (`subject::SubjectFacts::profile_columns`); every held case names its
//!   profile's file (`case_set::CaseSet::held_view`).
//!
//! Places:
//!
//! ```text
//! <run>/generalization/profiles/given-<workload>.json   the given data's profile (gendb.data_profile.v1), and its lock
//! <case>/data-profile.json                               a case's profile, beside its build.json
//! ```
//!
//! A profile that cannot be computed is a fact of the facts (its error), never a refusal: the step goes on without it.
//!
//! Trust: host code and DuckDB; descriptive facts, not proof inputs.

use super::case_set::CaseSet;
use super::subject::GivenData;
use crate::controller::records::{read_json, write_json_atomic};
use crate::file_lock::FileLock;
use crate::workload_folder::case::Case;
use crate::workload_folder::data::constraints::Declared;
use crate::workload_folder::data::data_profile::{self, PROFILE_FILE, ProfileInputs, TopValues};
use crate::workload_folder::data::duckdb::DuckdbHelper;
use crate::workload_folder::data::{FileFacts, locations};
use crate::workload_folder::{FolderError, WorkloadFolder};
use gendb_frontend::parser::SqlParser;
use gendb_storage::import::DATA_FACTS_FILE;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// Whether the given data's profile has every column's top value share (one more full read of the given data; on TPC-H
/// SF100 the whole profile takes about 144 s and 72 GB of peak memory, once per run); `TopValues::Omitted` drops it and
/// the record says why.
pub const GIVEN_TOP_VALUES: TopValues = TopValues::Computed;

/// The workload's name in the profiles' file names: the folder's `name` setting, else its directory's name.
fn workload_name(workload: &WorkloadFolder) -> String {
    workload.settings.name_or(&workload.root)
}

/// The file of the given data's profile of the run whose cases `cases` are.
pub fn given_file<D: Clone>(cases: &CaseSet<D>) -> PathBuf {
    cases.profiles_dir().join(format!("given-{}.json", workload_name(&cases.workload)))
}

/// `record` with the column facts of `file` added, when the file holds facts and the record has none yet.
fn completed(mut record: Value, file: Option<&Path>) -> Value {
    if record["column_facts"].is_null()
        && let Some(file) = file
        && let Some(facts) = data_profile::read_column_facts(file)
    {
        data_profile::with_column_facts(&mut record, &facts, file);
    }
    record
}

/// What one profile is made of: a dataset of `workload`'s schema named `dataset` with its `files`, and the column facts
/// it gets when its record has none.
struct Dataset<'a> {
    workload: &'a WorkloadFolder,
    dataset: &'a str,
    files: &'a std::collections::BTreeMap<String, Vec<FileFacts>>,
    column_facts: Option<&'a Path>,
}

/// The profile of `data`: the record at `file` when it is reusable (`data_profile::reusable`: the same files and choice
/// of top values), else computed in `work` (removed afterwards); with its column facts added when it has none.
fn profile(data: &Dataset, top_values: TopValues, file: &Path, work: &Path, parser: &SqlParser, helper: &DuckdbHelper) -> Result<Value, FolderError> {
    let identity = data_profile::identity(data.files);
    let existing: Option<Value> = read_json(file).ok().filter(|record| data_profile::reusable(record, &identity, top_values));
    let record = match existing {
        Some(record) => record,
        None => {
            let declared = Declared::read(data.workload, parser, &work.join("frontend"))?;
            let inputs = ProfileInputs { dataset: data.dataset, schema: &data.workload.schema, declared: &declared, files: data.files, top_values };
            let record = data_profile::compute(&inputs, helper, &work.join("duckdb"));
            let _ = std::fs::remove_dir_all(work);
            record?
        }
    };
    Ok(completed(record, data.column_facts))
}

fn write(file: &Path, record: &Value) -> Result<(), FolderError> {
    write_json_atomic(file, record).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", file.display())))
}

/// The given data's profile of the run (module documentation): computed or reused under its lock (several sessions of a
/// run may prepare at once); returns its file.
pub fn given<D: Clone>(cases: &CaseSet<D>, given: &GivenData, parser: &SqlParser) -> Result<PathBuf, String> {
    let file = given_file(cases);
    let dir = cases.profiles_dir();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lock_file = file.with_extension("lock");
    let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(&lock_file).map_err(|e| format!("{}: {e}", lock_file.display()))?;
    let _lock = FileLock::acquire(lock, libc::LOCK_EX).map_err(|e| format!("{}: {e}", lock_file.display()))?;
    let files = FileFacts::of_dataset(&given.dataset).map_err(|e| e.to_string())?;
    let helper = cases.helper().map_err(|e| e.to_string())?;
    let data = Dataset { workload: &cases.workload, dataset: "given", files: &files, column_facts: given.column_facts.as_deref() };
    let record = profile(&data, GIVEN_TOP_VALUES, &file, &file.with_extension("work"), parser, &helper).map_err(|e| e.to_string())?;
    write(&file, &record).map_err(|e| e.to_string())?;
    Ok(file)
}

/// The profile of `case`'s data at `scale` (the data a build keeps), written beside its `build.json`; `work` holds the
/// job (removed afterwards). Returns the record.
pub fn of_case(workload: &WorkloadFolder, case: &Case, scale: &str, parser: &SqlParser, helper: &DuckdbHelper, work: &Path) -> Result<Value, FolderError> {
    let files = FileFacts::of_dataset(&workload.schema.dataset(&locations(&workload.schema, &case.data_dir(scale))?))?;
    let file = case.root.join(PROFILE_FILE);
    let name = case.name();
    let mut record = profile(&Dataset { workload, dataset: &name, files: &files, column_facts: None }, TopValues::Computed, &file, work, parser, helper)?;
    // The files of another scale are another identity: a profile is reused only for the same data.
    record["scale"] = json!(scale);
    write(&file, &record)?;
    Ok(record)
}

/// Add the column facts of the case's capture under `prepared` (`<case>/prepared/capture/data-facts.json`) to the case
/// folder `folder`'s profile of its case-size data, when both exist; a failure leaves the profile as it was.
pub fn complete_case(folder: &Path, capture: &Path) {
    let file = folder.join(PROFILE_FILE);
    let Ok(record) = read_json::<Value>(&file) else { return };
    if record["scale"] != crate::workload_folder::case::CASE_SCALE {
        return;
    }
    let record = completed(record, Some(&capture.join(DATA_FACTS_FILE)));
    let _ = write_json_atomic(&file, &record);
}

/// The columns that the statements of `bench` read (their demand; row counts left out), each once, in order: the
/// columns that the facts and a case build's profile show (where the kind shows columns).
pub fn read_columns(bench: &crate::tools::bench::Workbench) -> Vec<(String, String)> {
    let mut columns: Vec<(String, String)> = vec![];
    for statement in &bench.statements {
        for table in &statement.statement().source.tables {
            for column in table.columns.iter().filter(|c| !c.row_count_only) {
                let read = (table.name.clone(), column.name.clone());
                if !columns.contains(&read) {
                    columns.push(read);
                }
            }
        }
    }
    columns
}

/// The profile at `file` as a reader is shown it (`data_profile::view`, with the columns `columns`), or why there is none.
pub fn view_of(file: &Path, columns: &[(String, String)]) -> Value {
    match read_json::<Value>(file) {
        Ok(record) => data_profile::view(&record, file, columns),
        Err(error) => json!({"file":file,"error":error.to_string()}),
    }
}

/// The step's facts of the given data's profile (module documentation): `given` the outcome of [`given`] in this
/// session (`None`: not computed in this session: the run's file is read when it exists), `columns` the columns shown.
pub fn facts_view<D: Clone>(cases: &CaseSet<D>, given: Option<&Result<PathBuf, String>>, columns: &[(String, String)]) -> Value {
    match given {
        Some(Err(error)) => json!({"given":null,"error":error}),
        Some(Ok(file)) => json!({"given":view_of(file, columns)}),
        None => {
            let file = given_file(cases);
            if file.is_file() { json!({"given":view_of(&file, columns)}) } else { Value::Null }
        }
    }
}
