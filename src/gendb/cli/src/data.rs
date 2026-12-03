//! The data tools of a workload folder, without any agent (`gendb_synthesis::workload_folder::data`):
//!
//! - `gendb data-variant FOLDER RECIPE --out OUT [--scale S] [--config FILE]`: the data variant of FOLDER's data at one
//!   scale that the recipe file describes, written as the new workload folder OUT with its record `OUT/variant.json`
//!   (`data::variant`); exit 1 when the variant fails its constraint test (a generator defect, recorded);
//! - `gendb validate-constraints FOLDER [--scale S] [--config FILE] [--out RECORD]`: the declared constraints tested on
//!   FOLDER's data at one scale with DuckDB (`data::constraint_validation`), the record printed and written to RECORD
//!   (default `FOLDER/runs/constraints/<scale>.json`); exit 1 when a constraint is violated (the refusal on stderr);
//! - `gendb data-profile FOLDER --out RECORD [--scale S] [--config FILE] [--facts DATA_FACTS] [--no-top-values]`: the
//!   data profile of FOLDER's data at one scale (`data::data_profile`), with the column facts of a capture's
//!   `data-facts.json` when `--facts` names one, written to RECORD (its time and the job's are in it).
//!
//! The scale is `--scale`, else the folder's `scale` setting, else the only scale under `data/`. DuckDB runs under the
//! host's shared activity lease (the lock files of `$GENDB_HOME`, `workload_folder::requests::RunContext`).

use super::run::effective_settings;
use gendb_frontend::parser::SqlParser;
use gendb_synthesis::workload_folder::data::constraint_validation::{refusal, validate};
use gendb_synthesis::workload_folder::data::FileFacts;
use gendb_synthesis::workload_folder::data::constraints::Declared;
use gendb_synthesis::workload_folder::data::data_profile::{self, ProfileInputs, TopValues};
use gendb_synthesis::workload_folder::data::duckdb::DuckdbHelper;
use gendb_synthesis::workload_folder::data::variant::data_variant;
use gendb_synthesis::workload_folder::requests::RunContext;
use gendb_synthesis::workload_folder::settings::Settings;
use gendb_synthesis::workload_folder::{FolderError, WorkloadFolder};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const VARIANT_USAGE: &str = "usage: gendb data-variant FOLDER RECIPE.json --out OUT [--scale S] [--config FILE]";
const VALIDATE_USAGE: &str = "usage: gendb validate-constraints FOLDER [--scale S] [--config FILE] [--out RECORD.json]";
const PROFILE_USAGE: &str = "usage: gendb data-profile FOLDER --out RECORD.json [--scale S] [--config FILE] [--facts DATA_FACTS.json] [--no-top-values]";

/// The words of the data commands: positional arguments and the flags `--out`, `--scale`, `--config`, and the data
/// profile's `--facts` and `--no-top-values`.
#[derive(Default)]
struct Words {
    positional: Vec<String>,
    out: Option<PathBuf>,
    scale: Option<String>,
    config: Option<PathBuf>,
    facts: Option<PathBuf>,
    no_top_values: bool,
}

fn parse(arguments: &[OsString]) -> Result<Words, String> {
    let words: Vec<&str> = arguments.iter().map(|w| w.to_str().ok_or("arguments must be UTF-8")).collect::<Result<_, _>>()?;
    let mut parsed = Words::default();
    let mut words = words.into_iter();
    while let Some(word) = words.next() {
        let mut value = || words.next().map(str::to_string).ok_or_else(|| format!("{word} needs a value"));
        match word {
            "--out" => parsed.out = Some(PathBuf::from(value()?)),
            "--scale" => parsed.scale = Some(value()?),
            "--config" => parsed.config = Some(PathBuf::from(value()?)),
            "--facts" => parsed.facts = Some(PathBuf::from(value()?)),
            "--no-top-values" => parsed.no_top_values = true,
            flag if flag.starts_with("--") => return Err(format!("unknown option {flag}")),
            positional => parsed.positional.push(positional.to_string()),
        }
    }
    Ok(parsed)
}

/// The folder read with its settings (`--config`, `--scale` on top) and the scale to work on.
fn folder_and_scale(folder: &Path, words: &Words) -> Result<(WorkloadFolder, String), String> {
    let settings = effective_settings(folder, words.config.as_deref(), Settings { scale: words.scale.clone(), ..Settings::default() })?;
    let folder = WorkloadFolder::read(folder, settings).map_err(|e| e.to_string())?;
    let scale = match (&folder.settings.scale, folder.data_scales().as_slice()) {
        (Some(scale), _) => scale.clone(),
        (None, [only]) => only.clone(),
        (None, found) => return Err(format!("{}/data has the scales {found:?}: give --scale", folder.root.display())),
    };
    Ok((folder, scale))
}

/// The DuckDB helper under the host's lock files and the SQL frontend.
fn tools(work: &Path) -> Result<(DuckdbHelper, SqlParser), String> {
    let locks = RunContext::from_environment(work).map_err(|e| e.to_string())?.host_locks;
    let helper = DuckdbHelper::from_environment(Some(locks)).map_err(|e| e.to_string())?;
    let parser = SqlParser::from_environment().map_err(|e| format!("SQL frontend: {e}"))?;
    Ok((helper, parser))
}

fn usage(usage: &str, problem: &str) -> ExitCode {
    eprintln!("{problem}\n{usage}");
    ExitCode::from(2)
}

fn print(record: &serde_json::Value) {
    println!("{}", serde_json::to_string_pretty(record).expect("JSON values serialize"));
}

/// Exit 1 for a recorded non-success (a violation, an invalid variant), 3 for any other failure.
fn failed(command: &str, error: &FolderError) -> ExitCode {
    eprintln!("gendb {command}: {error}");
    ExitCode::from(if matches!(error.reason, "constraint_violation" | "variant_invalid") { 1 } else { 3 })
}

/// Entry of `gendb data-variant`.
pub fn data_variant_command(arguments: &[OsString]) -> ExitCode {
    let words = match parse(arguments) {
        Ok(words) => words,
        Err(problem) => return usage(VARIANT_USAGE, &problem),
    };
    let ([folder, recipe], Some(out)) = (words.positional.as_slice(), words.out.clone()) else {
        return usage(VARIANT_USAGE, "FOLDER, RECIPE and --out OUT are required");
    };
    let prepared = folder_and_scale(Path::new(folder), &words).and_then(|(folder, scale)| Ok((folder, scale, tools(&out)?)));
    let (folder, scale, (helper, parser)) = match prepared {
        Ok(prepared) => prepared,
        Err(error) => {
            eprintln!("gendb data-variant: {error}");
            return ExitCode::from(3);
        }
    };
    let out = std::path::absolute(&out).unwrap_or(out);
    match data_variant(&folder, &scale, Path::new(recipe), &out, &parser, &helper) {
        Ok(record) => {
            print(&record);
            ExitCode::SUCCESS
        }
        Err(error) => failed("data-variant", &error),
    }
}

/// Entry of `gendb validate-constraints`.
pub fn validate_constraints_command(arguments: &[OsString]) -> ExitCode {
    let words = match parse(arguments) {
        Ok(words) => words,
        Err(problem) => return usage(VALIDATE_USAGE, &problem),
    };
    let [folder] = words.positional.as_slice() else {
        return usage(VALIDATE_USAGE, "FOLDER is required");
    };
    let result = (|| -> Result<serde_json::Value, String> {
        let (folder, scale) = folder_and_scale(Path::new(folder), &words)?;
        let record_file = words.out.clone().unwrap_or_else(|| folder.root.join("runs/constraints").join(format!("{scale}.json")));
        let work = record_file.with_extension("work");
        let (helper, parser) = tools(&work)?;
        let declared = Declared::read(&folder, &parser, &work.join("frontend")).map_err(|e| e.to_string())?;
        let record = validate(&folder, &scale, &declared, &helper, &work).map_err(|e| e.to_string())?;
        let text = serde_json::to_string_pretty(&record).expect("JSON values serialize") + "\n";
        std::fs::create_dir_all(record_file.parent().unwrap_or(Path::new("."))).and_then(|()| std::fs::write(&record_file, text)).map_err(|e| format!("{}: {e}", record_file.display()))?;
        Ok(record)
    })();
    match result {
        Ok(record) => {
            print(&record);
            match refusal(&record) {
                Some(violation) => failed("validate-constraints", &violation),
                None => ExitCode::SUCCESS,
            }
        }
        Err(error) => {
            eprintln!("gendb validate-constraints: {error}");
            ExitCode::from(3)
        }
    }
}

/// Entry of `gendb data-profile`.
pub fn data_profile_command(arguments: &[OsString]) -> ExitCode {
    let words = match parse(arguments) {
        Ok(words) => words,
        Err(problem) => return usage(PROFILE_USAGE, &problem),
    };
    let ([folder], Some(record_file)) = (words.positional.as_slice(), words.out.clone()) else {
        return usage(PROFILE_USAGE, "FOLDER and --out RECORD are required");
    };
    let result = (|| -> Result<serde_json::Value, String> {
        let (folder, scale) = folder_and_scale(Path::new(folder), &words)?;
        let work = record_file.with_extension("work");
        let (helper, parser) = tools(&work)?;
        let declared = Declared::read(&folder, &parser, &work.join("frontend")).map_err(|e| e.to_string())?;
        let files = FileFacts::of_dataset(&folder.schema.dataset(&folder.locations(&scale).map_err(|e| e.to_string())?)).map_err(|e| e.to_string())?;
        let top_values = if words.no_top_values { TopValues::Omitted("left out on the command line (--no-top-values)") } else { TopValues::Computed };
        let inputs = ProfileInputs { dataset: &scale, schema: &folder.schema, declared: &declared, files: &files, top_values };
        let mut record = data_profile::compute(&inputs, &helper, &work.join("duckdb")).map_err(|e| e.to_string())?;
        if let Some(facts_file) = &words.facts {
            let facts = data_profile::read_column_facts(facts_file).ok_or_else(|| format!("{}: no readable data facts", facts_file.display()))?;
            data_profile::with_column_facts(&mut record, &facts, facts_file);
        }
        let _ = std::fs::remove_dir_all(&work);
        let text = serde_json::to_string_pretty(&record).expect("JSON values serialize") + "\n";
        std::fs::create_dir_all(record_file.parent().unwrap_or(Path::new("."))).and_then(|()| std::fs::write(&record_file, text)).map_err(|e| format!("{}: {e}", record_file.display()))?;
        Ok(record)
    })();
    match result {
        Ok(record) => {
            print(&record);
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("gendb data-profile: {error}");
            ExitCode::from(3)
        }
    }
}
