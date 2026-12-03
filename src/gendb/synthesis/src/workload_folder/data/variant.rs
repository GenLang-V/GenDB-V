//! `gendb data-variant FOLDER RECIPE --out OUT`: a data variant of a workload folder's data at one scale:
//! the given data after a [`recipe::Recipe`], an ordered list of transformations
//! (`transformations`), each mapping a valid database of the schema to a valid database of the same schema. No agent;
//! nothing outside OUT is written.
//!
//! OUT is a workload folder that `gendb run`, `gendb import` and the DuckDB baselines read unchanged: `schema.sql`
//! and the query files copied, the bindings of the scale copied (`bindings/<scale>.json` or `bindings.json`, as the
//! input has them), and `data/<scale>/` with one Parquet file per table and `MANIFEST.json`. Its data size
//! (`original_data_bytes`, the storage budget) is the input's, scaled per table by the variant's rows over the input's
//! rows and weighted by each table's share of the input's uncompressed Parquet bytes. Settings (`gendb.toml`) are not
//! copied: a run gives them with `--config`; a saved baselines folder or a capture of the input does not fit the
//! variant. `variant.json` records the recipe, the input's identity (each file's size, rows and footer digest, no data
//! read), what each step did and left alone with the reason, the output files, the schema check of every file footer
//! and the constraint test of the output (`constraint_validation`). A variant that fails that test is a generator
//! defect: its record says `invalid` and the command fails with `variant_invalid`.
//!
//! The heavy work is DuckDB's (one session, the steps as views, small tables for key sets and maps; DuckDB sorts and
//! joins in parallel and spills when memory is short), and pyarrow writes the files (`duckdb::Job` outputs): DuckDB
//! alone cannot write a NOT NULL column as a required Parquet field, which the schema check requires. Determinism:
//! every draw is a hash of a row ordinal and the seed, every output is ordered by a unique ordinal and written in row
//! groups of a fixed size, so the same recipe on the same input gives the same bytes with the same duckdb and pyarrow
//! versions (recorded).

pub mod recipe;
pub mod transformations;

use super::constraint_validation::{self, refusal};
use super::constraints::Declared;
use super::duckdb::{DuckdbHelper, Job, Output, input_views};
use super::{DataSize, FileFacts, MANIFEST_FILE};
use crate::workload_folder::settings::Settings;
use crate::workload_folder::{FolderError, SCHEMA_FILE, WorkloadFolder, write_text};
use gendb_artifacts::ContentId;
use gendb_frontend::ast::Translation;
use gendb_frontend::columns;
use gendb_frontend::parser::SqlParser;
use recipe::Recipe;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;
use transformations::{Plan, TemplateComparison};

/// The record of a variant, in its folder.
pub const RECORD_FILE: &str = "variant.json";
/// The record's format.
pub const FORMAT: &str = "gendb.data_variant.v1";

/// Write the variant of `input`'s data at `scale` that `recipe_file` describes as the new workload folder `out`; returns
/// its record (also `out/variant.json`). `out` must not exist; its `work/` (the helper's jobs and the frontend's
/// files) is removed when the variant is valid.
pub fn data_variant(input: &WorkloadFolder, scale: &str, recipe_file: &Path, out: &Path, parser: &SqlParser, helper: &DuckdbHelper) -> Result<Value, FolderError> {
    let started = std::time::Instant::now();
    let io = |path: &Path, e: std::io::Error| FolderError::new("folder_invalid", format!("{}: {e}", path.display()));
    if out.exists() {
        return Err(FolderError::new("variant_out_exists", format!("{} exists: name a new folder", out.display())));
    }
    let recipe_bytes = std::fs::read(recipe_file).map_err(|e| io(recipe_file, e))?;
    let recipe = Recipe::parse(&String::from_utf8_lossy(&recipe_bytes))?;
    input.check_data(scale)?;
    let input_files = FileFacts::of_dataset(&input.schema.dataset(&input.locations(scale)?))?;
    let input_size = input.data_size(scale)?;
    let work = out.join("work");
    let declared = Declared::read(input, parser, &work.join("frontend"))?;
    let comparisons = if recipe.remaps_keys() { template_comparisons(input, parser, &work.join("frontend"))? } else { vec![] };

    let input_view = |i: usize| format!("gendb__s0_t{i}");
    let mut job = Job { statements: input_views(&input.schema, &input_files, input_view)?, ..Job::default() };
    let mut plan = Plan::new(&input.schema, &declared, &comparisons, (0..input.schema.tables.len()).map(input_view).collect());
    let steps = recipe.steps.iter().map(|step| plan.apply(step)).collect::<Result<Vec<_>, _>>()?;
    job.statements.extend(plan.statements.iter().cloned());
    let data_dir = out.join("data").join(scale);
    job.outputs = input
        .schema
        .tables
        .iter()
        .zip(&plan.current)
        .map(|(table, relation)| Output { relation: relation.clone(), fields: table.fields.clone(), path: data_dir.join(format!("{}.parquet", table.name)) })
        .collect();

    copy_workload_files(input, scale, out)?;
    let generated = helper.run(&job, &work.join("generate"))?;
    let output_files = FileFacts::of_dataset(&input.schema.dataset(&super::locations(&input.schema, &data_dir)?))?;
    let original_data_bytes = scaled_data_size(&input_size, &input_files, &output_files);
    let manifest = json!({"original_data_bytes": original_data_bytes,
        "measure": format!("the input's data size ({}, {} bytes) scaled per table by the variant's rows over the input's rows, weighted by each table's uncompressed Parquet bytes", input_size.measure, input_size.original_data_bytes),
        "record": format!("../../{RECORD_FILE}")});
    write_text(&data_dir.join(MANIFEST_FILE), &(serde_json::to_string_pretty(&manifest).expect("JSON values serialize") + "\n"))?;

    let variant = WorkloadFolder::read(out, Settings { scale: Some(scale.to_string()), ..Settings::default() })?;
    let schema_check = variant.check_data(scale);
    let validation = match schema_check {
        Ok(()) => Some(constraint_validation::validate(&variant, scale, &declared, helper, &work.join("validation"))?),
        Err(_) => None,
    };
    let invalid = match (&schema_check, &validation) {
        (Err(error), _) => Some(error.clone()),
        (Ok(()), Some(validation)) => refusal(validation),
        (Ok(()), None) => None,
    };
    let tables: BTreeMap<&str, Value> = input
        .schema
        .tables
        .iter()
        .map(|t| {
            let rows = |files: &BTreeMap<String, Vec<FileFacts>>| files[&t.name].iter().map(|f| f.rows).sum::<u64>();
            (t.name.as_str(), json!({"input_rows": rows(&input_files), "output_rows": rows(&output_files)}))
        })
        .collect();
    let record = json!({"format": FORMAT, "status": if invalid.is_some() { "invalid" } else { "valid" },
        "meaning": "a data variant of the input: valid by construction for the schema and the declared constraints, then tested (schema check of every file footer, constraint test with DuckDB); a test, not a proof",
        "recipe": serde_json::from_slice::<Value>(&recipe_bytes).unwrap_or(Value::Null), "recipe_file": recipe_file,
        "recipe_sha256": ContentId::from_bytes(Sha256::digest(&recipe_bytes).into()).to_hex(),
        "input": {"folder": input.root, "scale": scale, "data_size": input_size, "files": input_files},
        "steps": steps, "tables": tables,
        "output": {"folder": variant.root, "scale": scale, "data_size": variant.data_size(scale)?, "files": output_files,
            "written": generated.outputs.iter().map(|o| json!({"path": o.path, "rows": o.rows, "seconds": o.seconds})).collect::<Vec<_>>()},
        "schema_check": schema_check.as_ref().map_or_else(|e| json!(e.to_string()), |()| json!("passed")), "constraint_validation": validation,
        "tools": {"duckdb": generated.duckdb, "pyarrow": generated.pyarrow},
        "seconds": {"generate": generated.seconds, "total": started.elapsed().as_secs_f64()}});
    write_text(&out.join(RECORD_FILE), &(serde_json::to_string_pretty(&record).expect("JSON values serialize") + "\n"))?;
    match invalid {
        Some(violation) => Err(FolderError::new("variant_invalid", format!("generator defect, the variant is not used ({}): {}", out.join(RECORD_FILE).display(), violation.detail))),
        None => {
            let _ = std::fs::remove_dir_all(&work);
            Ok(record)
        }
    }
}

/// Every atomic condition of every template of `folder` (`columns::comparisons`), named by its template.
fn template_comparisons(folder: &WorkloadFolder, parser: &SqlParser, scratch: &Path) -> Result<Vec<TemplateComparison>, FolderError> {
    let mut out = vec![];
    for (query, translation) in folder.queries.iter().zip(folder.translate_queries(parser, scratch)?) {
        let Translation::Ok(document) = translation else {
            return Err(FolderError::new("frontend_refusal", format!("{}: the frontend refuses it (gendb run names the reason)", query.name)));
        };
        let demand = columns::analyze(&document).map_err(|e| FolderError::new("frontend_refusal", format!("{}: {e}", query.name)))?;
        out.extend(columns::comparisons(&document, &demand).into_iter().map(|comparison| TemplateComparison { template: query.name.clone(), comparison }));
    }
    Ok(out)
}

/// `schema.sql`, every query file and the bindings of `scale` of `input`, copied into `out`.
fn copy_workload_files(input: &WorkloadFolder, scale: &str, out: &Path) -> Result<(), FolderError> {
    let copy = |from: &Path, to: &Path| -> Result<(), FolderError> {
        std::fs::create_dir_all(to.parent().expect("a file in a folder")).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", to.display())))?;
        std::fs::copy(from, to).map(|_| ()).map_err(|e| FolderError::new("folder_invalid", format!("{} -> {}: {e}", from.display(), to.display())))
    };
    copy(&input.root.join(SCHEMA_FILE), &out.join(SCHEMA_FILE))?;
    let queries = input.root.join("queries");
    for entry in std::fs::read_dir(&queries).map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", queries.display())))? {
        let path = entry.map_err(|e| FolderError::new("folder_invalid", format!("{}: {e}", queries.display())))?.path();
        if path.extension().is_some_and(|x| x == "sql") {
            copy(&path, &out.join("queries").join(path.file_name().expect("a file name")))?;
        }
    }
    if let Some(bindings) = input.bindings_file(scale) {
        let relative = bindings.strip_prefix(&input.root).expect("the bindings file is in the folder");
        copy(&bindings, &out.join(relative))?;
    }
    Ok(())
}

/// The variant's data size: the input's, scaled per table by output rows over input rows, each table weighted by its
/// uncompressed Parquet bytes in the input (at least 1).
fn scaled_data_size(input: &DataSize, before: &BTreeMap<String, Vec<FileFacts>>, after: &BTreeMap<String, Vec<FileFacts>>) -> u64 {
    let (mut weight, mut scaled) = (0f64, 0f64);
    for (table, files) in before {
        let bytes = files.iter().map(|f| f.uncompressed_bytes).sum::<u64>() as f64;
        let rows_before = files.iter().map(|f| f.rows).sum::<u64>();
        let rows_after = after.get(table).map(|f| f.iter().map(|f| f.rows).sum::<u64>()).unwrap_or(0);
        weight += bytes;
        scaled += if rows_before == 0 { bytes } else { bytes * rows_after as f64 / rows_before as f64 };
    }
    let ratio = if weight > 0.0 { scaled / weight } else { 1.0 };
    ((input.original_data_bytes as f64 * ratio).round() as u64).max(1)
}
