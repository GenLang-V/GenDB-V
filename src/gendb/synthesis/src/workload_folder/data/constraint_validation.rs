//! The test of a workload folder's declared integrity constraints on its data at one scale:
//! one DuckDB query per constraint over the Parquet files, at DuckDB's
//! default settings, lists the rows that violate it. `gendb run` and `gendb import FOLDER` run it once per scale after
//! the data step (setting `validate_constraints`, on by default); `gendb data-variant` runs it on every variant;
//! `gendb validate-constraints FOLDER` runs it alone.
//!
//! This is a test of the given files, not a proof. The proofs still assume the declarations (trusted assumption
//! `declared_integrity_constraints`); DuckDB and the queries below are trusted for this verdict only. A violation is the
//! named refusal `constraint_violation` ([`refusal`]): the constraint, its number of violating rows and up to
//! [`SAMPLE_ROWS`] of them.
//!
//! What each query finds (the meaning of SQLSpec's `constraints_hold`, `sqlspec/semantics/constraints.rs`):
//! - NOT NULL (one query per table over its NOT NULL columns): a row with NULL in such a column. A primary key's
//!   columns are NOT NULL (`constraints_wf`), so this query also finds a primary key's NULLs.
//! - PRIMARY KEY / UNIQUE: a key tuple shared by two or more rows (GROUP BY, SQL equality: numerics by value, text by
//!   bytes under DuckDB's default binary collation). With NULLS DISTINCT (the default) a tuple with a NULL never
//!   collides; with NULLS NOT DISTINCT, NULL groups with NULL.
//! - FOREIGN KEY: a referencing tuple that is not exempt (MATCH SIMPLE: any NULL; MATCH FULL: all NULL) and equals no
//!   referenced tuple (`NOT EXISTS`; a referenced NULL never matches).
//! - CHECK: a row on which the predicate is false (`NOT (p)`; unknown is no violation). The predicate is the declared
//!   text, which DuckDB evaluates; the CHECK subset (no error, no text order) makes PostgreSQL's, SQLSpec's and
//!   DuckDB's meanings agree.
//!
//! Each query reads only the columns it names, once; the counts are queried only for violated constraints.

use super::FileFacts;
use super::constraints::{Declared, Kind};
use super::duckdb::{DuckdbHelper, Job, column_list, ident, input_views};
use crate::workload_folder::schema::Schema;
use crate::workload_folder::{FolderError, WorkloadFolder};
use serde_json::{Value, json};
use std::path::Path;

/// The record's format.
pub const FORMAT: &str = "gendb.constraint_validation.v1";
/// Violating rows shown per violated constraint.
pub const SAMPLE_ROWS: usize = 5;
/// What the record means, in every record.
pub const MEANING: &str = "Tested on these files, not proved: every declared constraint and every NOT NULL column was checked by one DuckDB \
     query over the Parquet files at DuckDB's default settings. The proofs still assume the declarations (trusted assumption \
     declared_integrity_constraints); DuckDB and these queries are trusted for this verdict only.";

/// One test: what it checks (its part of the record) and the query of its violating rows.
struct Test {
    what: Value,
    violations: String,
}

/// Test every declared constraint of `folder` (`declared`, `Declared::read`) on its data at `scale`; `work` holds the
/// helper's jobs and is removed afterwards. Returns the record (`status` `passed` or `violated`); [`refusal`] turns a
/// violated record into the named refusal.
pub fn validate(folder: &WorkloadFolder, scale: &str, declared: &Declared, helper: &DuckdbHelper, work: &Path) -> Result<Value, FolderError> {
    let started = std::time::Instant::now();
    let files = FileFacts::of_dataset(&folder.schema.dataset(&folder.locations(scale)?))?;
    let views = input_views(&folder.schema, &files, view)?;
    let tests = tests(&folder.schema, declared);
    let samples = Job { statements: views.clone(), queries: tests.iter().map(|t| format!("{} ORDER BY ALL LIMIT {SAMPLE_ROWS}", t.violations)).collect(), outputs: vec![] };
    let sampled = helper.run(&samples, &work.join("samples"))?;
    let violated: Vec<usize> = sampled.queries.iter().enumerate().filter(|(_, q)| !q.rows.is_empty()).map(|(i, _)| i).collect();
    let mut counts = vec![0u64; tests.len()];
    if !violated.is_empty() {
        let queries = violated.iter().map(|&i| format!("SELECT count(*) FROM ({}) AS v", tests[i].violations)).collect();
        let counted = helper.run(&Job { statements: views, queries, outputs: vec![] }, &work.join("counts"))?;
        for (&i, rows) in violated.iter().zip(&counted.queries) {
            counts[i] = rows.rows.first().and_then(|r| r.first()).cloned().flatten().and_then(|n| n.parse().ok()).unwrap_or(0);
        }
    }
    let _ = std::fs::remove_dir_all(work);
    let records: Vec<Value> = tests
        .iter()
        .zip(&sampled.queries)
        .zip(&counts)
        .map(|((test, sample), &count)| {
            let mut record = test.what.clone();
            record["violations"] = json!(count);
            if count > 0 {
                record["sample"] = json!({"columns": sample.columns, "rows": sample.rows});
            }
            record
        })
        .collect();
    let status = if violated.is_empty() { "passed" } else { "violated" };
    Ok(json!({"format": FORMAT, "meaning": MEANING, "status": status, "folder": folder.root, "scale": scale,
        "engine": {"name": "duckdb", "version": sampled.duckdb, "settings": "default (only temp_directory, where DuckDB spills, is set)"},
        "files": files, "tests": records, "seconds": started.elapsed().as_secs_f64()}))
}

/// The named refusal `constraint_violation` of a violated record (`None` when it passed): each violated constraint
/// with its number of violating rows and its first sample rows.
pub fn refusal(record: &Value) -> Option<FolderError> {
    let lines: Vec<String> = record["tests"]
        .as_array()?
        .iter()
        .filter(|t| t["violations"].as_u64().unwrap_or(0) > 0)
        .map(|t| {
            let what = t["sql"].as_str().map(str::to_string).unwrap_or_else(|| format!("NOT NULL {}", t["columns"]));
            format!("{} {what}: {} violating rows, e.g. columns {} rows {}", t["table"].as_str().unwrap_or_default(), t["violations"], t["sample"]["columns"], t["sample"]["rows"])
        })
        .collect();
    (!lines.is_empty()).then(|| FolderError::new("constraint_violation", format!("{} (data at scale {}): {}", record["folder"].as_str().unwrap_or_default(), record["scale"].as_str().unwrap_or_default(), lines.join("; "))))
}

/// The input view of table `i`.
fn view(i: usize) -> String {
    format!("gendb__t{i}")
}

/// One test per table with NOT NULL columns, then one per declaration, in declaration order.
fn tests(schema: &Schema, declared: &Declared) -> Vec<Test> {
    let mut tests = vec![];
    for (i, table) in schema.tables.iter().enumerate() {
        let required: Vec<&str> = table.fields.iter().filter(|f| !f.nullable).map(|f| f.name.as_str()).collect();
        if !required.is_empty() {
            let condition = required.iter().map(|c| format!("{} IS NULL", ident(c))).collect::<Vec<_>>().join(" OR ");
            tests.push(Test {
                what: json!({"constraint": "not_null", "table": table.name, "columns": required}),
                violations: format!("SELECT {} FROM {} WHERE {condition}", column_list(&table.fields, None), view(i)),
            });
        }
    }
    for d in &declared.declarations {
        let table = &schema.tables[d.table];
        let names = |columns: &[usize], alias: &str| columns.iter().map(|&c| format!("{alias}{}", ident(&table.fields[c].name))).collect::<Vec<_>>();
        let (constraint, violations) = match &d.kind {
            Kind::Key { primary, columns, nulls_distinct } => {
                let keys = names(columns, "").join(", ");
                let distinct = if *nulls_distinct { format!(" WHERE {}", names(columns, "").iter().map(|c| format!("{c} IS NOT NULL")).collect::<Vec<_>>().join(" AND ")) } else { String::new() };
                let kind = if *primary { "primary_key" } else { "unique" };
                (kind, format!("SELECT {keys}, count(*) AS gendb__rows FROM {}{distinct} GROUP BY {keys} HAVING count(*) > 1", view(d.table)))
            }
            Kind::ForeignKey { columns, table: parent, ref_columns, match_full } => {
                let child = names(columns, "c.");
                let joiner = if *match_full { " AND " } else { " OR " };
                let exempt = child.iter().map(|c| format!("{c} IS NULL")).collect::<Vec<_>>().join(joiner);
                let parent_fields = &schema.tables[*parent].fields;
                let equal = ref_columns.iter().zip(&child).map(|(&r, c)| format!("p.{} = {c}", ident(&parent_fields[r].name))).collect::<Vec<_>>().join(" AND ");
                let select = column_list(&table.fields, Some("c"));
                ("foreign_key", format!("SELECT {select} FROM {} AS c WHERE NOT ({exempt}) AND NOT EXISTS (SELECT 1 FROM {} AS p WHERE {equal})", view(d.table), view(*parent)))
            }
            Kind::Check { predicate, .. } => ("check", format!("SELECT {} FROM {} AS {} WHERE NOT {predicate}", column_list(&table.fields, None), view(d.table), ident(&table.name))),
        };
        tests.push(Test { what: json!({"constraint": constraint, "table": table.name, "declaration": d.index, "sql": d.sql}), violations });
    }
    tests
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload_folder::schema;

    /// The queries name the declared columns by position and follow each constraint's meaning.
    #[test]
    fn each_constraint_has_its_query() {
        let schema = schema::parse(
            "CREATE TABLE p (k bigint NOT NULL, j text);\nCREATE TABLE c (a bigint, b text, n integer NOT NULL);\n\
             ALTER TABLE p ADD UNIQUE (k, j);\nALTER TABLE c ADD UNIQUE NULLS NOT DISTINCT (a, b);\n\
             ALTER TABLE c ADD FOREIGN KEY (a, b) REFERENCES p (k, j) MATCH FULL;\nALTER TABLE c ADD CONSTRAINT pos CHECK (n > 0);\n",
        )
        .unwrap();
        let kinds = vec![
            Kind::Key { primary: false, columns: vec![0, 1], nulls_distinct: true },
            Kind::Key { primary: false, columns: vec![0, 1], nulls_distinct: false },
            Kind::ForeignKey { columns: vec![0, 1], table: 0, ref_columns: vec![0, 1], match_full: true },
            Kind::Check { predicate: "(n > 0)".into(), columns: [2].into() },
        ];
        let declarations = schema.constraints.as_ref().unwrap().declarations.iter().zip(kinds).enumerate();
        let declared = Declared {
            declarations: declarations.map(|(index, (d, kind))| super::super::constraints::Declaration { index, table: usize::from(d.table == "c"), sql: d.sql.clone(), kind }).collect(),
        };
        let queries: Vec<String> = tests(&schema, &declared).into_iter().map(|t| t.violations).collect();
        assert_eq!(queries[0], "SELECT \"k\", \"j\" FROM gendb__t0 WHERE \"k\" IS NULL");
        assert_eq!(queries[1], "SELECT \"a\", \"b\", \"n\" FROM gendb__t1 WHERE \"n\" IS NULL");
        assert_eq!(queries[2], "SELECT \"k\", \"j\", count(*) AS gendb__rows FROM gendb__t0 WHERE \"k\" IS NOT NULL AND \"j\" IS NOT NULL GROUP BY \"k\", \"j\" HAVING count(*) > 1");
        assert_eq!(queries[3], "SELECT \"a\", \"b\", count(*) AS gendb__rows FROM gendb__t1 GROUP BY \"a\", \"b\" HAVING count(*) > 1", "NULLS NOT DISTINCT");
        assert_eq!(
            queries[4],
            "SELECT c.\"a\", c.\"b\", c.\"n\" FROM gendb__t1 AS c WHERE NOT (c.\"a\" IS NULL AND c.\"b\" IS NULL) AND NOT EXISTS (SELECT 1 FROM gendb__t0 AS p WHERE p.\"k\" = c.\"a\" AND p.\"j\" = c.\"b\")",
            "MATCH FULL exempts only the all-NULL tuple"
        );
        assert_eq!(queries[5], "SELECT \"a\", \"b\", \"n\" FROM gendb__t1 AS \"c\" WHERE NOT (n > 0)");
    }
}
