//! The statistics of a case's data: one DuckDB pass over every table that
//! gives its row count, its data size and per column the facts two runs of a deterministic generator share.
//!
//! Per table: `rows`; `text_bytes`, the size of its rows as `|`-delimited text (every value as DuckDB casts it to
//! VARCHAR, a NULL as an empty field, every line ending in `|` and a newline; the measure of `original_data_bytes` in
//! the benchmarks' `MANIFEST.json`), which is the data size the case's size limit bounds. Per column: `values` (its
//! non-NULL count), `min` and `max` (as text), `digest`: the XOR over every row of DuckDB's 64-bit `hash(row
//! position, value)`, which changes when a value or the row order changes, and `text_bytes`: the bytes of its values as
//! that text (a string column: its strings' UTF-8 bytes, what the case's capture stores of it; `disk::capture_bytes`).
//!
//! "The same data" ([`Statistics::differences`]): every table has the same row count and text size, and every column
//! the same count, minimum, maximum and digest. Equal statistics do not prove equal data (two different tables can
//! share a 64-bit digest); a difference proves different data. The digest depends on DuckDB's hash function, so the
//! DuckDB version is recorded and compared too. A column's `text_bytes` is a size fact, not compared (the table's text
//! size is; records before it have none).
//!
//! The pass reads every column once. It is the only full read GenDB makes of a case at its size; the constraint test
//! (`data::constraint_validation`) reads only the columns its constraints name.

use crate::workload_folder::FolderError;
use crate::workload_folder::data::FileFacts;
use crate::workload_folder::data::duckdb::{DuckdbHelper, Job, ROW, ident, input_views};
use crate::workload_folder::schema::Schema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

/// The statistics of one dataset.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Statistics {
    /// The DuckDB version that computed them (its hash function makes the digests).
    pub duckdb: String,
    /// The sum of every table's `text_bytes`.
    pub text_bytes: u64,
    pub tables: BTreeMap<String, TableStatistics>,
}

/// One table's statistics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableStatistics {
    pub rows: u64,
    pub text_bytes: u64,
    pub columns: BTreeMap<String, ColumnStatistics>,
}

/// One column's statistics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ColumnStatistics {
    pub values: u64,
    pub min: Option<String>,
    pub max: Option<String>,
    pub digest: Option<String>,
    /// The bytes of its values as text (module documentation); absent in records made before it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text_bytes: Option<u64>,
}

impl Statistics {
    /// The statistics of the dataset whose files are `files` (by table, in `schema`'s order), computed by `helper` with
    /// `work` as its directory (removed afterwards). Also returns the job's tool versions (`duckdb`, `pyarrow`,
    /// `python`).
    pub fn compute(schema: &Schema, files: &BTreeMap<String, Vec<FileFacts>>, helper: &DuckdbHelper, work: &Path) -> Result<(Statistics, BTreeMap<String, String>), FolderError> {
        let view = |i: usize| format!("gendb__c{i}");
        // Per table: its row count, then per column its count, minimum, maximum, digest and text bytes; the table's text
        // size is the columns' text bytes and one delimiter per value and per line.
        let queries = schema.tables.iter().enumerate().map(|(i, table)| {
            let mut items = vec!["count(*)".to_string()];
            for field in &table.fields {
                let c = ident(&field.name);
                items.extend([format!("count({c})"), format!("CAST(min({c}) AS VARCHAR)"), format!("CAST(max({c}) AS VARCHAR)"), format!("CAST(bit_xor(hash({ROW}, {c})) AS VARCHAR)"),
                    format!("coalesce(sum(strlen(CAST({c} AS VARCHAR))), 0)")]);
            }
            format!("SELECT {} FROM {}", items.join(", "), view(i))
        });
        let job = Job { statements: input_views(schema, files, view)?, queries: queries.collect(), outputs: vec![] };
        let result = helper.run(&job, work)?;
        let _ = std::fs::remove_dir_all(work);
        let number = |text: &Option<String>, what: &str| -> Result<u64, FolderError> {
            text.as_deref().and_then(|t| t.parse().ok()).ok_or_else(|| FolderError::new("duckdb_failure", format!("the statistics pass gave no {what}")))
        };
        let mut tables = BTreeMap::new();
        for (table, rows) in schema.tables.iter().zip(&result.queries) {
            let row = rows.rows.first().ok_or_else(|| FolderError::new("duckdb_failure", format!("the statistics pass gave no row for {}", table.name)))?;
            let rows = number(&row[0], "row count")?;
            let mut columns = BTreeMap::new();
            let mut text_bytes = rows.saturating_mul(table.fields.len() as u64 + 1);
            for (k, field) in table.fields.iter().enumerate() {
                let at = 1 + 5 * k;
                let text = number(&row[at + 4], "text size")?;
                text_bytes = text_bytes.saturating_add(text);
                columns.insert(field.name.clone(), ColumnStatistics { values: number(&row[at], "count")?, min: row[at + 1].clone(), max: row[at + 2].clone(), digest: row[at + 3].clone(),
                    text_bytes: Some(text) });
            }
            tables.insert(table.name.clone(), TableStatistics { rows, text_bytes, columns });
        }
        let text_bytes = tables.values().map(|t| t.text_bytes).sum();
        let tools = BTreeMap::from([("duckdb".to_string(), result.duckdb.clone()), ("pyarrow".to_string(), result.pyarrow.clone()), ("python".to_string(), result.python.clone())]);
        Ok((Statistics { duckdb: result.duckdb, text_bytes, tables }, tools))
    }

    /// Every difference between these statistics and `other` (empty: the same data in the sense of the module
    /// documentation), each as `table.column field: this vs other`.
    pub fn differences(&self, other: &Statistics) -> Vec<String> {
        let mut out = vec![];
        if self.duckdb != other.duckdb {
            out.push(format!("duckdb version: {} vs {}", self.duckdb, other.duckdb));
        }
        let names: std::collections::BTreeSet<&String> = self.tables.keys().chain(other.tables.keys()).collect();
        for name in names {
            let (Some(a), Some(b)) = (self.tables.get(name), other.tables.get(name)) else {
                out.push(format!("{name}: a table of one side only"));
                continue;
            };
            if a.rows != b.rows {
                out.push(format!("{name} rows: {} vs {}", a.rows, b.rows));
            }
            if a.text_bytes != b.text_bytes {
                out.push(format!("{name} text_bytes: {} vs {}", a.text_bytes, b.text_bytes));
            }
            for (column, x) in &a.columns {
                match b.columns.get(column) {
                    None => out.push(format!("{name}.{column}: a column of one side only")),
                    Some(y) => {
                        let fields = [("values", x.values.to_string(), y.values.to_string())]
                            .into_iter()
                            .chain([("min", &x.min, &y.min), ("max", &x.max, &y.max), ("digest", &x.digest, &y.digest)].map(|(f, p, q)| (f, format!("{p:?}"), format!("{q:?}"))));
                        out.extend(fields.filter(|(_, p, q)| p != q).map(|(f, p, q)| format!("{name}.{column} {f}: {p} vs {q}")));
                    }
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stats(rows: u64, digest: &str) -> Statistics {
        let column = ColumnStatistics { values: rows, min: Some("1".into()), max: Some(rows.to_string()), digest: Some(digest.into()), text_bytes: Some(rows * 2) };
        let table = TableStatistics { rows, text_bytes: rows * 3, columns: BTreeMap::from([("k".to_string(), column)]) };
        Statistics { duckdb: "1.5.6".into(), text_bytes: rows * 3, tables: BTreeMap::from([("t".to_string(), table)]) }
    }

    #[test]
    fn differences_name_every_changed_fact() {
        assert!(stats(10, "42").differences(&stats(10, "42")).is_empty());
        let changed = stats(10, "42").differences(&stats(10, "43"));
        assert_eq!(changed, vec!["t.k digest: Some(\"42\") vs Some(\"43\")"]);
        let more = stats(10, "42").differences(&stats(11, "42"));
        assert!(more.contains(&"t rows: 10 vs 11".to_string()) && more.contains(&"t text_bytes: 30 vs 33".to_string()) && more.iter().any(|d| d.starts_with("t.k max")), "{more:?}");
        let mut other = stats(10, "42");
        other.duckdb = "1.5.7".into();
        assert_eq!(stats(10, "42").differences(&other), vec!["duckdb version: 1.5.6 vs 1.5.7"]);
        // A column's text size is a size fact: a record made before it (none) is the same data.
        let mut older = stats(10, "42");
        older.tables.get_mut("t").unwrap().columns.get_mut("k").unwrap().text_bytes = None;
        assert!(stats(10, "42").differences(&older).is_empty());
        let read: ColumnStatistics = serde_json::from_str(r#"{"values":1,"min":"1","max":"1","digest":"7"}"#).unwrap();
        assert_eq!(read.text_bytes, None, "an older record reads");
    }
}
