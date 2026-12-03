//! The data profile of one database of a workload's schema:
//! a small record of facts, the same fields for the given data and for every case, so that a reader sees
//! what one database fixes and how a case differs from the given data. It describes; it never judges: no field says
//! whether a value is large, and no threshold exists in it. None of its facts is promised by the schema.
//!
//! Its parts (record `gendb.data_profile.v1`, [`FORMAT`]):
//! - **Tables**: per table its rows (the files' footers) and its rows over the largest table's rows.
//! - **Unique keys** (each declared PRIMARY KEY and UNIQUE): its rows (key tuples without a NULL); for a key of one
//!   integer column its range density (rows over `max - min + 1`, exact: the key's values are distinct); and over the
//!   key tuple in stored row order, whether the rows are in key order, the share of adjacent pairs in non-decreasing order
//!   and the maximal non-decreasing runs.
//! - **Foreign keys** (each declared): child and parent rows and their ratio; the share of child rows whose key has a
//!   NULL (they name no parent); children per parent over every parent row (minimum, median, maximum: a parent that no
//!   child names counts 0); the share of parent rows that no child names; the share of the naming child rows that belong
//!   to the parent with the most; and the maximal runs of one parent's child rows in stored row order over the parents
//!   named (1: the child rows of every parent lie together).
//! - **Columns**: per declared column, the facts of the dataset's capture (`data-facts.json`,
//!   `gendb_storage::import::facts`: rows, NULLs, estimated distinct count, minimum, maximum, sortedness, the share of
//!   adjacent pairs in non-decreasing order, the runs, the integer range and its density, text lengths) once a capture
//!   has them ([`with_column_facts`]), and, when computed, the approximate share of the rows holding the most frequent
//!   value.
//!
//! How ([`compute`]): one job of the DuckDB helper (`duckdb`, DuckDB's default settings, the host's shared activity
//! lease). Per table with a key or a foreign key, one window over the tuples of its keys and foreign keys in stored row
//! order (`gendb__row`; `lag(.. IGNORE NULLS)`, so a tuple with a NULL is left out of the runs). Per foreign key, the
//! histogram of child rows per named parent (a GROUP BY of the child on its key, then of those counts): it has at most
//! about the square root of twice the child rows entries, so the minimum, median and maximum over every parent row are
//! exact. Per table, when asked ([`TopValues`]), each column's most frequent values by `approx_top_k` (approximate: a
//! few candidates) and their exact counts in a second pass, the largest of them the top value's. A foreign key's numbers assume what the declarations state and the load tests: it
//! holds, and the columns it references are a key of the parent.
//!
//! A record names its inputs' small identity (per table its files' paths, sizes and footer rows; no hash, no scan,
//! [`identity`]): a record with the same identity and the same choice of top values is reused ([`reusable`]).
//!
//! Trust: host code and DuckDB; descriptive statistics, not proof inputs.

use super::FileFacts;
use super::constraints::{Declared, Kind};
use super::duckdb::{DuckdbHelper, Job, ROW, ident, input_views};
use crate::controller::records::now_unix_ms;
use crate::workload_folder::FolderError;
use crate::workload_folder::schema::Schema;
use gendb_artifacts::ColType;
use gendb_storage::import::{ColumnFacts, DataFacts};
use serde_json::{Map, Value, json};
use std::collections::BTreeMap;
use std::path::Path;

/// The record's format.
pub const FORMAT: &str = "gendb.data_profile.v1";
/// A case's profile, beside its `build.json` (`workload_folder::case`).
pub const PROFILE_FILE: &str = "data-profile.json";
/// What the record means, in every record.
pub const MEANING: &str = "Facts of this one database, none of them promised by the schema: each is true here and may be different, or the opposite, \
     in another valid database of the schema. Counted by GenDB with DuckDB over the Parquet files (keys, foreign keys, top values) and read from the \
     capture's column facts (columns); estimated and approximate values say so. A freedom the profile does not show is still a freedom.";

/// The most frequent values `approx_top_k` proposes per column; each is counted exactly, and the largest count is the
/// top value's (so a candidate the sketch ranks wrongly still counts).
const TOP_CANDIDATES: usize = 4;

/// Whether a profile has each column's most frequent value and its share (one more pass over every column).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TopValues {
    Computed,
    /// Left out, with why.
    Omitted(&'static str),
}

/// What one profile is computed from.
pub struct ProfileInputs<'a> {
    /// The dataset's name in the record (`given`, or a case's name).
    pub dataset: &'a str,
    pub schema: &'a Schema,
    /// The declared keys and foreign keys (`Declared::read`).
    pub declared: &'a Declared,
    /// The dataset's files by table, with their footers' facts.
    pub files: &'a BTreeMap<String, Vec<FileFacts>>,
    pub top_values: TopValues,
}

/// The small identity of a dataset's files (module documentation): per table, every file's path, size and footer rows.
pub fn identity(files: &BTreeMap<String, Vec<FileFacts>>) -> Value {
    json!(files.iter().map(|(table, parts)| json!({"table":table,"files":parts.iter().map(|f| json!({"path":f.path,"bytes":f.bytes,"rows":f.rows})).collect::<Vec<_>>()})).collect::<Vec<_>>())
}

/// Whether `record` was made from files of identity `identity` with the same choice of top values (module documentation).
pub fn reusable(record: &Value, identity: &Value, top_values: TopValues) -> bool {
    record["format"] == FORMAT && record["inputs"] == *identity && (record["top_values"]["computed"] == true) == (top_values == TopValues::Computed)
}

/// One tuple of a table whose runs the job counts: the column ordinals of a key or a foreign key.
type Tuple = Vec<usize>;

/// What each query of the job answers.
enum Answer {
    /// The runs of the tuples of table `table` (in this order), and the minimum and maximum of each single integer
    /// column among them (by tuple index).
    Runs { table: usize, tuples: Vec<Tuple>, ranged: Vec<usize> },
    /// The histogram of child rows per named parent of foreign key `index` (declaration order among the foreign keys).
    Histogram { index: usize },
    /// Each column's most frequent value's count of table `table`.
    TopValues { table: usize },
}

/// The runs of one tuple in stored row order (module documentation).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Runs {
    /// Tuples without a NULL.
    rows: u64,
    /// Adjacent pairs in non-decreasing order, strict decreases, changes of value.
    ascending: u64,
    decreases: u64,
    changes: u64,
}

impl Runs {
    fn pairs(&self) -> u64 {
        self.rows.saturating_sub(1)
    }

    fn ascending_runs(&self) -> u64 {
        if self.rows == 0 { 0 } else { self.decreases + 1 }
    }

    fn value_runs(&self) -> u64 {
        if self.rows == 0 { 0 } else { self.changes + 1 }
    }

    fn ascending_pair_share(&self) -> Value {
        share(self.ascending, self.pairs())
    }
}

/// `part / whole` as a JSON number, `null` when `whole` is 0.
fn share(part: u64, whole: u64) -> Value {
    if whole == 0 { Value::Null } else { json!(part as f64 / whole as f64) }
}

/// The input view of table `i`.
fn input_view(i: usize) -> String {
    format!("gendb__p{i}")
}

/// A tuple as one SQL value: its column, or a row of its columns (NULL when any is NULL).
fn tuple_expression(schema: &Schema, table: usize, tuple: &[usize]) -> String {
    let names: Vec<String> = tuple.iter().map(|&c| ident(&schema.tables[table].fields[c].name)).collect();
    match names.as_slice() {
        [one] => one.clone(),
        many => format!("CASE WHEN {} THEN NULL ELSE row({}) END", many.iter().map(|n| format!("{n} IS NULL")).collect::<Vec<_>>().join(" OR "), many.join(", ")),
    }
}

fn is_integer(ty: ColType) -> bool {
    matches!(ty, ColType::I32 | ColType::I64 | ColType::U32 | ColType::U64)
}

/// The tuples of every table: its keys' and its foreign keys' column lists, each once, in declaration order.
fn tuples(declared: &Declared, tables: usize) -> Vec<Vec<Tuple>> {
    let mut out: Vec<Vec<Tuple>> = vec![vec![]; tables];
    for d in &declared.declarations {
        let columns = match &d.kind {
            Kind::Key { columns, .. } | Kind::ForeignKey { columns, .. } => columns.clone(),
            Kind::Check { .. } => continue,
        };
        if !out[d.table].contains(&columns) {
            out[d.table].push(columns);
        }
    }
    out
}

/// The job's queries and what each answers (module documentation).
fn queries(inputs: &ProfileInputs) -> (Vec<String>, Vec<Answer>) {
    let schema = inputs.schema;
    let (mut sql, mut answers) = (vec![], vec![]);
    for (table, tuples) in tuples(inputs.declared, schema.tables.len()).into_iter().enumerate() {
        if tuples.is_empty() {
            continue;
        }
        let ranged: Vec<usize> = (0..tuples.len()).filter(|&k| matches!(tuples[k].as_slice(), [c] if is_integer(schema.tables[table].fields[*c].ty))).collect();
        let columns: Vec<String> = tuples.iter().enumerate().map(|(k, t)| format!("{} AS t{k}", tuple_expression(schema, table, t))).collect();
        let lags: Vec<String> = (0..tuples.len()).map(|k| format!("t{k}, lag(t{k} IGNORE NULLS) OVER (ORDER BY {ROW}) AS p{k}")).collect();
        let mut counts: Vec<String> = (0..tuples.len())
            .flat_map(|k| [format!("count(t{k})"), format!("count(*) FILTER (WHERE t{k} >= p{k})"), format!("count(*) FILTER (WHERE t{k} < p{k})"), format!("count(*) FILTER (WHERE t{k} <> p{k})")])
            .collect();
        counts.extend(ranged.iter().flat_map(|k| [format!("CAST(min(t{k}) AS VARCHAR)"), format!("CAST(max(t{k}) AS VARCHAR)")]));
        sql.push(format!("SELECT {} FROM (SELECT {} FROM (SELECT {ROW}, {} FROM {}))", counts.join(", "), lags.join(", "), columns.join(", "), input_view(table)));
        answers.push(Answer::Runs { table, tuples, ranged });
    }
    for (index, fk) in inputs.declared.foreign_keys().enumerate() {
        let names: Vec<String> = fk.columns.iter().map(|&c| ident(&schema.tables[fk.table].fields[c].name)).collect();
        let named = names.iter().map(|n| format!("{n} IS NOT NULL")).collect::<Vec<_>>().join(" AND ");
        sql.push(format!("SELECT n, count(*) FROM (SELECT count(*) AS n FROM {} WHERE {named} GROUP BY {}) GROUP BY n ORDER BY n", input_view(fk.table), names.join(", ")));
        answers.push(Answer::Histogram { index });
    }
    if inputs.top_values == TopValues::Computed {
        for (table, shape) in schema.tables.iter().enumerate() {
            if shape.fields.is_empty() {
                continue;
            }
            let tops: Vec<String> = shape.fields.iter().enumerate().map(|(c, f)| format!("approx_top_k({}, {TOP_CANDIDATES}) AS v{c}", ident(&f.name))).collect();
            let counts: Vec<String> = shape.fields.iter().enumerate()
                .map(|(c, f)| format!("greatest({})", (1..=TOP_CANDIDATES).map(|k| format!("count(*) FILTER (WHERE p.{} = gendb__top.v{c}[{k}])", ident(&f.name))).collect::<Vec<_>>().join(", ")))
                .collect();
            sql.push(format!("WITH gendb__top AS (SELECT {} FROM {}) SELECT {} FROM {} AS p, gendb__top", tops.join(", "), input_view(table), counts.join(", "), input_view(table)));
            answers.push(Answer::TopValues { table });
        }
    }
    (sql, answers)
}

/// A count from the helper's text.
fn count(text: Option<&Option<String>>) -> Result<u64, FolderError> {
    text.and_then(|t| t.as_deref()).and_then(|t| t.parse().ok()).ok_or_else(|| FolderError::new("duckdb_failure", "the data profile's job gave no count"))
}

/// An integer bound from the helper's text.
fn bound(text: Option<&Option<String>>) -> Option<i128> {
    text.and_then(|t| t.as_deref()).and_then(|t| t.parse().ok())
}

/// Children per parent over every parent row (module documentation): `zeros` parents without a child, then the
/// histogram `(children, parents)` ascending; minimum, median (the mean of the two middle values for an even count) and
/// maximum, `null` without a parent row.
fn children_per_parent(zeros: u64, histogram: &[(u64, u64)]) -> Value {
    let buckets: Vec<(u64, u64)> = std::iter::once((0, zeros)).filter(|(_, n)| *n > 0).chain(histogram.iter().copied()).collect();
    let total: u64 = buckets.iter().map(|(_, n)| n).sum();
    if total == 0 {
        return json!({"min":null,"median":null,"max":null});
    }
    let at = |position: u64| {
        let mut seen = 0;
        buckets.iter().find(|(_, n)| {
            seen += n;
            seen > position
        }).map_or(0, |(value, _)| *value)
    };
    let median = (at((total - 1) / 2) + at(total / 2)) as f64 / 2.0;
    json!({"min":buckets[0].0,"median":median,"max":buckets[buckets.len() - 1].0})
}

/// The profile of the dataset `inputs` (module documentation), computed by `helper` in `work` (removed afterwards). The
/// column part has only the top values; [`with_column_facts`] adds a capture's column facts.
pub fn compute(inputs: &ProfileInputs, helper: &DuckdbHelper, work: &Path) -> Result<Value, FolderError> {
    let started = std::time::Instant::now();
    let schema = inputs.schema;
    let rows_of = |table: &str| inputs.files.get(table).map_or(0, |parts| parts.iter().map(|f| f.rows).sum::<u64>());
    let (sql, answers) = queries(inputs);
    let result = if sql.is_empty() {
        None
    } else {
        let job = Job { statements: input_views(schema, inputs.files, input_view)?, queries: sql, outputs: vec![] };
        let result = helper.run(&job, work);
        let _ = std::fs::remove_dir_all(work);
        Some(result?)
    };
    // Each query's own time, by what it counts (the record's `parts`).
    let fk_names: Vec<String> = inputs.declared.foreign_keys().map(|fk| format!("{}({})", schema.tables[fk.table].name, fk.columns.iter().map(|&c| schema.tables[fk.table].fields[c].name.as_str()).collect::<Vec<_>>().join(", "))).collect();
    let parts: Vec<Value> = answers.iter().zip(result.iter().flat_map(|r| &r.queries)).map(|(answer, rows)| {
        let part = match answer {
            Answer::Runs { table, .. } => format!("runs of {}", schema.tables[*table].name),
            Answer::Histogram { index } => format!("children per parent of {}", fk_names[*index]),
            Answer::TopValues { table } => format!("top values of {}", schema.tables[*table].name),
        };
        json!({"part":part,"seconds":rows.seconds})
    }).collect();
    let mut runs: BTreeMap<(usize, Tuple), (Runs, Option<(i128, i128)>)> = BTreeMap::new();
    let mut histograms: BTreeMap<usize, Vec<(u64, u64)>> = BTreeMap::new();
    let mut top_counts: BTreeMap<(usize, usize), u64> = BTreeMap::new();
    for (answer, rows) in answers.iter().zip(result.iter().flat_map(|r| &r.queries)) {
        match answer {
            Answer::Runs { table, tuples, ranged } => {
                let row = rows.rows.first().ok_or_else(|| FolderError::new("duckdb_failure", "the data profile's runs query gave no row"))?;
                for (k, tuple) in tuples.iter().enumerate() {
                    let found = Runs { rows: count(row.get(4 * k))?, ascending: count(row.get(4 * k + 1))?, decreases: count(row.get(4 * k + 2))?, changes: count(row.get(4 * k + 3))? };
                    let range = ranged.iter().position(|&r| r == k).and_then(|j| bound(row.get(4 * tuples.len() + 2 * j)).zip(bound(row.get(4 * tuples.len() + 2 * j + 1))));
                    runs.insert((*table, tuple.clone()), (found, range));
                }
            }
            Answer::Histogram { index } => {
                let buckets = rows.rows.iter().map(|r| Ok((count(r.first())?, count(r.get(1))?))).collect::<Result<Vec<_>, FolderError>>()?;
                histograms.insert(*index, buckets);
            }
            Answer::TopValues { table } => {
                let row = rows.rows.first().ok_or_else(|| FolderError::new("duckdb_failure", "the data profile's top values query gave no row"))?;
                for c in 0..schema.tables[*table].fields.len() {
                    top_counts.insert((*table, c), count(row.get(c))?);
                }
            }
        }
    }
    let largest = schema.tables.iter().map(|t| rows_of(&t.name)).max().unwrap_or(0);
    let tables: Vec<Value> = schema.tables.iter().map(|t| json!({"table":t.name,"rows":rows_of(&t.name),"rows_over_largest":share(rows_of(&t.name), largest)})).collect();
    let names = |table: usize, columns: &[usize]| columns.iter().map(|&c| schema.tables[table].fields[c].name.clone()).collect::<Vec<_>>();
    let keys: Vec<Value> = inputs
        .declared
        .declarations
        .iter()
        .filter_map(|d| match &d.kind {
            Kind::Key { primary, columns, .. } => Some((d.table, *primary, columns)),
            _ => None,
        })
        .map(|(table, primary, columns)| {
            let (found, range) = runs.get(&(table, columns.clone())).copied().unwrap_or_default();
            let density = range.map(|(min, max)| json!(found.rows as f64 / (max - min + 1) as f64)).unwrap_or(Value::Null);
            json!({"table":schema.tables[table].name,"columns":names(table, columns),"primary":primary,"rows":found.rows,"range_density":density,
                "rows_in_key_order":found.rows > 0 && found.decreases == 0,"ascending_pair_share":found.ascending_pair_share(),"ascending_runs":found.ascending_runs()})
        })
        .collect();
    let foreign_keys: Vec<Value> = inputs
        .declared
        .foreign_keys()
        .enumerate()
        .map(|(index, fk)| {
            let (child, parent) = (&schema.tables[fk.table].name, &schema.tables[fk.parent].name);
            let (child_rows, parent_rows) = (rows_of(child), rows_of(parent));
            let histogram = histograms.get(&index).cloned().unwrap_or_default();
            let named_rows: u64 = histogram.iter().map(|(n, k)| n * k).sum();
            let parents_named: u64 = histogram.iter().map(|(_, k)| k).sum();
            let zeros = parent_rows.saturating_sub(parents_named);
            let top = histogram.last().map_or(0, |(n, _)| *n);
            let (found, _) = runs.get(&(fk.table, fk.columns.to_vec())).copied().unwrap_or_default();
            json!({"child":child,"columns":names(fk.table, fk.columns),"parent":parent,"parent_columns":names(fk.parent, fk.ref_columns),
                "child_rows":child_rows,"parent_rows":parent_rows,"rows_ratio":share(child_rows, parent_rows),"null_share":share(child_rows.saturating_sub(named_rows), child_rows),
                "children_per_parent":children_per_parent(zeros, &histogram),"parents_without_child_share":share(zeros, parent_rows),"top_parent_share":share(top, named_rows),
                "parents_named":parents_named,"value_runs_over_distinct":share(found.value_runs(), parents_named)})
        })
        .collect();
    let columns: Vec<Value> = schema
        .tables
        .iter()
        .enumerate()
        .flat_map(|(t, shape)| {
            let rows = rows_of(&shape.name);
            let top_counts = &top_counts;
            shape.fields.iter().enumerate().map(move |(c, f)| {
                let top = top_counts.get(&(t, c)).map_or(Value::Null, |&n| share(n, rows));
                json!({"table":shape.name,"column":f.name,"type":f.ty,"top_value_share":top})
            })
        })
        .collect();
    let top_values = match inputs.top_values {
        TopValues::Computed => json!({"computed":true,"meaning":format!("each column's {TOP_CANDIDATES} most frequent values by DuckDB's approx_top_k (approximate), their rows counted exactly; the share is the largest count's")}),
        TopValues::Omitted(why) => json!({"computed":false,"reason":why}),
    };
    Ok(json!({"format":FORMAT,"dataset":inputs.dataset,"meaning":MEANING,"duckdb":result.as_ref().map(|r| r.duckdb.clone()),"seconds":started.elapsed().as_secs_f64(),
        "parts":parts,"at_unix_ms":now_unix_ms(),"inputs":identity(inputs.files),"top_values":top_values,"column_facts":null,
        "tables":tables,"keys":keys,"foreign_keys":foreign_keys,"columns":columns}))
}

/// A bound of the column facts as its declared type reads (the facts hold a decimal's coefficient at its scale and a
/// date's days since 1970-01-01); any other type, or a bound that is no integer, as recorded.
fn bound_text(bound: &Value, ty: Option<ColType>) -> Value {
    let Some(raw) = bound.as_str() else { return bound.clone() };
    match (ty, raw.parse::<i128>()) {
        (Some(ColType::Decimal { s, .. }), Ok(coefficient)) => json!(gendb_sqlspec::pg_text::numeric_text(coefficient, s.max(0) as u32)),
        (Some(ColType::Date32), Ok(days)) => json!(date_text(days as i64)),
        _ => bound.clone(),
    }
}

/// `YYYY-MM-DD` of `days` since 1970-01-01 (the proleptic Gregorian calendar; H. Hinnant's civil-from-days).
fn date_text(days: i64) -> String {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (d, m) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    format!("{:04}-{m:02}-{d:02}", yoe + era * 400 + i64::from(m <= 2))
}

/// One column's facts as the profile names them (module documentation), its bounds in its declared type `ty` (the
/// integer range and its density for integer columns only). A format 1 file has no runs: the ascending runs follow
/// exactly from its fraction of non-decreasing pairs (`pairs - ascending pairs + 1`), the value runs are absent.
fn column_view(facts: &ColumnFacts, ty: Option<ColType>) -> Map<String, Value> {
    let values = facts.rows.saturating_sub(facts.nulls);
    let pairs = values.saturating_sub(1);
    let derived = || if values == 0 { 0 } else { pairs - (facts.ascending_pair_fraction * pairs as f64).round() as u64 + 1 };
    let mut view = Map::new();
    view.insert("rows".into(), json!(facts.rows));
    view.insert("nulls".into(), json!(facts.nulls));
    view.insert("distinct_estimate".into(), json!(facts.distinct_estimate));
    view.insert("min".into(), bound_text(&facts.min, ty));
    view.insert("max".into(), bound_text(&facts.max, ty));
    view.insert("sorted".into(), json!(facts.sorted));
    view.insert("ascending_pair_share".into(), json!(facts.ascending_pair_fraction));
    view.insert("ascending_runs".into(), json!(facts.ascending_runs.unwrap_or_else(derived)));
    view.insert("value_runs".into(), json!(facts.value_runs));
    let integer = ty.is_none_or(is_integer);
    view.insert("value_range".into(), if integer { json!(facts.value_range) } else { Value::Null });
    view.insert("range_density".into(), if integer { json!(facts.key_density) } else { Value::Null });
    view.insert("mean_bytes".into(), json!(facts.mean_bytes));
    view.insert("max_bytes".into(), json!(facts.max_bytes));
    view
}

/// Add the column facts `facts` (read from `file`, a capture's `data-facts.json`) to `record`'s columns (module
/// documentation); a column the facts do not hold keeps its top value only.
pub fn with_column_facts(record: &mut Value, facts: &DataFacts, file: &Path) {
    for column in record["columns"].as_array_mut().into_iter().flatten() {
        let ty: Option<ColType> = serde_json::from_value(column["type"].clone()).ok();
        if let Some(found) = facts.columns.iter().find(|f| column["table"] == f.table.as_str() && column["column"] == f.column.as_str())
            && let Some(fields) = column.as_object_mut()
        {
            fields.extend(column_view(found, ty));
        }
    }
    record["column_facts"] = json!({"file":file,"format_version":facts.format_version,
        "meaning":"read from the capture's column facts, computed once at its import: the distinct count is an estimate; minimum and maximum of text are cut to 48 bytes; runs and sortedness are over the non-NULL values in stored row order"});
}

/// The capture's column facts in `file` (`data-facts.json`), when it exists and parses.
pub fn read_column_facts(file: &Path) -> Option<DataFacts> {
    std::fs::read(file).ok().and_then(|bytes| serde_json::from_slice(&bytes).ok())
}

/// The part of `record` a reader is shown: its tables, keys and foreign keys, the columns named by `columns` (`(table,
/// column)`; none when empty), what was left out, and the record's file.
pub fn view(record: &Value, file: &Path, columns: &[(String, String)]) -> Value {
    let shown: Vec<Value> = record["columns"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|c| columns.iter().any(|(t, n)| c["table"] == t.as_str() && c["column"] == n.as_str()))
        .cloned()
        .collect();
    json!({"file":file,"dataset":record["dataset"],"tables":record["tables"],"keys":record["keys"],"foreign_keys":record["foreign_keys"],"columns":shown,
        "top_values":record["top_values"],"column_facts":record["column_facts"]})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload_folder::data::constraints::Declaration;
    use crate::workload_folder::schema;

    /// Children per parent over every parent row: the parents without a child count 0; the median of an even count is
    /// the mean of the two middle values; no parent row gives no value.
    #[test]
    fn children_per_parent_counts_every_parent_row() {
        assert_eq!(children_per_parent(2, &[(3, 1), (4, 1)]), json!({"min":0,"median":1.5,"max":4}));
        assert_eq!(children_per_parent(0, &[(1, 3), (7, 1)]), json!({"min":1,"median":1.0,"max":7}));
        assert_eq!(children_per_parent(0, &[]), json!({"min":null,"median":null,"max":null}));
    }

    /// A format 1 column fact has no runs: the ascending runs follow from its fraction, the value runs stay absent; a
    /// format 2 fact keeps its own.
    #[test]
    fn column_facts_of_format_one_derive_the_ascending_runs() {
        let facts: ColumnFacts = serde_json::from_value(json!({"table":"t","column":"c","ordinal":0,"native":"i64","rows":11,"nulls":1,"min":"1","max":"9",
            "distinct_estimate":5,"sorted":"unsorted","ascending_pair_fraction":(7.0f64 / 9.0),"value_range":"9","key_density":0.556})).unwrap();
        let view = column_view(&facts, Some(ColType::I64));
        assert_eq!((view["ascending_runs"].as_u64(), view["value_runs"].is_null()), (Some(3), true), "9 pairs, 7 non-decreasing: 2 decreases");
        assert_eq!((view["min"].clone(), view["range_density"].is_null()), (json!("1"), false));
        // A decimal's bounds are its coefficients at its scale, a date's its days: shown in the declared type; no
        // integer range for them.
        let decimal = column_view(&facts, Some(ColType::Decimal { p: 15, s: 2 }));
        assert_eq!((decimal["min"].clone(), decimal["max"].clone(), decimal["value_range"].is_null()), (json!("0.01"), json!("0.09"), true));
        assert_eq!(column_view(&facts, Some(ColType::Date32))["max"], json!("1970-01-10"));
        assert_eq!((date_text(0), date_text(8_035), date_text(-1)), ("1970-01-01".to_string(), "1992-01-01".to_string(), "1969-12-31".to_string()));
        let newer: ColumnFacts = serde_json::from_value(json!({"table":"t","column":"c","ordinal":0,"native":"i64","rows":4,"nulls":0,"min":"1","max":"9",
            "distinct_estimate":3,"sorted":"unsorted","ascending_pair_fraction":0.5,"ascending_runs":2,"value_runs":3})).unwrap();
        assert_eq!((column_view(&newer, None)["ascending_runs"].as_u64(), column_view(&newer, None)["value_runs"].as_u64()), (Some(2), Some(3)));
    }

    /// The tiny dataset of [`the_profile_counts_keys_foreign_keys_ties_and_runs`]: a parent table `p` (key `k` in the
    /// stored order 10, 30, 20, 40; `g` with two values tied for the top) and a child table `c` (unique key `(pk, line)`, foreign
    /// key `pk -> p.k`; one row with a NULL key; parent 10's child rows in two blocks; parents 20 and 40 without a child).
    fn tiny(root: &Path) -> (Schema, Declared, BTreeMap<String, Vec<FileFacts>>) {
        use arrow::array::{ArrayRef, Int32Array, Int64Array, StringArray};
        use arrow::datatypes::{DataType, Field, Schema as ArrowSchema};
        use arrow::record_batch::RecordBatch;
        use std::sync::Arc;
        let write = |path: &Path, fields: Vec<Field>, columns: Vec<ArrayRef>| {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            let batch = RecordBatch::try_new(Arc::new(ArrowSchema::new(fields)), columns).unwrap();
            let mut writer = parquet::arrow::ArrowWriter::try_new(std::fs::File::create(path).unwrap(), batch.schema(), None).unwrap();
            writer.write(&batch).unwrap();
            writer.close().unwrap();
        };
        let schema = schema::parse("CREATE TABLE p (\n    k bigint NOT NULL,\n    g text NOT NULL\n);\nCREATE TABLE c (\n    pk bigint,\n    line integer NOT NULL,\n    v integer NOT NULL\n);\n\
            ALTER TABLE p ADD PRIMARY KEY (k);\nALTER TABLE c ADD UNIQUE (pk, line);\nALTER TABLE c ADD FOREIGN KEY (pk) REFERENCES p (k);\n").unwrap();
        write(&root.join("p.parquet"), vec![Field::new("k", DataType::Int64, false), Field::new("g", DataType::Utf8, false)],
            vec![Arc::new(Int64Array::from(vec![10, 30, 20, 40])), Arc::new(StringArray::from(vec!["a", "b", "b", "a"]))]);
        // Second file of c: the rows continue in file order (row positions from the footers).
        let c = |pk: Vec<Option<i64>>, line: Vec<i32>, v: Vec<i32>| -> Vec<ArrayRef> { vec![Arc::new(Int64Array::from(pk)), Arc::new(Int32Array::from(line)), Arc::new(Int32Array::from(v))] };
        let fields = || vec![Field::new("pk", DataType::Int64, true), Field::new("line", DataType::Int32, false), Field::new("v", DataType::Int32, false)];
        write(&root.join("c/part-0.parquet"), fields(), c(vec![Some(10), Some(10), Some(30), Some(10)], vec![1, 2, 1, 3], vec![5, 5, 7, 5]));
        write(&root.join("c/part-1.parquet"), fields(), c(vec![None, Some(30), Some(30), Some(30)], vec![1, 2, 3, 4], vec![9, 7, 7, 7]));
        let key = |table, columns: Vec<usize>, primary| Declaration { index: 0, table, sql: String::new(), kind: Kind::Key { primary, columns, nulls_distinct: true } };
        let declared = Declared { declarations: vec![key(0, vec![0], true), key(1, vec![0, 1], false),
            Declaration { index: 2, table: 1, sql: String::new(), kind: Kind::ForeignKey { columns: vec![0], table: 0, ref_columns: vec![0], match_full: false } }] };
        let locations = BTreeMap::from([("p".to_string(), vec![root.join("p.parquet")]), ("c".to_string(), vec![root.join("c/part-0.parquet"), root.join("c/part-1.parquet")])]);
        let files = FileFacts::of_dataset(&schema.dataset(&locations)).unwrap();
        (schema, declared, files)
    }

    /// Every part of the profile on a dataset with a known answer: table sizes; a key out of key order (one decrease)
    /// and its exact range density; a composite key whose NULL row is left out; a foreign key with a NULL key row, two
    /// parents without a child, one parent with the most child rows, and one parent's child rows in two blocks; each
    /// column's top value share (the top value counted exactly); the column facts added from a capture's facts; the
    /// identity a later run reuses it by.
    #[test]
    #[ignore = "runs the DuckDB helper (the frontend's Python with duckdb 1.5.6 and pyarrow, for example through PYTHONPATH); -- --ignored"]
    fn the_profile_counts_keys_foreign_keys_ties_and_runs() {
        let root = crate::controller::test_support::scratch_root("data-profile");
        let (schema, declared, files) = tiny(&root.join("data"));
        let helper = DuckdbHelper::from_environment(None).unwrap();
        let inputs = ProfileInputs { dataset: "tiny", schema: &schema, declared: &declared, files: &files, top_values: TopValues::Computed };
        let mut profile = compute(&inputs, &helper, &root.join("work")).unwrap();
        assert!(!root.join("work").exists(), "the job's directory is removed");
        assert_eq!(profile["tables"], json!([{"table":"p","rows":4,"rows_over_largest":0.5},{"table":"c","rows":8,"rows_over_largest":1.0}]));
        let keys = &profile["keys"];
        assert_eq!((keys[0]["rows"].as_u64(), keys[0]["rows_in_key_order"].as_bool(), keys[0]["ascending_runs"].as_u64()), (Some(4), Some(false), Some(2)), "{keys}");
        assert!((keys[0]["range_density"].as_f64().unwrap() - 4.0 / 31.0).abs() < 1e-12 && (keys[0]["ascending_pair_share"].as_f64().unwrap() - 2.0 / 3.0).abs() < 1e-12, "{keys}");
        assert_eq!((keys[1]["columns"].clone(), keys[1]["rows"].as_u64(), keys[1]["ascending_runs"].as_u64(), keys[1]["range_density"].is_null()), (json!(["pk", "line"]), Some(7), Some(2), true),
            "the NULL key row is left out; one decrease; no density for two columns: {keys}");
        let fk = &profile["foreign_keys"][0];
        assert_eq!(fk["children_per_parent"], json!({"min":0,"median":1.5,"max":4}), "{fk}");
        for (field, expected) in [("rows_ratio", 2.0), ("null_share", 1.0 / 8.0), ("parents_without_child_share", 0.5), ("top_parent_share", 4.0 / 7.0), ("value_runs_over_distinct", 2.0)] {
            assert!((fk[field].as_f64().unwrap() - expected).abs() < 1e-12, "{field}: {fk}");
        }
        assert_eq!((fk["parents_named"].as_u64(), fk["child"].as_str(), fk["parent"].as_str()), (Some(2), Some("c"), Some("p")));
        let top = |table: &str, column: &str| profile["columns"].as_array().unwrap().iter().find(|c| c["table"] == table && c["column"] == column).unwrap()["top_value_share"].as_f64().unwrap();
        assert_eq!((top("p", "g"), top("c", "v"), top("c", "line"), top("c", "pk")), (0.5, 0.5, 0.375, 0.5), "a tie at the top has one share; a NULL holds no value");
        // A capture's column facts join the columns; the identity is the files' and the choice of top values.
        let facts: DataFacts = serde_json::from_value(json!({"format_version":2,"columns":[{"table":"c","column":"v","ordinal":2,"native":"i32","rows":8,"nulls":0,"min":"5","max":"9",
            "distinct_estimate":3,"sorted":"unsorted","ascending_pair_fraction":0.714,"ascending_runs":3,"value_runs":5}]})).unwrap();
        with_column_facts(&mut profile, &facts, Path::new("/capture/data-facts.json"));
        let shown = view(&profile, Path::new("/p.json"), &[("c".into(), "v".into())]);
        assert_eq!((shown["columns"].as_array().map(Vec::len), shown["columns"][0]["value_runs"].as_u64(), shown["columns"][0]["top_value_share"].as_f64()), (Some(1), Some(5), Some(0.5)), "{shown}");
        assert!(reusable(&profile, &identity(&files), TopValues::Computed) && !reusable(&profile, &identity(&files), TopValues::Omitted("cost")));
        let mut moved = files.clone();
        moved.get_mut("p").unwrap()[0].rows += 1;
        assert!(!reusable(&profile, &identity(&moved), TopValues::Computed), "another footer row count is another dataset");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
