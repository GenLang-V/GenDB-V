//! The tables of a data profile (`workload_folder::data::data_profile::view`), shared by CURRENT FACTS (Data profile:
//! the given data) and the `case_build` summary (a case beside the given data, `tools::summary`): its tables, unique
//! keys and foreign keys, and its columns when the view has them. With `beside` (the given data's profile), every value
//! of a row is followed by the given data's value of the same row (`value / given`; children per parent as `(given
//! ..)`); a row the given data lacks shows `-` there.
//!
//! Display only: every value is the record's, in a short form ([`fact`]); nothing is judged.

use super::format::{Align, number, plain, table};
use serde_json::Value;

/// A recorded fact in a short form: an integer as it is, a fraction with 4 significant digits (very small or large ones
/// in exponent form), text as it is, `-` when not recorded.
pub fn fact(value: &Value) -> String {
    match value {
        Value::Number(n) if n.is_u64() || n.is_i64() => n.to_string(),
        Value::Number(_) => {
            let v = number(value).unwrap_or(0.0);
            if v == 0.0 {
                "0".into()
            } else if v.abs() >= 1e-3 && v.abs() < 1e7 {
                let text = format!("{:.*}", (3 - v.abs().log10().floor() as i32).max(0) as usize, v);
                if text.contains('.') { text.trim_end_matches('0').trim_end_matches('.').to_string() } else { text }
            } else {
                format!("{v:.3e}")
            }
        }
        Value::Bool(true) => "yes".into(),
        Value::Bool(false) => "no".into(),
        other => plain(other),
    }
}

/// `value`, followed by the other profile's when there is one (`value / other`).
fn pair(value: &Value, beside: Option<&Value>) -> String {
    match beside {
        None => fact(value),
        Some(other) => format!("{} / {}", fact(value), fact(other)),
    }
}

/// The rows of `part` (a list of the profile), each with the same row of the other profile (matched by `key`).
fn rows<'a>(profile: &'a Value, beside: Option<&'a Value>, part: &str, key: impl Fn(&Value) -> String) -> Vec<(&'a Value, Option<&'a Value>)> {
    profile[part]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            let other = beside.map(|b| b[part].as_array().into_iter().flatten().find(|o| key(o) == key(row)).unwrap_or(&Value::Null));
            (row, other)
        })
        .collect()
}

/// A list of names (`["a", "b"]`) as `a, b`.
fn names(list: &Value) -> String {
    list.as_array().map_or_else(|| plain(list), |names| names.iter().map(plain).collect::<Vec<_>>().join(", "))
}

/// The part of a profile view about `read` (table names; the whole view when empty): those tables and their unique
/// keys and columns, and the foreign keys between two of them (as CURRENT FACTS, Data profile shows them).
pub fn of_tables(profile: &Value, read: &[String]) -> Value {
    if read.is_empty() {
        return profile.clone();
    }
    let reads = |table: &Value| read.contains(&plain(table));
    let kept = |part: &str, keep: &dyn Fn(&Value) -> bool| Value::Array(profile[part].as_array().into_iter().flatten().filter(|row| keep(row)).cloned().collect());
    let mut view = profile.clone();
    view["tables"] = kept("tables", &|row| reads(&row["table"]));
    view["keys"] = kept("keys", &|row| reads(&row["table"]));
    view["foreign_keys"] = kept("foreign_keys", &|row| reads(&row["child"]) && reads(&row["parent"]));
    view["columns"] = kept("columns", &|row| reads(&row["table"]));
    view
}

/// The profile's tables, unique keys, foreign keys and (when it has any) columns as Markdown tables, each under a short
/// heading line (module documentation).
pub fn tables(profile: &Value, beside: Option<&Value>) -> Vec<String> {
    tables_with_columns_heading(profile, beside, "Columns:")
}

/// Whether a column of the profile (or of `beside`) has a recorded count of value runs; a table without one leaves the
/// column out.
pub fn shows_value_runs(profile: &Value) -> bool {
    profile["columns"].as_array().into_iter().flatten().any(|c| !c["value_runs"].is_null())
}

/// [`tables`] with `columns_heading` above the columns' table.
pub fn tables_with_columns_heading(profile: &Value, beside: Option<&Value>, columns_heading: &str) -> Vec<String> {
    let mut lines = vec![];
    let mut add = |heading: &str, header: &[(&str, Align)], body: Vec<Vec<String>>| {
        if !body.is_empty() {
            if !lines.is_empty() {
                lines.push(String::new());
            }
            lines.push(heading.to_string());
            lines.push(String::new());
            lines.extend(table(header, &body));
        }
    };
    let at = |row: &Value, other: Option<&Value>, field: &str| pair(&row[field], other.map(|o| &o[field]));
    let tables = rows(profile, beside, "tables", |r| plain(&r["table"]));
    add("Tables:", &[("Table", Align::Left), ("Rows", Align::Right), ("Rows over the largest", Align::Right)],
        tables.iter().map(|(r, o)| vec![plain(&r["table"]), at(r, *o, "rows"), at(r, *o, "rows_over_largest")]).collect());
    let keys = rows(profile, beside, "keys", |r| format!("{}({})", plain(&r["table"]), names(&r["columns"])));
    add("Unique keys:", &[("Table", Align::Left), ("Columns", Align::Left), ("Rows", Align::Right), ("Range density", Align::Right), ("In key order", Align::Left), ("Ascending runs", Align::Right)],
        keys.iter().map(|(r, o)| vec![plain(&r["table"]), names(&r["columns"]), at(r, *o, "rows"), at(r, *o, "range_density"), at(r, *o, "rows_in_key_order"), at(r, *o, "ascending_runs")]).collect());
    let foreign = rows(profile, beside, "foreign_keys", |r| format!("{}({})->{}", plain(&r["child"]), names(&r["columns"]), plain(&r["parent"])));
    let per_parent = |r: &Value| {
        let c = &r["children_per_parent"];
        format!("{} / {} / {}", fact(&c["min"]), fact(&c["median"]), fact(&c["max"]))
    };
    add("Foreign keys:", &[("Child", Align::Left), ("Columns", Align::Left), ("Parent", Align::Left), ("Child rows per parent row", Align::Right),
        ("Children per parent (min / median / max)", Align::Right), ("Parents without a child", Align::Right), ("Top parent's share", Align::Right), ("Runs per named parent", Align::Right)],
        foreign.iter().map(|(r, o)| {
            let children = match o {
                Some(other) => format!("{} (given {})", per_parent(r), per_parent(other)),
                None => per_parent(r),
            };
            vec![plain(&r["child"]), names(&r["columns"]), plain(&r["parent"]), at(r, *o, "rows_ratio"), children, at(r, *o, "parents_without_child_share"),
                at(r, *o, "top_parent_share"), at(r, *o, "value_runs_over_distinct")]
        }).collect());
    let columns = rows(profile, beside, "columns", |r| format!("{}.{}", plain(&r["table"]), plain(&r["column"])));
    let value_runs = shows_value_runs(profile) || beside.is_some_and(shows_value_runs);
    let mut header = vec![("Table", Align::Left), ("Column", Align::Left), ("NULLs", Align::Right), ("Distinct (estimate)", Align::Right), ("Min", Align::Left), ("Max", Align::Left),
        ("Top value share", Align::Right), ("Sorted", Align::Left), ("Ascending runs", Align::Right)];
    if value_runs {
        header.push(("Value runs", Align::Right));
    }
    add(columns_heading, &header,
        columns.iter().map(|(r, o)| {
            let mut row = vec![plain(&r["table"]), plain(&r["column"]), at(r, *o, "nulls"), at(r, *o, "distinct_estimate"), at(r, *o, "min"), at(r, *o, "max"),
                at(r, *o, "top_value_share"), at(r, *o, "sorted"), at(r, *o, "ascending_runs")];
            if value_runs {
                row.push(at(r, *o, "value_runs"));
            }
            row
        }).collect());
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// Facts keep integers whole and fractions short; a case's table shows each value beside the given data's.
    #[test]
    fn a_profile_reads_as_tables_with_the_given_data_beside() {
        assert_eq!([fact(&json!(150000000)), fact(&json!(0.25)), fact(&json!(1.0)), fact(&json!(4.0 / 31.0)), fact(&json!(1.17e-8)), fact(&json!(true)), fact(&Value::Null)],
            ["150000000", "0.25", "1", "0.129", "1.170e-8", "yes", "-"]);
        let profile = |max: u64, runs: f64| json!({"tables":[{"table":"c","rows":8,"rows_over_largest":1.0}],"keys":[],
            "foreign_keys":[{"child":"c","columns":["pk"],"parent":"p","rows_ratio":2.0,"children_per_parent":{"min":0,"median":1.5,"max":max},"parents_without_child_share":0.5,
                "top_parent_share":0.5,"value_runs_over_distinct":runs}],"columns":[]});
        let text = tables(&profile(4, 2.0), Some(&profile(7, 1.0))).join("\n");
        assert_eq!(text, "Tables:\n\n| Table | Rows | Rows over the largest |\n|---|---:|---:|\n| c | 8 / 8 | 1 / 1 |\n\nForeign keys:\n\n\
| Child | Columns | Parent | Child rows per parent row | Children per parent (min / median / max) | Parents without a child | Top parent's share | Runs per named parent |\n\
|---|---|---|---:|---:|---:|---:|---:|\n| c | pk | p | 2 / 2 | 0 / 1.5 / 4 (given 0 / 1.5 / 7) | 0.5 / 0.5 | 0.5 / 0.5 | 2 / 1 |");
    }
}
