//! The saved DuckDB and Umbra baselines of a dataset (`targets.json`): per template, binding and worker count each
//! engine's hot median and their answer agreement, read exactly from the saved decimal text; the faster baseline of a
//! cell and of a total ([`target_of`]). Written by GenDB's baselines helpers (`baselines/duckdb_baselines.py`,
//! `umbra_baselines.py`) for a workload folder's scale and for a case (`workload_folder::case::admission`).
//!
//! Units: whole nanoseconds (`_ns`). Saved millisecond values are converted exactly from their decimal text (at most 6
//! fractional digits). Nothing here is a measurement: these are saved records, not rerun.

use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

/// A saved record, or a total over it, that cannot be read as needed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TotalsError(pub String);

impl fmt::Display for TotalsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for TotalsError {}

/// The saved baseline medians of one template, binding and worker count.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BaselineCell {
    pub duckdb_ns: u64,
    /// Umbra's median; `None` when Umbra did not time this statement (`umbra_ms` absent: a statement measured on DuckDB
    /// alone). DuckDB is always measured.
    pub umbra_ns: Option<u64>,
    /// DuckDB/Umbra agreement of their answers (`exact-order`, `order-only`, `decimal-scale`; baselines README), or what
    /// the saved answer is when only DuckDB ran (`duckdb_only`).
    pub agreement: String,
}

impl BaselineCell {
    /// The faster measured baseline's median.
    pub fn faster_ns(&self) -> u64 {
        self.umbra_ns.map_or(self.duckdb_ns, |u| u.min(self.duckdb_ns))
    }
}

/// The faster baseline total and its engine from DuckDB's total and Umbra's (`None`: Umbra did not time every template,
/// so its total is not comparable and DuckDB's is the target).
pub fn target_of(duckdb_ns: u64, umbra_ns: Option<u64>) -> (u64, &'static str) {
    match umbra_ns {
        Some(umbra) if umbra <= duckdb_ns => (umbra, "umbra"),
        _ => (duckdb_ns, "duckdb"),
    }
}

/// The saved baselines: `(template, binding, workers)` -> cell.
#[derive(Clone, Debug, Default)]
pub struct Baselines {
    cells: BTreeMap<(String, String, usize), BaselineCell>,
}

impl Baselines {
    /// Read `targets.json` (`{template: {binding: {workers: {duckdb_ms, umbra_ms, target_ms, agreement}}}}`; `umbra_ms`
    /// absent or null where Umbra did not time the statement; the DuckDB helper's `baseline_setting` text is not a template).
    pub fn read(path: &Path) -> Result<Self, TotalsError> {
        let text = std::fs::read_to_string(path).map_err(|e| TotalsError(format!("{}: {e}", path.display())))?;
        Self::from_targets_json(&text).map_err(|e| TotalsError(format!("{}: {e}", path.display())))
    }

    pub fn from_targets_json(text: &str) -> Result<Self, TotalsError> {
        let root: Value = serde_json::from_str(text).map_err(|e| TotalsError(format!("not JSON: {e}")))?;
        let mut cells = BTreeMap::new();
        for (template, bindings) in object(&root, "targets")?.iter().filter(|(key, _)| key.as_str() != "baseline_setting") {
            for (binding, by_workers) in object(bindings, template)? {
                for (workers, cell) in object(by_workers, binding)? {
                    let at = format!("{template}/{binding}/{workers}");
                    let workers: usize = workers.parse().map_err(|_| TotalsError(format!("{at}: worker count is not a number")))?;
                    let agreement = cell["agreement"].as_str().ok_or_else(|| TotalsError(format!("{at}: agreement missing")))?.to_string();
                    let umbra_ns = if cell.get("umbra_ms").is_none_or(Value::is_null) { None } else { Some(ms_field(cell, "umbra_ms", &at)?) };
                    let cell = BaselineCell { duckdb_ns: ms_field(cell, "duckdb_ms", &at)?, umbra_ns, agreement };
                    cells.insert((template.clone(), binding.clone(), workers), cell);
                }
            }
        }
        Ok(Self { cells })
    }

    pub fn cell(&self, template: &str, binding: &str, workers: usize) -> Option<&BaselineCell> {
        self.cells.get(&(template.to_string(), binding.to_string(), workers))
    }

    /// Number of (template, binding, workers) cells.
    pub fn cell_count(&self) -> usize {
        self.cells.len()
    }

    /// Every template with a baseline cell, in name order.
    pub fn templates(&self) -> BTreeSet<&str> {
        self.cells.keys().map(|(t, _, _)| t.as_str()).collect()
    }

    /// The cells of `templates` at `binding` and each worker count of `workers` that have no baseline, as
    /// `(template, workers)` in the order given: empty when every such cell can be scored (`evaluation::score`).
    pub fn missing_cells<'t>(&self, templates: impl IntoIterator<Item = &'t str>, binding: &str, workers: &[usize]) -> Vec<(&'t str, usize)> {
        templates.into_iter().flat_map(|t| workers.iter().filter(move |&&w| self.cell(t, binding, w).is_none()).map(move |&w| (t, w))).collect()
    }

    /// The baseline totals of one binding and worker count over `templates`: (DuckDB, Umbra), Umbra's `None` unless it
    /// timed every one of them. A missing cell is an error (every saved baseline cell exists: 198/198 in the baselines
    /// README).
    pub fn totals(&self, templates: &BTreeSet<&str>, binding: &str, workers: usize) -> Result<(u64, Option<u64>), TotalsError> {
        let (mut duckdb, mut umbra) = (0u64, Some(0u64));
        for template in templates {
            let cell = self.cell(template, binding, workers).ok_or_else(|| TotalsError(format!("no baseline cell {template}/{binding}/{workers}")))?;
            duckdb += cell.duckdb_ns;
            umbra = umbra.zip(cell.umbra_ns).map(|(total, cell)| total + cell);
        }
        Ok((duckdb, umbra))
    }
}

fn object<'a>(value: &'a Value, at: &str) -> Result<&'a serde_json::Map<String, Value>, TotalsError> {
    value.as_object().ok_or_else(|| TotalsError(format!("{at}: not an object")))
}

fn ms_field(cell: &Value, field: &str, at: &str) -> Result<u64, TotalsError> {
    let number = cell.get(field).filter(|v| v.is_number()).ok_or_else(|| TotalsError(format!("{at}: {field} missing")))?;
    ms_text_to_ns(&number.to_string()).map_err(|e| TotalsError(format!("{at}: {field}: {e}")))
}

/// Exact conversion of a recorded millisecond value (decimal text, at most 6 fractional digits, no exponent, not
/// negative) to whole nanoseconds.
pub fn ms_text_to_ns(text: &str) -> Result<u64, TotalsError> {
    let refuse = || TotalsError(format!("{text} is not a non-negative millisecond value with at most 6 fractional digits"));
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let digits = |s: &str| s.bytes().all(|b| b.is_ascii_digit());
    if whole.is_empty() || !digits(whole) || !digits(fraction) || fraction.len() > 6 {
        return Err(refuse());
    }
    let whole: u64 = whole.parse().map_err(|_| refuse())?;
    let fraction: u64 = if fraction.is_empty() { 0 } else { format!("{fraction:0<6}").parse().map_err(|_| refuse())? };
    whole.checked_mul(1_000_000).and_then(|ns| ns.checked_add(fraction)).ok_or_else(refuse)
}

#[cfg(test)]
mod tests {
    use super::*;

    const TARGETS: &str = r#"{
        "Q01": {"v0": {"1": {"duckdb_ms": 10.5, "umbra_ms": 8.25, "target_ms": 8.25, "agreement": "exact-order"},
                       "32": {"duckdb_ms": 2, "umbra_ms": 3, "target_ms": 2, "agreement": "exact-order"}}},
        "Q08": {"v0": {"1": {"duckdb_ms": 20.000001, "umbra_ms": 4, "target_ms": 4, "agreement": "decimal-scale"},
                       "32": {"duckdb_ms": 1, "umbra_ms": 1, "target_ms": 1, "agreement": "decimal-scale"}}}
    }"#;

    #[test]
    fn milliseconds_convert_exactly() {
        assert_eq!(ms_text_to_ns("21010.746").unwrap(), 21_010_746_000);
        assert_eq!(ms_text_to_ns("781.569993").unwrap(), 781_569_993);
        assert_eq!(ms_text_to_ns("2").unwrap(), 2_000_000);
        for bad in ["1.0000001", "-1", "1e3", "", ".5", "1.2.3"] {
            assert!(ms_text_to_ns(bad).is_err(), "{bad}");
        }
    }

    /// The cells without a baseline, in the order of the templates and worker counts given: none when every cell has
    /// one; a worker count, a binding or a template the baselines do not have.
    #[test]
    fn missing_cells_names_every_cell_without_a_baseline() {
        let baselines = Baselines::from_targets_json(TARGETS).unwrap();
        assert!(baselines.missing_cells(["Q01", "Q08"], "v0", &[1, 32]).is_empty());
        assert_eq!(baselines.missing_cells(["Q08", "Q01"], "v0", &[1, 64]), [("Q08", 64), ("Q01", 64)]);
        assert_eq!(baselines.missing_cells(["Q01"], "v1", &[1]), [("Q01", 1)]);
        assert_eq!(baselines.missing_cells(["Q01", "Q99"], "v0", &[32]), [("Q99", 32)]);
        assert_eq!(Baselines::default().missing_cells(["Q01"], "v0", &[1, 32]), [("Q01", 1), ("Q01", 32)]);
    }

    /// A statement timed on DuckDB alone (`umbra_ms` absent or null): its cell has no Umbra median and DuckDB is its
    /// faster baseline; Umbra's total over a set with such a statement does not exist, so DuckDB's is the target; a set
    /// where Umbra timed every template keeps both.
    #[test]
    fn a_statement_timed_on_duckdb_alone() {
        let text = r#"{
            "Q01": {"v0": {"1": {"duckdb_ms": 10, "umbra_ms": 8, "target_ms": 8, "agreement": "exact-order"}}},
            "U07": {"v0": {"1": {"duckdb_ms": 5, "target_ms": 5, "agreement": "duckdb_only"}}},
            "U12": {"v0": {"1": {"duckdb_ms": 2.5, "umbra_ms": null, "target_ms": 2.5, "agreement": "duckdb_only"}}}
        }"#;
        let baselines = Baselines::from_targets_json(text).unwrap();
        let u07 = baselines.cell("U07", "v0", 1).unwrap();
        assert_eq!((u07.duckdb_ns, u07.umbra_ns, u07.faster_ns()), (5_000_000, None, 5_000_000));
        assert_eq!(baselines.cell("U12", "v0", 1).unwrap().umbra_ns, None, "null is absent");
        assert_eq!(baselines.cell("Q01", "v0", 1).unwrap().faster_ns(), 8_000_000);
        assert_eq!(baselines.totals(&baselines.templates(), "v0", 1).unwrap(), (17_500_000, None));
        assert_eq!(baselines.totals(&BTreeSet::from(["Q01"]), "v0", 1).unwrap(), (10_000_000, Some(8_000_000)));
        assert_eq!(target_of(17_500_000, None), (17_500_000, "duckdb"));
        assert_eq!((target_of(10, Some(8)), target_of(10, Some(12))), ((8, "umbra"), (10, "duckdb")));
        assert!(Baselines::from_targets_json(r#"{"U07": {"v0": {"1": {"duckdb_ms": 5, "umbra_ms": "x", "agreement": "duckdb_only"}}}}"#).is_err(), "a present Umbra time is a number");
    }
}
