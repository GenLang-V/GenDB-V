//! The recipe of a data variant: a small JSON file, data only, that lists the transformations in order with their
//! parameters and seeds (ids V1 to V4). The same recipe on the same input gives the
//! same bytes. Unknown fields are refused.
//!
//! ```json
//! {"format": "gendb.data_variant_recipe.v1",
//!  "steps": [{"kind": "row_order", "seed": 1},
//!            {"kind": "delete_and_append", "delete": 0.05, "append": 0.05, "seed": 2},
//!            {"kind": "key_remap", "form": "sparse", "factor": 1000, "offset": 7},
//!            {"kind": "key_remap", "form": "permuted", "seed": 3, "columns": ["orders.o_orderkey"]},
//!            {"kind": "other_scale", "fraction": 0.1, "seed": 4}]}
//! ```
//!
//! - `row_order` (V1) `seed`: every table's rows in a new order.
//! - `delete_and_append` (V2) `delete`, `append` (shares of rows, 0 to 1), `seed`.
//! - `key_remap` (V3) `form`: `sparse` with `factor` (an integer, at least 1) and optional `offset` (an integer,
//!   default 0), `k -> k * factor + offset`; or `permuted` with `seed`, a random bijection of the domain's values.
//!   Optional `columns` (`table.column`): only the key domains of these columns (default: every domain).
//! - `other_scale` (V4) `fraction` (above 0, at most 1), `seed`.

use crate::workload_folder::FolderError;
use serde::{Deserialize, Serialize};

/// The recipe's format.
pub const FORMAT: &str = "gendb.data_variant_recipe.v1";

/// A recipe, checked.
#[derive(Clone, Debug, PartialEq)]
pub struct Recipe {
    pub steps: Vec<Step>,
}

/// One transformation and its parameters.
#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Step {
    RowOrder { seed: u64 },
    DeleteAndAppend { delete: f64, append: f64, seed: u64 },
    KeyRemap {
        #[serde(flatten)]
        map: KeyMap,
        #[serde(skip_serializing_if = "Option::is_none")]
        columns: Option<Vec<String>>,
    },
    OtherScale { fraction: f64, seed: u64 },
}

/// The injective map of a key remap.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "form", rename_all = "snake_case")]
pub enum KeyMap {
    /// Order preserving: `k -> k * factor + offset`.
    Sparse { factor: u64, offset: i64 },
    /// A random bijection of the domain's values.
    Permuted { seed: u64 },
}

/// The written `form` of a key remap.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
enum RemapForm {
    Sparse,
    Permuted,
}

/// A recipe as written. Steps are read as one flat record and checked per kind ([`Recipe::parse`]): serde's tagged
/// enums buffer their fields, and `serde_json`'s `arbitrary_precision` (on in this workspace) then refuses numbers.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenRecipe {
    format: String,
    steps: Vec<WrittenStep>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WrittenStep {
    kind: String,
    seed: Option<u64>,
    delete: Option<f64>,
    append: Option<f64>,
    form: Option<RemapForm>,
    factor: Option<u64>,
    offset: Option<i64>,
    columns: Option<Vec<String>>,
    fraction: Option<f64>,
}

impl WrittenStep {
    /// The names of the parameters it gives.
    fn given(&self) -> Vec<&'static str> {
        let fields = [
            ("seed", self.seed.is_some()),
            ("delete", self.delete.is_some()),
            ("append", self.append.is_some()),
            ("form", self.form.is_some()),
            ("factor", self.factor.is_some()),
            ("offset", self.offset.is_some()),
            ("columns", self.columns.is_some()),
            ("fraction", self.fraction.is_some()),
        ];
        fields.into_iter().filter(|(_, given)| *given).map(|(name, _)| name).collect()
    }
}

impl Step {
    /// The design's id of the transformation.
    pub fn id(&self) -> &'static str {
        match self {
            Step::RowOrder { .. } => "V1",
            Step::DeleteAndAppend { .. } => "V2",
            Step::KeyRemap { .. } => "V3",
            Step::OtherScale { .. } => "V4",
        }
    }
}

impl Recipe {
    /// Read and check a recipe text: the format, at least one step, every kind with exactly its own parameters, each
    /// in its range. Refusals are `variant_recipe_invalid`.
    pub fn parse(text: &str) -> Result<Recipe, FolderError> {
        let invalid = |detail: String| FolderError::new("variant_recipe_invalid", detail);
        let written: WrittenRecipe = serde_json::from_str(text).map_err(|e| invalid(e.to_string()))?;
        if written.format != FORMAT {
            return Err(invalid(format!("format {:?}: write \"format\": \"{FORMAT}\"", written.format)));
        }
        if written.steps.is_empty() {
            return Err(invalid("steps is empty: list at least one transformation".into()));
        }
        let mut steps = vec![];
        for (i, w) in written.steps.into_iter().enumerate() {
            let at = |what: String| invalid(format!("steps[{i}] ({}): {what}", w.kind));
            let (required, optional): (&[&str], &[&str]) = match (w.kind.as_str(), w.form) {
                ("row_order", _) => (&["seed"], &[]),
                ("delete_and_append", _) => (&["delete", "append", "seed"], &[]),
                ("key_remap", Some(RemapForm::Sparse)) => (&["form", "factor"], &["offset", "columns"]),
                ("key_remap", Some(RemapForm::Permuted)) => (&["form", "seed"], &["columns"]),
                ("key_remap", None) => return Err(at("needs form: sparse or permuted".into())),
                ("other_scale", _) => (&["fraction", "seed"], &[]),
                (kind, _) => return Err(at(format!("unknown kind {kind:?}: row_order, delete_and_append, key_remap or other_scale"))),
            };
            let given = w.given();
            if let Some(missing) = required.iter().find(|r| !given.contains(r)) {
                return Err(at(format!("{missing} is required")));
            }
            if let Some(extra) = given.iter().find(|g| !required.contains(g) && !optional.contains(g)) {
                return Err(at(format!("{extra} is not a parameter of this kind (it takes {})", [required, optional].concat().join(", "))));
            }
            let share = |name: &str, value: f64, zero_allowed: bool| {
                let ok = value.is_finite() && value <= 1.0 && (value > 0.0 || (zero_allowed && value == 0.0));
                if ok { Ok(value) } else { Err(at(format!("{name} {value}: a share {} 0 and at most 1", if zero_allowed { "at least" } else { "above" }))) }
            };
            let seed = w.seed.unwrap_or(0);
            steps.push(match w.kind.as_str() {
                "row_order" => Step::RowOrder { seed },
                "delete_and_append" => Step::DeleteAndAppend { delete: share("delete", w.delete.unwrap_or(0.0), true)?, append: share("append", w.append.unwrap_or(0.0), true)?, seed },
                "other_scale" => Step::OtherScale { fraction: share("fraction", w.fraction.unwrap_or(0.0), false)?, seed },
                _ => {
                    let factor = w.factor.unwrap_or(1);
                    if factor == 0 {
                        return Err(at("factor 0: an integer of at least 1".into()));
                    }
                    if let Some(columns) = &w.columns
                        && (columns.is_empty() || columns.iter().any(|c| c.split_once('.').is_none()))
                    {
                        return Err(at("columns lists table.column names (omit it for every key domain)".into()));
                    }
                    let map = match w.form {
                        Some(RemapForm::Sparse) => KeyMap::Sparse { factor, offset: w.offset.unwrap_or(0) },
                        _ => KeyMap::Permuted { seed },
                    };
                    Step::KeyRemap { map, columns: w.columns }
                }
            });
        }
        Ok(Recipe { steps })
    }

    /// Whether some step remaps keys (it needs the templates' parameter comparisons).
    pub fn remaps_keys(&self) -> bool {
        self.steps.iter().any(|s| matches!(s, Step::KeyRemap { .. }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recipes_parse_and_refuse_by_name() {
        let example = r#"{"format": "gendb.data_variant_recipe.v1", "steps": [{"kind": "row_order", "seed": 1},
            {"kind": "delete_and_append", "delete": 0.05, "append": 0, "seed": 2}, {"kind": "key_remap", "form": "sparse", "factor": 1000},
            {"kind": "key_remap", "form": "permuted", "seed": 3, "columns": ["orders.o_orderkey"]}, {"kind": "other_scale", "fraction": 0.1, "seed": 4}]}"#;
        let recipe = Recipe::parse(example).unwrap();
        assert_eq!(recipe.steps.iter().map(Step::id).collect::<Vec<_>>(), ["V1", "V2", "V3", "V3", "V4"]);
        assert_eq!(recipe.steps[1], Step::DeleteAndAppend { delete: 0.05, append: 0.0, seed: 2 });
        assert_eq!(recipe.steps[2], Step::KeyRemap { map: KeyMap::Sparse { factor: 1000, offset: 0 }, columns: None });
        let recorded = serde_json::to_value(&recipe.steps[3]).unwrap();
        assert_eq!(recorded, serde_json::json!({"kind": "key_remap", "form": "permuted", "seed": 3, "columns": ["orders.o_orderkey"]}));
        assert!(recipe.remaps_keys());
        let refused = |steps: &str| Recipe::parse(&format!(r#"{{"format": "{FORMAT}", "steps": [{steps}]}}"#)).unwrap_err();
        for (steps, why) in [
            (r#"{"kind": "row_order"}"#, "seed is required"),
            (r#"{"kind": "row_order", "seed": 1, "extra": 1}"#, "unknown field"),
            (r#"{"kind": "row_order", "seed": 1, "fraction": 0.5}"#, "fraction is not a parameter of this kind"),
            (r#"{"kind": "shuffle", "seed": 1}"#, "unknown kind"),
            (r#"{"kind": "key_remap", "seed": 1}"#, "needs form"),
            (r#"{"kind": "delete_and_append", "delete": 1.5, "append": 0, "seed": 1}"#, "at most 1"),
            (r#"{"kind": "other_scale", "fraction": 0, "seed": 1}"#, "above 0"),
            (r#"{"kind": "key_remap", "form": "sparse", "factor": 0}"#, "at least 1"),
            (r#"{"kind": "key_remap", "form": "sparse", "factor": 2, "seed": 1}"#, "seed is not a parameter"),
            (r#"{"kind": "key_remap", "form": "permuted", "seed": 1, "offset": 2}"#, "offset is not a parameter"),
            (r#"{"kind": "key_remap", "form": "permuted", "seed": 1, "columns": ["o_orderkey"]}"#, "table.column"),
        ] {
            let error = refused(steps);
            assert!(error.reason == "variant_recipe_invalid" && error.detail.contains(why), "{steps}: {error}");
        }
        assert!(Recipe::parse(r#"{"format": "v0", "steps": [{"kind": "row_order", "seed": 1}]}"#).unwrap_err().detail.contains("format"));
        assert!(Recipe::parse(&format!(r#"{{"format": "{FORMAT}", "steps": []}}"#)).unwrap_err().detail.contains("empty"));
    }
}
