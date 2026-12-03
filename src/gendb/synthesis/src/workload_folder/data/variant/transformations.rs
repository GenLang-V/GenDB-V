//! The transformations of a data variant as DuckDB SQL. Each step maps every table to
//! a new relation (a view over the step before, with the row ordinal [`ROW`] that fixes the output order); small helper
//! tables hold key sets and maps. Every step maps a valid database of the schema to a valid database of the same
//! schema: the definitions below keep every declared key, foreign key, CHECK and NOT NULL by construction, and the
//! variant is validated after it is written. A draw is a hash of the row's ordinal, the seed, the table and the
//! purpose (DuckDB's `hash`), so it depends on nothing else.
//!
//! - **V1 `row_order`**: each table's rows sorted by the hash of their ordinal (ties by ordinal).
//! - **V2 `delete_and_append`**: in each table a share `delete` of rows is drawn for deletion, and a row is kept only
//!   when it is not drawn and every foreign key tuple references a kept row (MATCH SIMPLE exempts a tuple with a
//!   NULL, MATCH FULL only the all-NULL tuple): the deletion cascades along the foreign keys, tables in referenced-first
//!   order. Then a share `append` of each table's kept rows is copied to the end with fresh values in the table's
//!   origin columns (the key columns that reference nothing, `constraints::Declared::key_domains`): an integer gets
//!   the column's maximum plus the copy's rank, a text the maximum (byte order) followed by `-<rank>`, which is
//!   greater than every value. The copies keep every other value, so their foreign keys reference kept rows and the
//!   CHECKs that do not read an origin column hold. A table gets no copies, recorded with the reason, when one of its
//!   keys has no origin column (it cannot be fresh), a CHECK reads an origin column, or an origin column is neither an
//!   integer nor text. Skipped as a whole, recorded, when the foreign keys form a cycle.
//! - **V3 `key_remap`**: an injective map on a key domain, applied to every column of the domain, so keys stay unique
//!   and foreign keys keep their partners. `sparse`: `k * factor + offset` (order preserving, integers only);
//!   `permuted`: the domain's values (every column's, NULL excluded) in value order mapped to the same values in hash
//!   order. A domain is skipped, recorded, when a CHECK reads one of its columns; when a template's condition compares
//!   one of its columns with a value the map does not map (`gendb_frontend::columns::comparisons`): a parameter
//!   (mapping the parameter is not derived), a constant, or a column outside the domain (a join that no declared
//!   foreign key states, such as TPC-H's `n_regionkey = r_regionkey`); when its columns have different types; or
//!   (sparse) when they are not integers. An integer that no longer fits its column type refuses the job (the output
//!   cast).
//! - **V4 `other_scale`**: a foreign-key-closed sample. A share `fraction` of each table's rows is drawn, and every row
//!   that a kept row references (through the declared foreign keys, transitively) is kept too, tables in
//!   referencing-first order. Skipped, recorded, when the foreign keys form a cycle.

use crate::workload_folder::FolderError;
use crate::workload_folder::data::constraints::{Column, Declared, ForeignKey};
use crate::workload_folder::data::duckdb::{ROW, column_list, ident};
use crate::workload_folder::data::variant::recipe::{KeyMap, Step};
use crate::workload_folder::schema::Schema;
use gendb_artifacts::ColType;
use gendb_frontend::columns::Comparison;
use serde_json::{Value, json};
use std::collections::BTreeSet;

/// The rank of a copied row among a table's copies (V2).
const RANK: &str = "gendb__rank";

/// One atomic condition of a template: the template's name and what the condition compares.
#[derive(Clone, Debug)]
pub struct TemplateComparison {
    pub template: String,
    pub comparison: Comparison,
}

/// The SQL of a recipe over a schema: the statements so far and, per table, the relation that holds it now.
pub struct Plan<'a> {
    schema: &'a Schema,
    declared: &'a Declared,
    /// The conditions of the workload's templates.
    comparisons: &'a [TemplateComparison],
    pub statements: Vec<String>,
    pub current: Vec<String>,
    step: usize,
}

impl<'a> Plan<'a> {
    /// A plan whose tables start as the relations `input` (one per table, with [`ROW`]).
    pub fn new(schema: &'a Schema, declared: &'a Declared, comparisons: &'a [TemplateComparison], input: Vec<String>) -> Plan<'a> {
        Plan { schema, declared, comparisons, statements: vec![], current: input, step: 0 }
    }

    /// Add one step; returns its record (what it did and what it left alone, with the reasons).
    pub fn apply(&mut self, step: &Step) -> Result<Value, FolderError> {
        self.step += 1;
        let mut record = match step {
            Step::RowOrder { seed } => self.row_order(*seed),
            Step::DeleteAndAppend { delete, append, seed } => self.delete_and_append(*delete, *append, *seed),
            Step::KeyRemap { map, columns } => self.key_remap(*map, columns.as_deref())?,
            Step::OtherScale { fraction, seed } => self.other_scale(*fraction, *seed),
        };
        let parameters = serde_json::to_value(step).expect("a recipe step serializes");
        record["id"] = json!(step.id());
        record["step"] = parameters;
        Ok(record)
    }

    /// V1 (module documentation).
    fn row_order(&mut self, seed: u64) -> Value {
        for i in 0..self.schema.tables.len() {
            let out = self.relation("t", i);
            let order = format!("hash({ROW}, {seed}::UBIGINT, {i}::UBIGINT), {ROW}");
            self.statements.push(format!("CREATE VIEW {out} AS SELECT {}, row_number() OVER (ORDER BY {order}) AS {ROW} FROM {}", self.columns(i, None), self.current[i]));
            self.current[i] = out;
        }
        json!({"applied": true})
    }

    /// V2 (module documentation).
    fn delete_and_append(&mut self, delete: f64, append: f64, seed: u64) -> Value {
        let Some(order) = self.declared.referenced_first(self.schema.tables.len()) else {
            return json!({"applied": false, "reason": "the foreign keys form a cycle"});
        };
        let foreign_keys: Vec<ForeignKey> = self.declared.foreign_keys().collect();
        let mut kept = vec![String::new(); self.schema.tables.len()];
        for &i in &order {
            kept[i] = self.relation("kept", i);
            let mut conditions = vec![format!("NOT ({})", drawn(&format!("hash(x.{ROW}, {seed}::UBIGINT, {i}::UBIGINT, 0::UBIGINT)"), delete))];
            for f in foreign_keys.iter().filter(|f| f.table == i) {
                let keys = self.relation("keys", f.declaration.index);
                conditions.push(format!("({} OR EXISTS (SELECT 1 FROM {keys} AS p WHERE {}))", self.exempt(f, "x"), self.matches(f, "p", "x", true)));
            }
            self.statements.push(format!("CREATE VIEW {} AS SELECT {}, {ROW} FROM {} AS x WHERE {}", kept[i], self.columns(i, None), self.current[i], conditions.join(" AND ")));
            for f in foreign_keys.iter().filter(|f| f.parent == i) {
                let keys = self.relation("keys", f.declaration.index);
                let referenced = f.ref_columns.iter().enumerate().map(|(k, &c)| format!("{} AS k{k}", self.name(i, c))).collect::<Vec<_>>().join(", ");
                self.statements.push(format!("CREATE TABLE {keys} AS SELECT DISTINCT {referenced} FROM {}", kept[i]));
            }
        }
        let origins: Vec<Column> = self.declared.key_domains().into_iter().flat_map(|d| d.origins).collect();
        let (mut appended_to, mut no_appends) = (vec![], vec![]);
        for i in 0..self.schema.tables.len() {
            let out = self.relation("t", i);
            let own: Vec<usize> = origins.iter().filter(|(t, _)| *t == i).map(|(_, c)| *c).collect();
            let rows = format!("SELECT {}, {ROW} FROM {}", self.columns(i, None), kept[i]);
            let body = match (append > 0.0).then(|| self.copies(i, &own, &kept[i], append, seed)) {
                Some(Ok(copies)) => {
                    appended_to.push(json!(self.schema.tables[i].name));
                    format!("{rows} UNION ALL {copies}")
                }
                Some(Err(reason)) => {
                    no_appends.push(json!({"table": self.schema.tables[i].name, "reason": reason}));
                    rows
                }
                None => rows,
            };
            self.statements.push(format!("CREATE VIEW {out} AS {body}"));
            self.current[i] = out;
        }
        json!({"applied": true, "appended_to": appended_to, "no_appends": no_appends})
    }

    /// The copied rows of table `i` (V2): its kept rows drawn for copying, with fresh values in the origin columns
    /// `own`; `Err` with the reason when the table cannot take copies.
    fn copies(&self, i: usize, own: &[usize], kept: &str, share: f64, seed: u64) -> Result<String, String> {
        let table = &self.schema.tables[i];
        if let Some(key) = self.declared.keys_of(i).find(|key| !key.iter().any(|c| own.contains(c))) {
            let names: Vec<&str> = key.iter().map(|&c| table.fields[c].name.as_str()).collect();
            return Err(format!("key ({}) has no column that can take fresh values (each references another table)", names.join(", ")));
        }
        let checked = self.declared.check_columns(i);
        if let Some(&c) = own.iter().find(|c| checked.contains(c)) {
            return Err(format!("a CHECK reads the key column {}", table.fields[c].name));
        }
        let input = &self.current[i];
        let mut values = vec![];
        for (c, field) in table.fields.iter().enumerate() {
            let column = ident(&field.name);
            values.push(match (own.contains(&c), field.ty) {
                (false, _) => format!("n.{column}"),
                (true, ColType::I32 | ColType::I64) => format!("(SELECT coalesce(max({column}), 0) FROM {input}) + n.{RANK}"),
                (true, ColType::Utf8) => format!("(SELECT coalesce(max({column}), '') FROM {input}) || '-' || CAST(n.{RANK} AS VARCHAR)"),
                (true, other) => return Err(format!("key column {} has type {other:?} (fresh values are integers or texts)", field.name)),
            });
        }
        let draw = drawn(&format!("hash(a.{ROW}, {seed}::UBIGINT, {i}::UBIGINT, 1::UBIGINT)"), share);
        Ok(format!(
            "SELECT {}, (SELECT coalesce(max({ROW}), 0) FROM {input}) + n.{RANK} AS {ROW} FROM (SELECT *, row_number() OVER (ORDER BY {ROW}) AS {RANK} FROM {kept} AS a WHERE {draw}) AS n",
            values.join(", ")
        ))
    }

    /// V3 (module documentation).
    fn key_remap(&mut self, map: KeyMap, columns: Option<&[String]>) -> Result<Value, FolderError> {
        let domains = self.declared.key_domains();
        let mut chosen: BTreeSet<usize> = (0..domains.len()).collect();
        if let Some(names) = columns {
            chosen.clear();
            for name in names {
                let column = self.column_named(name)?;
                let d = domains.iter().position(|d| d.columns.contains(&column)).ok_or_else(|| {
                    FolderError::new("variant_recipe_invalid", format!("{name} is in no key domain (no declared key or foreign key names it)"))
                })?;
                chosen.insert(d);
            }
        }
        let mut mapped: Vec<Vec<Option<String>>> = self.schema.tables.iter().map(|t| vec![None; t.fields.len()]).collect();
        let (mut remapped, mut skipped) = (vec![], vec![]);
        for (n, domain) in domains.iter().enumerate().filter(|(n, _)| chosen.contains(n)) {
            let names: Vec<String> = domain.columns.iter().map(|&column| self.qualified(column)).collect();
            let types: BTreeSet<ColType> = domain.columns.iter().map(|&(t, c)| self.schema.tables[t].fields[c].ty).collect();
            let reason = if let Some(column) = domain.columns.iter().find(|(t, c)| self.declared.check_columns(*t).contains(c)) {
                Some(format!("a CHECK reads {}", self.qualified(*column)))
            } else if let Some(reason) = self.unmapped_comparison(&domain.columns) {
                Some(reason)
            } else if types.len() > 1 {
                Some("its columns have different types".to_string())
            } else if let Some(ty) = types.first().filter(|ty| matches!(map, KeyMap::Sparse { .. }) && !matches!(ty, ColType::I32 | ColType::I64)) {
                Some(format!("type {ty:?}: the sparse form maps integers"))
            } else {
                None
            };
            if let Some(reason) = reason {
                skipped.push(json!({"columns": names, "reason": reason}));
                continue;
            }
            match map {
                KeyMap::Sparse { factor, offset } => {
                    for &(t, c) in &domain.columns {
                        mapped[t][c] = Some(format!("CAST(x.{} AS HUGEINT) * {factor} + ({offset})", self.name(t, c)));
                    }
                }
                KeyMap::Permuted { seed } => {
                    let table = self.relation("map", n);
                    let values = domain.columns.iter().map(|&(t, c)| format!("SELECT {} AS v FROM {}", self.name(t, c), self.current[t])).collect::<Vec<_>>().join(" UNION ALL ");
                    self.statements.push(format!(
                        "CREATE TABLE {table} AS WITH d AS (SELECT DISTINCT v FROM ({values}) AS u WHERE v IS NOT NULL), \
                         a AS (SELECT v, row_number() OVER (ORDER BY v) AS i FROM d), \
                         b AS (SELECT v, row_number() OVER (ORDER BY hash(v, {seed}::UBIGINT), v) AS i FROM d) \
                         SELECT a.v AS old, b.v AS new FROM a JOIN b ON a.i = b.i"
                    ));
                    for &(t, c) in &domain.columns {
                        mapped[t][c] = Some(table.clone());
                    }
                }
            }
            remapped.push(json!(names));
        }
        for (t, columns) in mapped.iter().enumerate() {
            if columns.iter().all(Option::is_none) {
                continue;
            }
            let (mut values, mut joins) = (vec![], vec![]);
            for (c, mapping) in columns.iter().enumerate() {
                let column = self.name(t, c);
                values.push(match (mapping, map) {
                    (None, _) => format!("x.{column}"),
                    (Some(expression), KeyMap::Sparse { .. }) => format!("{expression} AS {column}"),
                    (Some(table), KeyMap::Permuted { .. }) => {
                        joins.push(format!("LEFT JOIN {table} AS m{c} ON m{c}.old = x.{column}"));
                        format!("m{c}.new AS {column}")
                    }
                });
            }
            let out = self.relation("t", t);
            self.statements.push(format!("CREATE VIEW {out} AS SELECT {}, x.{ROW} FROM {} AS x {}", values.join(", "), self.current[t], joins.join(" ")));
            self.current[t] = out;
        }
        Ok(json!({"applied": !remapped.is_empty(), "remapped": remapped, "skipped": skipped}))
    }

    /// V4 (module documentation).
    fn other_scale(&mut self, fraction: f64, seed: u64) -> Value {
        let Some(mut order) = self.declared.referenced_first(self.schema.tables.len()) else {
            return json!({"applied": false, "reason": "the foreign keys form a cycle"});
        };
        order.reverse();
        let foreign_keys: Vec<ForeignKey> = self.declared.foreign_keys().collect();
        for i in order {
            let out = self.relation("t", i);
            let mut keep = vec![drawn(&format!("hash(x.{ROW}, {seed}::UBIGINT, {i}::UBIGINT)"), fraction)];
            for f in foreign_keys.iter().filter(|f| f.parent == i) {
                let refs = self.relation("refs", f.declaration.index);
                keep.push(format!("EXISTS (SELECT 1 FROM {refs} AS r WHERE {})", self.matches(f, "r", "x", false)));
            }
            self.statements.push(format!("CREATE VIEW {out} AS SELECT {}, {ROW} FROM {} AS x WHERE {}", self.columns(i, None), self.current[i], keep.join(" OR ")));
            for f in foreign_keys.iter().filter(|f| f.table == i) {
                let refs = self.relation("refs", f.declaration.index);
                let referencing = f.columns.iter().enumerate().map(|(k, &c)| format!("x.{} AS k{k}", self.name(i, c))).collect::<Vec<_>>().join(", ");
                self.statements.push(format!("CREATE TABLE {refs} AS SELECT DISTINCT {referencing} FROM {out} AS x WHERE NOT ({})", self.exempt(f, "x")));
            }
            self.current[i] = out;
        }
        json!({"applied": true})
    }

    /// Why a map of the domain `columns` would change what a template's condition compares, if it would: the condition
    /// compares a column of the domain with a parameter, a constant or a column outside the domain.
    fn unmapped_comparison(&self, columns: &[Column]) -> Option<String> {
        self.comparisons.iter().find_map(|TemplateComparison { template, comparison }| {
            let inside = self.qualified(*comparison.columns.iter().find(|c| columns.contains(c))?);
            if comparison.parameter {
                return Some(format!("{template} compares {inside} with a parameter"));
            }
            if comparison.constant {
                return Some(format!("{template} compares {inside} with a constant"));
            }
            let outside = comparison.columns.iter().find(|c| !columns.contains(c))?;
            Some(format!("{template} compares {inside} with {}, which no declared foreign key joins to it", self.qualified(*outside)))
        })
    }

    /// `table.column`.
    fn qualified(&self, (table, column): Column) -> String {
        format!("{}.{}", self.schema.tables[table].name, self.schema.tables[table].fields[column].name)
    }

    /// The SQL condition that foreign key `f`'s tuple in the row `alias` is exempt (MATCH SIMPLE: a NULL; FULL: all NULL).
    fn exempt(&self, f: &ForeignKey, alias: &str) -> String {
        let joiner = if f.match_full { " AND " } else { " OR " };
        f.columns.iter().map(|&c| format!("{alias}.{} IS NULL", self.name(f.table, c))).collect::<Vec<_>>().join(joiner)
    }

    /// `set.k<n> = row.<column n>` for foreign key `f`: with `referencing_row`, `row` is a referencing row of `f.table`
    /// and `set` holds referenced tuples; else `row` is a row of the referenced table and `set` holds referencing tuples.
    fn matches(&self, f: &ForeignKey, set: &str, row: &str, referencing_row: bool) -> String {
        let (table, columns) = if referencing_row { (f.table, f.columns) } else { (f.parent, f.ref_columns) };
        columns.iter().enumerate().map(|(k, &c)| format!("{set}.k{k} = {row}.{}", self.name(table, c))).collect::<Vec<_>>().join(" AND ")
    }

    /// This step's relation `<what><n>`.
    fn relation(&self, what: &str, n: usize) -> String {
        format!("gendb__s{}_{what}{n}", self.step)
    }

    fn columns(&self, table: usize, alias: Option<&str>) -> String {
        column_list(&self.schema.tables[table].fields, alias)
    }

    fn name(&self, table: usize, column: usize) -> String {
        ident(&self.schema.tables[table].fields[column].name)
    }

    /// The column `table.column` of the schema.
    fn column_named(&self, name: &str) -> Result<Column, FolderError> {
        let (table, column) = name.split_once('.').unwrap_or((name, ""));
        let t = self.schema.tables.iter().position(|x| x.name == table);
        let c = t.and_then(|t| self.schema.tables[t].fields.iter().position(|f| f.name == column));
        t.zip(c).ok_or_else(|| FolderError::new("variant_recipe_invalid", format!("{name}: no such column in schema.sql")))
    }
}

/// SQL that holds for a share `share` of the rows: `hash` (a DuckDB UBIGINT) below `share` of 2^64.
fn drawn(hash: &str, share: f64) -> String {
    if share <= 0.0 {
        "false".into()
    } else if share >= 1.0 {
        "true".into()
    } else {
        format!("{hash} < {}::UBIGINT", (share * 18_446_744_073_709_551_616.0) as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload_folder::data::constraints::{Declaration, Kind};
    use crate::workload_folder::schema;

    fn schema() -> Schema {
        schema::parse("CREATE TABLE p (k bigint NOT NULL, n text NOT NULL);\nCREATE TABLE c (pk bigint NOT NULL, line integer NOT NULL, v integer);\n").unwrap()
    }

    /// `p(k)` primary key, `c(pk, line)` primary key, `c.pk -> p.k`.
    fn declared() -> Declared {
        let d = |index, table, kind| Declaration { index, table, sql: String::new(), kind };
        Declared {
            declarations: vec![
                d(0, 0, Kind::Key { primary: true, columns: vec![0], nulls_distinct: true }),
                d(1, 1, Kind::Key { primary: true, columns: vec![0, 1], nulls_distinct: true }),
                d(2, 1, Kind::ForeignKey { columns: vec![0], table: 0, ref_columns: vec![0], match_full: false }),
            ],
        }
    }

    #[test]
    fn draws_cover_their_share_of_the_hash_range() {
        assert_eq!(drawn("h", 0.0), "false");
        assert_eq!(drawn("h", 1.0), "true");
        assert_eq!(drawn("h", 0.5), "h < 9223372036854775808::UBIGINT");
    }

    /// V2 cascades along the foreign key and gives copies fresh origin values; V3 skips a domain that a condition
    /// compares with a parameter or with a column outside it, and refuses a column of no domain.
    #[test]
    fn steps_follow_the_declared_keys() {
        let (schema, declared) = (schema(), declared());
        let mut plan = Plan::new(&schema, &declared, &[], vec!["in0".into(), "in1".into()]);
        let record = plan.apply(&Step::DeleteAndAppend { delete: 0.5, append: 0.5, seed: 9 }).unwrap();
        assert_eq!(record["appended_to"], json!(["p", "c"]), "{record}");
        let kept_child = plan.statements.iter().find(|s| s.starts_with("CREATE VIEW gendb__s1_kept1")).unwrap();
        assert!(kept_child.contains("(x.\"pk\" IS NULL OR EXISTS (SELECT 1 FROM gendb__s1_keys2 AS p WHERE p.k0 = x.\"pk\"))"), "{kept_child}");
        assert!(plan.statements.iter().any(|s| s == "CREATE TABLE gendb__s1_keys2 AS SELECT DISTINCT \"k\" AS k0 FROM gendb__s1_kept0"));
        let child = plan.statements.iter().find(|s| s.starts_with("CREATE VIEW gendb__s1_t1")).unwrap();
        assert!(child.contains("n.\"pk\", (SELECT coalesce(max(\"line\"), 0) FROM in1) + n.gendb__rank, n.\"v\""), "the line number is the origin: {child}");
        assert_eq!(plan.current, ["gendb__s1_t0", "gendb__s1_t1"]);

        let comparison = |columns: &[Column], parameter, constant| TemplateComparison {
            template: "Q1".into(),
            comparison: Comparison { node: 0, columns: columns.iter().copied().collect(), parameter, constant },
        };
        let parameter = [comparison(&[(1, 0)], true, false)];
        let mut plan = Plan::new(&schema, &declared, &parameter, vec!["in0".into(), "in1".into()]);
        let record = plan.apply(&Step::KeyRemap { map: KeyMap::Sparse { factor: 10, offset: 0 }, columns: None }).unwrap();
        assert_eq!(record["skipped"][0]["reason"], "Q1 compares c.pk with a parameter");
        assert_eq!(record["remapped"], json!([["c.line"]]));
        assert!(plan.statements[0].contains("CAST(x.\"line\" AS HUGEINT) * 10 + (0) AS \"line\""), "{}", plan.statements[0]);
        assert_eq!(plan.current, ["in0", "gendb__s1_t1"], "a table without a remapped column keeps its relation");

        let join = [comparison(&[(1, 1), (1, 2)], false, false)];
        let mut plan = Plan::new(&schema, &declared, &join, vec!["in0".into(), "in1".into()]);
        let record = plan.apply(&Step::KeyRemap { map: KeyMap::Permuted { seed: 1 }, columns: Some(vec!["c.line".into()]) }).unwrap();
        assert_eq!(record["skipped"][0]["reason"], "Q1 compares c.line with c.v, which no declared foreign key joins to it");
        assert!(plan.apply(&Step::KeyRemap { map: KeyMap::Permuted { seed: 1 }, columns: Some(vec!["c.v".into()]) }).unwrap_err().detail.contains("in no key domain"));
    }
}
