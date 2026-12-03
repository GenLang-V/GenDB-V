//! The declared integrity constraints of a workload folder in the form the data tools use (the constraint validation
//! and the data variants): per declaration its table, its kind and its columns by position. They come from the
//! frontend's translation of the schema (the AST document's `ConstraintDef`, whose meaning is SQLSpec's `Constraint`,
//! `sqlspec/semantics/constraints.rs`), so no clause is parsed a second time; only a CHECK's predicate is kept as the
//! declared text, which DuckDB evaluates. Table and column names come from the schema only.
//!
//! Two derived views:
//! - [`Declared::referenced_first`]: the tables in an order where every table a foreign key references comes before
//!   the table that declares it (`None` when the foreign keys form a cycle, a self reference included);
//! - [`Declared::key_domains`]: the key domains. Every column of a key or a foreign key, on either side, is in exactly
//!   one domain; a foreign key joins each of its columns with the referenced column. A domain's **origins** are its
//!   columns that reference nothing (the key columns the values start from; a key column that no foreign key touches
//!   is a domain of its own). An injective map applied to every column of a domain keeps every key and foreign key.

use crate::workload_folder::schema::{Schema, check_predicate};
use crate::workload_folder::{FolderError, WorkloadFolder};
use gendb_frontend::ast::{ConstraintDef, FieldValue, TableDef};
use gendb_frontend::parser::SqlParser;
use gendb_verification::admission::integrity_constraints::ConstraintDeclaration;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// A column by position: `(table id, column ordinal)`.
pub type Column = (usize, usize);

/// The declared constraints of a schema, in declaration order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Declared {
    pub declarations: Vec<Declaration>,
}

/// One declaration of the request's list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    /// Position in the request's `integrity_constraints.declarations`.
    pub index: usize,
    pub table: usize,
    /// The clause as declared (after `ALTER TABLE <table> ADD`).
    pub sql: String,
    pub kind: Kind,
}

/// What a declaration constrains (column ordinals of its table unless said otherwise).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// PRIMARY KEY or UNIQUE; `nulls_distinct` false for `UNIQUE NULLS NOT DISTINCT`.
    Key { primary: bool, columns: Vec<usize>, nulls_distinct: bool },
    /// `columns` reference `ref_columns` of table `table`, position by position.
    ForeignKey { columns: Vec<usize>, table: usize, ref_columns: Vec<usize>, match_full: bool },
    /// `predicate`: the declared predicate text with its parentheses; `columns`: the columns it reads.
    Check { predicate: String, columns: BTreeSet<usize> },
}

/// One key domain ([`Declared::key_domains`]); columns in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyDomain {
    pub columns: Vec<Column>,
    pub origins: Vec<Column>,
}

impl Declared {
    /// The declared constraints of `folder`, from the frontend's translation of its schema (files under `scratch`).
    pub fn read(folder: &WorkloadFolder, parser: &SqlParser, scratch: &Path) -> Result<Declared, FolderError> {
        let Some(declared) = &folder.schema.constraints else { return Ok(Declared::default()) };
        let tables = folder.translate_schema(parser, scratch)?;
        Declared::from_translation(&folder.schema, &declared.declarations, &tables)
    }

    /// Pair each declaration with its translated constraint: the k-th declaration on a table is the k-th constraint of
    /// that table in the translation (`IntegrityConstraints::check_translation`).
    fn from_translation(schema: &Schema, declarations: &[ConstraintDeclaration], tables: &[TableDef]) -> Result<Declared, FolderError> {
        let invalid = |detail: String| FolderError::new("constraints_invalid", detail);
        let mut seen: BTreeMap<usize, usize> = BTreeMap::new();
        let mut out = vec![];
        for (index, declaration) in declarations.iter().enumerate() {
            let table = schema.tables.iter().position(|t| t.name == declaration.table).ok_or_else(|| invalid(format!("declaration {index}: no table {}", declaration.table)))?;
            let k = seen.entry(table).or_default();
            let constraint = tables.get(table).and_then(|t| t.constraints.get(*k)).ok_or_else(|| invalid(format!("declaration {index} ({}): not in the translation", declaration.sql)))?;
            *k += 1;
            let ordinals = |columns: &[u64]| columns.iter().map(|&c| c as usize).collect::<Vec<_>>();
            let kind = match constraint {
                ConstraintDef::Key { primary, columns, nulls_distinct, .. } => Kind::Key { primary: *primary, columns: ordinals(columns), nulls_distinct: *nulls_distinct },
                ConstraintDef::ForeignKey { columns, table, ref_columns, match_full, .. } => {
                    Kind::ForeignKey { columns: ordinals(columns), table: *table as usize, ref_columns: ordinals(ref_columns), match_full: *match_full }
                }
                ConstraintDef::Check { nodes, .. } => {
                    let predicate = check_predicate(&declaration.sql).ok_or_else(|| invalid(format!("declaration {index} ({}): write CONSTRAINT <name> CHECK (...)", declaration.sql)))?;
                    let columns = nodes
                        .iter()
                        .filter(|n| n.tag == "Col")
                        .filter_map(|n| match n.field("index") {
                            Some(FieldValue::Nat(c)) => Some(*c as usize),
                            _ => None,
                        })
                        .collect();
                    Kind::Check { predicate: predicate.to_string(), columns }
                }
            };
            out.push(Declaration { index, table, sql: declaration.sql.clone(), kind });
        }
        Ok(Declared { declarations: out })
    }

    /// The foreign keys, in declaration order.
    pub fn foreign_keys(&self) -> impl Iterator<Item = ForeignKey<'_>> {
        self.declarations.iter().filter_map(|d| match &d.kind {
            Kind::ForeignKey { columns, table, ref_columns, match_full } => {
                Some(ForeignKey { declaration: d, table: d.table, columns, parent: *table, ref_columns, match_full: *match_full })
            }
            _ => None,
        })
    }

    /// The keys (PRIMARY KEY and UNIQUE) of table `table`, as column ordinals.
    pub fn keys_of(&self, table: usize) -> impl Iterator<Item = &[usize]> {
        self.declarations.iter().filter(move |d| d.table == table).filter_map(|d| match &d.kind {
            Kind::Key { columns, .. } => Some(columns.as_slice()),
            _ => None,
        })
    }

    /// The columns of table `table` that its CHECKs read.
    pub fn check_columns(&self, table: usize) -> BTreeSet<usize> {
        self.declarations
            .iter()
            .filter(|d| d.table == table)
            .flat_map(|d| match &d.kind {
                Kind::Check { columns, .. } => columns.iter().copied().collect(),
                _ => vec![],
            })
            .collect()
    }

    /// The `tables` table ids ordered so that every referenced table precedes the tables that reference it (ties in id
    /// order); `None` when the foreign keys form a cycle (a self reference included).
    pub fn referenced_first(&self, tables: usize) -> Option<Vec<usize>> {
        let parents: Vec<BTreeSet<usize>> = (0..tables).map(|t| self.foreign_keys().filter(|f| f.table == t).map(|f| f.parent).collect()).collect();
        let mut order: Vec<usize> = vec![];
        while order.len() < tables {
            let next = (0..tables).find(|t| !order.contains(t) && parents[*t].iter().all(|p| order.contains(p) && p != t))?;
            order.push(next);
        }
        Some(order)
    }

    /// The key domains (module documentation), ordered by their first column.
    pub fn key_domains(&self) -> Vec<KeyDomain> {
        let mut members: BTreeSet<Column> = BTreeSet::new();
        let mut edges: Vec<(Column, Column)> = vec![];
        let mut referencing: BTreeSet<Column> = BTreeSet::new();
        for d in &self.declarations {
            if let Kind::Key { columns, .. } = &d.kind {
                members.extend(columns.iter().map(|&c| (d.table, c)));
            }
        }
        for f in self.foreign_keys() {
            for (&c, &r) in f.columns.iter().zip(f.ref_columns) {
                let (child, parent) = ((f.table, c), (f.parent, r));
                members.extend([child, parent]);
                referencing.insert(child);
                edges.push((child, parent));
            }
        }
        // Connected components by repeated merging (the declarations are few).
        let mut domain_of: BTreeMap<Column, usize> = members.iter().enumerate().map(|(i, &c)| (c, i)).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (a, b) in &edges {
                let (da, db) = (domain_of[a], domain_of[b]);
                if da != db {
                    let (keep, drop) = (da.min(db), da.max(db));
                    domain_of.values_mut().filter(|d| **d == drop).for_each(|d| *d = keep);
                    changed = true;
                }
            }
        }
        let mut domains: BTreeMap<usize, Vec<Column>> = BTreeMap::new();
        for (column, domain) in domain_of {
            domains.entry(domain).or_default().push(column);
        }
        let mut out: Vec<KeyDomain> = domains
            .into_values()
            .map(|columns| {
                let origins = columns.iter().copied().filter(|c| !referencing.contains(c)).collect();
                KeyDomain { columns, origins }
            })
            .collect();
        out.sort_by(|a, b| a.columns.cmp(&b.columns));
        out
    }
}

/// One foreign key ([`Declared::foreign_keys`]).
#[derive(Clone, Copy, Debug)]
pub struct ForeignKey<'a> {
    pub declaration: &'a Declaration,
    /// The table that declares it.
    pub table: usize,
    pub columns: &'a [usize],
    /// The referenced table.
    pub parent: usize,
    pub ref_columns: &'a [usize],
    pub match_full: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use gendb_frontend::ast::{ColumnDef, ConstraintTiming, PgType};

    /// `p(k)`, `c(k, line)` with key `(k, line)` and `k -> p.k`, `e(ck, cl)` -> `c(k, line)`, `s(x)` unique; no CHECK.
    fn declared() -> Declared {
        let key = |table, columns: Vec<usize>| Declaration { index: 0, table, sql: String::new(), kind: Kind::Key { primary: true, columns, nulls_distinct: true } };
        let fk = |table, columns: Vec<usize>, parent, ref_columns: Vec<usize>| Declaration {
            index: 0,
            table,
            sql: String::new(),
            kind: Kind::ForeignKey { columns, table: parent, ref_columns, match_full: false },
        };
        Declared { declarations: vec![key(0, vec![0]), key(1, vec![0, 1]), key(3, vec![0]), fk(1, vec![0], 0, vec![0]), fk(2, vec![0, 1], 1, vec![0, 1])] }
    }

    #[test]
    fn key_domains_follow_the_foreign_keys_and_name_their_origins() {
        let domains = declared().key_domains();
        let expected = [
            KeyDomain { columns: vec![(0, 0), (1, 0), (2, 0)], origins: vec![(0, 0)] },
            KeyDomain { columns: vec![(1, 1), (2, 1)], origins: vec![(1, 1)] },
            KeyDomain { columns: vec![(3, 0)], origins: vec![(3, 0)] },
        ];
        assert_eq!(domains, expected);
    }

    #[test]
    fn referenced_tables_come_first_and_a_cycle_has_no_order() {
        assert_eq!(declared().referenced_first(4), Some(vec![0, 1, 2, 3]));
        let mut cyclic = declared();
        cyclic.declarations.push(Declaration { index: 0, table: 3, sql: String::new(), kind: Kind::ForeignKey { columns: vec![0], table: 3, ref_columns: vec![0], match_full: false } });
        assert_eq!(cyclic.referenced_first(4), None, "a self reference is a cycle");
    }

    #[test]
    fn declarations_pair_with_the_translation_in_order() {
        use crate::workload_folder::schema;
        let schema = schema::parse("CREATE TABLE p (k bigint NOT NULL, n integer NOT NULL);\nALTER TABLE p ADD PRIMARY KEY (k);\nALTER TABLE p ADD CONSTRAINT pos CHECK (n > 0);\n").unwrap();
        let timing = ConstraintTiming { deferrable: false, initially_deferred: false };
        let col = |name: &str| ColumnDef { name: name.into(), ty: PgType::Int8, nullable: false };
        let check = gendb_frontend::ast::ConstraintDef::Check { name: Some("pos".into()), nodes: vec![], root: 0 };
        let tables = vec![TableDef { name: "p".into(), columns: vec![col("k"), col("n")], constraints: vec![ConstraintDef::Key { name: None, primary: true, columns: vec![0], nulls_distinct: true, timing }, check] }];
        let declared = Declared::from_translation(&schema, &schema.constraints.as_ref().unwrap().declarations, &tables).unwrap();
        assert_eq!(declared.declarations[0].kind, Kind::Key { primary: true, columns: vec![0], nulls_distinct: true });
        assert_eq!(declared.declarations[1].kind, Kind::Check { predicate: "(n > 0)".into(), columns: BTreeSet::new() });
        assert_eq!(declared.declarations[1].index, 1);
    }
}
