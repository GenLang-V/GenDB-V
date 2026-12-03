//! The plan's data type: per-workload layout choices, read by the builder at run time and checked against the schema
//! and the data there (an inapplicable entry is ignored: a table id past the schema, a column that is not an integer
//! column or is nullable, keys the index checks refuse). The defaults (`narrow: false`, `text: 0`, no key indexes)
//! keep every column in its declared width (no per-table overrides) and every text column a sorted dictionary.
use vstd::prelude::*;

verus! {

/// One table to store in the order of one of its columns (table id, column id); reserved, not read.
pub struct SortKey {
    pub table: u64,
    pub column: u64,
}

/// Key indexes on the leading `columns` columns of table `table` (each built when the column is a NOT NULL integer
/// column whose keys lie in the `i32` range and span at most `4 * rows + 1024` values).
pub struct KeyCols {
    pub table: u64,
    pub columns: u64,
}

/// The encoding choices of one table, overriding the plan's `narrow` and `text` for it.
pub struct TableEnc {
    pub table: u64,
    pub narrow: bool,
    pub text: u64,
}

/// The text encoding of one column (table id, column id), overriding its table's `text` (the same numbers).
pub struct ColEnc {
    pub table: u64,
    pub column: u64,
    pub text: u64,
}

/// The layout choices of one instance.
pub struct Plan {
    /// Reserved (not read by this version): tables stored in the order of a column.
    pub sort_keys: Vec<SortKey>,
    /// NOT NULL `bigint` columns as I32 when every value fits; NOT NULL numerics as I32 coefficients when every
    /// value fits (else I64 when every value fits, else I128).
    pub narrow: bool,
    /// Text encoding: 0 every text column a sorted dictionary (codes of the narrowest width); 1 a NOT NULL column
    /// of at most 256 distinct values a small sorted dictionary (U8 codes, U32 offsets), any other NOT NULL column
    /// plain offsets (U32 when the bytes fit, else I64); 2 every NOT NULL column plain offsets; nullable columns
    /// are sorted dictionaries in every mode (another number reads as 0).
    pub text: u64,
    /// Per-table overrides of `narrow` and `text` (the first entry naming a table applies).
    pub tables: Vec<TableEnc>,
    /// Own-table key indexes.
    pub key_indexes: Vec<KeyCols>,
    /// Per-column overrides of the text encoding (the first entry naming a column applies; a column that is not text
    /// ignores it).
    pub columns: Vec<ColEnc>,
}

} // verus!
