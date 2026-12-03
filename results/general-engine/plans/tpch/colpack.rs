use vstd::prelude::*;
use crate::builder::plan_data::{Plan, KeyCols, SortKey, TableEnc, ColEnc};

verus! {

// Narrow integers and numerics, small dictionaries else plain text offsets; tables 6 and 7 at declared widths with
// plain text offsets; key indexes on the leading integer key columns of tables 0 (3 columns), 1, 4 (2 columns)
// and 2, 3, 5 (1 column); column 6 of table 1 (about 1e5 distinct values over 1.5e8 rows, a grouping key) as a
// sorted dictionary with integer codes instead of plain offsets.
pub fn plan() -> Plan {
    Plan {
        sort_keys: vec![],
        narrow: true,
        text: 1,
        tables: vec![
            TableEnc { table: 6, narrow: false, text: 2 },
            TableEnc { table: 7, narrow: false, text: 2 },
        ],
        key_indexes: vec![
            KeyCols { table: 0, columns: 3 },
            KeyCols { table: 1, columns: 2 },
            KeyCols { table: 2, columns: 1 },
            KeyCols { table: 3, columns: 1 },
            KeyCols { table: 4, columns: 2 },
            KeyCols { table: 5, columns: 1 },
        ],
        columns: vec![
            ColEnc { table: 1, column: 6, text: 0 },
        ],
    }
}

} // verus!
