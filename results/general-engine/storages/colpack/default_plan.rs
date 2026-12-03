use vstd::prelude::*;
use crate::builder::plan_data::{Plan, KeyCols, SortKey, TableEnc, ColEnc};

verus! {

pub fn plan() -> Plan {
    Plan { sort_keys: vec![], narrow: false, text: 0, tables: vec![], key_indexes: vec![], columns: vec![] }
}

} // verus!
