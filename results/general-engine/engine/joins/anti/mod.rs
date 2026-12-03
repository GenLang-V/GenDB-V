//! Anti-joins: a LEFT JOIN whose WHERE keeps only unmatched left rows.
pub mod anti_join;
pub mod scan_fused_anti_join;
pub mod anti_join_correctness;
pub mod unmatched_rows;
pub mod open_addressing_code_set;
