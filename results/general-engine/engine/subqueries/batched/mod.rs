//! Subquery conjuncts answered for many tuples at once on worker tasks.
pub mod batched_subquery_conjuncts;
pub mod batched_scan_subqueries;
pub mod batched_join_residuals;
pub mod deferred_exists;
pub mod candidate_row_answers;
pub mod index_bucket_rows;
pub mod batched_scalar_comparisons;
