//! Subqueries: planning and evaluating conjuncts with subqueries, and the special plan kinds (the plan kinds themselves are
//! in `planning`). Batched answers are in `batched`.
pub mod subquery_plans;
pub mod in_subquery_sets;
pub mod derived_table_reuse;
pub mod single_input_subqueries;
pub mod memoized_subqueries;
pub mod indexed_correlated_aggregates;
pub mod semi_join_reduction;
pub mod batched;
