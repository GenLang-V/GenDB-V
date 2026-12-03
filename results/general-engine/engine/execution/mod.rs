//! Statement execution: the query evaluator (the dispatcher, also the recursive entry of the operators for nested
//! queries), ORDER BY and LIMIT, top-k over groups, the interpreter fallback.
pub mod query_evaluator;
pub mod order_by_limit;
pub mod top_k_groups;
pub mod interpreter_fallback;
