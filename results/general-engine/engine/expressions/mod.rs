//! Expression evaluation: per row, compiled, per block of tuples, group-key expressions and SELECT lists. Text functions
//! are in `text`.
pub mod row_evaluation;
pub mod compiled_expressions;
pub mod key_expressions;
pub mod bounded_block_evaluation;
pub mod block_evaluation;
pub mod projection;
pub mod text;
