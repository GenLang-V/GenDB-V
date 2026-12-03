//! Filters and scans: compiled single-input conditions (kernels), the WHERE of a one-table block, and how kernels are
//! applied.
pub mod scan_kernels;
pub mod nullable_kernel_leaves;
pub mod kernel_bitmasks;
pub mod block_selection;
pub mod single_table_filter;
pub mod materialized_input_filter;
