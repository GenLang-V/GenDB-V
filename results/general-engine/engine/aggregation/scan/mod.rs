//! Scan, filter and GROUP BY of one base table fused into one parallel pass.
pub mod fused_scan_aggregation;
pub mod dense_block_accumulation;
pub mod interleaved_lane_sums;
pub mod partitioned_accumulation;
pub mod direct_partitioned_accumulation;
pub mod accumulator_tree_merge;
pub mod min_max_accumulators;
pub mod group_key_ranges;
