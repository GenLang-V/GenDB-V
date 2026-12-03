//! Parallel GROUP BY by a dense group index (no hashing), over tuple lists.
pub mod dense_group_by;
pub mod computed_key_group_by;
pub mod columnar_accumulation;
pub mod chunked_accumulation;
pub mod range_partitioning;
pub mod partition_local_grouping;
pub mod radix_sort_pass;
pub mod injective_row_id_keys;
pub mod clustered_key_runs;
pub mod parallel_having;
pub mod clustered_key_having;
pub mod case_argument_check;
