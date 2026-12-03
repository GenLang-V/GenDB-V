//! Inner joins of a FROM block: the join planner, its estimates and loop, hash and index join steps, lazy candidates,
//! tuple lists, and JOIN ... ON trees evaluated as FROM blocks. LEFT JOIN is in `left`, anti-joins in `anti`.
pub mod from_block;
pub mod from_block_correctness;
pub mod join_cost_estimates;
pub mod join_loop;
pub mod deferred_filters;
pub mod chunked_tuple_lists;
pub mod tuple_list_flattening;
pub mod unfiltered_first_input;
pub mod filtered_first_input;
pub mod tuple_locality_sort;
pub mod scan_fused_join;
pub mod fact_last_join;
pub mod hash_join_keys;
pub mod parallel_build_keys;
pub mod parallel_hash_table;
pub mod typed_key_join;
pub mod parallel_key_translation;
pub mod wide_key_probe;
pub mod few_probe_index_join;
pub mod join_chain_flattening;
pub mod join_tree_flattening;
pub mod left;
pub mod anti;
