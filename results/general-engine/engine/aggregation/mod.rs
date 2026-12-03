//! GROUP BY in general: the hash path, routing, HAVING, eager aggregation, GROUP BY over a LEFT JOIN. The parallel
//! forms are in `dense`, `hash`, `scan` and `count_distinct`.
pub mod general_group_by;
pub mod group_by_key_columns;
pub mod aggregation_routing;
pub mod derived_table_counts;
pub mod having_recognition;
pub mod fused_having;
pub mod having_subquery_reuse;
pub mod eager_aggregation;
pub mod eager_aggregation_correctness;
pub mod left_join_match_counts;
pub mod dense;
pub mod hash;
pub mod scan;
pub mod count_distinct;
