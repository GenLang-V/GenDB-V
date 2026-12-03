//! General verified building blocks of this query (no query constants): growing worker output buffers, key
//! lookup and key indexes over a key column, a read-only key set for membership probes, and `LIKE` matchers.
pub mod slot_buffer;
pub mod key_lookup;
pub mod key_index;
pub mod find_rows;
pub mod rounds;
pub mod key_set;
pub mod collect;
pub mod relations;
pub mod like_suffix;
pub mod like_dp;
pub mod like_greedy;
pub mod swar;
pub mod like_chars;
pub mod like_collapse;
pub mod least_per_key;
