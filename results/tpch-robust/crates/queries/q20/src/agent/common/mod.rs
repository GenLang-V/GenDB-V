//! General modules of the query (no query constants): selection lists and range sums, rows kept by filters and
//! `= ANY`, `LIKE 'prefix%'` as a byte test, word bitmaps, even range splits, `trailing_zeros` for worker bodies, zeroed worker buffers, row triples kept in hashed key buckets, bulk appends, and a sorted order of key pairs with binary search.
pub mod selection;
pub mod rows;
pub mod like_prefix;
pub mod like_dp;
pub mod bitset;
pub mod split;
pub mod tz;
pub mod bigzero;
pub mod buckets;
pub mod hidx;
pub mod pairsort;
pub mod append;
