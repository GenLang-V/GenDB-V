//! General pieces of the query (no query constants, no storage layout): selection lists and range sums, sums over
//! products with a unique partner, 64-bit mask bits, byte strings compared a word at a time, guided row ranges for
//! parallel tasks, and a key set with two filters and a hash-table slot lookup, or a bitmap and a slot table over a dense key range.
pub mod selection;
pub mod sum_pick;
pub mod bits;
pub mod words;
pub mod ranges;
pub mod keyset;
pub mod find;
pub mod dense;
