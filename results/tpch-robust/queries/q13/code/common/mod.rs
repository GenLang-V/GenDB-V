//! General pieces of the query (no query constants, no storage layout): `LIKE '%s1%...%sk%'` as ordered byte
//! segments with a greedy matcher, a windowed literal search, a matching-rows kernel over a text column, GROUP BY
//! over blocks with one key each, `LIKE` over a text slice without allocation, a required literal of any `LIKE` pattern, even range splits, zero-filled vectors, the bounds of an `i64` column and running a
//! list of worker tasks.
pub mod find;
pub mod groups;
pub mod like_kmp;
pub mod like_shift;
pub mod like_text;
pub mod minmax;
pub mod runs;
pub mod segments;
pub mod split;
pub mod tasks;
pub mod text_rows;
pub mod zeroed;
