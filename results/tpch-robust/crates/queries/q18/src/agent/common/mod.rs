//! General modules (no query constants): per-key sums, the run scan with its parallel driver, key hashing, a key
//! directory, hash partitioning of key columns, ORDER BY .. LIMIT as a top-n selection, per-key sums over a sorted
//! column (galloping searches), and the run scan of a sorted prefix with an ascending tail.
pub mod keysum;
pub mod runscan;
pub mod runplan;
pub mod topk_spec;
pub mod hashing;
pub mod keydir;
pub mod scatter;
pub mod runscatter;
pub mod sortsum;
pub mod twoseg;
