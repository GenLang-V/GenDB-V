//! The parallel runtime crate `gendb_rt` as text: the trusted worker pool of the pool runtime (query entries v6 and v7).
//!
//! `verus/rt/lib.rs` holds the contracts (vstd's `spawn` and `join` text, the trusted items private) and `begin_call`;
//! `verus/rt/pool.rs` the pool (plain safe Rust; its module documentation states the behaviour the contracts rest on);
//! `verus/rt/placement.rs` the cores its threads bind themselves to (performance only; the crate's one `unsafe` call);
//! `verus/rt/profile.rs` the pool's per-call profile (performance only; off unless a host's profile run turns it on).
//! GenDB builds the crate once per pinned toolchain from exactly these texts (`gendb_verification::verus::runtime_crate`)
//! and links it into every library of those entries; the query shim of those entries calls `begin_call`
//! ([`crate::abi::GENDB_QUERY_SHIM_POOL_SOURCE`]). The pool's tests run here, on the same `pool.rs`. `placement.rs` is
//! also compiled into this crate: the worker child binds its calling thread with it (`worker` module `calling_thread`).

/// The crate's name: `--import gendb_rt=..`, `--extern gendb_rt=..` and the paths that name it.
pub const RUNTIME_CRATE_NAME: &str = "gendb_rt";

/// The crate's sources, `(file name, text)`, in build order: the crate root first.
pub const RUNTIME_CRATE_SOURCES: [(&str, &str); 4] = [
    ("lib.rs", include_str!("../verus/rt/lib.rs")),
    ("pool.rs", include_str!("../verus/rt/pool.rs")),
    ("placement.rs", include_str!("../verus/rt/placement.rs")),
    ("profile.rs", include_str!("../verus/rt/profile.rs")),
];

#[cfg(test)]
#[allow(dead_code)]
#[path = "../verus/rt/pool.rs"]
mod pool;

#[cfg(test)]
#[allow(dead_code)]
#[path = "../verus/rt/profile.rs"]
mod profile;

/// The crate's placement file, compiled here too: the worker child reads the allowed CPUs and the NUMA nodes and binds
/// its calling thread with it (`crate::worker` `calling_thread`); its tests run here.
#[allow(dead_code)]
#[path = "../verus/rt/placement.rs"]
pub(crate) mod placement;
