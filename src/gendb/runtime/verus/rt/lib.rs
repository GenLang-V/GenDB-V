// FRAMEWORK FILE (TRUSTED): the parallel runtime crate `gendb_rt` (`runtime/verus/rt/`): a worker pool that lives as long
// as the process, behind the contract text of vstd's `spawn` and `JoinHandle::join` (without the `Err` case).
//
// Built once per pinned toolchain by GenDB (`gendb_verification::verus::runtime_crate`: `rust_verify --export
// gendb_rt.vir --compile`, WITHOUT `--no-cheating`, pinned by the content hash of its four files and of the outputs)
// and given to every crate of a fixed entry on the pool runtime (query entries v6 and v7) with exactly `--import
// gendb_rt=<vir>` and `--extern gendb_rt=<rlib>`; the rlib is linked statically into the crate's library. Only the
// framework file `gendb_entry/parallel.rs` of those crates names it (`spawn`, `Handle`), and the shim calls
// `begin_call`, `end_call`, `prepare` and the profile's two functions; author files may not name it (refusal rule
// `direct_thread`).
//
// Trusted, unchecked by Verus, all private, so no importing crate can name them (Verus's export drops private items
// and every exec body, which is why `--no-cheating` of the importing crate accepts this crate; it exempts only vstd by
// name): the opaque `Handle`, the uninterpreted `handle_predicate` and the two `external_body` functions
// `spawn_trusted` and `join_trusted`, whose contracts are vstd's text. Public and checked by Verus against them: `spawn`,
// `Handle::join`, `Handle::predicate`. Plain Rust that Verus never sees: `begin_call`, `end_call`, `prepare`,
// `set_profiling` and `take_profile` (called by the shim only), the pool (`pool.rs`, safe Rust; its module
// documentation states the behaviour these contracts rest on), the placement of its threads on cores (`placement.rs`,
// performance only) and the per-call profile (`profile.rs`, performance only). Memory safety of the crate is rustc's
// (`#![deny(unsafe_code)]`) except the one `unsafe` call it allows: `placement::bind_current_thread`, the C library's
// `sched_setaffinity` for the calling thread with a pointer to a local mask and its size.
#![deny(unsafe_code)]
#![allow(unused_imports)]

use vstd::prelude::*;

mod placement;
mod pool;
mod profile;

verus! {

/// Handle of one spawned closure (its task in the pool).
#[verifier::external_body]
#[verifier::reject_recursive_types(Ret)]
pub struct Handle<Ret> {
    ticket: pool::Ticket<Ret>,
}

/// TRUSTED (private): the values a handle's `join` may return.
uninterp spec fn handle_predicate<Ret>(h: &Handle<Ret>, ret: Ret) -> bool;

/// TRUSTED (private): run `f` exactly once, on a thread of the process's pool or on the thread that joins it (contract
/// text of `vstd::thread::spawn`).
#[verifier::external_body]
fn spawn_trusted<F, Ret>(f: F) -> (h: Handle<Ret>) where
    F: FnOnce() -> Ret,
    F: Send + 'static,
    Ret: Send + 'static,

    requires
        f.requires(()),
    ensures
        forall|ret: Ret| #[trigger] handle_predicate(&h, ret) ==> f.ensures((), ret),
{
    Handle { ticket: pool::spawn(pool::global(), f) }
}

/// TRUSTED (private): wait until the closure has returned and return its value (vstd's `join` without `Err`).
#[verifier::external_body]
fn join_trusted<Ret>(h: Handle<Ret>) -> (ret: Ret)
    ensures
        handle_predicate(&h, ret),
{
    pool::join(pool::global(), h.ticket)
}

impl<Ret> Handle<Ret> {
    /// The values `join` may return: those that satisfy the spawned closure's postcondition (`spawn`).
    pub closed spec fn predicate(&self, ret: Ret) -> bool {
        handle_predicate(self, ret)
    }

    /// Wait until the closure has returned and return its value.
    pub fn join(self) -> (ret: Ret)
        ensures
            self.predicate(ret),
    {
        join_trusted(self)
    }
}

/// Run `f` exactly once, on a thread of the process's pool or on the thread that joins it.
pub fn spawn<F, Ret>(f: F) -> (h: Handle<Ret>) where
    F: FnOnce() -> Ret,
    F: Send + 'static,
    Ret: Send + 'static,

    requires
        f.requires(()),
    ensures
        forall|ret: Ret| #[trigger] h.predicate(ret) ==> f.ensures((), ret),
{
    spawn_trusted(f)
}

} // verus!

/// The worker count of the call that starts now: at most `workers` closures run at a time until the next call, the
/// joining thread being one of them (performance only; no contract). Called by the shim before the verified entry,
/// never by verified code.
pub fn begin_call(workers: usize) {
    pool::begin_call(pool::global(), workers)
}

/// The call that began with `begin_call` has returned (performance only; no contract): its profile ends here. Called
/// by the shim after the verified entry, never by verified code.
pub fn end_call() {
    pool::end_call(pool::global())
}

/// Read the pool's placement now, on the calling thread, from the CPUs it may use (performance only; no contract).
/// Called by the shim's `gendb_pool_prepare`, which a host calls before it narrows the calling thread; otherwise the
/// first `begin_call` reads it.
pub fn prepare() {
    pool::prepare(pool::global())
}

pub use profile::{CallProfile, Phase};

/// Record a profile of every call from now on (`on`), or no longer (performance only; no contract): one [`Phase`] per
/// `fork_join`. Called by the shim's `gendb_pool_profile` (a host's profile run), never by verified code.
pub fn set_profiling(on: bool) {
    pool::set_profiling(pool::global(), on)
}

/// The profile of the last call (empty when profiling is off), taken (performance only; no contract). Called by the
/// shim's `gendb_pool_profile_take`.
pub fn take_profile() -> CallProfile {
    pool::take_profile(pool::global())
}
