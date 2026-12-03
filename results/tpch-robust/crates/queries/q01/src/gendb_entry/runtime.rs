// FRAMEWORK FILE: runtime outcome types on the pool runtime (source `verification/obligations/pool/runtime.rs`,
// assembled as `crate::gendb_entry::runtime` into every crate of the query entries v6 and v7).
//
// Copied unchanged into those crates. Authors cannot edit it. It is checked by Verus with `--no-cheating` together with
// the candidate and contains no `assume`, `admit` or `external_body`.
//
// `WorkerFailure` has a private field and no constructor: no code can create one, so `QueryError::WorkerFailed` never
// occurs (`parallel::fork_join` always returns `Ok`; a task that fails aborts the process). The variant stays so that
// the fixed contracts and code written for the one-thread-per-task runtime keep their form.
use vstd::prelude::*;

verus! {

/// Query and build errors. `InvalidInput`: the input is outside the declared column domain. `Malformed`: a data
/// representation does not decode. `WorkerFailed`: no code creates its token on this runtime.
pub enum QueryError { InvalidInput, Malformed, WorkerFailed(WorkerFailure) }

pub struct WorkerFailure { _private: () }

} // verus!
