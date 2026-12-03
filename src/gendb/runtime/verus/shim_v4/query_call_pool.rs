/// The pool runtime of this library (query entries v6 and v7): its tasks run on the pool threads of `gendb_rt`, each
/// bound to its own core, or on the calling thread itself (one of the call's workers), never on threads that inherit
/// the calling thread's CPUs. Calling it reads the pool's placement
/// now, from the calling thread's CPUs (`gendb_rt::prepare`; else the first call does), so that the host may then bind
/// its calling thread to one NUMA node without narrowing the pool (`runtime/src/worker/calling_thread.rs`); a library
/// without it is never bound. Returns the version of this protocol. Performance only.
#[no_mangle]
pub extern "C" fn gendb_pool_prepare() -> u32 {
    gendb_rt::prepare();
    1
}

/// Words of one phase (one `fork_join`) in `gendb_pool_profile_take`'s phase buffer, in this order: start (ns from the
/// call's start to its first spawn), wall (ns to the return of its last join), tasks, the sum and the maximum of the
/// tasks' run times (ns), the delay to the first task's start (ns), the pool threads that ran a task, the tasks the
/// calling thread ran.
const POOL_PROFILE_PHASE_WORDS: usize = 8;

/// The pool's per-call profile (performance only): `on` 1 records one from the next call on, 0 stops. A host turns it
/// on for a profile run only. Returns the version of this protocol.
#[no_mangle]
pub extern "C" fn gendb_pool_profile(on: u32) -> u32 {
    gendb_rt::set_profiling(on != 0);
    1
}

/// The profile of the last call, taken: `call[0]` = its ns from the shim's `begin_call` to its `end_call`, `call[1]` =
/// the phases the pool did not record (beyond its cap); at `phases`, up to `capacity` phases of
/// `POOL_PROFILE_PHASE_WORDS` words. Returns the number of phases recorded. A null pointer is not written.
#[no_mangle]
pub unsafe extern "C" fn gendb_pool_profile_take(call: *mut u64, phases: *mut u64, capacity: u64) -> u64 {
    abort_on_panic(|| {
        let profile = gendb_rt::take_profile();
        if !call.is_null() {
            unsafe {
                *call = profile.call_ns;
                *call.add(1) = profile.phases_not_recorded;
            }
        }
        if !phases.is_null() {
            for (i, p) in profile.phases.iter().take(capacity as usize).enumerate() {
                let words = [p.start_ns, p.wall_ns, p.tasks, p.task_ns, p.task_max_ns, p.first_start_ns, p.pool_threads, p.joiner_tasks];
                for (k, word) in words.into_iter().enumerate() {
                    unsafe { *phases.add(i * POOL_PROFILE_PHASE_WORDS + k) = word };
                }
            }
        }
        profile.phases.len() as u64
    })
}

/// Query entry of a crate on the pool runtime (query entries v6 and v7): before the verified entry, the call's worker
/// count goes to the process's worker pool (`gendb_rt::begin_call`: at most `workers` tasks run at a time, the calling
/// thread being one of them; missing pool threads are started, and they stay for the next calls; performance only, no
/// contract); after it, `gendb_rt::end_call` (the end of the call's profile, when one is recorded). `Ok` delivers the GSQLRS1
/// rows wire, `SqlError` the error wire (and `sql_error`), `Capacity` the capacity wire; other statuses deliver nothing.
/// The request counters of every storage use are written for every status the entry returns. When the verified entry
/// returns, every task it gave the pool has finished and is dropped (`fork_join` joins each), so no pool thread holds a
/// slice of host memory any more.
#[no_mangle]
pub unsafe extern "C" fn gendb_verus_query_v4(
    inputs: *const StorageQueryInputs,
    sink: *const ResultWireSink,
    out: *mut StorageQueryRecord,
) -> i32 {
    abort_on_panic(|| {
        let Some(out) = (unsafe { out.as_mut() }) else { return -1 };
        reset_call_record(&mut out.call);
        out.counts_reported = 0;
        let (Some(inputs), Some(sink)) = (unsafe { inputs.as_ref() }, unsafe { sink.as_ref() }) else { return 0 };
        let (Some(put), Some(workers), Some(uses), Some(arguments)) = (
            sink.put,
            requested_workers(inputs.workers),
            unsafe { input_uses(inputs, out) },
            unsafe { input_arguments(inputs) },
        ) else {
            return 0;
        };
        gendb_rt::begin_call(workers);
        let answered = crate::gendb_entry::abi_query(uses, &arguments, workers);
        gendb_rt::end_call();
        unsafe { write_request_counts(out, &answered.requests) };
        let r = &answered.result;
        unsafe { write_dispatch(&mut out.call, &r.dispatch) };
        out.call.status = status_code(&r.status);
        let mut wire = RESULT_MAGIC.to_vec();
        match &r.status {
            AbiStatus::Ok => {
                wire = match &answered.columns {
                    Some(columns) => encode_columns(columns),
                    None => encode_rows(&r.rows),
                }
            }
            AbiStatus::SqlError(e) => {
                out.call.sql_error = error_code(e) as u32;
                wire.push(WIRE_SQL_ERROR);
                wire.push(error_code(e));
            }
            AbiStatus::Capacity => wire.push(WIRE_CAPACITY),
            _ => return 0,
        }
        if unsafe { put(sink.ctx, wire.as_ptr(), wire.len() as u64) } != 0 {
            out.call.status = STATUS_SINK_FAILED;
            return 0;
        }
        out.call.result_bytes = wire.len() as u64;
        0
    })
}
