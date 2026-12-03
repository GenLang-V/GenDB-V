/// Query entry. `Ok` delivers the GSQLRS1 rows wire, `SqlError` the error wire (and `sql_error`), `Capacity` the
/// capacity wire; other statuses deliver nothing. The request counters of every storage use are written for every
/// status the entry returns.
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
        let answered = crate::gendb_entry::abi_query(uses, &arguments, workers);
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
