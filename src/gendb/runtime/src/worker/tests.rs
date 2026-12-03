//! In-process checks of the worker's input delivery and request rules. Nothing here loads a library (see
//! `tests/worker_process.rs` for the child process). Scratch lives under a scratch `TMPDIR`, never `/tmp`.

use super::inputs::retained_columns;
use super::*;
use crate::abi::StatementArgument;
use arrow::array::{ArrayRef, Decimal128Array, Int64Array, StringArray};
use arrow::datatypes::{Field, Schema};
use arrow::record_batch::RecordBatch;
use gendb_artifacts::{ColType, ColumnSpec};
use gendb_storage::io::{
    NATIVE_TYPE_I32, NATIVE_TYPE_I64, NATIVE_TYPE_I128, NATIVE_TYPE_UTF8, ProjectedTable, SourceColumns,
};
use std::path::{Path, PathBuf};
use std::sync::Arc;

fn scratch(name: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let path = std::env::temp_dir().join(format!("gendb-runtime-worker-{name}-{}-{nanos}", std::process::id()));
    std::fs::create_dir_all(&path).unwrap();
    path
}

fn table(name: &str, fields: Vec<(usize, ColumnSpec, ArrayRef)>) -> ProjectedTable {
    let rows = fields[0].2.len();
    let schema = Arc::new(Schema::new(
        fields
            .iter()
            .map(|(_, spec, array)| Field::new(&spec.name, array.data_type().clone(), spec.nullable))
            .collect::<Vec<_>>(),
    ));
    let batch = RecordBatch::try_new(schema, fields.iter().map(|(_, _, array)| array.clone()).collect()).unwrap();
    ProjectedTable {
        table: name.into(),
        original_indices: fields.iter().map(|(ordinal, _, _)| *ordinal).collect(),
        fields: fields.into_iter().map(|(_, spec, _)| spec).collect(),
        batches: vec![batch],
        row_count: rows,
    }
}

fn spec(name: &str, ty: ColType) -> ColumnSpec {
    ColumnSpec { name: name.into(), ty, nullable: false }
}

/// The multi-table build input: two source tables with different row counts, projected from one prepared archive
/// (mapped column files) in the requested table order, each to its own ordinals; every column keeps its table's row
/// count. A table named twice is refused.
#[test]
fn tables_input_projects_every_table_with_its_own_row_count() {
    let root = scratch("tables");
    let orders = table(
        "orders",
        vec![
            (0, spec("o_key", ColType::I64), Arc::new(Int64Array::from(vec![1, 2, 3])) as ArrayRef),
            (2, spec("o_flag", ColType::Utf8), Arc::new(StringArray::from(vec!["a", "\u{e9}t\u{e9}", ""])) as ArrayRef),
        ],
    );
    let lines = table(
        "lines",
        vec![
            (0, spec("l_key", ColType::I64), Arc::new(Int64Array::from(vec![3, 3, 1, 9, 2])) as ArrayRef),
            (
                4,
                spec("l_price", ColType::Decimal { p: 15, s: 2 }),
                Arc::new(Decimal128Array::from(vec![100, -5, 7, 0, 12]).with_precision_and_scale(15, 2).unwrap())
                    as ArrayRef,
            ),
        ],
    );
    let archive = root.join("archive");
    let captured = SourceColumns::from_projected(vec![orders, lines]).unwrap();
    captured.write_archive(&archive).unwrap();
    captured.write_and_map_column_files(&archive).unwrap();
    let input = WorkerInput::Tables {
        path: archive.clone(),
        tables: vec![
            TableColumns { table: "lines".into(), ordinals: vec![0, 4] },
            TableColumns { table: "orders".into(), ordinals: vec![2] },
        ],
    };
    let columns = retained_columns(&input).unwrap();
    let shape: Vec<(i32, i64)> = columns.iter().map(|c| (c.type_tag, c.len)).collect();
    assert_eq!(shape, [(NATIVE_TYPE_I64, 5), (NATIVE_TYPE_I128, 5), (NATIVE_TYPE_UTF8, 3)]);
    // SAFETY: the columns are retained for the rest of this test process.
    let keys = unsafe { std::slice::from_raw_parts(columns[0].values.cast::<i64>(), 5) };
    assert_eq!(keys, [3, 3, 1, 9, 2]);
    let offsets = unsafe { std::slice::from_raw_parts(columns[2].offsets, 4) };
    let bytes = unsafe { std::slice::from_raw_parts(columns[2].bytes, offsets[3] as usize) };
    assert_eq!(&bytes[offsets[1] as usize..offsets[2] as usize], "\u{e9}t\u{e9}".as_bytes());
    let twice = WorkerInput::Tables {
        path: archive,
        tables: vec![
            TableColumns { table: "lines".into(), ordinals: vec![0] },
            TableColumns { table: "lines".into(), ordinals: vec![4] },
        ],
    };
    assert!(matches!(retained_columns(&twice), Err(WorkerError::Storage(_))));
}

/// Inline fixture columns: exact values in host order, Utf8 bytes with `len + 1` offsets from 0; a value outside its
/// element type is refused.
#[test]
fn inline_columns_are_exact() {
    let column = |elem, values: &[&str]| InlineColumn { elem, values: values.iter().map(|v| v.to_string()).collect(), validity: None };
    let input = WorkerInput::Inline {
        columns: vec![
            column(InlineElem::I32, &["-2147483648", "7"]),
            column(InlineElem::I128, &["-170141183460469231731687303715884105728"]),
            column(InlineElem::Utf8, &["ab", "", "\u{e9}"]),
        ],
    };
    let columns = retained_columns(&input).unwrap();
    let shape: Vec<(i32, i64)> = columns.iter().map(|c| (c.type_tag, c.len)).collect();
    assert_eq!(shape, [(NATIVE_TYPE_I32, 2), (NATIVE_TYPE_I128, 1), (NATIVE_TYPE_UTF8, 3)]);
    // SAFETY: the columns are retained for the rest of this test process.
    unsafe {
        assert_eq!(std::slice::from_raw_parts(columns[0].values.cast::<i32>(), 2), [i32::MIN, 7]);
        assert_eq!(*columns[1].values.cast::<i128>(), i128::MIN);
        assert_eq!(std::slice::from_raw_parts(columns[2].offsets, 4), [0, 2, 2, 4]);
        assert_eq!(std::slice::from_raw_parts(columns[2].bytes, 4), "ab\u{e9}".as_bytes());
    }
    for (elem, value) in [(InlineElem::I32, "2147483648"), (InlineElem::I64, "1.5")] {
        let input = WorkerInput::Inline { columns: vec![column(elem, &[value])] };
        assert!(matches!(retained_columns(&input), Err(WorkerError::Inline(_))), "{value}");
    }
}

/// The request rules, and the earlier version's JSON form of a v3 query request (only the build identity differs).
#[test]
fn request_rules_and_json_form() {
    let library = Path::new("library.so");
    let query = WorkerRequest::for_query(
        library,
        Some(Path::new("parts")),
        vec![vec![StatementArgument::Int(24)]],
        vec![1, 32],
        4,
        64,
    );
    assert_eq!(query.check_shape(), Ok(()));
    let build = WorkerRequest::for_build(library, WorkerInput::None, Path::new("out"), 64, 64);
    assert_eq!(build.check_shape(), Ok(()));
    let refusals = [
        WorkerRequest { workers: vec![], ..query.clone() },
        WorkerRequest { repetitions: 0, ..query.clone() },
        WorkerRequest { bindings: vec![], ..query.clone() },
        WorkerRequest { input: WorkerInput::Inline { columns: vec![] }, ..query.clone() },
        WorkerRequest { workers: vec![1, 2], ..build.clone() },
        WorkerRequest { repetitions: 2, ..build.clone() },
        WorkerRequest { bindings: vec![vec![]], ..build.clone() },
    ];
    for request in refusals {
        assert!(request.check_shape().is_err(), "{request:?}");
    }
    let saved_form = serde_json::json!({
        "abi": "v3", "build": {"runtime": crate::identity::runtime_build_identity()},
        "library": "library.so", "purpose": "candidate", "input": "none",
        "job": {"query": {"parts_directory": "parts"}}, "bindings": [[{"int": 24}]],
        "workers": [1, 32], "repetitions": 4, "range_capacity": 64
    });
    assert_eq!(serde_json::to_value(&query).unwrap(), saved_form);
    assert_eq!(serde_json::from_value::<WorkerRequest>(saved_form).unwrap(), query);
}

/// v4 requests: the job's ABI version must be the marker's, build/query rules as in v3, distinct storage-use names;
/// the serialized form (the recorded request) names every use in order and the explicit kernel advice.
#[test]
fn storage_request_rules_and_json_form() {
    use gendb_storage::io::{PartAccess, ReadAdvice};
    let library = Path::new("query.so");
    let use_of = |name: &str| StorageUseInput { name: name.into(), parts_directory: PathBuf::from(format!("assets/{name}")) };
    let access = PartAccess { read_advice: ReadAdvice::Random, drop_cached_pages: false };
    let query = WorkerRequest::for_storage_query(library, vec![use_of("lineitem_by_date")], access, vec![vec![]], vec![1], 2, 64);
    assert_eq!(query.check_shape(), Ok(()));
    let build = WorkerRequest::for_storage_build(Path::new("storage.so"), WorkerInput::None, Path::new("asset"), 8, 64);
    assert_eq!(build.check_shape(), Ok(()));
    let refusals = [
        WorkerRequest { abi: RequestAbi::V3, ..query.clone() },
        WorkerRequest { abi: RequestAbi::V4, ..WorkerRequest::for_query(library, None, vec![vec![]], vec![1], 1, 64) },
        WorkerRequest { job: WorkerJob::StorageQuery { storage_uses: vec![use_of("a"), use_of("a")], access }, ..query.clone() },
        WorkerRequest { job: WorkerJob::StorageQuery { storage_uses: vec![use_of("")], access }, ..query.clone() },
        WorkerRequest { bindings: vec![], ..query.clone() },
        WorkerRequest { input: WorkerInput::Inline { columns: vec![] }, ..query.clone() },
        WorkerRequest { workers: vec![1, 2], ..build.clone() },
        WorkerRequest { bindings: vec![vec![]], ..build.clone() },
    ];
    for request in refusals {
        assert!(request.check_shape().is_err(), "{request:?}");
    }
    let form = serde_json::json!({
        "abi": "v4", "build": {"runtime": crate::identity::runtime_build_identity()},
        "library": "query.so", "purpose": "candidate", "input": "none",
        "job": {"storage_query": {"storage_uses": [{"name": "lineitem_by_date", "parts_directory": "assets/lineitem_by_date"}],
            "access": {"read_advice": "random", "drop_cached_pages": false}}},
        "bindings": [[]], "workers": [1], "repetitions": 2, "range_capacity": 64
    });
    assert_eq!(serde_json::to_value(&query).unwrap(), form);
    assert_eq!(serde_json::from_value::<WorkerRequest>(form).unwrap(), query);
    assert_eq!(serde_json::to_value(&build).unwrap()["job"], serde_json::json!({"storage_build": {"output_directory": "asset"}}));
}

/// A child that refused a write at the storage reserve is recognized by its exit code and last stderr line only.
#[test]
fn storage_reserve_stop_is_the_refusal_as_last_line_with_exit_1() {
    let refusal = gendb_storage::io::StorageIoError::StorageReserve { path: "asset".into(), free: 5, reserve: 4, write: 2 }.to_string();
    let failure = |exit_code, stderr: &str| ChildFailure { exit_code, signal: None, stderr: stderr.into() };
    assert!(failure(Some(1), &format!("warning\n{refusal}\n")).stopped_at_storage_reserve());
    assert!(!failure(Some(1), &format!("{refusal}\nlater output")).stopped_at_storage_reserve());
    assert!(!failure(None, &refusal).stopped_at_storage_reserve(), "a signal is no refusal");
    assert!(!failure(Some(1), "asset/part-0001.bin: No space left on device (os error 28)").stopped_at_storage_reserve());
}

/// Limits: engine and v4 storage query jobs only; sampling: engine jobs only; positive values, absent from the JSON
/// when unset (earlier requests keep their form); [`CallLimits::GENERAL_ENGINE`] is 60 s and 144 GiB; a storage query
/// job takes a call limit alone (`with_call_limit`, no memory limit).
#[test]
fn engine_limits_and_sampling_rules_and_json_form() {
    use gendb_storage::io::PartAccess;
    let engine = WorkerRequest::for_engine_query(Path::new("engine.so"), vec![], PartAccess::default(), &[vec![1, 2]], vec![1], 4, 64);
    let plain = serde_json::to_value(&engine).unwrap();
    for field in ["call_limit_ns", "anon_memory_limit_bytes", "sampling"] {
        assert!(plain.get(field).is_none(), "{field} is absent when unset");
    }
    assert_eq!(CallLimits::GENERAL_ENGINE, CallLimits { call_limit_ns: 60_000_000_000, anon_memory_limit_bytes: 154_618_822_656 });
    let limited = engine.clone().with_call_limits(CallLimits::GENERAL_ENGINE).with_sampling(SamplingRequest { interval_us: 1000 });
    assert_eq!(limited.check_shape(), Ok(()));
    assert!(limited.is_limited() && !engine.is_limited());
    let form = serde_json::to_value(&limited).unwrap();
    assert_eq!((form["call_limit_ns"].as_u64(), form["anon_memory_limit_bytes"].as_u64()), (Some(60_000_000_000), Some(154_618_822_656)));
    assert_eq!(form["sampling"], serde_json::json!({"interval_us": 1000}));
    assert_eq!(serde_json::from_value::<WorkerRequest>(form).unwrap(), limited);
    let stored = WorkerRequest::for_storage_query(Path::new("q.so"), vec![], PartAccess::default(), vec![vec![]], vec![1], 4, 64);
    let timed = stored.clone().with_call_limit(60_000_000_000);
    assert_eq!((timed.check_shape(), timed.is_limited(), timed.anon_memory_limit_bytes), (Ok(()), true, None));
    assert!(serde_json::to_value(&stored).unwrap().get("call_limit_ns").is_none(), "an unlimited storage query keeps its form");
    let query = WorkerRequest::for_query(Path::new("q.so"), None, vec![vec![]], vec![1], 1, 64);
    let refusals = [
        WorkerRequest { sampling: Some(SamplingRequest { interval_us: 1 }), ..stored.clone() },
        WorkerRequest { call_limit_ns: Some(0), ..stored.clone() },
        WorkerRequest { call_limit_ns: Some(1), ..query.clone() },
        WorkerRequest { sampling: Some(SamplingRequest { interval_us: 1 }), ..query.clone() },
        WorkerRequest { call_limit_ns: Some(0), ..engine.clone() },
        WorkerRequest { anon_memory_limit_bytes: Some(0), ..engine.clone() },
        WorkerRequest { sampling: Some(SamplingRequest { interval_us: 0 }), ..engine.clone() },
    ];
    for request in refusals {
        assert!(request.check_shape().is_err(), "{request:?}");
    }
}

/// A warm-call limit: with a call limit only, it stops each binding and worker count's
/// first call (repetition 0) in place of the call limit, and the hot calls keep the call limit; absent from the JSON when
/// unset; refused without a call limit and at 0.
#[test]
fn a_warm_call_has_its_own_limit_when_the_request_sets_one() {
    use gendb_storage::io::PartAccess;
    let stored = WorkerRequest::for_storage_query(Path::new("q.so"), vec![], PartAccess::default(), vec![vec![]], vec![1], 4, 64);
    let (warm, hot) = (60_000_000_000, 10_000_000_000);
    let timed = stored.clone().with_call_limit(hot).with_warm_call_limit(warm);
    assert_eq!(timed.check_shape(), Ok(()));
    let limits: Vec<Option<u64>> = (0..4).map(|repetition| WorkerRequest::limit_of_call(timed.call_limit_ns, timed.warm_call_limit_ns, repetition)).collect();
    assert_eq!(limits, [Some(warm), Some(hot), Some(hot), Some(hot)]);
    assert_eq!(WorkerRequest::limit_of_call(Some(hot), None, 0), Some(hot), "without a warm-call limit the call limit stops the warm call");
    assert_eq!(WorkerRequest::limit_of_call(None, None, 0), None);
    let form = serde_json::to_value(&timed).unwrap();
    assert_eq!(form["warm_call_limit_ns"].as_u64(), Some(warm));
    assert_eq!(serde_json::from_value::<WorkerRequest>(form).unwrap(), timed);
    assert!(serde_json::to_value(stored.clone().with_call_limit(hot)).unwrap().get("warm_call_limit_ns").is_none(), "absent when unset");
    for request in [stored.clone().with_warm_call_limit(warm), stored.with_call_limit(hot).with_warm_call_limit(0)] {
        assert!(request.check_shape().is_err(), "{request:?}");
    }
}

/// An `Ok` call returning `rows` (its exact wire, no usage).
fn ok_outcome(rows: &[Vec<gendb_sqlspec::codec::HostValue>]) -> crate::abi::CallOutcome {
    crate::abi::CallOutcome {
        status: crate::abi::CallStatus::Ok,
        sql_error: None,
        result_wire: Some(gendb_sqlspec::codec::encode_result_rows(rows)),
        parts_delivered: 0,
        dispatch: crate::abi::DispatchEvidence::default(),
        usage: crate::abi::CallUsage::default(),
        storage_requests: vec![],
        pool_profile: None,
    }
}

/// The child's observation of a call with a large answer (an author's own statement): under the answer bound it
/// holds the first 100 rows, the row count and the wire's SHA-256 and size, and no wire, so the observation the child
/// writes is small; without a bound (a compared cell) it holds every row and the exact wire, as before.
#[test]
fn the_childs_observation_stores_a_large_answer_bounded_only_under_a_bound() {
    use gendb_sqlspec::codec::HostValue;
    let rows: Vec<Vec<HostValue>> = (0..20_000).map(|i| vec![HostValue::Int(i), HostValue::Text(b"a text value".to_vec())]).collect();
    let outcome = ok_outcome(&rows);
    let wire_bytes = outcome.result_wire.as_ref().map(Vec::len).unwrap() as u64;
    let bounded = super::child::observed_query(0, 32, 1, outcome.clone(), None, Some(AnswerBound::STORED)).unwrap();
    let stored = bounded.stored_answer.as_ref().expect("over the bound");
    assert_eq!((stored.rows, stored.stored_rows, stored.wire_bytes, stored.wire_sha256.len()), (20_000, 100, wire_bytes, 64));
    assert_eq!(bounded.rows.as_ref().map(Vec::len), Some(100));
    assert!(bounded.outcome.result_wire.is_none());
    let written = serde_json::to_vec_pretty(&bounded).unwrap().len();
    let full = super::child::observed_query(0, 32, 1, outcome, None, None).unwrap();
    assert!(full.stored_answer.is_none() && full.rows.as_ref().map(Vec::len) == Some(20_000) && full.outcome.result_wire.is_some());
    let written_full = serde_json::to_vec_pretty(&full).unwrap().len();
    assert!(written < 20_000 && written_full > 1_000_000, "bounded {written} bytes, full {written_full} bytes");
}

/// The stored-answer bound belongs to engine jobs and is absent from the JSON when unset.
#[test]
fn answer_bound_rules() {
    use gendb_storage::io::PartAccess;
    let engine = WorkerRequest::for_engine_query(Path::new("engine.so"), vec![], PartAccess::default(), &[vec![1]], vec![1], 2, 64);
    assert!(serde_json::to_value(&engine).unwrap().get("answer_bound").is_none(), "absent when unset");
    let bounded = engine.with_answer_bound(AnswerBound::STORED);
    assert_eq!(bounded.check_shape(), Ok(()));
    assert_eq!(serde_json::to_value(&bounded).unwrap()["answer_bound"], serde_json::json!({"rows": 100, "row_text_bytes": 1_048_576}));
    let query = WorkerRequest::for_query(Path::new("q.so"), None, vec![vec![]], vec![1], 1, 64);
    assert!(WorkerRequest { answer_bound: Some(AnswerBound::STORED), ..query }.check_shape().is_err(), "engine jobs only");
}

/// A result file as a child of an earlier build wrote it (every answer in full, no digest; the form of a real trial
/// result, cut to one row) still reads as a result.
const EARLIER_RESULT: &str = r#"{"abi":"v4","purpose":"candidate","library":"/w/libgendb_query.so","input_columns":0,"column_rows":[],
"bindings":[[{"text":"%special%requests%"}]],"observations":[{"binding":0,"workers":1,"repetition":0,"outcome":{"status":"ok","sql_error":null,
"result_wire":"4753514c525331000001000000000000000200000000000000020900000000000000024c36020000000000","parts_delivered":0,
"dispatch":{"spawned":18,"joined":18,"ranges":[[0,1]],"ranges_reported":18},"usage":{"wall_ns":1154416236,"process_user_ns":1046989000,
"process_system_ns":107233000,"caller_cpu_ns":1125377000},"storage_requests":[{"use_index":0,"requests":3,"elements":581036411,"bytes":742703084}]},
"rows":[[9,144972]],"sql_error":null}],"parts":null,"storage_uses":[{"name":"flat_orders","parts":13,"storage_bytes":2383736167}],
"malloc_tunables":"glibc.malloc.trim_threshold=18446744073709551615:glibc.malloc.mmap_threshold=33554432"}"#;

/// The parent's store of a result file it read (`parent::store_answers_once`): the file keeps each distinct answer
/// once and only a small one in full, names the rule, and every call keeps its digest; the result the caller gets keeps
/// every answer; every other field is unchanged; a result without an answer (a build job) is left as the child wrote
/// it; a file of an earlier build reads as a result.
#[test]
fn the_parent_stores_a_result_it_read_with_each_distinct_answer_once() {
    use crate::answer::rows_json;
    use gendb_sqlspec::codec::{HostValue, encode_result_rows};
    let earlier: WorkerResult = serde_json::from_str(EARLIER_RESULT).unwrap();
    assert_eq!((earlier.answer_storage, earlier.observations[0].answer_digest.as_ref(), earlier.observations[0].rows.as_ref().map(Vec::len)), (None, None, Some(1)));
    let rows = |n: i64| (0..n).map(|i| vec![HostValue::Int(i), HostValue::Text(b"a text value of the answer".to_vec())]).collect::<Vec<_>>();
    // 1 warm + 3 hot calls of one answer over the bound (a rule of 1 KiB, so that the test stays small), then two calls
    // of a small one (a second binding).
    let rule = AnswerStorage { version: 1, kept_wire_max_bytes: 1 << 10 };
    let (large, small) = (rows(400), rows(3));
    assert!(encode_result_rows(&large).len() as u64 > rule.kept_wire_max_bytes && encode_result_rows(&small).len() as u64 <= rule.kept_wire_max_bytes);
    let observation = |binding, repetition, rows: &[Vec<HostValue>]| CallObservation {
        binding: Some(binding),
        workers: 32,
        repetition,
        outcome: ok_outcome(rows),
        rows: Some(rows_json(rows).unwrap()),
        sql_error: None,
        process_io: None,
        peak_anon_bytes: None,
        samples: None,
        stored_answer: None,
        answer_digest: None,
    };
    let child_wrote = WorkerResult {
        observations: (0..4).map(|r| observation(0, r, &large)).chain((0..2).map(|r| observation(1, r, &small))).collect(),
        ..earlier.clone()
    };
    let work = scratch("stored-once");
    let file = work.join("verus-run.result.json");
    std::fs::write(&file, serde_json::to_vec_pretty(&child_wrote).unwrap()).unwrap();
    let written = std::fs::metadata(&file).unwrap().len();
    let mut result: WorkerResult = serde_json::from_slice(&std::fs::read(&file).unwrap()).unwrap();
    super::parent::store_answers_once(&work, &mut result, rule).unwrap();

    let kept: Vec<AnswerKept> = result.observations.iter().map(|o| o.answer_digest.as_ref().unwrap().kept).collect();
    use AnswerKept::*;
    assert_eq!(kept, [DigestOnly, DigestOnly, DigestOnly, DigestOnly, InFull, AsEarlier]);
    for (memory, child) in result.observations.iter().zip(&child_wrote.observations) {
        assert_eq!((&memory.rows, &memory.outcome), (&child.rows, &child.outcome), "the caller keeps every answer");
    }
    let stored: WorkerResult = serde_json::from_slice(&std::fs::read(&file).unwrap()).unwrap();
    let size = std::fs::metadata(&file).unwrap().len();
    assert!(written > 10 * size, "the child wrote {written} bytes, the stored file has {size}");
    assert_eq!(stored.answer_storage, Some(rule));
    assert_eq!(stored.observations.iter().map(|o| o.answer_digest.clone()).collect::<Vec<_>>(), result.observations.iter().map(|o| o.answer_digest.clone()).collect::<Vec<_>>());
    let digests: Vec<&AnswerDigest> = stored.observations.iter().map(|o| o.answer_digest.as_ref().unwrap()).collect();
    assert!(digests[..4].iter().all(|d| d.wire_sha256 == digests[0].wire_sha256 && d.rows == Some(400)), "every call keeps its hash and row count");
    assert_ne!(digests[4].wire_sha256, digests[0].wire_sha256);
    assert_eq!(digests[4].wire_sha256, wire_sha256(&encode_result_rows(&small)));
    assert_eq!(stored.observations[4], result.observations[4], "the first small answer is stored as the child wrote it, with its digest");
    assert!(stored.observations.iter().enumerate().all(|(i, o)| (o.rows.is_some(), o.outcome.result_wire.is_some()) == (i == 4, i == 4)), "only the first small answer is stored");
    assert_eq!(
        (&stored.bindings, &stored.storage_uses, &stored.malloc_tunables, &stored.library, stored.observations[0].outcome.usage.wall_ns),
        (&child_wrote.bindings, &child_wrote.storage_uses, &child_wrote.malloc_tunables, &child_wrote.library, child_wrote.observations[0].outcome.usage.wall_ns)
    );
    assert!(!work.join("verus-run.result.json.stored").exists());

    let mut build = WorkerResult { observations: vec![CallObservation { binding: None, rows: None, outcome: crate::abi::CallOutcome { result_wire: None, ..ok_outcome(&[]) }, ..observation(0, 0, &[]) }], ..earlier };
    std::fs::write(&file, b"as the child wrote it").unwrap();
    super::parent::store_answers_once(&work, &mut build, rule).unwrap();
    assert_eq!((std::fs::read(&file).unwrap(), build.answer_storage), (b"as the child wrote it".to_vec(), None));
    std::fs::remove_dir_all(&work).unwrap();
}

/// The unfinished record: its reason is the JSON tag, a stopped call carries its identity and measurements, and a
/// child failure carries the OS report; both read back unchanged.
#[test]
fn unfinished_results_read_back() {
    let stopped = Unfinished::OverTimeLimit(StoppedCall {
        statement: 1,
        workers: 4,
        repetition: 0,
        elapsed_ns: 1_000_100_000,
        limit: 1_000_000_000,
        anon_bytes: Some(1 << 20),
        peak_anon_bytes: Some(2 << 20),
        read_bytes: Some(4_520_591_360),
        samples: None,
    });
    let json = serde_json::to_value(&stopped).unwrap();
    assert_eq!((json["reason"].as_str(), json["statement"].as_u64(), json["limit"].as_u64(), json["read_bytes"].as_u64()), (Some("over_time_limit"), Some(1), Some(1_000_000_000), Some(4_520_591_360)));
    assert_eq!(serde_json::from_value::<Unfinished>(json.clone()).unwrap(), stopped);
    // A record written before the stopped call's device reads were kept reads back without them.
    let mut older = json;
    older.as_object_mut().unwrap().remove("read_bytes");
    assert_eq!(serde_json::from_value::<Unfinished>(older).unwrap(), Unfinished::OverTimeLimit(StoppedCall { read_bytes: None, ..match &stopped { Unfinished::OverTimeLimit(c) => c.clone(), _ => unreachable!() } }));
    let failed = Unfinished::ChildFailure(ChildFailure { exit_code: None, signal: Some(9), stderr: String::new() });
    let json = serde_json::to_value(&failed).unwrap();
    assert_eq!(json, serde_json::json!({"reason": "child_failure", "exit_code": null, "signal": 9, "stderr": ""}));
    assert_eq!(serde_json::from_value::<Unfinished>(json).unwrap(), failed);
    assert_eq!((stopped.reason(), failed.reason()), (UnfinishedReason::OverTimeLimit, UnfinishedReason::ChildFailure));
    assert!(stopped.stopped().is_some() && failed.stopped().is_none());
}

/// Serving never arms the sampler or a limit and never bounds an answer: the engine serving route builds its request
/// with `WorkerRequest::for_engine_query` only (no sampling, no limit, no answer bound), and no serving source names the
/// sampling, limit or answer-bound builders. The one exception: the serve
/// executor can stop a v4 storage query's calls at a caller's limit (`WorkerExecutor::with_call_limit`), which only the
/// final evaluation's measurement sets on request (`gendb evaluate --call-limit-seconds`, `synthesis/src/output/
/// evaluation.rs`); no serving route names it, and an executor has no limit unless it is set.
#[test]
fn serving_never_arms_the_sampler() {
    use gendb_storage::io::PartAccess;
    let request = WorkerRequest::for_engine_query(Path::new("engine.so"), vec![], PartAccess::default(), &[vec![0]], vec![1], 1, 64);
    assert!(request.sampling.is_none() && !request.is_limited() && request.answer_bound.is_none());
    let serving = [
        ("runtime/src/serve.rs", include_str!("../serve.rs")),
        ("runtime/src/serve/engine.rs", include_str!("../serve/engine.rs")),
        ("runtime/src/serve/executor.rs", include_str!("../serve/executor.rs")),
        ("runtime/src/serve/statement.rs", include_str!("../serve/statement.rs")),
        ("runtime/src/serve/asset.rs", include_str!("../serve/asset.rs")),
        ("synthesis/src/engine/serving.rs", include_str!("../../../synthesis/src/engine/serving.rs")),
        ("synthesis/src/controller/workload_run/serving.rs", include_str!("../../../synthesis/src/controller/workload_run/serving.rs")),
    ];
    for (path, text) in serving {
        let limit_words: &[&str] = if path.ends_with("executor.rs") { &[] } else { &["with_call_limit", "call_limit_ns"] };
        for word in ["with_sampling", "SamplingRequest", "sampling:", "with_call_limits", "with_answer_bound", "answer_bound"].iter().chain(limit_words) {
            assert!(!text.contains(word), "{path} names {word}");
        }
    }
    let executor = include_str!("../serve/executor.rs");
    assert!(executor.contains("call_limit_ns: None,") && !executor.contains("with_call_limits"), "an executor has no limit unless it is set");
    assert!(include_str!("../../../synthesis/src/output/evaluation.rs").contains(".with_call_limit(limit)"), "the evaluation's measurement sets it");
    assert!(include_str!("../serve/engine.rs").contains("WorkerRequest::for_engine_query("), "the engine serving route builds its request here");
}

/// The child reads a query job's answers after its calls once per distinct answer (turning every call's answer into
/// text costs tens of seconds per call for answers of 10^6 rows, in a held timing window): 1 warm + 2 hot calls of one
/// answer of 10^6 rows and one call of a small answer. The large answer keeps its wire once and no text (a record keeps
/// no text of an answer over `KEPT_WIRE_MAX_BYTES`); the later equal calls keep only their digest (`as_earlier`); the
/// large answer's wire is written once as bytes beside the result file (`in_file`), not as hex in it; the small answer
/// keeps its text. The parent gives every call its answer again (`restore_answers_of_earlier_calls`). Prints the
/// child's work before (each call's text, every wire in the file) and after, measured here.
#[test]
fn the_child_reads_each_distinct_answer_once_and_no_text_of_a_large_one() {
    use super::stored_answer::{AnswerKept, KEPT_WIRE_MAX_BYTES, restore_answers_of_earlier_calls};
    use gendb_sqlspec::codec::HostValue;
    use std::time::Instant;
    let large: Vec<Vec<HostValue>> = (0..1_000_000i64).map(|i| vec![HostValue::Text(format!("group-{i:07}").into_bytes()), HostValue::Int(i), HostValue::Int(i * 7)]).collect();
    let small: Vec<Vec<HostValue>> = (0..4i64).map(|i| vec![HostValue::Text(b"g".to_vec()), HostValue::Int(i), HostValue::Int(i)]).collect();
    let observation = |repetition, rows: &[Vec<HostValue>]| CallObservation {
        binding: Some(0), workers: 32, repetition, outcome: ok_outcome(rows), rows: None, sql_error: None, process_io: None, peak_anon_bytes: None, samples: None,
        stored_answer: None, answer_digest: None,
    };
    let calls = vec![observation(0, &large), observation(1, &large), observation(2, &large), observation(3, &small)];
    let wire_bytes = calls[0].outcome.result_wire.as_ref().unwrap().len() as u64;
    assert!(wire_bytes > KEPT_WIRE_MAX_BYTES, "{wire_bytes}");
    // Before: every call's text, and every call's wire and text written.
    let mut before = calls.clone();
    let started = Instant::now();
    for call in &mut before {
        super::child::readable_answer(call, None).unwrap();
    }
    let written_before = serde_json::to_vec_pretty(&before).unwrap().len();
    let before_seconds = started.elapsed().as_secs_f64();
    // After.
    let mut after = calls.clone();
    let started = Instant::now();
    let side = scratch("side-files");
    super::child::readable_answers(&mut after, None, Some(&side)).unwrap();
    let written_after = serde_json::to_vec_pretty(&after).unwrap().len();
    let after_seconds = started.elapsed().as_secs_f64();
    eprintln!("answers of 3 calls x 10^6 rows (wire {wire_bytes} B) and 1 small: before {before_seconds:.2} s, {written_before} B written; after {after_seconds:.2} s, {written_after} B written");
    let in_file = after[0].answer_digest.as_ref().expect("the large answer's wire beside the result file");
    assert!(after[0].outcome.result_wire.is_none() && after[0].rows.is_none() && in_file.kept == AnswerKept::InFile, "the large answer: its wire once, as bytes beside the result, no text");
    assert_eq!(std::fs::metadata(side.join(super::stored_answer::side_file_name(&in_file.wire_sha256))).unwrap().len(), wire_bytes);
    for later in &after[1..3] {
        let digest = later.answer_digest.as_ref().expect("a later equal call keeps its digest");
        assert!(later.outcome.result_wire.is_none() && later.rows.is_none() && digest.kept == AnswerKept::AsEarlier && digest.wire_bytes == wire_bytes);
    }
    assert_eq!(after[3].rows.as_ref().map(Vec::len), Some(4), "a small answer keeps its text");
    assert!(written_after * 100 < written_before, "{written_after} vs {written_before}");
    // The parent: every call has its answer again.
    restore_answers_of_earlier_calls(&mut after, &side).unwrap();
    assert!(after.iter().zip(&calls).all(|(a, c)| a.outcome.result_wire == c.outcome.result_wire), "every call keeps its exact wire");
    assert!(std::fs::read_dir(&side).unwrap().next().is_none(), "the side file is removed once read");
    let mut orphan = vec![after[1].clone()];
    orphan[0].outcome.result_wire = None;
    orphan[0].answer_digest = before[1].answer_digest.clone().or(Some(super::stored_answer::AnswerDigest { wire_sha256: "0".repeat(64), wire_bytes, rows: None, kept: AnswerKept::AsEarlier }));
    assert!(restore_answers_of_earlier_calls(&mut orphan, &side).is_err(), "a call naming an answer the result does not hold");
    std::fs::remove_dir_all(&side).unwrap();
}
