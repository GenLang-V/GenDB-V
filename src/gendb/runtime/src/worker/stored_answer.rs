//! Stored answers: what a record keeps of the answers of query calls. A query call can return millions of rows, and a
//! worker result file holds every call's answer twice (the rows as PostgreSQL output text and the exact result wire as
//! hex); a timed cell's child makes several calls. Two rules bound what is stored; neither touches what is compared (a
//! comparison always reads the full answer, in memory):
//!
//! - **The child's bound** ([`AnswerBound`], [`stored_rows`]): an engine job whose caller compares no rows
//!   (`WorkerRequest::answer_bound`) has its child store each rows answer over the bound as its [`StoredAnswer`] summary
//!   (row count, the result wire's size and SHA-256) and its first rows; the full answer never reaches the file.
//! - **The record rule** ([`AnswerStorage::CURRENT`]): a record keeps each distinct answer (equal SHA-256 of its result
//!   wire) at most once, and in full only when its result wire is at most [`KEPT_WIRE_MAX_BYTES`]; every call keeps its
//!   [`AnswerDigest`] (the wire's SHA-256 and size, the row count, and where the record keeps the answer), so whether
//!   all calls gave the same answer, and whether two versions agree, stays checkable from the records. The parent
//!   applies it to every result file it reads, after reading it (`super::parent::spawn`, [`stored_observations`]: the
//!   result it returns keeps every answer in full for its caller's comparisons), and records of served answers apply it
//!   with [`answer_record`] (one [`KeptAnswers`] per record).

use crate::abi::CallOutcome;
use crate::answer::{AnswerError, QueryAnswer, rows_json};
use gendb_sqlspec::codec::HostValue;
use gendb_sqlspec::pg_text::{NonUtf8Text, value_json};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

use super::protocol::CallObservation;

/// How much of a rows answer is stored: the first rows, at most `rows` rows and at most `row_text_bytes` bytes of their
/// compact JSON text (each row an array of PostgreSQL output text values).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnswerBound {
    pub rows: u64,
    pub row_text_bytes: u64,
}

impl AnswerBound {
    /// The framework's bound of a stored answer that is not compared: 100 rows and 1 MiB of row text.
    pub const STORED: AnswerBound = AnswerBound { rows: 100, row_text_bytes: 1 << 20 };

    /// The bound in words, as the records and the author's tool answers state it.
    pub fn describe(&self) -> String {
        format!("at most {} rows and {} bytes of row text", self.rows, self.row_text_bytes)
    }
}

/// A rows answer stored over its bound: `CallObservation::rows` then holds only its first `stored_rows` rows, and the
/// call's `result_wire` is absent (its size and digest are here).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoredAnswer {
    /// Rows of the whole answer.
    pub rows: u64,
    /// Rows kept in the result file (the answer's first rows, in its order).
    pub stored_rows: u64,
    /// Bytes of the call's result wire (the exact answer, SQLSpec result codec) and its SHA-256, lowercase hex.
    pub wire_bytes: u64,
    pub wire_sha256: String,
    /// The bound the answer was stored under.
    pub bound: AnswerBound,
}

impl StoredAnswer {
    fn of(wire: &[u8], rows: usize, stored_rows: usize, bound: AnswerBound) -> Self {
        Self { rows: rows as u64, stored_rows: stored_rows as u64, wire_bytes: wire.len() as u64, wire_sha256: wire_sha256(wire), bound }
    }

    /// The answer in words: `"<rows> rows; stored: the first <k> ..., the rest not stored; SHA-256 ..."`.
    pub fn describe(&self) -> String {
        format!(
            "{} rows; stored: the first {} rows ({}), the rest not stored; SHA-256 of the result wire {} ({} bytes)",
            self.rows,
            self.stored_rows,
            self.bound.describe(),
            self.wire_sha256,
            self.wire_bytes
        )
    }
}

/// The SHA-256 of a result wire, lowercase hex: the identity of an answer in every record.
pub fn wire_sha256(wire: &[u8]) -> String {
    Sha256::digest(wire).iter().map(|b| format!("{b:02x}")).collect()
}

/// The first rows of `rows` within `bound`: rows are taken in order while both the row count and the total of their
/// compact JSON text stay within it. At most `bound.rows` rows are read from the iterator.
fn first_rows<E>(rows: impl Iterator<Item = Result<Vec<Value>, E>>, bound: AnswerBound) -> Result<Vec<Vec<Value>>, E> {
    let mut kept = vec![];
    let mut text_bytes = 0u64;
    for row in rows.take(usize::try_from(bound.rows).unwrap_or(usize::MAX)) {
        let row = row?;
        let size = serde_json::to_vec(&row).map_or(u64::MAX, |text| text.len() as u64);
        text_bytes = text_bytes.saturating_add(size);
        if text_bytes > bound.row_text_bytes {
            break;
        }
        kept.push(row);
    }
    Ok(kept)
}

/// Child side: the rows of an `Ok` call to store, rendered as PostgreSQL output text. Within `bound`, every row and no
/// summary (the wire stays in `outcome`); over it, the first rows and their [`StoredAnswer`], with the wire taken out
/// of `outcome`. Only the stored rows are rendered.
pub(super) fn stored_rows(outcome: &mut CallOutcome, rows: &[Vec<HostValue>], bound: AnswerBound) -> Result<(Vec<Vec<Value>>, Option<StoredAnswer>), NonUtf8Text> {
    let kept = first_rows(rows.iter().map(|row| row.iter().map(value_json).collect()), bound)?;
    if kept.len() == rows.len() {
        return Ok((kept, None));
    }
    let wire = outcome.result_wire.take().unwrap_or_default();
    let stored = StoredAnswer::of(&wire, rows.len(), kept.len(), bound);
    Ok((kept, Some(stored)))
}

/// The largest result wire a record keeps in full: 4 MiB. A kept answer adds its wire as hex (at most 8 MiB) and its
/// rows as text to a worker result file, and its rows to a record of served answers.
pub const KEPT_WIRE_MAX_BYTES: u64 = 4 << 20;

/// The record rule a record was stored under (module documentation), as the record names it (`answer_storage`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnswerStorage {
    /// 1: each distinct answer at most once per record, in full only when its result wire is at most
    /// `kept_wire_max_bytes`; every call keeps its [`AnswerDigest`].
    pub version: u32,
    pub kept_wire_max_bytes: u64,
}

impl AnswerStorage {
    /// The rule of this build.
    pub const CURRENT: AnswerStorage = AnswerStorage { version: 1, kept_wire_max_bytes: KEPT_WIRE_MAX_BYTES };

    /// The rule in words, for records.
    pub fn describe(&self) -> String {
        format!(
            "each distinct answer (equal SHA-256 of its result wire) is stored at most once per record, in full only when its result wire is at most {} bytes; every call keeps the SHA-256 and size of its result wire and its row count",
            self.kept_wire_max_bytes
        )
    }

    /// The rule as a record names it: `{"version", "kept_wire_max_bytes", "meaning"}`.
    pub fn record(&self) -> Value {
        json!({"version":self.version,"kept_wire_max_bytes":self.kept_wire_max_bytes,"meaning":self.describe()})
    }
}

/// Where a record keeps one call's answer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnswerKept {
    /// Here, in full (its rows and result wire as the child wrote them).
    InFull,
    /// Here, as the child stored it under its bound: the first rows and the [`StoredAnswer`] summary.
    FirstRows,
    /// Not here: an earlier call (or cell) of the same record keeps the same answer (equal SHA-256).
    AsEarlier,
    /// Nowhere: its result wire is over the rule's bound ([`KEPT_WIRE_MAX_BYTES`]); only this digest.
    DigestOnly,
    /// In a child's result file only: the wire is the file [`side_file_name`] beside it (an answer over the rule's bound,
    /// written as bytes, not hex: `super::child::readable_answers`); the parent reads it back and removes it.
    InFile,
}

/// The file beside a child's result file that holds the result wire of SHA-256 `sha256` ([`AnswerKept::InFile`]).
pub fn side_file_name(sha256: &str) -> String {
    format!("answer-{sha256}.wire")
}

/// One call's answer as a record keeps it: the SHA-256 and size of its result wire (the exact answer, SQLSpec result
/// codec), its row count (a rows answer), and where the record keeps it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnswerDigest {
    pub wire_sha256: String,
    pub wire_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rows: Option<u64>,
    pub kept: AnswerKept,
}

/// The answers one record has stored so far (by the SHA-256 of their result wires) under its rule (`Default`:
/// [`AnswerStorage::CURRENT`]).
#[derive(Debug)]
pub struct KeptAnswers {
    rule: AnswerStorage,
    stored: BTreeSet<String>,
}

impl Default for KeptAnswers {
    fn default() -> Self {
        Self::under(AnswerStorage::CURRENT)
    }
}

impl KeptAnswers {
    /// A record that stores its answers under `rule`.
    pub fn under(rule: AnswerStorage) -> Self {
        Self { rule, stored: BTreeSet::new() }
    }

    /// The digest of an answer (`wire_sha256`, `wire_bytes`, `rows`) as this record keeps it, in record order: as an
    /// earlier answer of the record that is stored; else as the child stored it (`child_bounded`: its first rows), in
    /// full within the bound, or as its digest only over it.
    fn keep(&mut self, wire_sha256: String, wire_bytes: u64, rows: Option<u64>, child_bounded: bool) -> AnswerDigest {
        let kept = if self.stored.contains(&wire_sha256) {
            AnswerKept::AsEarlier
        } else if child_bounded {
            AnswerKept::FirstRows
        } else if wire_bytes <= self.rule.kept_wire_max_bytes {
            AnswerKept::InFull
        } else {
            AnswerKept::DigestOnly
        };
        if matches!(kept, AnswerKept::InFull | AnswerKept::FirstRows) {
            self.stored.insert(wire_sha256.clone());
        }
        AnswerDigest { wire_sha256, wire_bytes, rows, kept }
    }

    /// The digest of `observation`'s answer (its result wire, or the summary the child stored under its bound), or
    /// `None` for a call without an answer wire.
    fn observation(&mut self, observation: &CallObservation) -> Option<AnswerDigest> {
        match (&observation.stored_answer, observation.outcome.result_wire.as_deref()) {
            (Some(stored), _) => Some(self.keep(stored.wire_sha256.clone(), stored.wire_bytes, Some(stored.rows), true)),
            (None, Some(wire)) => Some(self.keep(wire_sha256(wire), wire.len() as u64, observation.rows.as_ref().map(|rows| rows.len() as u64), false)),
            (None, None) => None,
        }
    }
}

/// Parent side, the record rule `rule` over one result's calls: every call of `observations` with an answer gets its
/// [`AnswerDigest`] (`CallObservation::answer_digest`; the observations keep every answer in full), in call order, the
/// first call of each distinct answer keeping it. Returns the observations as the result file stores them (a call whose
/// answer is kept elsewhere or not at all without its rows and result wire), or `None` when no call has an answer (a
/// build job).
pub(super) fn stored_observations(observations: &mut [CallObservation], rule: AnswerStorage) -> Option<Vec<CallObservation>> {
    let mut kept = KeptAnswers::under(rule);
    let mut answered = false;
    let stored = observations
        .iter_mut()
        .map(|observation| {
            let Some(digest) = kept.observation(observation) else { return observation.clone() };
            answered = true;
            let here = matches!(digest.kept, AnswerKept::InFull | AnswerKept::FirstRows);
            observation.answer_digest = Some(digest);
            if here { observation.clone() } else { without_answer(observation) }
        })
        .collect();
    answered.then_some(stored)
}

/// Parent side, before the record rule: every call whose wire the child wrote beside its result file (its digest kept
/// `in_file`, in the result file's directory `dir`) gets it back (checked by its SHA-256; the file is removed), and every
/// call that the child wrote as an earlier call's answer (its digest kept `as_earlier` and no result wire: a child writes
/// each distinct answer once, `super::child::readable_answers`) gets that call's result wire and rows again, so the
/// result the parent returns keeps every answer in full (module documentation; nothing decoded). `Err` names a call
/// whose answer is not in the result or beside it.
pub(super) fn restore_answers_of_earlier_calls(observations: &mut [CallObservation], dir: &std::path::Path) -> Result<(), String> {
    for observation in observations.iter_mut().filter(|o| o.outcome.result_wire.is_none() && o.answer_digest.as_ref().is_some_and(|d| d.kept == AnswerKept::InFile)) {
        let sha = observation.answer_digest.as_ref().map(|d| d.wire_sha256.clone()).unwrap_or_default();
        let file = dir.join(side_file_name(&sha));
        let wire = std::fs::read(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        if wire_sha256(&wire) != sha {
            return Err(format!("{}: its SHA-256 is not the one its call names ({sha})", file.display()));
        }
        let _ = std::fs::remove_file(&file);
        observation.outcome.result_wire = Some(wire);
        observation.answer_digest = None;
    }
    let pending = |o: &CallObservation| o.outcome.result_wire.is_none() && o.answer_digest.as_ref().is_some_and(|d| d.kept == AnswerKept::AsEarlier);
    if !observations.iter().any(pending) {
        return Ok(());
    }
    let mut first_of: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    for index in 0..observations.len() {
        if let Some(wire) = observations[index].outcome.result_wire.as_deref() {
            first_of.entry(wire_sha256(wire)).or_insert(index);
            continue;
        }
        if !pending(&observations[index]) {
            continue;
        }
        let sha = observations[index].answer_digest.as_ref().map(|d| d.wire_sha256.clone()).unwrap_or_default();
        let earlier = *first_of.get(&sha).ok_or_else(|| format!("call {index} names the answer of an earlier call (SHA-256 {sha}), which the result does not hold"))?;
        let (wire, rows) = (observations[earlier].outcome.result_wire.clone(), observations[earlier].rows.clone());
        let observation = &mut observations[index];
        observation.outcome.result_wire = wire;
        observation.rows = rows;
        observation.answer_digest = None;
    }
    Ok(())
}

/// `observation` without its answer: no rows and no result wire; every other field copied.
fn without_answer(observation: &CallObservation) -> CallObservation {
    let outcome = &observation.outcome;
    CallObservation {
        binding: observation.binding,
        workers: observation.workers,
        repetition: observation.repetition,
        outcome: CallOutcome {
            status: outcome.status,
            sql_error: outcome.sql_error,
            result_wire: None,
            parts_delivered: outcome.parts_delivered,
            dispatch: outcome.dispatch.clone(),
            usage: outcome.usage.clone(),
            storage_requests: outcome.storage_requests.clone(),
            pool_profile: outcome.pool_profile.clone(),
        },
        rows: None,
        sql_error: observation.sql_error.clone(),
        process_io: observation.process_io,
        peak_anon_bytes: observation.peak_anon_bytes,
        samples: observation.samples.clone(),
        stored_answer: observation.stored_answer.clone(),
        answer_digest: observation.answer_digest.clone(),
    }
}

/// The record form of `answer` (the answer of the call `outcome`) in a record that stores its answers under the record
/// rule (`kept`: the record's answers so far): a rows answer is `{"status":"ok", "row_count", "wire_bytes",
/// "wire_sha256", "kept"}`, with `"rows"` (as [`QueryAnswer::record`] gives them) only when kept in full; every other
/// answer is [`QueryAnswer::record`]'s form.
pub fn answer_record(answer: &QueryAnswer, outcome: &CallOutcome, kept: &mut KeptAnswers) -> Result<Value, AnswerError> {
    let (QueryAnswer::Rows(rows), Some(wire)) = (answer, outcome.result_wire.as_deref()) else { return answer.record() };
    let digest = kept.keep(wire_sha256(wire), wire.len() as u64, Some(rows.len() as u64), false);
    let mut record = json!({"status":"ok","row_count":rows.len(),"wire_bytes":digest.wire_bytes,"wire_sha256":digest.wire_sha256,"kept":digest.kept});
    if digest.kept == AnswerKept::InFull {
        record["rows"] = json!(rows_json(rows)?);
    }
    Ok(record)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{CallStatus, CallUsage, DispatchEvidence};
    use gendb_sqlspec::codec::encode_result_rows;

    /// A rule with a small bound (1 KiB of result wire), so that the tests' large answers stay small.
    const SMALL_RULE: AnswerStorage = AnswerStorage { version: 1, kept_wire_max_bytes: 1 << 10 };

    fn answer(rows: usize, text: &str) -> Vec<Vec<HostValue>> {
        (0..rows).map(|i| vec![HostValue::Int(i as i64), HostValue::Text(text.as_bytes().to_vec())]).collect()
    }

    fn ok_outcome(rows: &[Vec<HostValue>]) -> CallOutcome {
        CallOutcome {
            status: CallStatus::Ok,
            sql_error: None,
            result_wire: Some(encode_result_rows(rows)),
            parts_delivered: 0,
            dispatch: DispatchEvidence::default(),
            usage: CallUsage::default(),
            storage_requests: vec![],
            pool_profile: None,
        }
    }

    /// The child's observation of a call answering `rows` (as `super::super::child::observed_query` without a bound).
    fn observed(repetition: u32, rows: &[Vec<HostValue>]) -> CallObservation {
        CallObservation {
            binding: Some(0),
            workers: 4,
            repetition,
            outcome: ok_outcome(rows),
            rows: Some(rows_json(rows).unwrap()),
            sql_error: None,
            process_io: None,
            peak_anon_bytes: Some(7),
            samples: None,
            stored_answer: None,
            answer_digest: None,
        }
    }

    /// Over the row bound the child keeps the first rows, the count, the wire's size and SHA-256, and drops the wire;
    /// within the bound it stores every row and keeps the wire. The byte bound cuts wide rows too.
    #[test]
    fn the_child_stores_an_answer_over_the_bound_as_its_summary_and_first_rows() {
        let bound = AnswerBound { rows: 3, row_text_bytes: 1 << 20 };
        let many = answer(10, "x");
        let mut outcome = ok_outcome(&many);
        let wire = outcome.result_wire.clone().unwrap();
        let (kept, stored) = stored_rows(&mut outcome, &many, bound).unwrap();
        let stored = stored.expect("over the bound");
        assert_eq!(kept, (0..3).map(|i| vec![Value::from(i), Value::from("x")]).collect::<Vec<_>>());
        assert_eq!((stored.rows, stored.stored_rows, stored.wire_bytes), (10, 3, wire.len() as u64));
        assert_eq!(stored.wire_sha256, Sha256::digest(&wire).iter().map(|b| format!("{b:02x}")).collect::<String>());
        assert!(outcome.result_wire.is_none(), "the full answer is not stored");
        assert!(stored.describe().starts_with("10 rows; stored: the first 3 rows (at most 3 rows and 1048576 bytes of row text), the rest not stored; SHA-256 of the result wire "));

        let few = answer(3, "x");
        let mut outcome = ok_outcome(&few);
        let (kept, stored) = stored_rows(&mut outcome, &few, bound).unwrap();
        assert!(stored.is_none() && kept.len() == 3 && outcome.result_wire.is_some(), "an answer within the bound is stored in full");

        let wide = answer(3, &"y".repeat(100));
        let mut outcome = ok_outcome(&wide);
        let (kept, stored) = stored_rows(&mut outcome, &wide, AnswerBound { rows: 3, row_text_bytes: 250 }).unwrap();
        assert_eq!((kept.len(), stored.map(|s| s.stored_rows)), (2, Some(2)), "two rows of 106 bytes fit 250 bytes, three do not");
    }

    /// The record rule over one result: the first call of a small answer keeps it in full, a later equal call only its
    /// digest (`as_earlier`), a different small answer is kept again, an answer over the bound is kept nowhere
    /// (`digest_only`, every call), and a call the child stored bounded keeps its first rows once. Every call has its
    /// digest; the observations in memory keep every answer; the stored ones drop exactly rows and wire.
    #[test]
    fn a_result_keeps_each_distinct_answer_once_and_only_small_ones() {
        let small = answer(3, "s");
        let other = answer(2, "o");
        let large = answer(200, "a large answer!");
        let large_wire = encode_result_rows(&large).len() as u64;
        assert!(large_wire > SMALL_RULE.kept_wire_max_bytes && encode_result_rows(&small).len() as u64 <= SMALL_RULE.kept_wire_max_bytes, "{large_wire}");
        let mut bounded = observed(0, &answer(10, "b"));
        let (first, summary) = stored_rows(&mut bounded.outcome, &answer(10, "b"), AnswerBound { rows: 2, row_text_bytes: 1 << 20 }).unwrap();
        (bounded.rows, bounded.stored_answer) = (Some(first), summary);
        let mut calls = vec![observed(0, &small), observed(1, &small), observed(2, &other), observed(3, &large), observed(4, &large), bounded.clone(), bounded];
        let refused = CallObservation { outcome: CallOutcome { status: CallStatus::ParamRefused, result_wire: None, ..ok_outcome(&[]) }, rows: None, ..observed(5, &[]) };
        calls.push(refused.clone());
        let full = calls.clone();
        let stored = stored_observations(&mut calls, SMALL_RULE).expect("calls with answers");
        let kept: Vec<Option<AnswerKept>> = calls.iter().map(|c| c.answer_digest.as_ref().map(|d| d.kept)).collect();
        use AnswerKept::*;
        assert_eq!(kept, [Some(InFull), Some(AsEarlier), Some(InFull), Some(DigestOnly), Some(DigestOnly), Some(FirstRows), Some(AsEarlier), None]);
        let digest = calls[3].answer_digest.as_ref().unwrap();
        assert_eq!((digest.wire_bytes, digest.rows, digest.wire_sha256.clone()), (large_wire, Some(200), wire_sha256(&encode_result_rows(&large))));
        assert_eq!(calls[0].answer_digest.as_ref().unwrap().wire_sha256, calls[1].answer_digest.as_ref().unwrap().wire_sha256, "equal answers, equal hashes");
        assert_eq!(calls[5].answer_digest.as_ref().unwrap().wire_sha256, calls[5].stored_answer.as_ref().unwrap().wire_sha256, "a bounded call's digest is the child's");
        for (memory, before) in calls.iter().zip(&full) {
            assert_eq!((&memory.rows, &memory.outcome), (&before.rows, &before.outcome), "the caller keeps every answer");
        }
        for (i, (file, memory)) in stored.iter().zip(&calls).enumerate() {
            let here = matches!(memory.answer_digest.as_ref().map(|d| d.kept), Some(InFull | FirstRows) | None);
            assert_eq!(file.answer_digest, memory.answer_digest, "call {i}");
            assert_eq!((file.rows.is_some(), file.outcome.result_wire.is_some()), (here && memory.rows.is_some(), here && memory.outcome.result_wire.is_some()), "call {i}");
            assert_eq!((file.outcome.usage.wall_ns, file.peak_anon_bytes, file.repetition, &file.stored_answer), (memory.outcome.usage.wall_ns, memory.peak_anon_bytes, memory.repetition, &memory.stored_answer));
        }
        let (stored_bytes, every_answer) = (serde_json::to_vec(&stored).unwrap().len(), serde_json::to_vec(&full).unwrap().len());
        assert!(stored_bytes * 2 < every_answer, "the large answer is not stored: {stored_bytes} of {every_answer} bytes");
        assert!(stored_observations(&mut [refused], SMALL_RULE).is_none(), "no answer, nothing to store again");
    }

    /// Records of served answers: a rows answer kept in full has the rows of `QueryAnswer::record` and its digest; the
    /// same answer again, or one over the bound, has the digest without rows; other answers keep their record form.
    #[test]
    fn a_record_of_served_answers_keeps_each_distinct_small_answer_once() {
        let rows = answer(2, "r");
        let outcome = ok_outcome(&rows);
        let served = QueryAnswer::Rows(rows.clone());
        let mut kept = KeptAnswers::default();
        let first = answer_record(&served, &outcome, &mut kept).unwrap();
        let sha = wire_sha256(outcome.result_wire.as_deref().unwrap());
        assert_eq!(first, json!({"status":"ok","rows":served.record().unwrap()["rows"],"row_count":2,"wire_bytes":outcome.result_wire.as_ref().unwrap().len(),"wire_sha256":sha,"kept":"in_full"}));
        let again = answer_record(&served, &outcome, &mut kept).unwrap();
        assert_eq!((again.get("rows"), &again["kept"], &again["wire_sha256"]), (None, &json!("as_earlier"), &json!(sha)));
        let large = answer(200, "a large answer!");
        let large_outcome = ok_outcome(&large);
        let over = answer_record(&QueryAnswer::Rows(large), &large_outcome, &mut KeptAnswers::under(SMALL_RULE)).unwrap();
        assert_eq!((over.get("rows"), &over["kept"], &over["row_count"]), (None, &json!("digest_only"), &json!(200)));
        let capacity = CallOutcome { status: CallStatus::Capacity, result_wire: Some(b"GSQLRS1\0\x02".to_vec()), ..ok_outcome(&[]) };
        assert_eq!(answer_record(&QueryAnswer::Capacity, &capacity, &mut kept).unwrap(), QueryAnswer::Capacity.record().unwrap());
        assert_eq!(AnswerStorage::CURRENT, AnswerStorage { version: 1, kept_wire_max_bytes: 4_194_304 });
        assert_eq!(serde_json::to_value(AnswerStorage::CURRENT).unwrap(), json!({"version":1,"kept_wire_max_bytes":4_194_304}));
    }
}
