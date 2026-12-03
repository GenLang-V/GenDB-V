//! The step's two-part score, the noise-aware order of the versions, success and the stop. Pure functions of the
//! session's trials and the step's facts in the prepared context
//! (`context["cases"]`, `step_role::StepRole` refreshes them).
//!
//! - **A dataset's score** ([`dataset_score`]): a given dataset or a held case; its cells carry their baselines (the
//!   faster baseline's time at that cell, and DuckDB's and Umbra's where known, `evaluation::cell::TargetedCell`), and
//!   its score `(F, G)` is the kind's aggregate over them (template kind: the geometric mean of time over target;
//!   engine kind: per worker count the total over the faster baseline's total, summed;
//!   `evaluation::score::Aggregate::dataset_score`). An unfinished cell enters at the call limit.
//! - **The two-part score** of one side of a comparison ([`two_part`]): `F` the finished cells of every dataset;
//!   `G = G_given + G_cases`, two terms of equal weight: `G_given` the given datasets' `G` (one given dataset: its `G`;
//!   several, as the engine kind's counted workloads: grouped at equal weight), `G_cases` the cases' `G` grouped at
//!   equal weight (`evaluation::score::Aggregate::group`), so every case weighs the same; and its **cliff cells**
//!   (`evaluation::cell::TargetedCell::is_cliff`: not finished, or its time above the larger of 1 s and 10 times its
//!   target).
//! - **The order** ([`compare`], one function for both kinds): a
//!   submission and the head are timed in one window on every given dataset and on every held case (the submission's
//!   record, `measurements::STEP_FIELD`). A race that failed: the head stays. Otherwise, in this order: (1) fewer **cliff
//!   cells** in this race replace the head and more never do (a count, no noise applies); (2) with as many, more passed
//!   **success tests** in this race replace it and fewer never do ([`SuccessTests`]: one test per worker count for each
//!   part of success, the given data and, when the race holds a case, the cases; a part's test at a worker count passes
//!   when every cell of that part finished and the kind's aggregate over them at that worker count is below 1: the
//!   tests of [`success`]'s part "fast" counted test by test on this race's cells; a count, no noise applies); (3) with
//!   as many passed, `G` beyond the noise interval of `G` (the head's own, on the same datasets, measured in this
//!   evaluation when a comparison first needs it, or reused from an earlier comparison with the same head on the same
//!   datasets, `measurements::measure_noise`): the submission's `G` over the head's below it replaces the head, above
//!   it never; (4) **inside the noise** (the comparison cannot say slower or faster) the submission replaces the head:
//!   the newest version wins, so that a fix that no case measures is not dropped; not when its code is identical (the
//!   same version; the controller never races an unchanged resubmission: `controller::run`,
//!   `unchanged_effective_candidate`). Every noise interval holds 1 (`[1/h, h]`), so without the head's interval a
//!   ratio below 1 replaces the head under (3) or (4) alike; the band of the noise ([`noise_band`] by the comparison's
//!   held cases) decides what no interval could change: above its upper edge the head stays (beyond every interval
//!   recorded); only a ratio from 1 to the upper edge needs the noise ([`Decision::needs_noise`]). The decision is
//!   recorded with the submission, under the interval of its time (`noise_interval`, `null` when not needed), with the
//!   rule that decided (`cliff_cells`, `success_tests`, `score`, `noise`; `race_failed`; `finished_cells` in older
//!   records), both sides' cliff cells and passed tests.
//! - **The head** ([`head_chain`]): E0 first; each recorded version, in order, that was raced against the head of its
//!   time and replaced it (its recorded decision; a record without one is compared again) is the head from then on. The versions are the subject's, as the step's facts list them
//!   (`context["cases"]["versions"]`: template kind every eligible submission of the session; engine kind every admitted
//!   version of the run, each admitted because it replaced the head). The selection order ([`selection_order`]) is that
//!   chain, newest first, as the session's trials (a head of an earlier session has none), so the qualification tries
//!   the head, then the heads before it; a version that never replaced a head is not selected.
//! - **Success** of the head ([`success`]): two parts, both required.
//!   **Fast** (`fast`): one test on two sets of cells: every cell of the head finished, and at every worker count the
//!   kind's aggregate over the cells of the head's time is below 1 (template kind: the geometric mean of time over
//!   target; engine kind: the total over the faster baseline's total; it beats the faster of DuckDB and Umbra, hence
//!   both, there). (a) The cases: at least one held case, over every case cell (each version's timing on the case,
//!   `measurements::case_timing`); a held case where the head is not timed yet (its timing interrupted or still running)
//!   leaves the condition not measured yet, never unfinished. (b) The given data: over every cell of every given
//!   dataset, the head's cells in the timing that first timed it there ([`given_cells`]: a submission's race against the
//!   head it replaced, its step record's given datasets; E0's own evaluation, or its first race against itself where its
//!   kind's evaluation times no given cell, `measurements` records it). **No very bad test** (`no_cliff`): the head has
//!   no cliff cell among those same cells, on the given data and on every held case; each cliff cell is listed with its
//!   dataset, binding, workers, state and target. No noise interval and no other version is part of either part.
//! - **Information against the incumbent** ([`against_incumbent`]): the head's `G_given` over E0's in one window (its own
//!   race when E0 was the head it replaced, else its races against E0 at the session's close,
//!   `measurements::information_at_close`, or, in older records, at its replacement, `against_e0`), with the
//!   noise interval of `G_given` when the head's own noise was measured (a comparison needed it); before the close a head
//!   that did not replace E0 has none (`at_close`). Published in the status (`information_against_incumbent`), the facts
//!   and the pages. It decides nothing.
//! - **A submission's own conditions** ([`race_conditions`]): the test of both conditions and its cliff cells on the
//!   submission's cells in its race against the head (its case cells and its given cells there), shown beside the
//!   selected version's in the facts; information, it decides nothing. Both sides' success tests in that race, test by
//!   test with each test's target ([`race_tests`]), are shown in the feedback: the tests that the order counts.
//! - **The step's status** ([`status`]): `met` exactly when the head succeeds (both parts). The selected
//!   version's report (`report`; a later report of another version apart, `later_report`) is published with it, its `open` weaknesses and its coverage record's counts
//!   by decision (`coverage`); neither is ever a condition. The step does not stop on success: the author ends it by its
//!   first unchanged resubmission whose report keeps the form (`step_role::StepPolicy`, `StopReason::StepEndedByAuthor`),
//!   or the ledger's budget or submission limit does.
//!
//! `G` is kept in integer billionths (`evaluation::score::NormalizedTime`); the noise interval of the order, the bound 1
//! of success and the cliff limit are the thresholds that decide, measured or exact; the band [`NOISE_BAND_LOWS`] only
//! says when the measured interval is needed, derived from every interval recorded (its documentation), never tuned to a
//! session.

use super::measurements::STEP_FIELD;
use super::subject::E0;
use crate::controller::Trial;
use crate::evaluation::cell::{CLIFF_RULE, CellStatus, TargetedCell, cliff_limit_ns};
use crate::evaluation::noise::{Difference, NoiseInterval, classify_ratio};
use crate::evaluation::score::{Aggregate, DatasetScore, NormalizedTime, Score};
use gendb_runtime::worker::UnfinishedReason;
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// `objective.kind` of the step.
pub const STEP_OBJECTIVE: &str = "robust_step";

/// The rule as records and the prompt state it.
pub const STEP_RULE: &str = "the step of robust code synthesis: every submission is timed against the head in one window (the interleaved race) on every given dataset and on every held case, each side of a cell 1 warm + 3 hot calls, the median hot call, each hot call stopped at the cell's stop limit (the warm call at the call limit; the stop limit the larger of 10 s and the cliff limit, the cliff limit being the larger of 1 s and 10 times the cell's target, the faster baseline's time there), 1 warm + 1 hot call where the side's first hot call was above the cliff limit; a cliff cell is a cell that is not finished (a cell stopped at its stop limit is above the cliff limit) or whose time is above the cliff limit; per side its cliff cells, F (finished cells) and G = G_given + G_cases under the kind's aggregate (template kind: each a geometric mean of the cell time over the faster baseline's time at that cell; engine kind: per worker count the total over the faster baseline's total, summed; G_given groups several given datasets and G_cases the cases at equal weight; a cell that did not finish at the call limit); the submission replaces the head when its race has fewer cliff cells, and never when it has more; with as many, when it passes more success tests in this race (one test per worker count for the given data and, when the race holds a case, for the cases: every cell of that part finished and the aggregate over that part's cells at that worker count below 1; a count, no noise applies), and never when it passes fewer; with as many passed, when its G over the head's is below the noise interval of G, never when it is above it, and inside the noise (the newest version wins) unless its code is identical (the head's own noise: the head against itself in one window on every dataset of the score, on the cells where both sides finished, measured in the evaluation of the first submission whose comparison with that head reaches this step with a ratio from 1 to the upper edge of the band, the band's low edge by the comparison's held cases (0.87 with none, 0.75 with 1, 0.86 with 2, 0.90 with 3, 0.92 with 4, 0.94 with 5 or more) and its upper edge its inverse, on every dataset it lacks then, and reused while the head and its datasets are unchanged); without the head's interval a ratio below 1 replaces the head (below the noise or inside it) and one above the upper edge does not (beyond every noise interval recorded for that many cases); the incumbent is the first head; success has two parts: fast (one test on the cases and on the given data: at least one case, every case cell of the head finished and at every worker count the aggregate over the case cells below 1; every given cell of the head finished (its cells in the timing that first timed it there: a submission's race against the head it replaced, the incumbent's own evaluation or its first race against itself) and at every worker count the aggregate over the given cells below 1) and no very bad test (no cliff cell of the head among those cells, on the given data and on every held case); the head against the incumbent in one window on the given data (G_given over the incumbent's, with the head's noise of G_given when measured; timed once at the session's close unless the head's own race was against the incumbent) is published as information and decides nothing; the step's status is met exactly on success; the session ends at the author's first unchanged resubmission whose report keeps the form (one whose report is invalid or missing counts and does not end it), or at the budget or the submission limit; the published report is the selected version's (a later report of another version is published apart); the report's open weaknesses are published, never a condition; the report's coverage record and its properties are published, never a condition";

/// A dataset's name in the step's records: `given` for the subject's own given data, another given dataset by its name
/// (engine kind: a counted workload), a held case by its name.
pub const GIVEN: &str = "given";

/// The lower edge of the band where the head's noise interval could change a comparison's decision, by the number of
/// held cases in the comparison (index; 5 for five or more): module documentation, the order's third step. Every
/// interval is `[1/h, h]`, and it narrows as cases join, because `G_cases` averages the cases at equal weight. The
/// widest interval of `G` recorded in earlier step runs (GenDB's bootstrap over every score state that each head's
/// recorded A/A races allow: the given data and every subset of its cases), by held cases: 0: low 0.8968 (55 states);
/// 1: 0.7945 (185); 2: 0.8918 (339); 3: 0.9244 (424); 4: 0.9417 (408); 5: 0.9543 (300; with all of a head's 4 to 9
/// cases: 0.9589). Each edge widens that widest by a safety factor of 1.25 on `ln h` and rounds down to two decimals
/// (0.8968^1.25 = 0.873 → 0.87; 0.7500; 0.867 → 0.86; 0.906 → 0.90; 0.928 → 0.92; 0.943 → 0.94); more than five cases
/// keep five's edge (more cases narrow the interval further). Every interval that judged a recorded decision had its
/// low at or above 0.9184.
pub const NOISE_BAND_LOWS: [f64; 6] = [0.87, 0.75, 0.86, 0.90, 0.92, 0.94];
/// The band as a rule in words (records state it).
pub const NOISE_BAND_RULE: &str = "the head's noise is measured only for a ratio of G from 1 to the band's upper edge 1/edge, where an interval could change the decision, the edge by the comparison's held cases: 0.87 with none, 0.75 with 1, 0.86 with 2, 0.90 with 3, 0.92 with 4, 0.94 with 5 or more (the widest noise interval of G recorded in earlier step runs for that many cases, widened by a factor of 1.25 in the logarithm), and reused while the head and its datasets are unchanged; a ratio below 1 replaces the head without it (below the noise or inside it, where the newest version wins), one above 1/edge never does";

/// The band of a comparison with `held_cases` held cases ([`NOISE_BAND_LOWS`]): its edge to the edge's inverse.
pub fn noise_band(held_cases: usize) -> NoiseInterval {
    let low = NOISE_BAND_LOWS[held_cases.min(NOISE_BAND_LOWS.len() - 1)];
    NoiseInterval { low, high: 1.0 / low }
}

/// One dataset's score under `aggregate` (module documentation).
pub fn dataset_score(aggregate: Aggregate, cells: &[TargetedCell], call_limit_ns: u64) -> Result<DatasetScore, String> {
    aggregate.dataset_score(cells, call_limit_ns).map_err(|e| e.to_string())
}

/// Whether a dataset entry of a step record is a given dataset's (`given`; the template kind's records before the engine
/// kind name only one, `given`).
pub fn is_given(dataset: &Value) -> bool {
    dataset["given"] == true || dataset["dataset"] == GIVEN
}

/// The score of several datasets' scores at equal weight; one dataset's is its own.
fn grouped(aggregate: Aggregate, scores: &[Score]) -> Option<Score> {
    match scores {
        [one] => Some(*one),
        many => aggregate.group(many),
    }
}

/// One side's two-part score in a comparison (module documentation).
#[derive(Clone, Debug, PartialEq)]
pub struct TwoPart {
    /// `G_given`.
    pub given: Score,
    /// `G_cases`; `None` without a held case.
    pub cases: Option<Score>,
    /// `F` over every dataset and `G = G_given + G_cases`.
    pub total: Score,
    /// Every cell of every dataset.
    pub cells: usize,
    /// Per worker count, the geometric mean over every case cell at that count of time over target.
    pub cases_by_workers: BTreeMap<usize, NormalizedTime>,
    /// Every case cell finished (false without a case).
    pub cases_finished: bool,
    /// The cliff cells of every dataset (`evaluation::cell::TargetedCell::is_cliff`).
    pub cliff_cells: usize,
}

impl TwoPart {
    /// The record of a side's score; every `G` and ratio is its `NormalizedTime` (exact decimal text).
    pub fn view(&self) -> Value {
        json!({"finished":self.total.finished,"cells":self.cells,"cliff_cells":self.cliff_cells,"g_given":self.given.normalized_time,"g_cases":self.cases.map(|c| c.normalized_time),
            "g":self.total.normalized_time,"cases_finished":self.cases_finished,
            "cases_by_workers":self.cases_by_workers.iter().map(|(w, r)| json!({"workers":w,"ratio":r})).collect::<Vec<_>>()})
    }
}

/// The two-part score of the cells `given` (one list per given dataset) and `cases` (one list per held case) under
/// `aggregate`.
pub fn two_part(aggregate: Aggregate, given: &[Vec<TargetedCell>], cases: &[Vec<TargetedCell>], call_limit_ns: u64) -> Result<TwoPart, String> {
    let given_scores = given.iter().map(|g| dataset_score(aggregate, g, call_limit_ns).map(|s| s.score)).collect::<Result<Vec<Score>, String>>()?;
    let given_score = grouped(aggregate, &given_scores).ok_or("no given dataset was timed")?;
    let case_scores = cases.iter().map(|c| dataset_score(aggregate, c, call_limit_ns).map(|s| s.score)).collect::<Result<Vec<Score>, String>>()?;
    let cases_score = aggregate.group(&case_scores);
    let pooled: Vec<TargetedCell> = cases.iter().flatten().cloned().collect();
    let cases_by_workers = if pooled.is_empty() { BTreeMap::new() } else { dataset_score(aggregate, &pooled, call_limit_ns)?.by_workers };
    let finished = given_score.finished + cases_score.map_or(0, |c| c.finished);
    let billionths = given_score.normalized_time.billionths().checked_add(cases_score.map_or(0, |c| c.normalized_time.billionths())).ok_or("G overflows")?;
    Ok(TwoPart {
        given: given_score,
        cases: cases_score,
        total: Score { finished, normalized_time: NormalizedTime::from_billionths(billionths) },
        cells: given.iter().map(Vec::len).sum::<usize>() + pooled.len(),
        cases_by_workers,
        cases_finished: !pooled.is_empty() && pooled.iter().all(|c| c.cell.is_finished()),
        cliff_cells: given.iter().flatten().chain(&pooled).filter(|c| c.is_cliff(call_limit_ns)).count(),
    })
}

/// The cliff cells among `cells` of the dataset `dataset` (`given`: a given dataset) under the call limit `limit`, as the
/// status and the pages name them: the dataset, the cell, its state (its time where it finished), its target and its
/// cliff limit.
pub fn cliff_list(dataset: &str, given: bool, cells: &[TargetedCell], limit: u64) -> Vec<Value> {
    cells.iter().filter(|c| c.is_cliff(limit)).map(|c| json!({"dataset":dataset,"given":given,"template":c.template,"binding":c.binding,"workers":c.workers,"cell":c.cell,
        "target_ns":c.target_ns,"cliff_limit_ns":cliff_limit_ns(c.target_ns)})).collect()
}

/// The cells of one side (`head` or `candidate`) of a dataset entry of a step record.
fn side_cells(dataset: &Value, side: &str) -> Result<Vec<TargetedCell>, String> {
    serde_json::from_value(dataset["cells"][side].clone()).map_err(|e| format!("the {side}'s cells on {}: {e}", dataset["dataset"]))
}

/// The success tests one side of a race passes (module documentation): `of` tests, one per worker count for each part
/// (the given data; the cases when the race holds a case), `passed` of them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SuccessTests {
    pub passed: usize,
    pub of: usize,
}

impl std::ops::Add for SuccessTests {
    type Output = SuccessTests;
    fn add(self, other: SuccessTests) -> SuccessTests {
        SuccessTests { passed: self.passed + other.passed, of: self.of + other.of }
    }
}

/// The success tests of one part over its `cells` (every given cell, or every case cell, of one side of a race): one per
/// worker count of the cells; at a worker count the test passes when every cell of the part finished and the kind's
/// aggregate over the part's cells at that worker count is below 1 (so all of them pass exactly when [`beats_both`] is
/// met).
fn part_tests(aggregate: Aggregate, cells: &[TargetedCell], limit: u64) -> SuccessTests {
    let of = cells.iter().map(|c| c.workers).collect::<std::collections::BTreeSet<usize>>().len();
    let every_cell_finished = !cells.is_empty() && cells.iter().all(|c| c.cell.is_finished());
    let passed = if every_cell_finished {
        dataset_score(aggregate, cells, limit).map_or(0, |s| s.by_workers.values().filter(|r| r.billionths() < 1_000_000_000).count())
    } else {
        0
    };
    SuccessTests { passed, of }
}

/// The rule of the order that decided a comparison (module documentation).
pub const RULE_RACE_FAILED: &str = "race_failed";
/// The rule of older records (more finished cells replaced the head); no comparison decides by it.
pub const RULE_FINISHED_CELLS: &str = "finished_cells";
pub const RULE_CLIFF_CELLS: &str = "cliff_cells";
pub const RULE_SUCCESS_TESTS: &str = "success_tests";
pub const RULE_SCORE: &str = "score";
pub const RULE_NOISE: &str = "noise";

/// The noise-aware comparison of a submission with the head of its time (module documentation).
#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub difference: Difference,
    pub replaces_head: bool,
    /// The submission's `G` over the head's (`None` when a race failed).
    pub ratio: Option<f64>,
    pub reason: String,
    /// The rule that decided: [`RULE_RACE_FAILED`], [`RULE_CLIFF_CELLS`], [`RULE_SUCCESS_TESTS`], [`RULE_SCORE`] (`G`
    /// beyond the noise, or below 1 without the head's interval) or [`RULE_NOISE`] (`G` inside the noise: the newest
    /// version wins; or the noise is needed and not measured).
    pub rule: &'static str,
    /// Both sides' scores; `None` when a race failed.
    pub scores: Option<(TwoPart, TwoPart)>,
    /// Both sides' success tests in this race (head, submission); `None` when a race failed.
    pub tests: Option<(SuccessTests, SuccessTests)>,
    /// The comparison reached `G` without the head's interval and its ratio lies where an interval could change the
    /// decision ([`noise_band`]: from 1 to its upper edge): only the head's noise decides it (the head stays meanwhile).
    pub needs_noise: bool,
}

impl Decision {
    pub fn view(&self) -> Value {
        let tests = self.tests.map(|(h, c)| json!({"head":h.passed,"candidate":c.passed,"of":c.of}));
        let cliffs = self.scores.as_ref().map(|(h, c)| json!({"head":h.cliff_cells,"candidate":c.cliff_cells}));
        json!({"difference":self.difference,"replaces_head":self.replaces_head,"ratio":self.ratio,"reason":self.reason,"rule":self.rule,"success_tests":tests,"cliff_cells":cliffs,
            "head_score":self.scores.as_ref().map(|(h, _)| h.view()),"candidate_score":self.scores.as_ref().map(|(_, c)| c.view())})
    }
}

/// The submission's `G` over the head's (a head's `G` of 0: 1 when the submission's is 0 too, else infinite).
fn g_ratio(head: &Score, candidate: &Score) -> f64 {
    let (h, c) = (head.normalized_time.billionths(), candidate.normalized_time.billionths());
    match h {
        0 if c == 0 => 1.0,
        0 => f64::INFINITY,
        _ => c as f64 / h as f64,
    }
}

/// The one order function (module documentation): the submission recorded by `record` (its evaluation's
/// `measurements::STEP_FIELD`) against the head it was raced with, under the noise interval `interval` (`None`: not
/// measured; then a ratio from 1 to the band's upper edge needs it, [`Decision::needs_noise`]).
pub fn compare(record: &Value, interval: Option<&NoiseInterval>) -> Result<Decision, String> {
    let aggregate: Aggregate = serde_json::from_value(record["aggregate"].clone()).map_err(|e| format!("the step record's aggregate: {e}"))?;
    let limit = record["call_limit_ns"].as_u64().ok_or("the step record names no call limit")?;
    let datasets = record["datasets"].as_array().cloned().unwrap_or_default();
    if let Some(failed) = datasets.iter().find(|d| d["status"] != "raced") {
        let reason = format!("the race on {} failed ({}: {}): the selected version stays", failed["dataset"].as_str().unwrap_or("?"), failed["failure"]["side"].as_str().unwrap_or("setup"), failed["failure"]["error"].as_str().unwrap_or("?"));
        return Ok(Decision { difference: Difference::Worse, replaces_head: false, ratio: None, reason, rule: RULE_RACE_FAILED, scores: None, tests: None, needs_noise: false });
    }
    let (given, cases): (Vec<&Value>, Vec<&Value>) = datasets.iter().partition(|d| is_given(d));
    if given.is_empty() {
        return Err("the step record has no race on the given data".into());
    }
    let side = |name: &str| -> Result<(TwoPart, SuccessTests), String> {
        let cells_of = |entries: &[&Value]| entries.iter().map(|d| side_cells(d, name)).collect::<Result<Vec<_>, String>>();
        let (given_cells, case_cells) = (cells_of(&given)?, cells_of(&cases)?);
        let mut tests = part_tests(aggregate, &given_cells.concat(), limit);
        if !cases.is_empty() {
            tests = tests + part_tests(aggregate, &case_cells.concat(), limit);
        }
        Ok((two_part(aggregate, &given_cells, &case_cells, limit)?, tests))
    };
    let ((head, head_tests), (candidate, candidate_tests)) = (side("head")?, side("candidate")?);
    let ratio = g_ratio(&head.total, &candidate.total);
    let decided = |difference: Difference, replaces_head: bool, reason: String, rule: &'static str, needs_noise: bool| Decision {
        difference,
        replaces_head,
        ratio: Some(ratio),
        reason,
        rule,
        scores: Some((head.clone(), candidate.clone())),
        tests: Some((head_tests, candidate_tests)),
        needs_noise,
    };
    let better_or_worse = |replaces: bool| if replaces { Difference::Better } else { Difference::Worse };
    // (1) The cliff cells: a count, no noise applies.
    if head.cliff_cells != candidate.cliff_cells {
        let replaces = candidate.cliff_cells < head.cliff_cells;
        let reason = format!("cliff cells {} vs {} (base first): a count, no noise applies: {}", head.cliff_cells, candidate.cliff_cells, verdict(replaces));
        return Ok(decided(better_or_worse(replaces), replaces, reason, RULE_CLIFF_CELLS, false));
    }
    // (2) The success tests: a count, no noise applies.
    let passed = format!("success tests passed {} vs {} of {} (base first)", head_tests.passed, candidate_tests.passed, candidate_tests.of);
    if head_tests.passed != candidate_tests.passed {
        let replaces = candidate_tests.passed > head_tests.passed;
        let reason = format!("as many cliff cells ({}); {passed}: a count, no noise applies: {}", head.cliff_cells, verdict(replaces));
        return Ok(decided(better_or_worse(replaces), replaces, reason, RULE_SUCCESS_TESTS, false));
    }
    // (3) G beyond the noise, (4) inside it the newest version wins, unless its code is identical: the same version (the
    // controller never races an unchanged resubmission, module documentation).
    let identical = record["head"].is_u64() && record["head"] == record["candidate"];
    let ratio_text = format!("as many cliff cells ({}); {passed}; normalized time ratio {ratio:.4}", head.cliff_cells);
    let Some(interval) = interval else {
        let band = noise_band(cases.len());
        return Ok(match without_noise_words(ratio, &band, identical) {
            Some(why) => {
                let replaces = ratio < 1.0;
                decided(better_or_worse(replaces), replaces, format!("{ratio_text}, {why}: {}", verdict(replaces)), RULE_SCORE, false)
            }
            None => {
                let from = if identical { format!("{:.2}", band.low) } else { "1".to_string() };
                let reason = format!("{ratio_text}: from {from} to {:.4} only the noise of the selected version decides, and it is not measured: {}", band.high, verdict(false));
                decided(Difference::EqualWithinNoise, false, reason, RULE_NOISE, true)
            }
        });
    };
    let against = format!("{ratio_text} against the noise interval [{:.4}, {:.4}]", interval.low, interval.high);
    Ok(match classify_ratio(ratio, interval) {
        Difference::Better => decided(Difference::Better, true, format!("{against}: below it: {}", verdict(true)), RULE_SCORE, false),
        Difference::Worse => decided(Difference::Worse, false, format!("{against}: above it, slower beyond the noise: {}", verdict(false)), RULE_SCORE, false),
        Difference::EqualWithinNoise if identical => decided(Difference::EqualWithinNoise, false, format!("{against}: inside it, and the code is identical: {}", verdict(false)), RULE_NOISE, false),
        Difference::EqualWithinNoise => decided(Difference::EqualWithinNoise, true, format!("{against}: inside it, the newest version wins: {}", verdict(true)), RULE_NOISE, false),
    })
}

/// Why a ratio of `G` decides a comparison without the head's noise interval under its `band` ([`noise_band`];
/// `identical`: the submission's code is the head's, so inside the noise it would not replace it), in the words of the
/// decision, the feedback and the facts; `None` where only the noise decides: from 1 to the band's upper edge (and,
/// for identical code, from the band's lower edge).
pub fn without_noise_words(ratio: f64, band: &NoiseInterval, identical: bool) -> Option<String> {
    if ratio < band.low {
        Some(format!("decided without the noise: below {:.2}, beyond every noise interval recorded", band.low))
    } else if ratio > band.high {
        Some(format!("decided without the noise: above {:.4}, beyond every noise interval recorded", band.high))
    } else if ratio < 1.0 && !identical {
        Some("decided without the noise: below 1, so below the noise or inside it, where the newest version wins".to_string())
    } else {
        None
    }
}

/// The end of a decision's reason.
fn verdict(replaces: bool) -> &'static str {
    if replaces { "the submission replaces the selected version" } else { "the selected version stays" }
}

/// Whether [`compare`] decides the submission recorded by `record` without the head's noise interval: a race failed,
/// the two sides have different numbers of cliff cells or passed different numbers of success tests (counts, no noise
/// applies), or the ratio of `G` lies where no interval could change the decision ([`noise_band`]). The noise of the
/// head is needed exactly otherwise ([`Decision::needs_noise`]; `measurements::on_submission` measures a missing one
/// then).
pub fn decided_without_noise(record: &Value) -> Result<bool, String> {
    Ok(!compare(record, None)?.needs_noise)
}

/// The noise interval of the step's facts, when measured.
fn noise_interval(context: &Value) -> Option<NoiseInterval> {
    serde_json::from_value(context["cases"]["noise"]["interval"].clone()).ok()
}

/// The head after each version (module documentation): E0, then every version that replaced the head of its time, in
/// order. `versions` are the recorded versions with their step records (`measurements::STEP_FIELD` of their
/// evaluations), in any order; none without E0.
pub fn head_chain<'a>(versions: impl IntoIterator<Item = (u32, &'a Value)>, interval: Option<&NoiseInterval>) -> Vec<u32> {
    let mut ordered: Vec<(u32, &Value)> = versions.into_iter().collect();
    ordered.sort_by_key(|(number, _)| *number);
    let mut chain: Vec<u32> = vec![];
    for (number, record) in ordered {
        if number == E0 {
            chain.push(E0);
            continue;
        }
        let Some(&head) = chain.last() else { continue };
        // The decision recorded at its time (under that time's noise interval), else compared again.
        let replaces = record["decision"]["replaces_head"].as_bool().unwrap_or_else(|| compare(record, interval).is_ok_and(|d| d.replaces_head));
        if record["head"].as_u64() == Some(u64::from(head)) && replaces {
            chain.push(number);
        }
    }
    chain
}

/// The eligible trials of the session as (iteration, evaluation).
fn eligible<'a>(trials: &'a [Trial]) -> impl Iterator<Item = (u32, &'a Value)> + 'a {
    trials.iter().filter(|t| t.eligible()).map(|t| (t.iteration, &t.evaluation))
}

/// The subject's recorded versions in the step's facts (`context["cases"]["versions"]`: number, label, the session's
/// iteration it is, and its step record).
fn versions(context: &Value) -> Vec<&Value> {
    context["cases"]["versions"].as_array().map(|v| v.iter().collect()).unwrap_or_default()
}

/// The head chain of the facts' versions under the facts' noise interval.
fn chain_of(context: &Value) -> Vec<u32> {
    head_chain(versions(context).into_iter().filter_map(|v| Some((u32::try_from(v["number"].as_u64()?).ok()?, &v["step"]))), noise_interval(context).as_ref())
}

/// The facts' version numbered `number`.
fn version<'a>(context: &'a Value, number: u32) -> Option<&'a Value> {
    versions(context).into_iter().find(|v| v["number"].as_u64() == Some(u64::from(number)))
}

/// The heads of the session, newest first (module documentation).
pub fn selection_order<'a>(context: &Value, trials: &'a [Trial]) -> Vec<&'a Trial> {
    chain_of(context)
        .iter()
        .rev()
        .filter_map(|&n| version(context, n)?["iteration"].as_u64())
        .filter_map(|i| trials.iter().find(|t| u64::from(t.iteration) == i))
        .collect()
}

/// The cells of `version` on the held case `member` (a member of the step's facts): its recorded cells when its timing
/// there is `timed`; otherwise (a failed timing) every cell of the case unfinished (at the call limit). A version not
/// timed there has no cells to read ([`success`] says so, never unfinished).
fn member_cells(member: &Value, version: u32) -> Vec<TargetedCell> {
    let timing = &member["timings"][version.to_string()];
    if timing["status"] == "timed" {
        if let Ok(cells) = serde_json::from_value::<Vec<TargetedCell>>(timing["cells"].clone()) {
            return cells;
        }
    }
    member["cells"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|c| Some(TargetedCell { template: c["query"].as_str().unwrap_or_default().to_string(), binding: c["binding"].as_str()?.to_string(), workers: c["workers"].as_u64()? as usize,
            cell: CellStatus::Unfinished { reason: UnfinishedReason::ChildFailure }, target_ns: c["target_ns"].as_u64()?, duckdb_ns: c["duckdb_ns"].as_u64(), umbra_ns: c["umbra_ns"].as_u64(),
            hot_calls: None }))
        .collect()
}

/// The test of one condition of [`success`] over `cells` (module documentation): every cell finished and at every
/// worker count the kind's aggregate below 1; with the counts and the aggregate per worker count.
fn beats_both(aggregate: Aggregate, cells: &[TargetedCell], limit: u64) -> Value {
    let by_workers = if cells.is_empty() { Ok(BTreeMap::new()) } else { dataset_score(aggregate, cells, limit).map(|s| s.by_workers) };
    let every_cell_finished = !cells.is_empty() && cells.iter().all(|c| c.cell.is_finished());
    let beats = by_workers.as_ref().is_ok_and(|b| !b.is_empty() && b.values().all(|r| r.billionths() < 1_000_000_000));
    json!({"met":every_cell_finished && beats,"every_cell_finished":every_cell_finished,"finished_cells":cells.iter().filter(|c| c.cell.is_finished()).count(),"cells":cells.len(),
        "error":by_workers.as_ref().err(),
        "by_workers":by_workers.unwrap_or_default().iter().map(|(w, r)| json!({"workers":w,"ratio":r.as_f64(),"beats":r.billionths() < 1_000_000_000})).collect::<Vec<_>>()})
}

/// Both conditions of [`success`]'s part "fast" and its cliff cells (`no_cliff`) tested on the submission's own cells
/// in its race recorded by `record` (module documentation): its case cells (at least one case) and its given cells
/// there; `Null` when a race failed or the record is not readable.
pub fn race_conditions(record: &Value) -> Value {
    let (Ok(aggregate), Some(limit)) = (serde_json::from_value::<Aggregate>(record["aggregate"].clone()), record["call_limit_ns"].as_u64()) else { return Value::Null };
    let datasets = record["datasets"].as_array().cloned().unwrap_or_default();
    if datasets.is_empty() || datasets.iter().any(|d| d["status"] != "raced") {
        return Value::Null;
    }
    let (given, cases): (Vec<&Value>, Vec<&Value>) = datasets.iter().partition(|d| is_given(d));
    let cells_of = |entries: &[&Value]| entries.iter().map(|d| side_cells(d, "candidate")).collect::<Result<Vec<_>, String>>().map(|c| c.concat());
    let (Ok(given_cells), Ok(case_cells)) = (cells_of(&given), cells_of(&cases)) else { return Value::Null };
    let mut cases_condition = beats_both(aggregate, &case_cells, limit);
    cases_condition["met"] = json!(!cases.is_empty() && cases_condition["met"] == true);
    cases_condition["members"] = json!(cases.len());
    let given_condition = beats_both(aggregate, &given_cells, limit);
    let mut cliffs = vec![];
    for entry in given.iter().chain(&cases) {
        let Ok(cells) = side_cells(entry, "candidate") else { return Value::Null };
        cliffs.extend(cliff_list(entry["dataset"].as_str().unwrap_or("?"), is_given(entry), &cells, limit));
    }
    let checked = given_cells.len() + case_cells.len();
    json!({"met":cases_condition["met"] == true && given_condition["met"] == true,"cases":cases_condition,"given":given_condition,
        "no_cliff":{"met":cliffs.is_empty(),"measured":true,"cells":checked,"cliff_cells":cliffs.len(),"list":cliffs}})
}

/// Both sides' success tests in the race recorded by `record`, test by test ([`SuccessTests`], [`part_tests`]): the
/// feedback shows them so that the author sees which test decided (the race's own values, not the selected version's
/// standing values from other timings). `aggregate` and `tests`: one entry
/// per part (`given`; `cases` when the race holds a case) and worker count, in that order, with its `target_ns` (the
/// time that the aggregate there compares with, `evaluation::score::Aggregate::target_by_workers`; one for both sides,
/// whose cells are the same) and per side (`head`, `candidate`) its `value` (the aggregate there: the times over that
/// target), whether every cell of the part finished, and whether the test `passed`. `Null` when a race failed or the
/// record is not readable.
pub fn race_tests(record: &Value) -> Value {
    let (Ok(aggregate), Some(limit)) = (serde_json::from_value::<Aggregate>(record["aggregate"].clone()), record["call_limit_ns"].as_u64()) else { return Value::Null };
    let datasets = record["datasets"].as_array().cloned().unwrap_or_default();
    if datasets.is_empty() || datasets.iter().any(|d| d["status"] != "raced") {
        return Value::Null;
    }
    let (given, cases): (Vec<&Value>, Vec<&Value>) = datasets.iter().partition(|d| is_given(d));
    let mut tests = vec![];
    for (part, entries) in [("given", given), ("cases", cases)] {
        if entries.is_empty() {
            continue;
        }
        let cells_of = |side: &str| entries.iter().map(|d| side_cells(d, side)).collect::<Result<Vec<_>, String>>().map(|c| c.concat());
        let (Ok(head), Ok(candidate)) = (cells_of("head"), cells_of("candidate")) else { return Value::Null };
        let Ok(targets) = aggregate.target_by_workers(&candidate) else { return Value::Null };
        let side = |cells: &[TargetedCell]| {
            let finished = !cells.is_empty() && cells.iter().all(|c| c.cell.is_finished());
            (dataset_score(aggregate, cells, limit).map(|s| s.by_workers).unwrap_or_default(), finished)
        };
        let ((head_values, head_finished), (candidate_values, candidate_finished)) = (side(&head), side(&candidate));
        for (workers, target) in targets {
            let view = |values: &BTreeMap<usize, NormalizedTime>, finished: bool| {
                let value = values.get(&workers);
                json!({"value":value,"every_cell_finished":finished,"passed":finished && value.is_some_and(|v| v.billionths() < 1_000_000_000)})
            };
            tests.push(json!({"part":part,"workers":workers,"target_ns":target,"head":view(&head_values, head_finished),"candidate":view(&candidate_values, candidate_finished)}));
        }
    }
    json!({"aggregate":aggregate,"tests":tests})
}

/// Whether the head `head` succeeds (module documentation): both parts, `fast` (its conditions `cases` and `given`) and
/// `no_cliff` ([`no_cliff_condition`]), with each condition's facts.
pub fn success(context: &Value, head: u32) -> Value {
    let facts = &context["cases"];
    let limit = facts["limits"]["call_limit_seconds"].as_u64().unwrap_or(0).saturating_mul(1_000_000_000);
    let aggregate: Aggregate = serde_json::from_value(facts["aggregate"].clone()).unwrap_or(Aggregate::Geometric);
    let members = facts["members"].as_array().cloned().unwrap_or_default();
    // A held case where the head is not timed yet (its `case_add` timing still runs, or a stopped run interrupted it):
    // the condition is not measured yet (module documentation), never unfinished.
    let not_timed: Vec<String> = members.iter().filter(|m| m["timings"][head.to_string()].is_null()).map(|m| m["name"].as_str().unwrap_or("?").to_string()).collect();
    let mut cases = if not_timed.is_empty() {
        let case_cells: Vec<TargetedCell> = members.iter().flat_map(|m| member_cells(m, head)).collect();
        beats_both(aggregate, &case_cells, limit)
    } else {
        json!({"met":false,"measured":false,"not_timed":not_timed,
            "reason":format!("the selected version is not timed yet on {}: GenDB times it before the next comparison (its timing after case_check or case_add still runs, or a stopped run interrupted it)", not_timed.join(", "))})
    };
    cases["met"] = json!(!members.is_empty() && cases["met"] == true);
    cases["members"] = json!(members.len());
    let given = given_condition(context, head, aggregate, limit);
    let fast = cases["met"] == true && given["met"] == true;
    let no_cliff = no_cliff_condition(context, head, &members, limit);
    json!({"met":fast && no_cliff["met"] == true,"fast":{"met":fast,"meaning":"the success tests: the cases condition and the given-database condition"},"no_cliff":no_cliff,"cases":cases,"given":given})
}

/// The cliff cells of a `no_cliff` record ([`success`], [`race_conditions`]) by name, as the facts, the feedback and the
/// pages show them: `case skew, binding a, 1 worker: 2000.0 ms, target 150.0 ms`; the template too when the cells are
/// of several; at most [`CLIFF_NAMES_SHOWN`], then how many more.
pub fn cliff_names(no_cliff: &Value) -> String {
    let list = no_cliff["list"].as_array().cloned().unwrap_or_default();
    let several = list.iter().map(|c| c["template"].as_str().unwrap_or_default()).collect::<std::collections::BTreeSet<_>>().len() > 1;
    let ms = |ns: &Value| format!("{:.1} ms", ns.as_f64().unwrap_or(0.0) / 1e6);
    let mut names: Vec<String> = list.iter().take(CLIFF_NAMES_SHOWN).map(|c| {
        let dataset = if c["given"] == true && c["dataset"] == GIVEN { "the given data".to_string() } else if c["given"] == true { format!("given {}", c["dataset"].as_str().unwrap_or("?")) } else { format!("case {}", c["dataset"].as_str().unwrap_or("?")) };
        let template = if several { format!("{} ", c["template"].as_str().unwrap_or("?")) } else { String::new() };
        let workers = c["workers"].as_u64().unwrap_or(0);
        let state = match c["cell"]["status"].as_str() {
            Some("finished") => ms(&c["cell"]["median_ns"]),
            Some("above_bound") => crate::evaluation::cell::above_cliff_text(c["cell"]["bound_ns"].as_u64().unwrap_or(0)),
            Some(other) => other.to_string(),
            None => "?".to_string(),
        };
        format!("{dataset}, {template}binding {}, {workers} worker{}: {state}, target {}", c["binding"].as_str().unwrap_or("?"), if workers == 1 { "" } else { "s" }, ms(&c["target_ns"]))
    }).collect();
    if list.len() > CLIFF_NAMES_SHOWN {
        names.push(format!("and {} more", list.len() - CLIFF_NAMES_SHOWN));
    }
    names.join("; ")
}

/// How many cliff cells [`cliff_names`] names.
pub const CLIFF_NAMES_SHOWN: usize = 10;

/// The two parts of a success record ([`success`]) as the facts, the feedback and the page show them, each one line:
/// `No very bad test<whose>: ...` with the count of cliff cells and their names, and `Fast<whose>: ...` (`whose`: the
/// version named after the part, such as ` (submission 2)`); none for an older record, made before the parts.
pub fn success_part_lines(success: &Value, whose: &str) -> Vec<String> {
    let no_cliff = &success["no_cliff"];
    if !no_cliff.is_object() {
        return vec![];
    }
    let cells = no_cliff["cells"].as_u64().unwrap_or(0);
    let count = no_cliff["cliff_cells"].as_u64().unwrap_or(0);
    let first = if no_cliff["measured"] == false {
        format!("No very bad test{whose}: not measured yet ({}).", no_cliff["reason"].as_str().unwrap_or("-"))
    } else if no_cliff["met"] == true {
        format!("No very bad test{whose}: met (no cliff cell among {cells} cells).")
    } else if no_cliff["cliff_cells"].is_null() {
        format!("No very bad test{whose}: not met ({}).", no_cliff["reason"].as_str().unwrap_or("-"))
    } else {
        format!("No very bad test{whose}: not met ({count} cliff cell{} among {cells} cells: {}).", if count == 1 { "" } else { "s" }, cliff_names(no_cliff))
    };
    let fast = format!("Fast{whose}: {} (the success tests: the cases condition and the given-database condition).", if success["fast"]["met"] == true { "met" } else { "not met" });
    vec![first, fast]
}

/// Success's part "no very bad test" for `head` (module documentation): no cliff cell
/// among its cells that the part "fast" reads, on every given dataset ([`given_cells`]) and on every held case among
/// `members` (its timing there; a failed timing: every cell unfinished). `measured` false while a set of those cells
/// is not timed yet (not met, and no failure); the cliff cells listed with their dataset, binding, workers, state and
/// target (`cliff_list`).
fn no_cliff_condition(context: &Value, head: u32, members: &[Value], limit: u64) -> Value {
    let (mut cliffs, mut checked, mut missing) = (vec![], 0, vec![]);
    match given_cells(context, head) {
        Ok((lists, from)) => {
            for (k, cells) in lists.iter().enumerate() {
                let name = from["races"][k]["dataset"].as_str().unwrap_or(GIVEN);
                checked += cells.len();
                cliffs.extend(cliff_list(name, true, cells, limit));
            }
        }
        // A failed timing counts its cells unfinished: the given condition says so; here the cells are not known.
        Err((true, reason)) => return json!({"met":false,"measured":true,"cells":0,"cliff_cells":null,"list":[],"reason":format!("the given cells are not known: {reason}"),"rule":CLIFF_RULE}),
        Err((false, _)) => missing.push("the given data".to_string()),
    }
    for member in members {
        let name = member["name"].as_str().unwrap_or("?");
        if member["timings"][head.to_string()].is_null() {
            missing.push(name.to_string());
            continue;
        }
        let cells = member_cells(member, head);
        checked += cells.len();
        cliffs.extend(cliff_list(name, false, &cells, limit));
    }
    let measured = missing.is_empty();
    let reason = if measured {
        format!("{} cliff cells among {checked} cells of the selected version", cliffs.len())
    } else {
        format!("the selected version is not timed yet on {}", missing.join(", "))
    };
    json!({"met":measured && cliffs.is_empty(),"measured":measured,"cells":checked,"cliff_cells":cliffs.len(),"list":cliffs,"reason":reason,"rule":CLIFF_RULE})
}

/// The head's cells on every given dataset in the timing that first timed it there (module documentation), one list per
/// given dataset, and where they come from: a submission's race against the head it replaced (its step record's given
/// datasets, side `candidate`); E0's own evaluation, or its first race against itself (side A), on each given dataset
/// (its version's `given` in the facts, recorded by `measurements`). `Err`: whether the cells were measured at all
/// (`false`: not yet), and what is missing or which timing failed.
fn given_cells(context: &Value, head: u32) -> Result<(Vec<Vec<TargetedCell>>, Value), (bool, String)> {
    let failed_to = |reason: String| (true, reason);
    let version = version(context, head).ok_or((false, "the selected version is not among the recorded versions".to_string()))?;
    if head == E0 {
        let measured = version["given"].as_array().cloned().unwrap_or_default();
        if measured.is_empty() || measured.iter().any(Value::is_null) {
            return Err((false, "the incumbent's cells on each given dataset are not recorded yet".into()));
        }
        if let Some(failed) = measured.iter().find(|m| m["status"] != "timed") {
            return Err(failed_to(format!("the incumbent's race against itself on {} failed: {}", failed["dataset"].as_str().unwrap_or("?"), failed["failure"]["error"].as_str().unwrap_or("?"))));
        }
        let cells = measured.iter().map(|m| serde_json::from_value(m["cells"].clone()).map_err(|e| failed_to(format!("the incumbent's cells on {}: {e}", m["dataset"])))).collect::<Result<Vec<_>, _>>()?;
        let races: Vec<Value> = measured.iter().map(|m| json!({"dataset":m["dataset"],"race":m["race"],"window":m["window"],"evaluation":m["evaluation"]})).collect();
        // Its own evaluation (`source` `evaluation`), else its race against itself (records before the evaluation's).
        let source = if measured.iter().all(|m| m["source"] == "evaluation") { "incumbent_evaluation" } else { "incumbent_against_itself" };
        return Ok((cells, json!({"source":source,"races":races})));
    }
    let step = &version["step"];
    let given: Vec<&Value> = step["datasets"].as_array().into_iter().flatten().filter(|d| is_given(d)).collect();
    if given.is_empty() {
        return Err((false, "no race of the selected version on the given data is recorded".into()));
    }
    if let Some(failed) = given.iter().find(|d| d["status"] != "raced") {
        return Err(failed_to(format!("its race on {} failed: {}", failed["dataset"].as_str().unwrap_or("?"), failed["failure"]["error"].as_str().unwrap_or("?"))));
    }
    let cells = given.iter().map(|d| side_cells(d, "candidate")).collect::<Result<Vec<_>, String>>().map_err(failed_to)?;
    let races: Vec<Value> = given.iter().map(|d| json!({"dataset":d["dataset"],"race":d["race"],"window":d["window"]})).collect();
    Ok((cells, json!({"source":"datasets","against":step["head"],"races":races})))
}

/// Condition (b) of [`success`] for `head`: the test of condition (a) on its given cells ([`given_cells`]), with its
/// `G_given` there and where the cells come from; `measured` false while its cells are not timed yet (not met, and no
/// failure: E0 before its race against itself).
fn given_condition(context: &Value, head: u32, aggregate: Aggregate, limit: u64) -> Value {
    let (cells, from) = match given_cells(context, head) {
        Ok(found) => found,
        Err((measured, reason)) => return json!({"met":false,"measured":measured,"reason":reason}),
    };
    let pooled: Vec<TargetedCell> = cells.iter().flatten().cloned().collect();
    let mut condition = beats_both(aggregate, &pooled, limit);
    condition["measured"] = json!(true);
    let scores = cells.iter().map(|c| dataset_score(aggregate, c, limit).map(|s| s.score)).collect::<Result<Vec<Score>, String>>();
    condition["g_given"] = json!(scores.ok().and_then(|s| grouped(aggregate, &s)).map(|s| s.normalized_time));
    condition["source"] = from["source"].clone();
    condition["against"] = from["against"].clone();
    condition["races"] = from["races"].clone();
    condition["reason"] = json!(match (condition["every_cell_finished"] == true, condition["met"] == true) {
        (false, _) => "not every given cell finished",
        (true, true) => "every given cell finished, and at every worker count the aggregate over the given cells is below 1",
        (true, false) => "every given cell finished, but not below 1 at every worker count",
    });
    condition
}

/// The information against the incumbent (module documentation) for `head`: its race against E0 on the given data,
/// read from its step record, with the noise interval of `G_given`. It decides nothing.
fn against_incumbent(context: &Value, head: u32, aggregate: Aggregate, limit: u64) -> Value {
    let noise = &context["cases"]["noise"];
    let meaning = "information: the selected version against the incumbent on the given data in one window; it decides nothing";
    if head == E0 {
        return json!({"meaning":meaning,"reason":"the selected version is the incumbent"});
    }
    // The head's own noise of G_given, when a comparison measured it (a record before the noise covered the cases has
    // only the given data's interval; an older one names its version per dataset).
    let noise_version = if noise["version"].is_string() { &noise["version"] } else { &noise["datasets"][0]["version"] };
    let own = version(context, head).is_some_and(|v| v["label"] == *noise_version);
    let interval = match (own, noise["given_interval"].is_object()) {
        (false, _) => Value::Null,
        (true, true) => noise["given_interval"].clone(),
        (true, false) => noise["interval"].clone(),
    };
    let record = version(context, head).map(|v| v["step"].clone()).unwrap_or(Value::Null);
    let at_close = version(context, head).map(|v| v["information"].clone()).unwrap_or(Value::Null);
    // The given datasets' races against E0: its own when E0 was the head it replaced; else its races at the session's
    // close (`measurements::information_at_close`), or at its replacement in older records (`against_e0`; a
    // record of one given dataset holds one object there).
    let (source, against_e0): (&str, Vec<Value>) = if record["head"].as_u64() == Some(u64::from(E0)) {
        ("datasets", record["datasets"].as_array().into_iter().flatten().filter(|d| is_given(d)).cloned().collect())
    } else if at_close["races"].is_array() {
        ("close", at_close["races"].as_array().cloned().unwrap_or_default())
    } else {
        match &record["against_e0"] {
            Value::Array(races) => ("against_e0", races.clone()),
            race if race.is_object() => ("against_e0", vec![race.clone()]),
            _ if record.is_object() => return json!({"meaning":meaning,"at_close":true,
                "reason":"timed once, at the session's close: GenDB then times the version selected at the close against the incumbent in one window"}),
            _ => ("against_e0", vec![]),
        }
    };
    if against_e0.is_empty() {
        return json!({"meaning":meaning,"reason":"no race of the selected version against the incumbent on the given data"});
    }
    if let Some(failed) = against_e0.iter().find(|d| d["status"] != "raced") {
        return json!({"meaning":meaning,"reason":format!("the race against the incumbent on the given data failed: {}", failed["failure"]["error"])});
    }
    let score = |side: &str| -> Result<Score, String> {
        let scores = against_e0.iter().map(|d| side_cells(d, side).and_then(|cells| dataset_score(aggregate, &cells, limit)).map(|s| s.score)).collect::<Result<Vec<Score>, String>>()?;
        grouped(aggregate, &scores).ok_or_else(|| "no given dataset".to_string())
    };
    let (incumbent, selected) = match (score("head"), score("candidate")) {
        (Ok(i), Ok(s)) => (i, s),
        (Err(e), _) | (_, Err(e)) => return json!({"meaning":meaning,"reason":e}),
    };
    let race = if against_e0.len() == 1 { against_e0[0]["race"].clone() } else { json!(against_e0.iter().map(|d| d["race"].clone()).collect::<Vec<_>>()) };
    let ratio = selected.normalized_time.as_f64() / incumbent.normalized_time.as_f64().max(f64::MIN_POSITIVE);
    json!({"meaning":meaning,"ratio_over_incumbent":ratio,"finished":selected.finished,"incumbent_finished":incumbent.finished,"noise_interval":interval,"race":race,
        "g_given_incumbent":incumbent.normalized_time,"g_given_selected":selected.normalized_time,"source":source})
}

/// The latest counted submission's report (by iteration) as the facts record it, `Null` when none was recorded.
/// The version a submission's report describes: the submission's code, which for an unchanged resubmission is the
/// earlier submission it repeats (`duplicate_of_iteration`).
pub fn described_version(trial: &Trial) -> u32 {
    let duplicate = &trial.evaluation["duplicate_of_iteration"];
    duplicate.as_u64().or_else(|| duplicate.as_str().and_then(|d| d.parse().ok())).map_or(trial.iteration, |d| d as u32)
}

/// `(the report of the selected version, later findings)`: the latest report of a counted submission that describes
/// `selected` (any submission when `None`), with `describes`; and, when the session's latest report describes another
/// version, that report with `describes` (its findings are not the selected version's).
fn reports_of(context: &Value, trials: &[Trial], selected: Option<u32>) -> (Value, Value) {
    let counted: Vec<&Trial> = trials.iter().filter(|t| t.iteration != E0 && !t.framework_failure()).collect();
    let view = |t: &Trial| {
        let mut report = context["cases"]["reports"][t.iteration.to_string()].clone();
        if report.is_object() {
            report["iteration"] = json!(t.iteration);
            report["describes"] = json!(described_version(t));
        }
        report
    };
    let latest = counted.iter().max_by_key(|t| t.iteration);
    let of_selected = counted.iter().filter(|t| selected.is_none_or(|s| described_version(t) == s) && context["cases"]["reports"][t.iteration.to_string()].is_object())
        .max_by_key(|t| t.iteration).map_or(Value::Null, |t| view(t));
    let later = latest.filter(|t| selected.is_some_and(|s| described_version(t) != s) && context["cases"]["reports"][t.iteration.to_string()].is_object()).map_or(Value::Null, |t| view(t));
    (of_selected, later)
}

/// The step's objective status (module documentation): the head and its chain, every submission's comparison (its
/// recorded decision, else compared again), the head's success, which alone is the status (`met` or `unmet`), the
/// information against the incumbent (`information_against_incumbent`, deciding nothing), and the
/// selected version's report with its open weaknesses and its coverage counts (`null` without a valid report of format
/// 2), published, and a later report of another version apart.
pub fn status(context: &Value, trials: &[Trial]) -> Value {
    let interval = noise_interval(context);
    let chain = chain_of(context);
    let head = chain.last().copied();
    let success = head.map_or(json!({"met":false,"reason":"no selected version: the incumbent has no exact verified evaluation"}), |h| success(context, h));
    let limit = context["cases"]["limits"]["call_limit_seconds"].as_u64().unwrap_or(0).saturating_mul(1_000_000_000);
    let aggregate: Aggregate = serde_json::from_value(context["cases"]["aggregate"].clone()).unwrap_or(Aggregate::Geometric);
    let information = head.map_or(Value::Null, |h| against_incumbent(context, h, aggregate, limit));
    // The published report describes the selected version; a later report of another version is shown apart.
    let (report, later_report) = reports_of(context, trials, head);
    let succeeded = success["met"] == true;
    let comparisons: Vec<Value> = eligible(trials)
        .filter(|(i, e)| *i != E0 && e[STEP_FIELD].is_object())
        .map(|(i, e)| {
            let record = &e[STEP_FIELD];
            let decision = if record["decision"]["replaces_head"].is_boolean() { record["decision"].clone() } else { compare(record, interval.as_ref()).map_or_else(|error| json!({"error":error}), |d| d.view()) };
            // The noise interval this decision was judged by (the head's own, at the time of the decision), the
            // submission's own conditions in its race, and both sides' success tests there, test by test.
            json!({"iteration":i,"head":record["head"],"head_label":record["head_label"],"decision":decision,"noise_interval":record["noise_interval"],"noise":record["noise"],
                "conditions":race_conditions(record),"tests":race_tests(record)})
        })
        .collect();
    let selected_label = head.and_then(|h| version(context, h)).map(|v| v["label"].clone());
    let coverage = json!({"counts":report["coverage"],"report_status":report["status"],"file":report["file"]});
    json!({"kind":STEP_OBJECTIVE,"status":if succeeded {"met"} else {"unmet"},"succeeded":succeeded,"selected_iteration":head,"selected_label":selected_label,"heads":chain,
        "comparisons":comparisons,"success":success,"information_against_incumbent":information,"report":report,"later_report":later_report,"open_weaknesses":report["open"],"coverage":coverage,"noise":context["cases"]["noise"],"rule":STEP_RULE})
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::controller::ledger::TrialStatus;

    const LIMIT_NS: u64 = 60_000_000_000;

    fn cells(binding: &str, medians: [Option<u64>; 2], target: u64) -> Value {
        let cell = |workers: usize, median: Option<u64>| {
            let state = median.map_or(CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }, |m| CellStatus::Finished { median_ns: m });
            TargetedCell { template: "Q18".into(), binding: binding.into(), workers, cell: state, target_ns: target, duckdb_ns: Some(target * 2), umbra_ns: Some(target), hot_calls: None }
        };
        json!([cell(1, medians[0]), cell(2, medians[1])])
    }

    /// A dataset entry: both sides' cells (given data: targets 1000 ns; a case: targets 100 ns).
    fn raced(dataset: &str, head: [Option<u64>; 2], candidate: [Option<u64>; 2]) -> Value {
        let (binding, target) = if dataset == GIVEN { ("v0", 1000) } else { ("c0", 100) };
        json!({"dataset":dataset,"status":"raced","cells":{"head":cells(binding, head, target),"candidate":cells(binding, candidate, target)}})
    }

    fn record(head: u32, datasets: Vec<Value>, against_e0: Value) -> Value {
        json!({"head":head,"aggregate":"geometric","call_limit_ns":LIMIT_NS,"datasets":datasets,"against_e0":against_e0})
    }

    fn trial(iteration: u32, step: Value) -> Trial {
        let mut evaluation = json!({"eligible":true,"score_ns":1});
        if !step.is_null() {
            evaluation[STEP_FIELD] = step;
        }
        serde_json::from_value(json!({"iteration":iteration,"call_id":iteration,"candidate":{},"status":TrialStatus::Evaluated,"evaluation":evaluation})).unwrap()
    }

    fn context(timings: Value, reports: Value) -> Value {
        json!({"cases":{"step":true,"aggregate":"geometric","limits":{"call_limit_seconds":60},"noise":{"interval":{"low":1.0 / 1.1,"high":1.1}},"reports":reports,
            "members":[{"name":"skew","cells":[{"binding":"c0","workers":1,"target_ns":100},{"binding":"c0","workers":2,"target_ns":100}],"timings":timings}]}})
    }

    fn timed(medians: [Option<u64>; 2]) -> Value {
        json!({"status":"timed","cells":cells("c0", medians, 100)})
    }

    /// `context` with the subject's versions of the facts: every eligible trial, numbered by its iteration (the
    /// template kind's); E0 with its cells on the given data from its race against itself (500 ns at both worker counts).
    fn with_versions(mut context: Value, trials: &[Trial]) -> Value {
        let e0_given = json!([{"dataset":GIVEN,"status":"timed","cells":cells("v0", [Some(500); 2], 1000),"race":"/s/generalization/noise-timing/race.json"}]);
        context["cases"]["versions"] = json!(eligible(trials).map(|(i, e)| {
            let mut v = json!({"number":i,"label":format!("{i:04}"),"iteration":i,"step":e[STEP_FIELD]});
            if i == E0 {
                v["given"] = e0_given.clone();
            }
            v
        }).collect::<Vec<_>>());
        context
    }

    /// Both parts count with equal weight; the order: fewer cliff cells replace the head
    /// whatever the success tests and G, more never do; with as many, more passed success tests; with as many passed, a
    /// smaller G beyond the noise replaces it and a larger one beyond the noise never does; inside the noise the
    /// submission replaces it (the newest version wins), unless the code is identical (the same version); structure
    /// metrics decide nothing; a failed race keeps the head.
    #[test]
    fn the_order_is_cliff_cells_then_success_tests_then_g_beyond_the_noise_then_the_newest() {
        let noise = NoiseInterval { low: 1.0 / 1.1, high: 1.1 };
        // Given 500 / 1000 = 0.5 on both sides; the case 400 / 100 = 4 against 50, 80 over 100: G 4.5 against 0.5 + 0.632.
        let faster = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(500); 2]), raced("skew", [Some(400); 2], [Some(50), Some(80)])], Value::Null);
        let d = compare(&faster, Some(&noise)).unwrap();
        let (head, candidate) = d.scores.clone().unwrap();
        assert!((head.total.normalized_time.as_f64() - 4.5).abs() < 1e-8 && (candidate.total.normalized_time.as_f64() - (0.5 + (0.5f64 * 0.8).sqrt())).abs() < 1e-8, "{d:?}");
        assert_eq!((d.difference, d.replaces_head, head.total.finished, candidate.cells, head.cliff_cells), (Difference::Better, true, 4, 4, 0));
        // (1) Fewer cliff cells decide first. The head's case cells take 0.999 s against a target of 100 ns: no cliff cell
        // (the floor of 1 s). The submission is faster on the given data and on one case cell and passes more success
        // tests (3 against 2), but its other case cell takes 1.001 s: one cliff cell, so the head stays.
        let cliff = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(100); 2]), raced("skew", [Some(999_000_000); 2], [Some(1_001_000_000), Some(10)])], Value::Null);
        let d = compare(&cliff, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.tests.map(|(h, c)| (h.passed, c.passed))), (false, RULE_CLIFF_CELLS, Some((2, 3))), "{d:?}");
        assert!(d.ratio.is_some_and(|r| r < 0.01) && d.reason.starts_with("cliff cells 0 vs 1 (base first): a count, no noise applies"), "G alone would replace the head: {d:?}");
        assert_eq!(d.view()["cliff_cells"], json!({"head":0,"candidate":1}));
        // The other way round: the submission removes the cliff cell (an unfinished one here) and is slower everywhere else.
        let removes = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(900); 2]), raced("skew", [None, Some(10)], [Some(999_000_000), Some(999_000_000)])], Value::Null);
        let d = compare(&removes, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.difference), (true, RULE_CLIFF_CELLS, Difference::Better), "{d:?}");
        assert!(decided_without_noise(&removes).unwrap() && decided_without_noise(&cliff).unwrap(), "a count decides without the noise");
        // (3) Beyond the noise: 2% faster is inside [0.909, 1.1]; 14% slower is above it: the head stays.
        let slower = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(570); 2])], Value::Null);
        let d = compare(&slower, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.difference), (false, RULE_SCORE, Difference::Worse), "{d:?}");
        assert!(d.reason.contains("above it, slower beyond the noise"), "{d:?}");
        // (4) Inside the noise the newest version wins: 2% faster, and 5% slower, both replace the head.
        for candidate in [490, 525] {
            let close = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(candidate); 2])], Value::Null);
            let d = compare(&close, Some(&noise)).unwrap();
            assert_eq!((d.replaces_head, d.rule, d.difference), (true, RULE_NOISE, Difference::EqualWithinNoise), "{candidate}: {d:?}");
            assert!(d.reason.contains("inside it, the newest version wins: the submission replaces the selected version"), "{d:?}");
            // Structure metrics decide nothing (no kind records them; they were an exception inside the noise before).
            let mut tidier = close.clone();
            tidier["structure"] = json!({"head":{"dead_items":1},"candidate":{"dead_items":3}});
            assert!(compare(&tidier, Some(&noise)).unwrap().replaces_head);
            // Identical code (the same version) inside the noise does not replace the head.
            let mut same = close.clone();
            same["candidate"] = same["head"].clone();
            let d = compare(&same, Some(&noise)).unwrap();
            assert!(!d.replaces_head && d.reason.contains("inside it, and the code is identical"), "{d:?}");
        }
        // A failed race keeps the head.
        let failed = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(100); 2]), json!({"dataset":"skew","status":"failed","failure":{"side":"candidate","error":"rows disagree"}})], Value::Null);
        let d = compare(&failed, Some(&noise)).unwrap();
        assert!(!d.replaces_head && d.reason.contains("rows disagree"), "{d:?}");
        // Without the head's interval: a ratio below the band replaces it (decided without the noise).
        let much_faster = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(100); 2])], Value::Null);
        let banded = compare(&much_faster, None).unwrap();
        assert!(banded.replaces_head && !banded.needs_noise && banded.reason.contains("decided without the noise: below 0.87"), "{banded:?}");
    }

    /// The noise only when it can decide: every interval holds 1, so without
    /// the head's interval a ratio below 1 replaces the head (below the band's edge: beyond every interval recorded;
    /// from the edge to 1: below the noise or inside it, where the newest version wins), one above the band's upper edge
    /// keeps it, both without the noise; a ratio from 1 to the upper edge needs the noise (inside it the submission would
    /// replace the head, above it not). For identical code a ratio inside the whole band needs the noise. A count decides
    /// first. A measured interval always judges.
    #[test]
    fn the_noise_is_needed_only_from_one_to_the_upper_edge_of_the_band() {
        assert_eq!((0..8).map(|k| noise_band(k).low).collect::<Vec<_>>(), [0.87, 0.75, 0.86, 0.90, 0.92, 0.94, 0.94, 0.94]);
        // The given data alone (edges 0.87 and 1.1494); targets 1000 ns, the head at 2000 and the candidate at twice
        // `ratio` (both above the targets: as many passed success tests, none): the G ratio is `ratio` / 1000.
        let at = |ratio: u64| record(3, vec![raced(GIVEN, [Some(2000); 2], [Some(2 * ratio); 2])], Value::Null);
        let without = |candidate: u64| compare(&at(candidate), None).unwrap();
        let below = without(655);
        assert_eq!((below.replaces_head, below.needs_noise, below.rule, below.difference), (true, false, RULE_SCORE, Difference::Better), "{below:?}");
        assert!(below.reason.contains("normalized time ratio 0.6550, decided without the noise: below 0.87, beyond every noise interval recorded"), "{}", below.reason);
        // Ratios below 1, such as 0.923 and 0.951, replace the head without the noise.
        for ratio in [870, 923, 951, 990, 999] {
            let d = without(ratio);
            assert!(d.replaces_head && !d.needs_noise && d.reason.contains("decided without the noise: below 1, so below the noise or inside it, where the newest version wins"), "{ratio}: {d:?}");
        }
        for ratio in [1000, 1050, 1149] {
            let d = without(ratio);
            assert!(!d.replaces_head && d.needs_noise && d.rule == RULE_NOISE, "{ratio}: from 1 to the upper edge: {d:?}");
            assert!(!decided_without_noise(&at(ratio)).unwrap());
        }
        let above = without(1150);
        assert!(!above.replaces_head && !above.needs_noise && above.reason.contains("decided without the noise: above 1.1494, beyond every noise interval recorded"), "{above:?}");
        assert!(decided_without_noise(&at(999)).unwrap() && decided_without_noise(&at(1150)).unwrap());
        // Four held cases (edges 0.92 and 1.0870): G = G_given + G_cases, each part at the same ratio.
        let four = |ratio: u64| {
            let mut datasets = vec![raced(GIVEN, [Some(2000); 2], [Some(2 * ratio); 2])];
            datasets.extend(["a", "b", "c", "d"].map(|case| json!({"dataset":case,"status":"raced","cells":{"head":cells("c0", [Some(200); 2], 100),"candidate":cells("c0", [Some(ratio / 5); 2], 100)}})));
            record(3, datasets, Value::Null)
        };
        assert!(compare(&four(950), None).unwrap().replaces_head && !compare(&four(950), None).unwrap().needs_noise, "0.95 with 4 cases");
        assert!(compare(&four(1050), None).unwrap().needs_noise && !compare(&four(1100), None).unwrap().needs_noise, "inside and above the band's upper edge 1.0870");
        // Identical code (the same version): the whole band needs the noise.
        let mut same = at(950);
        same["candidate"] = json!(3);
        assert!(compare(&same, None).unwrap().needs_noise && !compare(&same, None).unwrap().replaces_head);
        // A measured interval judges, whatever the band: inside a wide interval the newest version wins, also at 1.3; above
        // it the head stays.
        let wide = NoiseInterval { low: 0.7, high: 1.0 / 0.7 };
        for (ratio, replaces, rule) in [(740, true, RULE_NOISE), (1300, true, RULE_NOISE), (1500, false, RULE_SCORE), (650, true, RULE_SCORE)] {
            let d = compare(&at(ratio), Some(&wide)).unwrap();
            assert!(d.replaces_head == replaces && !d.needs_noise && d.rule == rule, "{ratio}: {d:?}");
        }
    }

    /// The head chain: E0, then each submission that replaced the head of its time; one raced against an older head is
    /// not compared; the selection is the chain newest first. Success, and the status, are the cases condition and the
    /// given condition (each: every cell of the head finished, below 1 at every worker count) alone: the race against E0
    /// is information, and the report's open weaknesses are published, never a condition.
    #[test]
    fn the_head_succeeds_by_the_two_conditions_alone() {
        let replaces = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(520); 2]), raced("skew", [Some(400); 2], [Some(50), Some(80)])], Value::Null);
        let stays = record(1, vec![raced(GIVEN, [Some(520); 2], [Some(700); 2]), raced("skew", [Some(50), Some(80)], [Some(49), Some(79)])], Value::Null);
        let stale = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(10); 2])], Value::Null);
        let trials = [trial(0, Value::Null), trial(1, replaces), trial(2, stays), trial(3, stale)];
        // The published report is the selected version's (1); a later report of another version (3) is shown apart.
        let done = json!({"1":{"status":"valid","open":0},"3":{"status":"valid","open":5}});
        let ctx = with_versions(context(json!({"0":timed([Some(400); 2]),"1":timed([Some(50), Some(80)])}), done.clone()), &trials);
        assert_eq!(head_chain(eligible(&trials).map(|(i, e)| (i, &e[STEP_FIELD])), noise_interval(&ctx).as_ref()), [0, 1], "2 is slower beyond the noise; 3 raced E0, not the head of its time");
        assert_eq!(selection_order(&ctx, &trials).iter().map(|t| t.iteration).collect::<Vec<_>>(), [1, 0]);
        let step = status(&ctx, &trials);
        assert_eq!((step["selected_iteration"].as_u64(), step["status"].as_str()), (Some(1), Some("met")), "{step}");
        assert!((step["information_against_incumbent"]["ratio_over_incumbent"].as_f64().unwrap() - 1.04).abs() < 1e-6, "information: 1.04 against E0 in its own race: {step}");
        assert_eq!((step["success"]["given"]["met"].as_bool(), step["success"]["given"]["source"].as_str(), step["success"]["given"]["cells"].as_u64()), (Some(true), Some("datasets"), Some(2)), "{step}");
        assert_eq!((step["succeeded"].as_bool(), step["open_weaknesses"].as_u64()), (Some(true), Some(0)));
        assert_eq!((step["report"]["iteration"].as_u64(), step["later_report"]["iteration"].as_u64(), step["later_report"]["open"].as_u64()), (Some(1), Some(3), Some(5)), "{step}");
        let mut tight = ctx.clone();
        tight["cases"]["noise"]["given_interval"] = json!({"low":1.0 / 1.01,"high":1.01});
        tight["cases"]["noise"]["version"] = json!("0001");
        let tight_status = status(&tight, &trials);
        assert_eq!((tight_status["success"]["given"]["met"].as_bool(), tight_status["information_against_incumbent"]["noise_interval"]["high"].as_f64()), (Some(true), Some(1.01)),
            "the noise of G_given is shown with the information; it decides nothing (1.04 above 1.01): {tight_status}");
        // Another version's noise (the head before it, measured for an earlier comparison) is not shown with it.
        tight["cases"]["noise"]["version"] = json!("0000");
        let other = status(&tight, &trials);
        assert!(other["information_against_incumbent"]["noise_interval"].is_null() && other["information_against_incumbent"]["ratio_over_incumbent"].is_number(), "{other}");
        let open = with_versions(context(json!({"0":timed([Some(400); 2]),"1":timed([Some(50), Some(80)])}), json!({"1":{"status":"valid","open":2}})), &trials);
        let open_status = status(&open, &trials);
        assert_eq!((open_status["status"].as_str(), open_status["open_weaknesses"].as_u64()), (Some("met"), Some(2)), "open weaknesses are published, not a condition");
        // The coverage record is published and never a condition: the status is met with an
        // empty coverage, with only not_attacked entries, and with an invalid report.
        let timings = json!({"0":timed([Some(400); 2]),"1":timed([Some(50), Some(80)])});
        for (report, counts) in [(json!({"status":"valid","open":0,"coverage":{"attacked":0,"cannot_change_cost":0,"not_attacked":0},"file":"/w/REPORT.json"}), json!({"attacked":0,"cannot_change_cost":0,"not_attacked":0})),
            (json!({"status":"valid","open":0,"coverage":{"attacked":0,"cannot_change_cost":0,"not_attacked":4},"file":"/w/REPORT.json"}), json!({"attacked":0,"cannot_change_cost":0,"not_attacked":4})),
            (json!({"status":"invalid","error":"coverage[0]: attacked names no case (cases)","file":"/w/REPORT.json"}), Value::Null)] {
            let covered = status(&with_versions(context(timings.clone(), json!({"1":report.clone()})), &trials), &trials);
            assert_eq!((covered["status"].as_str(), covered["coverage"]["counts"].clone(), covered["coverage"]["report_status"].clone()), (Some("met"), counts, report["status"].clone()), "{covered}");
        }
        // A decision recorded at its time stands, whatever the interval now (the noise may change as cases join).
        let mut recorded = trials.clone();
        recorded[2].evaluation[STEP_FIELD]["decision"] = json!({"replaces_head":true,"reason":"recorded"});
        assert_eq!(head_chain(eligible(&recorded).map(|(i, e)| (i, &e[STEP_FIELD])), noise_interval(&ctx).as_ref()), [0, 1, 2], "the recorded decision of 2 is used");
        assert_eq!(status(&with_versions(ctx.clone(), &recorded), &recorded)["comparisons"][1]["decision"]["reason"], "recorded");
        // A case cell at the target at one worker count does not beat; an unfinished one fails the cases' condition.
        let at_target = with_versions(context(json!({"1":timed([Some(50), Some(100)])}), done.clone()), &trials);
        assert_eq!(status(&at_target, &trials)["success"]["cases"]["met"], false, "a ratio of exactly 1 at 2 workers does not beat");
        let unfinished = with_versions(context(json!({"1":{"status":"failed","error":"execution_failure"}}), done.clone()), &trials);
        assert_eq!(status(&unfinished, &trials)["success"]["cases"]["every_cell_finished"], false);
        // A head after another head is judged on its own race on the given data; its race against E0 is information.
        let second = record(1, vec![raced(GIVEN, [Some(520); 2], [Some(300); 2]), raced("skew", [Some(50), Some(80)], [Some(20), Some(30)])], Value::Null);
        let two_heads = [trial(0, Value::Null), trial(1, record(0, vec![raced(GIVEN, [Some(500); 2], [Some(520); 2]), raced("skew", [Some(400); 2], [Some(50), Some(80)])], Value::Null)), trial(2, second)];
        let ctx2 = context(json!({"2":timed([Some(20), Some(30)])}), json!({"2":{"status":"valid","open":0}}));
        let without_e0 = status(&with_versions(ctx2.clone(), &two_heads), &two_heads);
        assert_eq!((without_e0["status"].as_str(), without_e0["success"]["given"]["against"].as_u64()), (Some("met"), Some(1)), "its own race against submission 1 decides: {without_e0}");
        assert_eq!(without_e0["information_against_incumbent"]["at_close"], true, "timed once, at the session's close: {without_e0}");
        // At the close: its races against E0 then (`measurements::information_at_close`) give the information.
        let mut closed = with_versions(ctx2.clone(), &two_heads);
        closed["cases"]["versions"][2]["information"] = json!({"races":[raced(GIVEN, [Some(500); 2], [Some(450); 2])]});
        let at_close = status(&closed, &two_heads);
        assert_eq!(at_close["information_against_incumbent"]["source"], "close", "{at_close}");
        assert!((at_close["information_against_incumbent"]["ratio_over_incumbent"].as_f64().unwrap() - 0.9).abs() < 1e-6, "{at_close}");
        let mut with_e0 = two_heads.clone();
        with_e0[2].evaluation[STEP_FIELD]["against_e0"] = json!([raced(GIVEN, [Some(500); 2], [Some(300); 2])]);
        assert_eq!(status(&with_versions(ctx2.clone(), &with_e0), &with_e0)["status"], "met");
        with_e0[2].evaluation[STEP_FIELD]["against_e0"] = raced(GIVEN, [Some(500); 2], [Some(300); 2]);
        let one = status(&with_versions(ctx2, &with_e0), &with_e0);
        assert_eq!(one["status"], "met", "a record of one given dataset with one race against E0");
        assert!((one["information_against_incumbent"]["ratio_over_incumbent"].as_f64().unwrap() - 0.6).abs() < 1e-6, "{one}");
        assert_eq!((success(&ctx, 0)["given"]["met"].as_bool(), success(&ctx, 0)["given"]["source"].as_str()), (Some(true), Some("incumbent_against_itself")));
        // E0's cells from its own evaluation (the template kind's, `measurements::record_incumbent_given`) decide alike.
        let mut evaluated = ctx.clone();
        evaluated["cases"]["versions"][0]["given"][0]["source"] = json!("evaluation");
        assert_eq!((success(&evaluated, 0)["given"]["met"].as_bool(), success(&evaluated, 0)["given"]["source"].as_str()), (Some(true), Some("incumbent_evaluation")));
        // A version of an earlier session (no iteration of this session) is a head but no trial to select.
        let mut earlier = ctx.clone();
        earlier["cases"]["versions"][1]["iteration"] = Value::Null;
        assert_eq!(selection_order(&earlier, &trials).iter().map(|t| t.iteration).collect::<Vec<_>>(), [0]);
        assert_eq!(status(&earlier, &trials)["selected_iteration"].as_u64(), Some(1));
    }

    /// A submission that stays behind the head shows its own conditions from its race (its case and given cells there),
    /// whatever the selected version's; a failed race shows none.
    #[test]
    fn a_submission_has_its_own_conditions_in_its_race() {
        // The head (1) finishes the case only above target at 2 workers (3 of 4 success tests); submission 2 beats both
        // baselines on the case in the same race but not on the given data at 1 worker (3 of 4 too), and its G is higher.
        let first = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(520); 2]), raced("skew", [Some(400); 2], [Some(50), Some(120)])], Value::Null);
        let second = record(1, vec![raced(GIVEN, [Some(520); 2], [Some(1300), Some(510)]), raced("skew", [Some(50), Some(120)], [Some(50), Some(95)])], Value::Null);
        let trials = [trial(0, Value::Null), trial(1, first), trial(2, second.clone())];
        let ctx = with_versions(context(json!({"0":timed([Some(400); 2]),"1":timed([Some(50), Some(120)])}), json!({})), &trials);
        let step = status(&ctx, &trials);
        assert_eq!((step["selected_iteration"].as_u64(), step["success"]["cases"]["met"].as_bool()), (Some(1), Some(false)), "{step}");
        assert_eq!((step["comparisons"][1]["decision"]["rule"].as_str(), step["comparisons"][1]["decision"]["success_tests"].clone()), (Some(RULE_SCORE), json!({"head":3,"candidate":3,"of":4})), "{step}");
        let own = &step["comparisons"][1]["conditions"];
        assert_eq!((own["met"].as_bool(), own["cases"]["met"].as_bool(), own["given"]["met"].as_bool(), own["cases"]["members"].as_u64()), (Some(false), Some(true), Some(false), Some(1)), "{own}");
        let ratios: Vec<f64> = own["cases"]["by_workers"].as_array().unwrap().iter().map(|w| w["ratio"].as_f64().unwrap()).collect();
        assert_eq!(ratios, [0.5, 0.95], "{own}");
        let mut failed = second;
        failed["datasets"][1] = json!({"dataset":"skew","status":"failed","failure":{"side":"candidate","error":"rows disagree"}});
        assert!(race_conditions(&failed).is_null());
    }

    /// Both sides' success tests in their race, test by test (the race's values, not the selected version's standing
    /// values): per part and worker count the target (the geometric mean of the targets), each
    /// side's value and whether it passed (a part with an unfinished cell passes none of its tests); the passed tests
    /// are those the order counts; a failed race has none.
    #[test]
    fn the_success_tests_of_a_race_show_both_sides_test_by_test() {
        let race = record(1, vec![raced(GIVEN, [Some(500), Some(1100)], [Some(900), Some(990)]), raced("skew", [Some(50), None], [Some(120), Some(80)])], Value::Null);
        let tests = race_tests(&race);
        assert_eq!(tests["aggregate"], "geometric");
        let rows: Vec<(String, u64, f64, Option<f64>, bool, Option<f64>, bool)> = tests["tests"].as_array().unwrap().iter().map(|t| {
            let value = |side: &str| t[side]["value"].as_str().and_then(|v| v.parse::<f64>().ok()).map(|v| (v * 1e3).round() / 1e3);
            (t["part"].as_str().unwrap().to_string(), t["workers"].as_u64().unwrap(), t["target_ns"].as_f64().unwrap().round(), value("head"), t["head"]["passed"] == true, value("candidate"), t["candidate"]["passed"] == true)
        }).collect();
        assert_eq!(rows, [("given".into(), 1, 1000.0, Some(0.5), true, Some(0.9), true), ("given".into(), 2, 1000.0, Some(1.1), false, Some(0.99), true),
            ("cases".into(), 1, 100.0, Some(0.5), false, Some(1.2), false), ("cases".into(), 2, 100.0, Some(600_000_000.0), false, Some(0.8), true)], "{tests}");
        assert_eq!(tests["tests"][2]["head"]["every_cell_finished"], false, "the head's case cell at 2 workers is unfinished");
        let counted = compare(&race, None).unwrap().tests.unwrap();
        let passed = |side: &str| tests["tests"].as_array().unwrap().iter().filter(|t| t[side]["passed"] == true).count();
        assert_eq!((counted.0.passed, counted.1.passed), (passed("head"), passed("candidate")), "the tests the order counts: {counted:?}");
        let mut failed = race;
        failed["datasets"][1] = json!({"dataset":"skew","status":"failed","failure":{"side":"candidate","error":"rows disagree"}});
        assert!(race_tests(&failed).is_null());
    }

    /// A submission's step record (both sides' scores on the given data and on a held case, the decision, the noise
    /// interval of its time, as `measurements::on_submission` writes it) inside its evaluation is what admission stores
    /// as qualification evidence: the scores are exact text, and the measured ratios become decimal text there (a
    /// float in this record would cost the selected submission its qualification).
    #[test]
    fn a_step_record_with_case_cells_is_admissible_qualification_evidence() {
        use gendb_artifacts::{CanonError, content_id};
        use gendb_verification::admission::qualification_v4::{QUALIFICATION_EVIDENCE_KIND, qualification_evidence_payload};
        let noise = NoiseInterval { low: 1.0 / 1.1, high: 1.1 };
        let mut step = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(450); 2]), raced("skew", [Some(400); 2], [Some(50), Some(80)])], Value::Null);
        let decision = compare(&step, Some(&noise)).unwrap();
        assert!(decision.replaces_head && decision.ratio.is_some(), "{decision:?}");
        step["decision"] = decision.view();
        step["noise_interval"] = json!(noise);
        let evaluation = json!({"eligible":true,"score_ns":1,STEP_FIELD:step});
        let candidate = &evaluation[STEP_FIELD]["decision"]["candidate_score"];
        for g in [&candidate["g"], &candidate["g_given"], &candidate["g_cases"], &candidate["cases_by_workers"][0]["ratio"]] {
            assert!(serde_json::from_value::<NormalizedTime>(g.clone()).is_ok(), "a score is its exact text: {g}");
        }
        let raw = content_id(1, QUALIFICATION_EVIDENCE_KIND, &json!({"evaluation":evaluation}));
        assert!(matches!(raw, Err(CanonError::FloatNotAllowed { .. })), "the decision's ratio and the noise bounds are measured floats: {raw:?}");
        let payload = qualification_evidence_payload(&evaluation, &[], std::path::Path::new("statement.json"));
        content_id(1, QUALIFICATION_EVIDENCE_KIND, &payload).expect("admission stores the evaluation with its step record");
        let stored_ratio = payload["evaluation"][STEP_FIELD]["decision"]["ratio"].as_str().and_then(|r| r.parse::<f64>().ok());
        assert_eq!(stored_ratio, decision.ratio, "the decimal text is the same number");
    }

    /// The total aggregate over several given datasets (the engine kind's counted workloads): each dataset's G is its
    /// total over its faster baseline's total, summed over worker counts; G_given their mean.
    #[test]
    fn several_given_datasets_weigh_equally_under_the_total_aggregate() {
        // Workload a: totals 500 + 500 over targets 1000 at each count: G 1.0 per side ... and b 100 over 200.
        let total = |dataset: &str, given: bool, head: [Option<u64>; 2], candidate: [Option<u64>; 2]| {
            let mut entry = raced(dataset, head, candidate);
            entry["given"] = json!(given);
            entry
        };
        let record = json!({"head":0,"aggregate":"total","call_limit_ns":LIMIT_NS,"against_e0":null,
            "datasets":[total(GIVEN, true, [Some(500); 2], [Some(500); 2]), total("sec", true, [Some(100); 2], [Some(10); 2]), total("skew", false, [Some(100); 2], [Some(100); 2])]});
        let d = compare(&record, Some(&NoiseInterval { low: 1.0 / 1.1, high: 1.1 })).unwrap();
        let (head, candidate) = d.scores.clone().unwrap();
        // Targets: the given data's faster baseline 1000 per cell (Umbra), sec's 100 (Umbra): head G_given (1.0 + 2.0) / 2.
        assert!((head.given.normalized_time.as_f64() - 1.5).abs() < 1e-8 && (candidate.given.normalized_time.as_f64() - 0.6).abs() < 1e-8, "{d:?}");
        assert_eq!((head.cells, d.replaces_head), (6, true));
    }

    /// The given-database condition is the cases condition's test on the given data:
    /// an unfinished given cell fails it; an aggregate at 1 at one worker count fails it; how the selected version
    /// compares with the incumbent does not matter (slower than the incumbent and below the targets: met; faster than the
    /// incumbent and above the targets: not met); E0 is judged on its race against itself, which must be recorded.
    #[test]
    fn the_given_condition_is_the_test_of_the_cases_on_the_given_data() {
        let case = |head: [Option<u64>; 2], candidate: [Option<u64>; 2]| raced("skew", head, candidate);
        let given_of = |e0: [Option<u64>; 2], candidate: [Option<u64>; 2]| {
            let trials = [trial(0, Value::Null), trial(1, record(0, vec![raced(GIVEN, e0, candidate), case([Some(400); 2], [Some(50), Some(80)])], Value::Null))];
            let ctx = with_versions(context(json!({"0":timed([Some(400); 2]),"1":timed([Some(50), Some(80)])}), json!({})), &trials);
            status(&ctx, &trials)
        };
        // Targets 1000 ns on the given data. Slower than the incumbent (900 against 100), below the targets: met.
        let slower = given_of([Some(100); 2], [Some(900); 2]);
        assert_eq!((slower["selected_iteration"].as_u64(), slower["success"]["given"]["met"].as_bool(), slower["status"].as_str()), (Some(1), Some(true), Some("met")), "{slower}");
        assert!((slower["information_against_incumbent"]["ratio_over_incumbent"].as_f64().unwrap() - 9.0).abs() < 1e-6, "the ratio is information: {slower}");
        let by_workers: Vec<f64> = slower["success"]["given"]["by_workers"].as_array().unwrap().iter().map(|w| w["ratio"].as_f64().unwrap()).collect();
        assert_eq!(by_workers, [0.9, 0.9], "{slower}");
        // Faster than the incumbent (1500 against 3000), above the targets: not met.
        let above = given_of([Some(3000); 2], [Some(1500); 2]);
        assert_eq!((above["success"]["given"]["met"].as_bool(), above["status"].as_str()), (Some(false), Some("unmet")), "{above}");
        assert!((above["information_against_incumbent"]["ratio_over_incumbent"].as_f64().unwrap() - 0.5).abs() < 1e-6, "{above}");
        // At the target at one worker count: not met.
        let at_target = given_of([Some(3000); 2], [Some(500), Some(1000)]);
        assert_eq!((at_target["success"]["given"]["met"].as_bool(), at_target["success"]["given"]["by_workers"][1]["beats"].as_bool()), (Some(false), Some(false)), "{at_target}");
        // An unfinished given cell: not met, whatever the rest (the submission finished more cells than E0 there).
        let unfinished = given_of([None; 2], [Some(100), None]);
        assert_eq!((unfinished["selected_iteration"].as_u64(), unfinished["success"]["given"]["met"].as_bool(), unfinished["success"]["given"]["every_cell_finished"].as_bool()),
            (Some(1), Some(false), Some(false)), "{unfinished}");
        assert_eq!(unfinished["success"]["given"]["finished_cells"].as_u64(), Some(1));
        // E0: its race against itself decides; not recorded, or failed: not met.
        let trials = [trial(0, Value::Null)];
        let ctx = with_versions(context(json!({"0":timed([Some(50); 2])}), json!({})), &trials);
        assert_eq!((status(&ctx, &trials)["status"].as_str(), status(&ctx, &trials)["information_against_incumbent"]["reason"].as_str()), (Some("met"), Some("the selected version is the incumbent")));
        let mut unrecorded = ctx.clone();
        unrecorded["cases"]["versions"][0]["given"] = Value::Null;
        assert_eq!((success(&unrecorded, 0)["given"]["reason"].as_str(), success(&unrecorded, 0)["given"]["measured"].as_bool()),
            (Some("the incumbent's cells on each given dataset are not recorded yet"), Some(false)), "not measured yet is no failure");
        let mut failed = ctx.clone();
        failed["cases"]["versions"][0]["given"] = json!([{"dataset":GIVEN,"status":"failed","failure":{"error":"rows disagree"}}]);
        assert_eq!((success(&failed, 0)["given"]["met"].as_bool(), success(&failed, 0)["given"]["measured"].as_bool(), success(&failed, 0)["given"]["reason"].as_str()),
            (Some(false), Some(true), Some("the incumbent's race against itself on given failed: rows disagree")));
    }

    /// A held case where the selected version is not timed yet (a run stopped during `case_add`, its cells never
    /// timed): the cases condition is not measured yet, never unfinished; a failed timing still counts every cell
    /// unfinished.
    #[test]
    fn a_case_without_the_heads_timing_is_not_measured_yet() {
        let trials = [trial(0, Value::Null)];
        let ctx = with_versions(context(json!({}), json!({})), &trials);
        let cases = &success(&ctx, 0)["cases"];
        assert_eq!((cases["met"].as_bool(), cases["measured"].as_bool(), cases["not_timed"].clone()), (Some(false), Some(false), json!(["skew"])), "{cases}");
        assert!(cases["reason"].as_str().is_some_and(|r| r.starts_with("the selected version is not timed yet on skew")), "{cases}");
        let failed = with_versions(context(json!({"0":{"status":"failed","error":"execution_failure"}}), json!({})), &trials);
        let cases = &success(&failed, 0)["cases"];
        assert_eq!((cases["measured"].is_null(), cases["every_cell_finished"].as_bool(), cases["finished_cells"].as_u64()), (true, Some(false), Some(0)), "{cases}");
    }

    /// Success has two parts: the six success tests ("fast") and no cliff cell of the
    /// selected version on the given data or on any held case ("no very bad test"). A cell 13 times its target and above
    /// 1 s (2 s against 150 ms) beside a fast cell passes the test of its worker count (geometric mean 0.82) but is a
    /// cliff cell: the step does not succeed, and the cliff cell is named. A held case not timed yet leaves the part not
    /// measured; a failed timing makes every cell of the case a cliff cell.
    #[test]
    fn success_needs_the_success_tests_and_no_cliff_cell() {
        let cell = |binding: &str, median_ns: u64, target_ns: u64| json!({"template":"Q18","binding":binding,"workers":1,"cell":{"status":"finished","median_ns":median_ns},"target_ns":target_ns});
        let trials = [trial(0, Value::Null)];
        let cliff = with_versions(context(json!({"0":{"status":"timed","cells":[cell("a", 2_000_000_000, 150_000_000), cell("b", 50_000_000, 1_000_000_000)]}}), json!({})), &trials);
        let parts = success(&cliff, 0);
        assert_eq!((parts["met"].as_bool(), parts["fast"]["met"].as_bool(), parts["no_cliff"]["met"].as_bool(), parts["no_cliff"]["cliff_cells"].as_u64(), parts["no_cliff"]["cells"].as_u64()),
            (Some(false), Some(true), Some(false), Some(1), Some(4)), "{parts}");
        let named = &parts["no_cliff"]["list"][0];
        assert_eq!((named["dataset"].as_str(), named["given"].as_bool(), named["binding"].as_str(), named["workers"].as_u64(), named["cell"]["median_ns"].as_u64(), named["target_ns"].as_u64(), named["cliff_limit_ns"].as_u64()),
            (Some("skew"), Some(false), Some("a"), Some(1), Some(2_000_000_000), Some(150_000_000), Some(1_500_000_000)), "{named}");
        assert_eq!(status(&cliff, &trials)["status"], "unmet");
        // Without the cliff cell (1.4 s is below its cliff limit of 1.5 s): both parts met.
        let fine = with_versions(context(json!({"0":{"status":"timed","cells":[cell("a", 1_400_000_000, 150_000_000), cell("b", 50_000_000, 1_000_000_000)]}}), json!({})), &trials);
        assert_eq!((success(&fine, 0)["met"].as_bool(), success(&fine, 0)["no_cliff"]["reason"].as_str()), (Some(true), Some("0 cliff cells among 4 cells of the selected version")));
        assert_eq!(status(&fine, &trials)["status"], "met");
        // Not timed yet on the case: not measured; a failed timing: every case cell is a cliff cell.
        let untimed = with_versions(context(json!({}), json!({})), &trials);
        assert_eq!((success(&untimed, 0)["no_cliff"]["measured"].as_bool(), success(&untimed, 0)["no_cliff"]["met"].as_bool()), (Some(false), Some(false)));
        let failed = with_versions(context(json!({"0":{"status":"failed","error":"execution_failure"}}), json!({})), &trials);
        assert_eq!(success(&failed, 0)["no_cliff"]["cliff_cells"].as_u64(), Some(2));
        // A submission's own cliff cells in its race (information beside the selected version's).
        let raced_cliff = record(0, vec![raced(GIVEN, [Some(500); 2], [Some(520); 2]), raced("skew", [Some(50); 2], [None, Some(2_000_000_000)])], Value::Null);
        let own = race_conditions(&raced_cliff);
        assert_eq!((own["no_cliff"]["cliff_cells"].as_u64(), own["no_cliff"]["list"][1]["cell"]["median_ns"].as_u64()), (Some(2), Some(2_000_000_000)), "{own}");
    }

    /// Cells of one binding at 1, 32 and 64 workers (`None`: unfinished).
    fn cells3(binding: &str, medians: [Option<u64>; 3], target: u64) -> Value {
        let cell = |workers: usize, median: Option<u64>| {
            let state = median.map_or(CellStatus::Unfinished { reason: UnfinishedReason::OverTimeLimit }, |m| CellStatus::Finished { median_ns: m });
            TargetedCell { template: "Q09".into(), binding: binding.into(), workers, cell: state, target_ns: target, duckdb_ns: Some(target * 2), umbra_ns: Some(target), hot_calls: None }
        };
        json!([cell(1, medians[0]), cell(32, medians[1]), cell(64, medians[2])])
    }

    /// A dataset entry at 1, 32 and 64 workers (given data: targets 1000 ns; a case: targets 100 ns).
    fn raced3(dataset: &str, head: [Option<u64>; 3], candidate: [Option<u64>; 3]) -> Value {
        let (binding, target) = if dataset == GIVEN { ("v0", 1000) } else { ("c0", 100) };
        json!({"dataset":dataset,"status":"raced","cells":{"head":cells3(binding, head, target),"candidate":cells3(binding, candidate, target)}})
    }

    /// The order's second rule: with as many cliff cells, the side that passes more success tests in the race wins,
    /// whatever G and its noise; with as many passed, G decides (the third rule). A count: no noise interval is needed
    /// for it.
    #[test]
    fn with_as_many_cliff_cells_more_passed_success_tests_decide() {
        let noise = NoiseInterval { low: 0.9, high: 1.1 };
        // Q09: the submission passes 6 of 6 tests (both conditions), the head 5 of 6 (cases at 32 workers above 1);
        // G 0.785 + 0.48 against 0.832 + 0.5: a ratio of 0.95, inside the noise.
        let q09 = record(2, vec![raced3(GIVEN, [Some(500); 3], [Some(480); 3]), raced3("skew", [Some(80), Some(120), Some(60)], [Some(85), Some(95), Some(60)])], Value::Null);
        let d = compare(&q09, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.difference, d.tests), (true, RULE_SUCCESS_TESTS, Difference::Better, Some((SuccessTests { passed: 5, of: 6 }, SuccessTests { passed: 6, of: 6 }))), "{d:?}");
        assert!(d.ratio.is_some_and(|r| r > 0.9 && r < 1.0) && d.reason.contains("as many cliff cells (0); success tests passed 5 vs 6 of 6 (base first): a count, no noise applies"), "{d:?}");
        assert_eq!(d.view()["success_tests"], json!({"head":5,"candidate":6,"of":6}));
        assert!(decided_without_noise(&q09).unwrap(), "a count decides without the noise");
        assert!(compare(&q09, None).unwrap().replaces_head, "also before the head's noise is measured");
        // Fewer passed with a much lower G: the head stays (the submission is slow on the case at 32 workers only).
        let fewer = record(2, vec![raced3(GIVEN, [Some(500); 3], [Some(100); 3]), raced3("skew", [Some(80), Some(95), Some(60)], [Some(10), Some(101), Some(10)])], Value::Null);
        let d = compare(&fewer, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.difference), (false, RULE_SUCCESS_TESTS, Difference::Worse), "{d:?}");
        assert!(d.ratio.is_some_and(|r| r < 0.9), "G alone would have replaced the head: {d:?}");
        // As many passed (6 and 6): G beyond the noise replaces the head; inside it the newest version wins too; slower
        // beyond it the head stays.
        let both = |candidate: u64| record(2, vec![raced3(GIVEN, [Some(500); 3], [Some(candidate); 3]), raced3("skew", [Some(80); 3], [Some(80); 3])], Value::Null);
        let (beyond, inside, slower) = (compare(&both(100), Some(&noise)).unwrap(), compare(&both(490), Some(&noise)).unwrap(), compare(&both(700), Some(&noise)).unwrap());
        assert_eq!((beyond.replaces_head, beyond.rule, inside.replaces_head, inside.rule, slower.replaces_head, slower.rule), (true, RULE_SCORE, true, RULE_NOISE, false, RULE_SCORE), "{beyond:?} {inside:?} {slower:?}");
        assert!(!decided_without_noise(&both(510)).unwrap(), "as many passed, a ratio from 1 to the band's upper edge: the noise decides");
        assert!(decided_without_noise(&both(490)).unwrap() && decided_without_noise(&both(100)).unwrap(), "as many passed, a ratio below 1: decided without the noise");
        // Fewer cliff cells decide first, whatever the tests.
        let finishes = record(2, vec![raced3(GIVEN, [Some(500); 3], [Some(900); 3]), raced3("skew", [Some(80), Some(95), None], [Some(200), Some(200), Some(200)])], Value::Null);
        let d = compare(&finishes, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.tests.map(|(h, c)| (h.passed, c.passed))), (true, RULE_CLIFF_CELLS, Some((3, 3))), "{d:?}");
        let failed = record(2, vec![raced3(GIVEN, [Some(500); 3], [Some(100); 3]), json!({"dataset":"skew","status":"failed","failure":{"side":"candidate","error":"rows disagree"}})], Value::Null);
        assert_eq!((compare(&failed, Some(&noise)).unwrap().rule, compare(&failed, Some(&noise)).unwrap().view()["success_tests"].clone()), (RULE_RACE_FAILED, Value::Null));
    }

    /// Without a held case the cases contribute no test to either side: three tests (the given data's), not six.
    #[test]
    fn without_a_case_only_the_given_tests_count() {
        let noise = NoiseInterval { low: 0.9, high: 1.1 };
        // The head is above the target at 32 workers (2 of 3); the submission below it (3 of 3); G ratio 0.935: inside.
        let given_only = record(1, vec![raced3(GIVEN, [Some(500), Some(1100), Some(500)], [Some(500), Some(900), Some(500)])], Value::Null);
        let d = compare(&given_only, Some(&noise)).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.view()["success_tests"].clone()), (true, RULE_SUCCESS_TESTS, json!({"head":2,"candidate":3,"of":3})), "{d:?}");
        // An unfinished given cell fails every test of that part (and is a cliff cell, which decides first).
        let unfinished = record(1, vec![raced3(GIVEN, [Some(500); 3], [Some(500), None, Some(100)])], Value::Null);
        let d = compare(&unfinished, Some(&noise)).unwrap();
        assert_eq!((d.rule, d.replaces_head, d.tests.map(|(h, c)| (h.passed, c.passed, c.of))), (RULE_CLIFF_CELLS, false, Some((3, 0, 3))), "{d:?}");
    }

    /// Judges recorded comparisons again under the current order, offline (no timing): `GENDB_REJUDGE` names a file with
    /// one `evaluation.json` path per line; each step record is compared again under the noise interval recorded with
    /// it, and the recorded decision and the current one are printed side by side. Reads files only.
    #[test]
    #[ignore = "re-judges recorded step records: GENDB_REJUDGE=<file of evaluation.json paths>; -- --ignored --nocapture"]
    fn rejudge_recorded_comparisons() {
        let list = std::fs::read_to_string(std::env::var("GENDB_REJUDGE").expect("GENDB_REJUDGE")).unwrap();
        for path in list.lines().filter(|l| !l.trim().is_empty()) {
            let evaluation: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
            let record = &evaluation[STEP_FIELD];
            if !record["datasets"].is_array() {
                println!("{path}\tno step record");
                continue;
            }
            let interval: Option<NoiseInterval> = serde_json::from_value(record["noise_interval"].clone()).ok();
            let recorded = &record["decision"];
            match compare(record, interval.as_ref()) {
                Ok(d) => println!("{path}\thead {}\trecorded {} ({})\tnow {} by {} (tests head {} candidate {} of {}; ratio {:?})\t{}", record["head"], recorded["replaces_head"],
                    recorded["reason"].as_str().unwrap_or("-"), d.replaces_head, d.rule, d.tests.map_or(0, |t| t.0.passed), d.tests.map_or(0, |t| t.1.passed), d.tests.map_or(0, |t| t.1.of), d.ratio,
                    if Some(d.replaces_head) == recorded["replaces_head"].as_bool() { "same" } else { "DIFFERS" }),
                Err(e) => println!("{path}\terror {e}"),
            }
        }
    }

    /// Judges recorded comparisons again under the noise band, offline (no timing): `GENDB_REJUDGE` names
    /// a file with one `evaluation.json` path per line; each step record is compared without an interval first; where the
    /// band decides (no noise needed) that decision is set beside the decision under the interval recorded with it and
    /// the recorded decision; where the ratio lies inside the band the recorded interval judges. Prints whether the
    /// noise would have been measured. Reads files only.
    #[test]
    #[ignore = "re-judges recorded step records under the noise band: GENDB_REJUDGE=<file of evaluation.json paths>; -- --ignored --nocapture"]
    fn rejudge_recorded_comparisons_under_the_noise_band() {
        let list = std::fs::read_to_string(std::env::var("GENDB_REJUDGE").expect("GENDB_REJUDGE")).unwrap();
        for path in list.lines().filter(|l| !l.trim().is_empty()) {
            let evaluation: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
            let record = &evaluation[STEP_FIELD];
            if !record["datasets"].is_array() {
                println!("{path}\tno step record");
                continue;
            }
            let interval: Option<NoiseInterval> = serde_json::from_value(record["noise_interval"].clone()).ok();
            let recorded = record["decision"]["replaces_head"].as_bool();
            let (Ok(banded), Ok(judged)) = (compare(record, None), compare(record, interval.as_ref())) else {
                println!("{path}\terror");
                continue;
            };
            let (now, noise) = if banded.needs_noise { (judged.replaces_head, "measured (inside the band)") } else if banded.rule == RULE_SCORE { (banded.replaces_head, "not needed (the band)") } else { (banded.replaces_head, "not needed (a count)") };
            let interval_text = interval.map_or("-".to_string(), |i| format!("[{:.4}, {:.4}]", i.low, i.high));
            println!("{path}\thead {}\trule {}\tratio {:?}\tinterval {interval_text}\tnoise {noise}\trecorded {recorded:?}\tunder the recorded interval {}\tunder the band {now}\tband vs interval {}\tband vs recorded {}",
                record["head"], banded.rule, banded.ratio, judged.replaces_head, if now == judged.replaces_head { "same" } else { "DIFFERS" }, if Some(now) == recorded { "same" } else { "DIFFERS" });
        }
    }

    /// The engine kind: the same order under its aggregate (per worker count the total over the faster baseline's
    /// total), the given cells of every counted workload together, as success tests them.
    #[test]
    fn the_engine_kind_counts_its_tests_by_its_totals() {
        let given = |dataset: &str, target: u64, head: [Option<u64>; 3], candidate: [Option<u64>; 3]| {
            json!({"dataset":dataset,"given":true,"status":"raced","cells":{"head":cells3(dataset, head, target),"candidate":cells3(dataset, candidate, target)}})
        };
        // Given totals at every worker count: (500 + 50) over (1000 + 100) on both sides. The case: the head's total at 32
        // workers 120 over 100 (5 of 6), the submission's 95 (6 of 6). G 1.5 + 2.6 against 1.5 + 2.4: inside a wide noise.
        let record = json!({"head":3,"aggregate":"total","call_limit_ns":LIMIT_NS,"against_e0":null,"datasets":[
            given(GIVEN, 1000, [Some(500); 3], [Some(500); 3]), given("sec", 100, [Some(50); 3], [Some(50); 3]),
            raced3("skew", [Some(80), Some(120), Some(60)], [Some(85), Some(95), Some(60)])]});
        let d = compare(&record, Some(&NoiseInterval { low: 0.5, high: 2.0 })).unwrap();
        assert_eq!((d.replaces_head, d.rule, d.tests), (true, RULE_SUCCESS_TESTS, Some((SuccessTests { passed: 5, of: 6 }, SuccessTests { passed: 6, of: 6 }))), "{d:?}");
        let (head, candidate) = d.scores.unwrap();
        assert!((head.total.normalized_time.as_f64() - 4.1).abs() < 1e-8 && (candidate.total.normalized_time.as_f64() - 3.9).abs() < 1e-8, "{head:?} {candidate:?}");
    }
}
