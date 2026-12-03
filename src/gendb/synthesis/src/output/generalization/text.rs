//! The text of the two files (module documentation of `output::generalization`): `REPORT.md` and
//! `GENERALIZATION.md` of one subject, from its records ([`super::records::StepRecords`]). Display only: every value is a
//! record's, combined for display (a geometric mean or a total of times; the kind's score part per worker count by
//! `evaluation::score::Aggregate`); nothing is decided here.

use super::records::{Baseline, CaseRecord, RecordedVersion, ReportCopy, Spend, StepRecords};
use super::REPORT_MARKDOWN;
use crate::controller::layout::INCUMBENT_ITERATION;
use crate::evaluation::cell::{CellStatus, TargetedCell, above_cliff_text};
use crate::evaluation::score::Aggregate;
use crate::generalization::records::StepFiles;
use crate::generalization::report::{WeaknessReport, WeaknessStatus, counts_text, coverage_table, properties_table};
use crate::generalization::score::{self, is_given};
use crate::prompts::data_sections::format::{Align, decimal, dollars, ms, plain, size, table};
use crate::prompts::data_sections::profile;
use gendb_runtime::worker::UnfinishedReason;
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// The agent's own words on one line (line breaks joined).
fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A recorded text on one line.
fn words(value: &Value) -> String {
    one_line(&plain(value))
}

/// A list of names (`["a", "b"]`) as `a, b`, or `none`; `code` puts each in backticks.
fn listed(list: &Value, code: bool) -> String {
    let items: Vec<String> = list.as_array().into_iter().flatten().map(|v| if code { format!("`{}`", words(v)) } else { words(v) }).collect();
    if items.is_empty() { "none".into() } else { items.join(", ") }
}

/// A ratio with four decimals, `-` when not recorded.
fn ratio(value: &Value) -> String {
    decimal(value, 4)
}

/// A worker count in words (`1 worker`, `32 workers`).
fn workers(count: &Value) -> String {
    if count.as_u64() == Some(1) { "1 worker".into() } else { format!("{} workers", plain(count)) }
}

/// A met or unmet condition.
fn met(value: &Value) -> &'static str {
    if value == &Value::Bool(true) { "met" } else { "not met" }
}

/// Whether `records` name the selected version's report in the current form: then the status has `later_report`
/// beside `report`, and `report` is null when no report describes the selected version. An older record, or a subject
/// without a timed score, has no such field: its report is the newest.
fn names_the_selected_report(records: &StepRecords) -> bool {
    records.status.get("later_report").is_some()
}

/// The report of the step: the selected version's (older records: the newest), and the newest valid one when that one
/// is not valid.
fn final_reports(records: &StepRecords) -> (Option<&ReportCopy>, Option<&ReportCopy>) {
    let named = records.status["report"]["iteration"].as_u64().and_then(|i| records.reports.iter().find(|r| u64::from(r.iteration) == i));
    let latest = if names_the_selected_report(records) { named } else { named.or(records.reports.last()) };
    let valid = records.reports.iter().rev().find(|r| r.record["status"] == "valid");
    let earlier_valid = if latest.is_some_and(|l| l.record["status"] == "valid") { None } else { valid };
    (latest, earlier_valid)
}

/// The text of `REPORT.md` (module documentation): the selected version's report, then a later report of another
/// version apart.
pub fn report_markdown(records: &StepRecords) -> String {
    let mut lines = vec![format!("# Weakness report: {}", records.name), String::new()];
    lines.extend(selected_report(records));
    lines.extend(later_findings(records));
    lines.join("\n") + "\n"
}

/// The selected version's report: its weaknesses and its coverage record; or why there is none.
fn selected_report(records: &StepRecords) -> Vec<String> {
    let mut lines = vec![];
    let (latest, earlier) = final_reports(records);
    let Some(latest) = latest else {
        lines.push(if records.reports.is_empty() {
            format!("No report was read: no submission of the step on {} handed one in.", records.name)
        } else {
            let selected = records.status["selected_iteration"].as_u64().map_or("none".into(), |n| version_label(records, &json!(n)));
            format!("No report handed in describes the selected version ({selected}).")
        });
        return lines;
    };
    lines.push(format!("The agent's final report of the step of robust code synthesis on {}: the report handed in with submission {} (`{}`). GenDB read it at that submission's freeze and checked its form only. The weaknesses, the properties and the coverage record are the agent's own words.",
        records.name, latest.iteration, records.place.shown(&latest.file)));
    lines.push(String::new());
    let shown = match latest.record["status"].as_str() {
        Some("valid") => latest,
        status => {
            lines.push(format!("That report is {}: {}.", status.unwrap_or("unread"), words(&latest.record["error"])));
            lines.push(String::new());
            match earlier {
                Some(earlier) => {
                    lines.push(format!("The newest valid report is the one of submission {} (`{}`); it follows.", earlier.iteration, records.place.shown(&earlier.file)));
                    lines.push(String::new());
                    earlier
                }
                None => return lines,
            }
        }
    };
    let Some(report) = serde_json::from_value::<WeaknessReport>(shown.record["report"].clone()).ok() else {
        lines.push("Its text was not kept with the record.".into());
        return lines;
    };
    lines.extend(weakness_lines(&report));
    lines.extend([String::new(), PROPERTIES_HEADING.to_string(), String::new()]);
    lines.extend(properties_table(&report));
    lines.extend([String::new(), "## Coverage".to_string(), String::new()]);
    lines.extend(coverage_table(&report));
    lines
}

/// The heading of the published properties.
const PROPERTIES_HEADING: &str = "## Properties of the data that the code uses";

/// The selected version's report's properties for `GENERALIZATION.md`: the table of the report that `REPORT.md`
/// shows, or why there is none.
fn properties_lines(records: &StepRecords) -> Vec<String> {
    let (latest, earlier) = final_reports(records);
    let shown = latest.filter(|l| l.record["status"] == "valid").or(earlier);
    match shown.and_then(|r| serde_json::from_value::<WeaknessReport>(r.record["report"].clone()).ok()) {
        Some(report) => properties_table(&report),
        None => vec!["No valid report of the selected version is recorded.".to_string()],
    }
}

/// A later report that describes another version than the selected one, published apart and labelled.
fn later_findings(records: &StepRecords) -> Vec<String> {
    let later = &records.status["later_report"];
    let Some(copy) = later["iteration"].as_u64().and_then(|i| records.reports.iter().find(|r| u64::from(r.iteration) == i)) else { return vec![] };
    let Ok(report) = serde_json::from_value::<WeaknessReport>(copy.record["report"].clone()) else { return vec![] };
    let mut lines = vec![String::new(), "## Later findings (not the selected version)".to_string(), String::new(),
        format!("The report handed in with submission {} (`{}`) describes submission {}, which was not selected: its findings are not the selected version's.",
            copy.iteration, records.place.shown(&copy.file), plain(&later["describes"])), String::new()];
    lines.extend(weakness_lines(&report).into_iter().map(|l| if l.starts_with("## ") { format!("#{l}") } else { l }));
    lines
}

/// A report's weaknesses by status (the counts, then one section per status).
fn weakness_lines(report: &WeaknessReport) -> Vec<String> {
    let mut lines = vec![];
    let count = |status: WeaknessStatus| report.weaknesses.iter().filter(|w| w.status == status).count();
    let counts = json!({"open":count(WeaknessStatus::Open),"fixed":count(WeaknessStatus::Fixed),"blocked":count(WeaknessStatus::Blocked),"beyond_cases":count(WeaknessStatus::BeyondCases),
        "properties":report.properties.as_ref().map(Vec::len)});
    lines.push(format!("Format {}: {}.", report.format, counts_text(&counts)));
    for (status, heading) in [(WeaknessStatus::Fixed, "Fixed"), (WeaknessStatus::Open, "Open"), (WeaknessStatus::Blocked, "Blocked"), (WeaknessStatus::BeyondCases, "Beyond cases")] {
        let listed_here: Vec<_> = report.weaknesses.iter().filter(|w| w.status == status).collect();
        lines.extend([String::new(), format!("## {heading} ({})", listed_here.len()), String::new()]);
        if listed_here.is_empty() {
            lines.push("None.".into());
        }
        for (k, weakness) in listed_here.iter().enumerate() {
            lines.push(format!("{}. **{}**", k + 1, one_line(&weakness.weakness)));
            lines.push(format!("   - Where: {}", listed(&json!(weakness.location), true)));
            lines.push(format!("   - Why: {}", one_line(&weakness.why)));
            lines.push(format!("   - Cases: {}", listed(&json!(weakness.cases), false)));
        }
    }
    lines
}

/// The kind's combination of times (ns) for display: their geometric mean (geometric aggregate) or total (total).
fn combined(aggregate: Aggregate, times: &[u64]) -> Option<f64> {
    if times.is_empty() {
        return None;
    }
    Some(match aggregate {
        Aggregate::Total => times.iter().map(|&t| t as f64).sum(),
        Aggregate::Geometric => (times.iter().map(|&t| (t.max(1) as f64).ln()).sum::<f64>() / times.len() as f64).exp(),
    })
}

/// How the per-worker tables combine the cells (said above them); `timed`: the tables show versions.
fn combination_rule(aggregate: Aggregate, timed: bool) -> &'static str {
    match (aggregate, timed) {
        (Aggregate::Geometric, true) => "Per worker count: the geometric mean of the cells' times (Target: the faster baseline's), and each version's score part there, the geometric mean of its time over the target (below 1 beats both systems). A system shows - where it did not time every cell.",
        (Aggregate::Total, true) => "Per worker count: the total of the cells' times (Target: the faster baseline's), and each version's score part there, its total over the faster baseline's total (below 1 beats both systems). A system shows - where it did not time every cell.",
        (Aggregate::Geometric, false) => "Per worker count: the geometric mean of the cells' times (Target: the faster baseline's). A system shows - where it did not time every cell.",
        (Aggregate::Total, false) => "Per worker count: the total of the cells' times (Target: the faster baseline's). A system shows - where it did not time every cell.",
    }
}

/// A version's cells on a case from its measurement record there (both formats), with the case's baselines; `None`
/// when the version was not timed on it. A failed timing leaves every cell unfinished.
fn measured_cells(record: Option<&Value>, baselines: &[Baseline]) -> Option<Vec<TargetedCell>> {
    let record = record?;
    match record["status"].as_str() {
        Some("failed") => Some(baselines.iter().map(|b| b.with(CellStatus::Unfinished { reason: UnfinishedReason::ChildFailure }, None)).collect()),
        Some("timed") => Some(
            baselines
                .iter()
                .map(|b| {
                    let found = record["cells"].as_array().into_iter().flatten().find(|c| {
                        c["binding"] == b.binding.as_str() && c["workers"].as_u64() == Some(b.workers as u64) && c["template"].as_str().is_none_or(|t| t == b.template)
                    });
                    // Format 2 holds the cell's state; format 1 the median of a cell its one child finished.
                    let cell = match found {
                        Some(c) if c["cell"].is_object() => serde_json::from_value(c["cell"].clone()).unwrap_or(CellStatus::Unfinished { reason: UnfinishedReason::ChildFailure }),
                        Some(c) => c["median_ns"].as_u64().map_or(CellStatus::Unfinished { reason: UnfinishedReason::ChildFailure }, |median_ns| CellStatus::Finished { median_ns }),
                        None => CellStatus::Unfinished { reason: UnfinishedReason::ChildFailure },
                    };
                    b.with(cell, found.and_then(|c| c["hot_calls"].as_u64()).and_then(|n| u32::try_from(n).ok()))
                })
                .collect(),
        ),
        _ => None,
    }
}

/// A failure's text without the evidence path that follows it.
fn failure(error: &Value) -> String {
    let text = words(error);
    text.split("; evidence ").next().unwrap_or_default().to_string()
}

/// One cell's state as the tables show it, marked when its time is one hot call ([`ONE_HOT_CALL`]).
fn cell_text(cell: &TargetedCell) -> String {
    let one = if cell.hot_calls == Some(1) { ONE_HOT_CALL_MARK } else { "" };
    match cell.cell {
        CellStatus::Finished { median_ns } => format!("{}{one}", ms(&json!(median_ns))),
        CellStatus::Unfinished { reason } => format!("unfinished ({})", plain(&json!(reason))),
        CellStatus::Unchecked { median_ns } => format!("unchecked {}{one}", ms(&json!(median_ns))),
        CellStatus::AboveBound { bound_ns } => above_cliff_text(bound_ns),
    }
}

/// `cells` with each cell above the cliff limit at the limit where its call was stopped, and whether one was: what a
/// table shows of such a version is then a lower bound (`>`).
fn at_bounds(cells: &[TargetedCell]) -> (Vec<TargetedCell>, bool) {
    let above = cells.iter().any(|c| matches!(c.cell, CellStatus::AboveBound { .. }));
    let lowered = cells.iter().map(|c| match c.cell {
        CellStatus::AboveBound { bound_ns } => TargetedCell { cell: CellStatus::Finished { median_ns: bound_ns }, ..c.clone() },
        _ => c.clone(),
    }).collect();
    (lowered, above)
}

/// The mark of a cell whose time is one hot call, and its note under a table that shows one.
const ONE_HOT_CALL_MARK: &str = " (1 hot)";
const ONE_HOT_CALL: &str = "(1 hot): the time of one hot call after the warm call, not the median of 3: its first hot call was above the cliff limit (the larger of 1 s and 10 times its target; a cliff cell), or the version was timed for information only (1 warm + 1 hot call per cell; in records of the earlier rule also a cell whose first warm and hot calls were each above the larger of 10 s and 10 times its target).";
/// The note under a table that shows a cell above the cliff limit.
const ABOVE_THE_CLIFF_LIMIT: &str = "Above the cliff limit (> s): GenDB stopped a call at the larger of 10 s and the cell's cliff limit (the larger of 1 s and 10 times its target; in records of the earlier rule only a version timed for information, at the same bound): a cliff cell. A row or score with such a cell (>) counts it at the limit where it was stopped: a lower bound.";

/// A version's column in a per-worker table: its label and its cells (`None`: not timed).
struct Column<'a> {
    label: String,
    cells: Option<&'a [TargetedCell]>,
}

/// The per-worker table of `baselines` and the versions `columns` (module documentation).
fn worker_table(records: &StepRecords, baselines: &[Baseline], columns: &[Column]) -> Vec<String> {
    let mut workers: Vec<usize> = baselines.iter().map(|b| b.workers).collect();
    workers.sort_unstable();
    workers.dedup();
    let limit = records.call_limit_ns;
    // DuckDB's and Umbra's columns where the cells carry their times (a race's cells on the given data carry targets).
    let systems = baselines.iter().any(|b| b.duckdb_ns.is_some() || b.umbra_ns.is_some());
    // A cell above the cliff limit counts at the limit where it was stopped: the version's value there is a lower bound
    // (`>`).
    let scores: Vec<Option<BTreeMap<usize, (f64, bool)>>> = columns
        .iter()
        .map(|c| c.cells.and_then(|cells| {
            let (lowered, _) = at_bounds(cells);
            let above = |w: usize| cells.iter().any(|t| t.workers == w && matches!(t.cell, CellStatus::AboveBound { .. }));
            records.aggregate.dataset_score(&lowered, limit).ok().map(|s| s.by_workers.into_iter().map(|(w, r)| (w, (r.as_f64(), above(w)))).collect())
        }))
        .collect();
    let rows: Vec<Vec<String>> = workers
        .iter()
        .map(|&w| {
            let at: Vec<&Baseline> = baselines.iter().filter(|b| b.workers == w).collect();
            let shown = |times: Option<Vec<u64>>| times.and_then(|t| combined(records.aggregate, &t)).map_or("-".to_string(), |ns| ms(&json!(ns)));
            let mut row = vec![w.to_string(), at.len().to_string()];
            if systems {
                row.extend([shown(at.iter().map(|b| b.duckdb_ns).collect()), shown(at.iter().map(|b| b.umbra_ns).collect())]);
            }
            row.push(shown(Some(at.iter().map(|b| b.target_ns).collect())));
            for column in columns {
                row.push(match column.cells {
                    None => "-".into(),
                    Some(cells) => {
                        let here: Vec<&TargetedCell> = cells.iter().filter(|c| c.workers == w).collect();
                        let above = here.iter().filter(|c| matches!(c.cell, CellStatus::AboveBound { .. })).count();
                        let unfinished = here.iter().filter(|c| !c.cell.is_finished()).count() - above;
                        let times = here.iter().map(|c| match c.cell {
                            CellStatus::AboveBound { bound_ns } => bound_ns,
                            other => other.time_ns(limit),
                        });
                        let value = shown(Some(times.collect()));
                        let value = if above > 0 { format!("> {value}") } else { value };
                        let notes: Vec<String> = [(unfinished, "unfinished"), (above, "above the cliff limit")].iter().filter(|(n, _)| *n > 0).map(|(n, what)| format!("{n} {what}")).collect();
                        if notes.is_empty() { value } else { format!("{value} ({})", notes.join(", ")) }
                    }
                });
            }
            row.extend(scores.iter().map(|s| s.as_ref().and_then(|s| s.get(&w)).map_or("-".to_string(), |(r, above)| if *above { format!("> {}", ratio(&json!(r))) } else { ratio(&json!(r)) })));
            row
        })
        .collect();
    let labels: Vec<(String, String)> = columns.iter().map(|c| (format!("{} ms", c.label), format!("{} over target", c.label))).collect();
    let mut header: Vec<(&str, Align)> = vec![("Workers", Align::Right), ("Cells", Align::Right)];
    if systems {
        header.extend([("DuckDB ms", Align::Right), ("Umbra ms", Align::Right)]);
    }
    header.push(("Target ms", Align::Right));
    header.extend(labels.iter().map(|(t, _)| (t.as_str(), Align::Right)));
    header.extend(labels.iter().map(|(_, r)| (r.as_str(), Align::Right)));
    table(&header, &rows)
}

/// The per-cell table of one case.
fn cell_table(baselines: &[Baseline], columns: &[Column]) -> Vec<String> {
    let several = baselines.iter().any(|b| b.template != baselines[0].template);
    let rows: Vec<Vec<String>> = baselines
        .iter()
        .map(|b| {
            let mut row = if several { vec![b.template.clone()] } else { vec![] };
            // Umbra's column: its time, or its state where it gave none (the target is then DuckDB's).
            let umbra = match (b.umbra_ns, &b.umbra_untimed) {
                (None, Some(state)) => state.clone(),
                _ => ms(&json!(b.umbra_ns)),
            };
            row.extend([b.binding.clone(), b.workers.to_string(), ms(&json!(b.duckdb_ns)), umbra, ms(&json!(b.target_ns))]);
            row.extend(columns.iter().map(|c| {
                c.cells.and_then(|cells| cells.iter().find(|t| t.template == b.template && t.binding == b.binding && t.workers == b.workers)).map_or("-".into(), cell_text)
            }));
            row
        })
        .collect();
    let labels: Vec<String> = columns.iter().map(|c| format!("{} ms", c.label)).collect();
    let mut header: Vec<(&str, Align)> = if several { vec![("Statement", Align::Left)] } else { vec![] };
    header.extend([("Binding", Align::Left), ("Workers", Align::Right), ("DuckDB ms", Align::Right), ("Umbra ms", Align::Right), ("Target ms", Align::Right)]);
    header.extend(labels.iter().map(|l| (l.as_str(), Align::Right)));
    let mut lines = table(&header, &rows);
    if columns.iter().flat_map(|c| c.cells.into_iter().flatten()).any(|c| c.hot_calls == Some(1)) {
        lines.extend([String::new(), ONE_HOT_CALL.to_string()]);
    }
    if columns.iter().flat_map(|c| c.cells.into_iter().flatten()).any(|c| matches!(c.cell, CellStatus::AboveBound { .. })) {
        lines.extend([String::new(), ABOVE_THE_CLIFF_LIMIT.to_string()]);
    }
    lines
}

/// The selected version (the head) of the status, when there is one.
fn selected(records: &StepRecords) -> Option<&RecordedVersion> {
    let number = records.status["selected_iteration"].as_u64()?;
    records.versions.iter().find(|v| u64::from(v.number) == number)
}

/// The versions shown beside the baselines: E0, and the selected version when it is another (none for a subject that
/// the step does not time).
fn shown_versions(records: &StepRecords) -> Vec<&RecordedVersion> {
    if !records.scored {
        return vec![];
    }
    let e0 = records.versions.iter().find(|v| v.number == INCUMBENT_ITERATION);
    let head = selected(records).filter(|v| v.number != INCUMBENT_ITERATION);
    e0.into_iter().chain(head).collect()
}

/// The label of a version in the tables.
fn column_label(version: &RecordedVersion) -> String {
    if version.number == INCUMBENT_ITERATION { format!("E0 {}", version.label) } else { format!("Selected {}", version.label) }
}

/// The status's result lines (both formats).
fn result_lines(records: &StepRecords) -> Vec<String> {
    let status = &records.status;
    let mut lines = vec![];
    if status.is_null() {
        lines.push("No status is recorded yet: the subject has no step record and no timed score.".to_string());
        return lines;
    }
    match (&records.closed, &records.recorded_status) {
        (Some(reason), Some(recorded)) => lines.push(format!("- Session: closed (`{reason}`). The step's record at the close (`step.json`) set the status `{}` by an earlier rule of the step; the status below is computed now from the records by the current rule.", plain(&recorded["status"]))),
        (Some(reason), None) => lines.push(format!("- Session: closed (`{reason}`). The status below is the step's record at the close (`step.json`).")),
        (None, _) => lines.push("- Session: running (not closed). The status below is computed now from the records by the step's own rule.".to_string()),
    }
    if records.scored {
        let success = &status["success"];
        let name = if status["status"] == "met" { "succeeded" } else { "not succeeded" };
        lines.push(format!("- Step: {name} (status `{}`).", plain(&status["status"])));
        // Success's two parts; a status of an earlier rule has none.
        lines.extend(score::success_part_lines(success, "").into_iter().map(|part| format!("- {part}")));
        if status.get("report_done").is_some() && success["met"] == true && status["status"] != "met" {
            lines.push("- This record of format 1 sets its status by an earlier rule: both conditions and a report that names no open weakness.".to_string());
        }
        let heads = status["heads"].as_array().map(|h| format!("; heads in order: {}", h.iter().map(|n| version_label(records, n)).collect::<Vec<_>>().join(", "))).unwrap_or_default();
        lines.push(format!("- Selected version: {}{heads}.", status["selected_iteration"].as_u64().map_or("none".into(), |n| version_label(records, &json!(n)))));
        let by_workers = |condition: &Value| -> String {
            let at: Vec<String> = condition["by_workers"].as_array().into_iter().flatten().map(|w| format!("{} at {}", ratio(&w["ratio"]), workers(&w["workers"]))).collect();
            if at.is_empty() { "-".into() } else { at.join(", ") }
        };
        if success["cases"]["measured"] == false {
            lines.push(format!("- Cases: not measured ({}). Held cases: {}.", words(&success["cases"]["reason"]), plain(&success["cases"]["members"])));
        } else {
            lines.push(format!("- Cases: {}. Held cases: {}; every case cell finished: {}; the selected version over the faster baseline: {}.", met(&success["cases"]["met"]), plain(&success["cases"]["members"]),
                if success["cases"]["every_cell_finished"] == true { "yes" } else { "no" }, by_workers(&success["cases"])));
        }
        let given = &success["given"];
        if given.get("by_workers").is_some() || given.get("ratio_over_incumbent").is_none() && given.get("score_over_incumbent").is_none() {
            // The current rule: the test of the cases on the given data (not measured yet is no failure).
            let finished = if given["every_cell_finished"] == true { "yes" } else { "no" };
            if given["measured"] == false {
                lines.push(format!("- Given data: not measured ({}).", words(&given["reason"])));
            } else {
                lines.push(format!("- Given data: {}. Every given cell finished: {finished}; the selected version over the faster baseline: {} ({}).", met(&given["met"]), by_workers(given), words(&given["reason"])));
            }
            let information = &status["information_against_incumbent"];
            if information["ratio_over_incumbent"].is_number() {
                lines.push(format!("- Against the incumbent (information; it decides nothing): G_given over the incumbent's {} in one window{}.",
                    ratio(&information["ratio_over_incumbent"]), given_noise(&information["noise_interval"])));
            } else if information["reason"].is_string() {
                lines.push(format!("- Against the incumbent (information; it decides nothing): {}.", words(&information["reason"])));
            }
        } else {
            // A record of an earlier rule: the given data against the incumbent within the noise.
            let over = given.get("ratio_over_incumbent").or_else(|| given.get("score_over_incumbent")).unwrap_or(&Value::Null);
            lines.push(format!("- Given data, by an earlier rule (against the incumbent within the noise): {}. G_given over the incumbent's {}, noise bound {}: {}.", met(&given["met"]), ratio(over), ratio(&given["noise_high"]), words(&given["reason"])));
        }
    } else {
        lines.push(format!("- This session has no timed score: its status is its role's ({}: `{}`).", plain(&status["kind"]), plain(&status["status"])));
    }
    // The status's report (the selected version's: `names_the_selected_report`); an older record, or a subject without
    // a timed score, has the latest read.
    let latest = records.reports.last().map(|r| &r.record).filter(|_| !names_the_selected_report(records));
    let report = if status["report"].is_object() { &status["report"] } else { latest.unwrap_or(&Value::Null) };
    let coverage = &report["coverage"];
    let coverage_text = if coverage.is_object() {
        format!(" Coverage: {} attacked, {} cannot change cost, {} not attacked.", plain(&coverage["attacked"]), plain(&coverage["cannot_change_cost"]), plain(&coverage["not_attacked"]))
    } else {
        String::new()
    };
    match report["status"].as_str() {
        Some("valid") => lines.push(format!("- Report: valid; {} ({REPORT_MARKDOWN}).{coverage_text}", counts_text(report))),
        Some(other) => lines.push(format!("- Report: {other} ({}).", words(&report["error"]))),
        None if status["later_report"].is_object() => lines.push(format!("- Report: no report describes the selected version; the report handed in with submission {} describes submission {} (later findings, {REPORT_MARKDOWN}).",
            plain(&status["later_report"]["iteration"]), plain(&status["later_report"]["describes"]))),
        None => lines.push("- Report: none read yet.".to_string()),
    }
    lines.push(spend_line(&records.spend));
    lines
}

/// A version number as its label (`0005`, `v001`).
fn version_label(records: &StepRecords, number: &Value) -> String {
    number.as_u64().and_then(|n| records.versions.iter().find(|v| u64::from(v.number) == n)).map_or_else(|| plain(number), |v| format!("`{}`", v.label))
}

fn spend_line(spend: &Spend) -> String {
    let budget = spend.budget.map_or(String::new(), |b| format!(" of the {}'s budget {}", spend.budget_of, dollars(&json!(b.decimal()))));
    let settled = if spend.unsettled == 0 { "every call settled".to_string() } else { format!("{} not settled yet", spend.unsettled) };
    let calls = if spend.calls == 1 { "1 call".to_string() } else { format!("{} calls", spend.calls) };
    format!("- Spend: {} provider-reported{budget}; {calls}, {settled}.", dollars(&json!(spend.spent.decimal())))
}

/// One case's section.
fn case_lines(records: &StepRecords, case: &CaseRecord) -> Vec<String> {
    let folder = case.folder.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    let mut lines = vec![String::new(), format!("### {} (`{folder}`)", case.entry.name), String::new()];
    let note = &case.definition["note"];
    lines.push(format!("- Weakness: {}", words(&note["weakness"])));
    lines.push(format!("- Where: {}", listed(&note["where"], true)));
    lines.push(format!("- Why: {}", words(&note["why"])));
    let generator = &case.build["measured"];
    lines.push(format!("- Data: {} (at most {}); generator {} s wall, peak memory {}, {} of files.", size(&case.build["data_bytes"]), size(&records.limits["data_bytes"]),
        decimal(&generator["wall_seconds"], 1), size(&generator["peak_group_rss_bytes"]), size(&generator["output_file_bytes"])));
    let state = match (&case.entry.retired, case.released) {
        (Some(retired), _) => format!("retired ({}): it left the score", words(&retired["reason"])),
        (None, true) => "held; its data released (rebuildable)".into(),
        (None, false) => "held".into(),
    };
    lines.push(format!("- State: {state}."));
    for version in shown_versions(records) {
        match case.measurements.get(&version.number) {
            Some(record) if record["status"] == "failed" => lines.push(format!("- {} on this case: its timing failed ({}).", column_label(version), failure(&record["error"]))),
            Some(record) if record["source"] == "race" => lines.push(format!("- {} on this case: its side of its race against {} there (no measurement of its own here; the same calls per cell).",
                column_label(version), version_label(records, &record["against"]["iteration"]))),
            None => lines.push(format!("- {} was not timed on this case.", column_label(version))),
            Some(_) => {}
        }
    }
    if case.baselines.is_empty() {
        lines.push("- No checked cells are recorded for it.".into());
        return lines;
    }
    let shown = shown_versions(records);
    let cells: Vec<Option<Vec<TargetedCell>>> = shown.iter().map(|v| measured_cells(case.measurements.get(&v.number), &case.baselines)).collect();
    let columns: Vec<Column> = shown.iter().zip(&cells).map(|(v, c)| Column { label: column_label(v), cells: c.as_deref() }).collect();
    lines.extend([String::new(), combination_rule(records.aggregate, records.scored).to_string(), String::new()]);
    lines.extend(worker_table(records, &case.baselines, &columns));
    lines.extend([String::new(), "Per cell (the median of the hot calls, or why the cell did not finish):".to_string(), String::new()]);
    lines.extend(cell_table(&case.baselines, &columns));
    lines.push(String::new());
    match (&case.profile, &records.given_profile) {
        (Some(profile), Some(given)) => {
            lines.push("Data profile of the case, each value beside the given database's (case / given):".to_string());
            lines.push(String::new());
            lines.extend(profile::tables(profile, Some(given)));
        }
        (Some(profile), None) => {
            lines.push("Data profile of the case (no profile of the given database is recorded):".into());
            lines.push(String::new());
            lines.extend(profile::tables(profile, None));
        }
        (None, _) => lines.push("No data profile is recorded for this case.".into()),
    }
    lines
}

/// Every held case together: the cases condition per worker count.
fn all_cases_lines(records: &StepRecords) -> Vec<String> {
    let held: Vec<&CaseRecord> = records.cases.iter().filter(|c| c.entry.retired.is_none()).collect();
    let baselines: Vec<Baseline> = held.iter().flat_map(|c| c.baselines.iter().cloned()).collect();
    if baselines.is_empty() {
        return vec!["No held case has checked cells.".into()];
    }
    let shown = shown_versions(records);
    let cells: Vec<Option<Vec<TargetedCell>>> = shown
        .iter()
        .map(|v| held.iter().map(|c| measured_cells(c.measurements.get(&v.number), &c.baselines)).collect::<Option<Vec<Vec<TargetedCell>>>>().map(|all| all.concat()))
        .collect();
    let columns: Vec<Column> = shown.iter().zip(&cells).map(|(v, c)| Column { label: column_label(v), cells: c.as_deref() }).collect();
    let count = if held.len() == 1 { "1 case".to_string() } else { format!("{} cases", held.len()) };
    let mut lines = vec![format!("Every held case's cells together ({count}): this is the cases condition. {}", combination_rule(records.aggregate, true)), String::new()];
    lines.extend(worker_table(records, &baselines, &columns));
    lines
}

/// The given data: the selected version's cells there that decide the given-database condition (its race against the
/// head it replaced, or E0's own evaluation or race against itself), then the information against E0 in one window,
/// with the noise interval when the selected version's was measured.
fn given_lines(records: &StepRecords) -> Vec<String> {
    let mut lines = vec![];
    let head = selected(records);
    let given = &records.status["success"]["given"];
    let baselines_of = |cells: &[TargetedCell]| -> Vec<Baseline> {
        cells.iter().map(|c| Baseline { template: c.template.clone(), binding: c.binding.clone(), workers: c.workers, duckdb_ns: c.duckdb_ns, umbra_ns: c.umbra_ns, umbra_untimed: None, target_ns: c.target_ns }).collect()
    };
    let cells_of = |list: &Value| serde_json::from_value::<Vec<TargetedCell>>(list.clone()).ok();
    let e0 = records.versions.iter().find(|v| v.number == INCUMBENT_ITERATION);
    let e0_label = e0.map_or("E0".to_string(), column_label);
    // The deciding cells (the current rule's records only).
    match head {
        Some(head) if given.get("by_workers").is_some() && head.number == INCUMBENT_ITERATION => {
            for measured in &head.given {
                let timing = if measured["source"] == "evaluation" { "in its own evaluation, each cell timed alone" } else { "in its race against itself" };
                lines.push(format!("Given dataset `{}`: {} {timing} ({}): its cells decide the given-database condition.", plain(&measured["dataset"]), e0_label, plain(&measured["status"])));
                lines.push(String::new());
                if let Some(cells) = cells_of(&measured["cells"]) {
                    lines.extend(worker_table(records, &baselines_of(&cells), &[Column { label: e0_label.clone(), cells: Some(cells.as_slice()) }]));
                    lines.push(String::new());
                }
            }
        }
        Some(head) if given.get("by_workers").is_some() && head.step.is_object() => {
            let replaced = head.step["head"].as_u64().and_then(|n| records.versions.iter().find(|v| u64::from(v.number) == n));
            let replaced_label = replaced.map_or("Replaced".to_string(), |v| if v.number == INCUMBENT_ITERATION { column_label(v) } else { format!("Replaced {}", v.label) });
            for race in head.step["datasets"].as_array().into_iter().flatten().filter(|d| is_given(d)) {
                lines.push(format!("Given dataset `{}`: the selected version {} in its race against {} ({}): its cells decide the given-database condition.", plain(&race["dataset"]), head.label,
                    replaced.map_or("the head it replaced".to_string(), |v| v.label.clone()), plain(&race["status"])));
                lines.push(String::new());
                if let (Some(other), Some(mine)) = (cells_of(&race["cells"]["head"]), cells_of(&race["cells"]["candidate"])) {
                    let columns = [Column { label: replaced_label.clone(), cells: Some(other.as_slice()) }, Column { label: column_label(head), cells: Some(mine.as_slice()) }];
                    lines.extend(worker_table(records, &baselines_of(&mine), &columns));
                    lines.push(String::new());
                }
            }
        }
        _ => {}
    }
    if given.get("by_workers").is_some() {
        lines.push(format!("The given-database condition is {}: {}.", met(&given["met"]), words(&given["reason"])));
        lines.push(String::new());
    } else if given["measured"] == false {
        lines.push(format!("The given-database condition is not measured: {}.", words(&given["reason"])));
        lines.push(String::new());
    }
    lines.extend(["### Against the incumbent (information)".to_string(), String::new()]);
    match head {
        Some(head) if head.number != INCUMBENT_ITERATION && head.step.is_object() => {
            // The selected version's race against E0 on each given dataset: its own when it replaced E0, else its races at
            // the session's close (`measurements::information_at_close`), or at its replacement in records of an
            // earlier format (`against_e0`).
            let at_close: Value = crate::controller::records::read_json(&StepFiles::information(&head.records)).unwrap_or(Value::Null);
            let races: Vec<Value> = if head.step["head"].as_u64() == Some(u64::from(INCUMBENT_ITERATION)) {
                head.step["datasets"].as_array().into_iter().flatten().filter(|d| is_given(d)).cloned().collect()
            } else if let Some(races) = at_close["races"].as_array() {
                races.clone()
            } else {
                match &head.step["against_e0"] {
                    Value::Array(races) => races.clone(),
                    race if race.is_object() => vec![race.clone()],
                    _ => vec![],
                }
            };
            for race in &races {
                let (e0_cells, candidate) = (cells_of(&race["cells"]["head"]), cells_of(&race["cells"]["candidate"]));
                lines.push(format!("Given dataset `{}`: E0 and the selected version {} timed in one window ({}).", plain(&race["dataset"]), head.label, plain(&race["status"])));
                lines.push(String::new());
                if let Some(e0_cells) = &e0_cells {
                    let columns = [Column { label: e0_label.clone(), cells: Some(e0_cells.as_slice()) }, Column { label: column_label(head), cells: candidate.as_deref() }];
                    lines.extend(worker_table(records, &baselines_of(e0_cells), &columns));
                    lines.push(String::new());
                }
            }
            if races.is_empty() {
                let when = if records.closed.is_none() { " (GenDB times it once, at the session's close)" } else { "" };
                lines.push(format!("No race of the selected version against E0 on the given data is recorded{when}."));
                lines.push(String::new());
            }
        }
        Some(head) if head.number == INCUMBENT_ITERATION => lines.extend(["The selected version is E0 itself.".to_string(), String::new()]),
        _ => lines.extend(["The records hold no race of the selected version against E0 on the given data (format 1: each version was timed in its own window; the ratio below is of those timings).".to_string(), String::new()]),
    }
    let information = &records.status["information_against_incumbent"];
    if information["ratio_over_incumbent"].is_number() {
        lines.push(format!("G_given of the selected version over E0's: {} in one window{}. It decides nothing.", ratio(&information["ratio_over_incumbent"]), given_noise(&information["noise_interval"])));
        lines.push(String::new());
    } else if given.is_object() && given.get("by_workers").is_none() {
        // A record of an earlier rule: its given condition was this comparison.
        let over = given.get("ratio_over_incumbent").or_else(|| given.get("score_over_incumbent")).unwrap_or(&Value::Null);
        lines.push(format!("G_given of the selected version over E0's: {}; the noise bound {}; by the earlier rule the condition is {}: {}.", ratio(over), ratio(&given["noise_high"]), met(&given["met"]), words(&given["reason"])));
        lines.push(String::new());
    }
    lines.extend(noise_lines(&records.noise));
    lines
}

/// The noise of `G_given` beside the information against E0 when the selected version's was measured (a comparison
/// needed it), else that it was not.
fn given_noise(interval: &Value) -> String {
    if interval.is_object() { format!("; the noise of G_given [{}, {}]", ratio(&interval["low"]), ratio(&interval["high"])) } else { "; the noise of the selected version was not measured (no comparison needed it)".to_string() }
}

/// The noise record in words (both formats).
fn noise_lines(noise: &Value) -> Vec<String> {
    if noise.is_null() {
        return vec!["No noise of identical code is recorded yet.".into()];
    }
    let interval = |i: &Value| format!("[{}, {}]", ratio(&i["low"]), ratio(&i["high"]));
    let datasets: Vec<String> = noise["datasets"].as_array().into_iter().flatten()
        .map(|d| format!("{} ({} cells, version {})", plain(&d["name"]), d["pairs"].as_array().map_or(0, Vec::len), plain(&d["version"]))).collect();
    let mut lines = vec![];
    if datasets.is_empty() {
        // Records before the noise covered the cases: an A/A race on the given data, or (format 1) two timings.
        let how = if noise["race"].is_string() { "against itself in one window" } else { "twice" };
        lines.push(format!("Noise of identical code: the incumbent timed {how} on the given data ({} cells, ratio {}); interval {}.", plain(&noise["cells"]), ratio(&noise["observed_ratio"]), interval(&noise["interval"])));
    } else {
        // The noise of the head whose comparison last needed it (its record's `version`); older records: the head
        // of each race's time.
        let whose = noise["version"].as_str().map_or_else(|| "the head of its time".to_string(), |v| format!("version {v} (the head whose comparison needed it)"));
        lines.push(format!("Noise of identical code: {whose} against itself in one window on every dataset of the score, on the cells where both sides finished: {}. Interval of G {}; of G_given {} (shown with the information against the incumbent); {} cells, ratio {}.",
            datasets.join(", "), interval(&noise["interval"]), interval(&noise["given"]["interval"]), plain(&noise["cells"]), ratio(&noise["observed_ratio"])));
        let left: u64 = noise["datasets"].as_array().into_iter().flatten().filter_map(|d| d["left_out"].as_u64()).sum();
        if left > 0 {
            lines.push(format!("{left} cells where a side did not finish are left out."));
        }
        let unmeasured: Vec<String> = noise["unmeasured"].as_array().into_iter().flatten().map(|u| format!("{} ({})", plain(&u["name"]), plain(&u["reason"]))).collect();
        if !unmeasured.is_empty() {
            lines.push(format!("Not measured: {}.", unmeasured.join("; ")));
        }
        let failed: Vec<String> = noise["failed"].as_array().into_iter().flatten().map(|f| plain(&f["name"])).collect();
        if !failed.is_empty() {
            lines.push(format!("The A/A race failed on {} (left out).", failed.join(", ")));
        }
    }
    lines
}

/// Every submission's comparison (format 2: with the head of its time in one window; format 1: each version's score).
fn submission_lines(records: &StepRecords) -> Vec<String> {
    let status = &records.status;
    let pair = |head: &Value, candidate: &Value| format!("{} / {}", ratio(head), ratio(candidate));
    if let Some(comparisons) = status["comparisons"].as_array() {
        if comparisons.is_empty() {
            return vec!["No submission was timed yet.".into()];
        }
        let rows: Vec<Vec<String>> = comparisons
            .iter()
            .map(|c| {
                let d = &c["decision"];
                let (h, s) = (&d["head_score"], &d["candidate_score"]);
                let t = &d["success_tests"];
                let tests = if t.is_object() { format!("{} / {} of {}", plain(&t["head"]), plain(&t["candidate"]), plain(&t["of"])) } else { "-".to_string() };
                let cliffs = if d["cliff_cells"].is_object() { format!("{} / {}", plain(&d["cliff_cells"]["head"]), plain(&d["cliff_cells"]["candidate"])) } else { "-".to_string() };
                vec![plain(&c["iteration"]), version_label(records, &c["head"]), cliffs, format!("{} / {}", plain(&h["finished"]), plain(&s["finished"])), tests, pair(&h["g_given"], &s["g_given"]),
                    pair(&h["g_cases"], &s["g_cases"]), pair(&h["g"], &s["g"]), ratio(&d["ratio"]), if d["replaces_head"] == true { "yes".into() } else { "no".into() }, words(&d["reason"])]
            })
            .collect();
        let mut lines = vec!["Each submission timed against the head of its time in one window; each pair is head / submission (cliff cells: cells that did not finish or took more than the larger of 1 s and 10 times their target, counted in records of the current rule; success tests: the tests of success, one per worker count of each condition, passed in that race).".to_string(), String::new()];
        lines.extend(table(&[("Submission", Align::Right), ("Against", Align::Left), ("Cliff cells", Align::Right), ("Finished", Align::Right), ("Success tests", Align::Right), ("G_given", Align::Right), ("G_cases", Align::Right), ("G", Align::Right),
            ("Ratio", Align::Right), ("Replaces", Align::Left), ("Why", Align::Left)], &rows));
        return lines;
    }
    if let Some(scores) = status["scores"].as_array() {
        let rows: Vec<Vec<String>> = scores
            .iter()
            .map(|s| vec![version_label(records, &s["iteration"]), format!("{} of {}", plain(&s["finished"]), plain(&s["cells"])), ratio(&s["g_given"]), ratio(&s["g_cases"]), ratio(&s["g"])])
            .collect();
        let mut lines = vec!["Each version's score (format 1: each timed in its own window; the version with the most finished cells, then the lowest G, was selected).".to_string(), String::new()];
        lines.extend(table(&[("Version", Align::Left), ("Finished", Align::Right), ("G_given", Align::Right), ("G_cases", Align::Right), ("G", Align::Right)], &rows));
        return lines;
    }
    vec!["No comparison is recorded.".into()]
}

/// The structure metrics of the selected version's step record, when the kind records them (fewer is better).
fn structure_lines(records: &StepRecords) -> Vec<String> {
    let Some(structure) = selected(records).map(|v| &v.step["structure"]).filter(|s| s.is_object()) else { return vec![] };
    let rows: Vec<Vec<String>> = structure["candidate"].as_object().into_iter().flatten().map(|(name, value)| vec![name.clone(), plain(&structure["head"][name]), plain(value)]).collect();
    let mut lines = vec![String::new(), "## Structure metrics".to_string(), String::new(), "Counts where fewer is better, of the selected version and of the head it was timed against.".to_string(), String::new()];
    lines.extend(table(&[("Metric", Align::Left), ("Head before", Align::Right), ("Selected", Align::Right)], &rows));
    lines
}

/// The text of `GENERALIZATION.md` (module documentation).
pub fn generalization_markdown(records: &StepRecords) -> String {
    let kind = if records.place.is_engine() { "engine kind" } else { "template kind" };
    let mut lines = vec![
        format!("# Robust code synthesis: {}", records.name),
        String::new(),
        format!("The step of robust code synthesis on {} ({kind}; its records under `{}`). GenDB wrote this page from the step's JSON records; nothing is measured here. The cases are a sample chosen by the agent: robustness is measured on them, not proved.",
            records.name, records.place.shown(&StepFiles::of(&records.place.subject).dir())),
        String::new(),
        "## Result".to_string(),
        String::new(),
    ];
    lines.extend(result_lines(records));
    if records.scored || !records.reports.is_empty() {
        lines.extend([String::new(), PROPERTIES_HEADING.to_string(), String::new()]);
        lines.extend(properties_lines(records));
    }
    lines.extend([String::new(), "## Cases".to_string(), String::new()]);
    let e0 = if records.scored { " E0 is the version that entered the step." } else { "" };
    lines.push(format!("Times in ms are medians of the hot calls; an unfinished cell counts at the call limit ({} s).{e0}", plain(&records.limits["call_limit_seconds"])));
    if records.cases.is_empty() {
        lines.extend([String::new(), "The subject holds no case.".to_string()]);
    }
    for case in &records.cases {
        lines.extend(case_lines(records, case));
    }
    if records.scored {
        lines.extend([String::new(), "## Every case together".to_string(), String::new()]);
        lines.extend(all_cases_lines(records));
        lines.extend([String::new(), "## Given data".to_string(), String::new()]);
        lines.extend(given_lines(records));
        lines.extend([String::new(), "## Submissions".to_string(), String::new()]);
        lines.extend(submission_lines(records));
        lines.extend(structure_lines(records));
    }
    lines.join("\n") + "\n"
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// The noise names the version measured, the cells left out and the datasets not measured.
    #[test]
    fn the_noise_names_its_version_and_what_it_left_out() {
        let noise = json!({"version":"0003","interval":{"low":0.95,"high":1.05},"given":{"interval":{"low":0.96,"high":1.04}},"cells":12,"observed_ratio":1.01,
            "datasets":[{"name":"given","version":"0003","pairs":[[1.0, 1.0]],"left_out":0},{"name":"skew","version":"0003","pairs":[[1.0, 1.0]],"left_out":4}],
            "unmeasured":[{"name":"sparse","reason":"0003 finished no cell of sparse on both sides"}]});
        let lines = noise_lines(&noise).join("\n");
        assert!(lines.starts_with("Noise of identical code: version 0003 (the head whose comparison needed it) against itself in one window")
            && lines.contains("4 cells where a side did not finish are left out.") && lines.contains("Not measured: sparse (0003 finished no cell of sparse on both sides)."), "{lines}");
    }

    /// A case's cell table shows Umbra's state where it gave no time (its server crashed there): the target is DuckDB's.
    #[test]
    fn a_cell_where_umbra_crashed_says_so() {
        let baseline = |workers: usize, umbra_ns: Option<u64>, umbra_untimed: Option<&str>, target_ns: u64| Baseline { template: "Q13".into(), binding: "e".into(), workers,
            duckdb_ns: Some(3_338_000_000), umbra_ns, umbra_untimed: umbra_untimed.map(str::to_string), target_ns };
        let lines = cell_table(&[baseline(1, None, Some("crashed"), 3_338_000_000), baseline(32, Some(80_000_000), None, 80_000_000)], &[]).join("\n");
        assert!(lines.contains("| e | 1 | 3338.000 | crashed | 3338.000 |\n| e | 32 | 3338.000 | 80.000 | 80.000 |"), "{lines}");
    }

    /// A cell stopped at its stop limit (the incumbent timed for information, and every timing of the step; for example
    /// every E0 case cell running to a 60-s call limit) reads "above the cliff limit (> 10 s)"
    /// with the note; its row and score part count it at that limit, a lower bound (`>`).
    #[test]
    fn a_cell_above_the_cliff_limit_says_so() {
        let baseline = |binding: &str| Baseline { template: "Q10".into(), binding: binding.into(), workers: 1, duckdb_ns: Some(524_000_000), umbra_ns: Some(242_000_000), umbra_untimed: None,
            target_ns: 242_000_000 };
        let baselines = [baseline("a0"), baseline("a1")];
        let cells = [baselines[0].with(CellStatus::AboveBound { bound_ns: 10_000_000_000 }, None), baselines[1].with(CellStatus::Finished { median_ns: 4_840_000_000 }, Some(1))];
        let columns = [Column { label: "E0 0000".into(), cells: Some(&cells) }];
        let lines = cell_table(&baselines, &columns).join("\n");
        assert!(lines.contains("| a0 | 1 | 524.000 | 242.000 | 242.000 | above the cliff limit (> 10 s) |") && lines.contains("| a1 | 1 | 524.000 | 242.000 | 242.000 | 4840.000 (1 hot) |")
            && lines.contains(ABOVE_THE_CLIFF_LIMIT), "{lines}");
        let records = StepRecords::for_tests(Aggregate::Geometric, 60_000_000_000);
        let table = worker_table(&records, &baselines, &columns).join("\n");
        // Geometric mean of 10 s and 4.84 s = 6957 ms; over the target 242 ms: 28.75.
        assert!(table.contains("| > 6957.011 (1 above the cliff limit) | > 28.7480 |"), "{table}");
    }
}
