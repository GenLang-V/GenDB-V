//! HANDOFF FROM EARLIER CALLS (a fresh call: where every record is, the author's notes verbatim, the counts of the
//! earlier local trials and profiles with the folder of their records) and LEDGER (submissions, the cost limit and
//! spend, earlier calls without a candidate).

use super::format::{dollars, fenced, plain};
use super::paths::Roots;
use super::{AuthorKind, DataViews};
use serde_json::Value;

/// The heading of the handoff of a fresh call.
pub const HEADING: &str = "# HANDOFF FROM EARLIER CALLS";

/// The HANDOFF FROM EARLIER CALLS section.
pub fn handoff(views: &DataViews) -> Vec<String> {
    let handoff = views.handoff;
    let paths = &handoff["paths"];
    let roots = Roots::of(views.context);
    let shown = |path: &Value| roots.show(&plain(path));
    let frozen = match views.author {
        AuthorKind::Query => "`frozen/crate/` (the submitted crate), `frozen/manifest.json`",
        AuthorKind::WorkloadStorage => "`frozen/storages/<name>/` (each submitted storage crate), `frozen/submission.json`",
        AuthorKind::Engine | AuthorKind::GeneralEngine => "`frozen/crate/` (the submitted engine crate), `frozen/manifest.json`",
    };
    let mut lines = vec![
        HEADING.to_string(),
        String::new(),
        "This call is a fresh Claude session. GenDB's facts are the authority; the earlier notes are hints. The code of the earlier calls is in the workspace, and every earlier file stays on disk. The official result of every submission is in CURRENT FACTS.".to_string(),
        String::new(),
        format!("- Submission records: `{}/<NNNN>/`: `evaluation.json` (the full evaluation), {frozen}, `NOTES.md` (the notes as they were at that submission).", shown(&paths["submission_records"])),
        format!("- Earlier calls: `{}/<NNNN>/`: `prompt.txt` (that call's prompt), `local-jobs/<job>/result.json` (each local job's full result).", shown(&paths["earlier_prompts"])),
        String::new(),
        "## Notes of the earlier calls".to_string(),
        String::new(),
        "The workspace `NOTES.md` (`files.notes`) as this call started:".to_string(),
        String::new(),
    ];
    match handoff["notes"]["text"].as_str() {
        Some(text) => lines.extend(fenced("markdown", text)),
        None => lines.push("(no NOTES.md was written)".to_string()),
    }
    lines.extend([String::new(), "## Local trials and profiles".to_string(), String::new()]);
    let trials = handoff["local_trials"].as_array().cloned().unwrap_or_default();
    if trials.is_empty() {
        lines.push("None.".to_string());
    } else {
        lines.extend(job_counts(&trials));
        lines.push(String::new());
        lines.push(format!("Records: `{}/<NNNN>/local-jobs/`.", shown(&paths["earlier_prompts"])));
    }
    lines
}

/// One line per kind of local job (its action), in the order of their first job: how many ran, verified and
/// unverified, how many were refused, and on which data (the given database or a held case).
fn job_counts(trials: &[Value]) -> Vec<String> {
    let mut kinds: Vec<(String, Vec<&Value>)> = vec![];
    for trial in trials {
        let kind = plain(&trial["action"]);
        match kinds.iter_mut().find(|(known, _)| *known == kind) {
            Some((_, jobs)) => jobs.push(trial),
            None => kinds.push((kind, vec![trial])),
        }
    }
    kinds.iter().map(|(kind, jobs)| {
        let count = |test: fn(&Value) -> bool| jobs.iter().filter(|job| test(job)).count();
        let (verified, refused, on_cases) = (count(|j| j["verified"] == true), count(|j| j["status"] != "completed"), count(|j| j["case"].is_string()));
        let all = jobs.len();
        format!("- {kind}: {all} job{}; {verified} verified, {} unverified; {refused} refused; {} on the given database, {on_cases} on a case.", if all == 1 { "" } else { "s" }, all - verified, all - on_cases)
    }).collect()
}

/// The LEDGER section (`roots` shows the receipts' file).
pub fn ledger(ledger: &Value, roots: &Roots) -> Vec<String> {
    let mut lines = vec!["# LEDGER".to_string(), String::new()];
    let submissions = &ledger["submissions"];
    if submissions.is_object() {
        let uncounted: Vec<String> = submissions["not_counted_framework_failures"].as_array().into_iter().flatten().map(plain).collect();
        let uncounted = if uncounted.is_empty() { String::new() } else { format!(" Framework failures, not counted: {}.", uncounted.join(", ")) };
        if submissions["limit"] == "unset" {
            lines.push(format!("- Submissions: {} used; no submission limit.{uncounted}", plain(&submissions["used"])));
        } else {
        lines.push(format!(
            "- Submissions: {} used of {}; {} left, with the submission of this author call.{uncounted}",
            plain(&submissions["used"]),
            plain(&submissions["limit"]),
            plain(&submissions["remaining_including_this_call"]),
        ));
        }
    }
    if !ledger["spent_usd"].is_null() {
        let complete = if ledger["spent_complete"] == false { " (incomplete: a receipt had no cost)" } else { "" };
        lines.push(if ledger["max_cost_usd"] == "unset" {
            format!("- Cost: {} spent{complete}; no cost limit.", dollars(&ledger["spent_usd"]))
        } else {
            format!("- Cost: {} spent of {}{complete}; {} left.", dollars(&ledger["spent_usd"]), dollars(&ledger["max_cost_usd"]), dollars(&ledger["remaining_usd"]))
        });
        let _ = roots;
    }
    for run in ledger["runs_without_candidate"].as_array().into_iter().flatten() {
        let range = if run["first_call"] == run["last_call"] {
            format!("Call {}", plain(&run["first_call"]))
        } else {
            format!("Calls {}-{} ({} calls)", plain(&run["first_call"]), plain(&run["last_call"]), plain(&run["calls"]))
        };
        let last = if run["calls"].as_u64().unwrap_or(1) > 1 { "; the last" } else { "" };
        // A call the controller found unsettled when it started again (`controller::run`): GenDB's run stopped while it ran.
        let outcome = if run["outcome_class"] == "controller_loss_recovery" {
            "GenDB's run stopped while it ran (not a result of your work)".to_string()
        } else {
            plain(&run["last_outcome"]).lines().next().unwrap_or_default().to_string()
        };
        lines.push(format!("- {range} of iteration {} ended without a candidate{last}: {outcome}.", plain(&run["iteration"])));
    }
    let this_call = &ledger["this_call"];
    if this_call.is_object() {
        lines.push(format!("- This is author call {}.", plain(&this_call["call"])));
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    use serde_json::json;

    /// The earlier local jobs are counted per kind (no line per job: the notes carry the lessons, the records the
    /// numbers): verified and unverified, refused, and on which data.
    #[test]
    fn the_local_trials_are_counted_per_kind() {
        let job = |action: &str, verified: bool, status: &str, case: Value| json!({"call":"0001","job":"j","action":action,"verified":verified,"status":status,"case":case});
        let trials = [job("trial", true, "completed", Value::Null), job("trial", false, "completed", json!("scattered")), job("profile", false, "completed", json!("scattered")),
            job("trial", false, "refused", Value::Null)];
        assert_eq!(job_counts(&trials), ["- trial: 3 jobs; 1 verified, 2 unverified; 1 refused; 2 on the given database, 1 on a case.",
            "- profile: 1 job; 0 verified, 1 unverified; 0 refused; 0 on the given database, 1 on a case."]);
    }
}
