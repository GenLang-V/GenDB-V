//! CURRENT FACTS: the paths (`paths`), what is being solved (a query author's own statement, or every workload statement
//! for the storage author), the official results so far, the storage situation, the declared integrity constraints and
//! the host. Facts only: an instruction names a facts section, and a facts section holds no instruction (at most one line
//! on how to read a table). Paths are shown relative to `<workspace>`, `<session>` and `<run>` (`paths::Roots`).

use super::format::{Align, cpu_list, decimal, fenced, ms, ms_rounded, number, plain, size, table};
use super::paths::{self, Roots};
use super::{AuthorKind, DataViews, profile};
use crate::generalization::report::counts_text;
use crate::prompts::generalization;
use crate::prompts::policy::Objective;
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// The CPU flags the host line names (vector, bit-manipulation and crypto instructions); the full list is in a file.
const NAMED_CPU_FLAGS: [&str; 19] =
    ["sse4_1", "sse4_2", "ssse3", "avx", "avx2", "fma", "f16c", "bmi1", "bmi2", "popcnt", "abm", "lzcnt", "movbe", "adx", "aes", "pclmulqdq", "sha_ni", "vaes", "vpclmulqdq"];

/// The heading of the facts.
pub const HEADING: &str = "# CURRENT FACTS";

/// The CURRENT FACTS section of a template session: a fact is here when a decision uses it in most author calls; every
/// other number is one file away.
pub fn current_facts(views: &DataViews) -> Vec<String> {
    let context = views.context;
    let roots = Roots::of(context);
    let mut lines = vec![HEADING.to_string(), String::new(), "GenDB wrote these facts before this author call.".to_string()];
    let mut add = |section: Vec<String>| {
        if !section.is_empty() {
            lines.push(String::new());
            lines.extend(section);
        }
    };
    add(paths::paths(context, &roots, false));
    match views.author {
        AuthorKind::Query => {
            add(query(context));
            add(incumbent(views, &roots));
            add(query_results(views));
            add(step_score(views));
            add(cases(views));
            add(integrity_constraints(context));
            add(data_profile(views));
        }
        AuthorKind::WorkloadStorage => {
            add(statements(context, views.targets));
            add(submission_list(views, "## Official results"));
            add(cases(views));
            add(integrity_constraints(context));
            add(data_profile(views));
        }
        AuthorKind::Engine | AuthorKind::GeneralEngine => {}
    }
    add(storage(context));
    add(host(views));
    lines
}

/// The CURRENT FACTS section of the schema-engine author: the paths, the engine's own facts (`engine_facts`, rendered by
/// `prompts::engine_facts`), then the shared Storage, Integrity constraints and Host sections.
pub fn engine_current_facts(views: &DataViews, engine_facts: &[String]) -> Vec<String> {
    let mut lines = vec![HEADING.to_string()];
    let mut sections = vec![paths::paths(views.context, &Roots::of(views.context), true), engine_facts.to_vec()];
    sections.extend([storage(views.context), integrity_constraints(views.context), host(views)]);
    for section in sections.into_iter().filter(|s| !s.is_empty()) {
        lines.push(String::new());
        lines.extend(section);
    }
    lines
}

/// The CURRENT FACTS section of the general engine line: on a full prompt (the context of the session, `general`) the
/// paths (`<records>`: the run's records), then the line's own facts (`general_facts`, rendered by
/// `prompts::engine_facts::general`, which also state the storage and the disk), in the step the Data profile section,
/// in a run with cases the Cases and Step score sections, then its compact Integrity constraints and Host sections. A
/// continued call's context names the files only: its paths are the first prompt's.
pub fn general_current_facts(views: &DataViews, general_facts: &[String]) -> Vec<String> {
    let context = views.context;
    let roots = Roots::of_engine(context, crate::prompts::engine_facts::general::engine_dir(context));
    let paths = if context["general"].is_object() { paths::paths(context, &roots, true) } else { vec![] };
    let mut lines = vec![HEADING.to_string()];
    for section in [paths, general_facts.to_vec(), data_profile(views), cases(views), step_score(views), general_integrity_constraints(context), general_host(context)] {
        if !section.is_empty() {
            lines.push(String::new());
            lines.extend(section);
        }
    }
    lines
}

/// The declared integrity constraints of the general line: what they mean for the engine and their trust in one
/// sentence, the contract file, and one line per table.
fn general_integrity_constraints(context: &Value) -> Vec<String> {
    let constraints = &context["integrity_constraints"];
    let declarations = constraints["declarations"].as_array().cloned().unwrap_or_default();
    if declarations.is_empty() {
        return vec![];
    }
    let mut sentence = String::new();
    if let Some(in_words) = constraints["in_words"].as_str() {
        let mut letters = in_words.chars();
        sentence.push_str(&letters.next().map(|first| first.to_uppercase().chain(letters).collect::<String>()).unwrap_or_default());
        sentence.push_str(". ");
    }
    let file = constraints["details"].as_str().and_then(|p| std::path::Path::new(p).file_name()).map(|f| f.to_string_lossy().into_owned());
    sentence.push_str(&format!("Trust: {}. Details: contract `{}`.", plain(&constraints["trust"]), file.unwrap_or_else(|| plain(&constraints["details"]))));
    let mut tables: Vec<(String, Vec<String>)> = vec![];
    for declaration in &declarations {
        let table = plain(&declaration["table"]);
        match tables.iter_mut().find(|(name, _)| *name == table) {
            Some((_, sqls)) => sqls.push(plain(&declaration["sql"])),
            None => tables.push((table, vec![plain(&declaration["sql"])])),
        }
    }
    let mut lines = vec!["## Integrity constraints".to_string(), String::new(), sentence, String::new()];
    lines.extend(tables.into_iter().map(|(table, sqls)| format!("- {table}: {}", sqls.join("; "))));
    lines
}

/// The host of the general line as observed once at preparation, compact: the worker counts, CPU and NUMA in one line,
/// the caches grouped by how many logical CPUs share each, memory, the named CPU flags and the crash-dump setting.
/// The timing protocol is in the instructions (The loop), so it is not repeated here.
fn general_host(context: &Value) -> Vec<String> {
    let observed = &context["observed_hardware"];
    let workers: Vec<String> = context["hardware"]["threads"].as_array().into_iter().flatten().map(plain).collect();
    if workers.is_empty() && !observed.is_object() {
        return vec![];
    }
    let mut lines = vec!["## Host".to_string(), String::new()];
    let counts = if workers.is_empty() { String::new() } else { format!("; worker counts {}", workers.join(", ")) };
    lines.push(format!("Observed once at preparation{counts}."));
    if !observed.is_object() {
        return lines;
    }
    let numa: Vec<String> = observed["numa_nodes"].as_array().into_iter().flatten()
        .map(|n| {
            let node = plain(&n["node"]);
            let node = if node.starts_with("node") { node } else { format!("node{node}") };
            format!("{node} CPUs {} (distances {})", cpu_list(n["cpu_list"].as_str().unwrap_or_default()), plain(&n["distance"]))
        })
        .collect();
    let numa_nodes = observed["numa_nodes"].as_array().map_or(0, Vec::len);
    let memory_nodes = observed["allowed_memory_nodes"].as_str().unwrap_or_default();
    let memory_note = if memory_nodes.is_empty() || memory_nodes == format!("0-{}", numa_nodes.saturating_sub(1)) || numa_nodes <= 1 { String::new() } else { format!("; allowed memory nodes {memory_nodes}") };
    lines.push(format!(
        "- CPU: {}; {} packages, {} physical cores, {} logical CPUs in affinity ({}){memory_note}{}.",
        plain(&observed["cpu_model"]),
        plain(&observed["packages_in_affinity"]),
        plain(&observed["physical_cores_in_affinity"]),
        plain(&observed["logical_cpus_in_affinity"]),
        plain(&observed["affinity_cpu_list"]),
        if numa.is_empty() { String::new() } else { format!("; NUMA {}", numa.join(", ")) }
    ));
    lines.extend(caches_line(observed));
    let memory = &observed["host_memory_bytes"];
    if memory.is_object() {
        lines.push(format!("- Memory: {} total, {} available when observed ({}); swap free {}.", size(&memory["total"]), size(&memory["available"]), plain(&observed["memory_scope"]), size(&memory["swap_free"])));
    }
    if let Some(features) = observed["cpu_features"].as_str() {
        let named: Vec<&str> = features.split_whitespace().filter(|flag| NAMED_CPU_FLAGS.contains(flag) || flag.starts_with("avx512") || flag.starts_with("amx")).collect();
        lines.push(format!("- Vector, bit and crypto instructions: {} (every flag: `files.data` `hardware.observed.cpu_features`).", named.join(" ")));
    }
    let dumps = &observed["crash_dumps"];
    if dumps.is_object() {
        let error = dumps["containment_error"].as_str().map(|e| format!(", containment error: {e}")).unwrap_or_default();
        lines.push(format!("- Crash dumps: coredump_filter {}, contained {}{error}.", plain(&dumps["coredump_filter"]), plain(&dumps["contained"])));
    } else if !dumps.is_null() {
        lines.push(format!("- Crash dumps: {}.", plain(dumps)));
    }
    lines
}

/// The query author's statement: its name in the case files, the SQL, the parameters with their domains and the
/// benchmark bindings (one line each when they are short).
fn query(context: &Value) -> Vec<String> {
    let mut lines = vec!["## Query".to_string(), String::new()];
    if let Some(name) = context["cases"]["subject"].as_str() {
        lines.extend([format!("Statement name: {name}."), String::new()]);
    }
    lines.extend(fenced("sql", context["sql"].as_str().unwrap_or_default()));
    let parameters: Vec<String> = context["parameters"].as_array().into_iter().flatten()
        .map(|p| format!("`${}`: {}, domain {}", plain(&p["index"]), plain(&p["type"]), domain(&p["binding"])))
        .collect();
    let bindings = context["objective"]["bindings"].as_array().cloned().unwrap_or_default();
    // `origin` is shown only when some binding is not a user benchmark binding; then the bindings are a table.
    let with_origin = bindings.iter().any(|b| !b["origin"].is_null() && b["origin"] != "benchmark");
    let mut line = match parameters.len() {
        0 => String::new(),
        1 => format!("Parameter {}.", parameters[0]),
        _ => format!("Parameters: {}.", parameters.join("; ")),
    };
    if !bindings.is_empty() && !with_origin {
        let listed: Vec<String> = bindings.iter().map(|b| format!("{} = {}", plain(&b["name"]), arguments(&b["arguments"]))).collect();
        line = format!("{line} Benchmark bindings (samples of the domain): {}.", listed.join("; ")).trim_start().to_string();
    }
    if !line.is_empty() {
        lines.extend([String::new(), line]);
    }
    if !bindings.is_empty() && with_origin {
        lines.extend([String::new(), "Benchmark bindings (samples of the domain):".to_string(), String::new()]);
        let rows: Vec<Vec<String>> = bindings.iter().map(|b| vec![plain(&b["name"]), arguments(&b["arguments"]), plain(&b["origin"])]).collect();
        lines.extend(table(&[("Binding", Align::Left), ("Arguments", Align::Left), ("Origin", Align::Left)], &rows));
    }
    lines
}

/// A binding's arguments, comma-separated.
fn arguments(arguments: &Value) -> String {
    let listed: Vec<String> = arguments.as_array().into_iter().flatten().map(plain).collect();
    if listed.is_empty() { "-".to_string() } else { listed.join(", ") }
}

/// The declared parameters: placeholder, slot, type and domain (`[min, max]` or the domain text verbatim).
fn parameters(parameters: &Value) -> Vec<String> {
    let rows: Vec<Vec<String>> = parameters
        .as_array()
        .into_iter()
        .flatten()
        .map(|p| vec![format!("${}", plain(&p["index"])), plain(&p["slot"]), plain(&p["type"]), domain(&p["binding"])])
        .collect();
    if rows.is_empty() {
        return vec![];
    }
    table(&[("Placeholder", Align::Left), ("Slot", Align::Right), ("Type", Align::Left), ("Domain", Align::Left)], &rows)
}

fn domain(binding: &Value) -> String {
    let free = &binding["free"];
    if let Some(text) = free["domain"].as_str() {
        text.to_string()
    } else if !free["min"].is_null() || !free["max"].is_null() {
        format!("[{}, {}]", plain(&free["min"]), plain(&free["max"]))
    } else {
        binding.to_string()
    }
}

/// What the prompt says of an incumbent whose source package is from before the pool runtime
/// (`query::incumbent::source_before_the_pool`): its author code was written for one thread per task.
const INCUMBENT_BEFORE_THE_POOL: &str = "- The incumbent was written for the earlier runtime: one thread per task, and a task could not allocate. \
Its task counts and its buffers on the calling thread are workarounds from then. Measure them again (`parallel.json`).";

/// A continuing session's incumbent (the submission view of iteration 0, `policy::submission_results`): where its notes
/// and its full evaluation are, and its proof and answers in one line; one more line when its source package is from
/// before the pool runtime. Empty for every other session.
fn incumbent(views: &DataViews, roots: &Roots) -> Vec<String> {
    let Some(incumbent) = views.submissions.as_array().into_iter().flatten().find(|s| s["incumbent"].is_object()) else { return vec![] };
    let provenance = &incumbent["incumbent"]["provenance"];
    let directory = plain(&incumbent["directory"]);
    let notes = provenance["source_notes"].as_str().map(|notes| format!(" Its notes: `{}`.", roots.show(notes))).unwrap_or_default();
    let verus = &incumbent["verus"];
    let proof = if verus.is_object() { format!(" Proof: {}, {}.", plain(&verus["detail"]), super::format::seconds(&verus["wall_ns"])) } else { String::new() };
    let answers = match (incumbent["answers_agree"].as_bool(), incumbent["answers_partly"].as_str()) {
        (Some(true), Some(partly)) => format!(" Answers: agree in every cell; {partly}; GenDB's rules need one engine to agree."),
        (Some(true), None) => " Answers: agree in every cell.".to_string(),
        (Some(false), _) if incumbent["answers_not_compared"] == true => " Answers: not compared with saved answers in that evaluation (the record).".to_string(),
        (Some(false), _) => " Answers: not every cell agrees (the record).".to_string(),
        (None, _) => String::new(),
    };
    let mut lines = vec![
        "## Incumbent".to_string(),
        String::new(),
        format!("- Source: the package that an earlier session admitted.{notes}"),
        format!("- Its evaluation with every number: `{}`.{proof}{answers}", roots.show(&format!("{directory}/evaluation.json"))),
    ];
    if crate::query::incumbent::source_before_the_pool(provenance) {
        lines.push(INCUMBENT_BEFORE_THE_POOL.to_string());
    }
    if incumbent["render_only"] == true {
        lines.push("- Render only: the incumbent's numbers are the source session's recorded evaluation. Nothing was evaluated for this render.".to_string());
    }
    lines
}

/// How a submission view is named in the prompt: `the incumbent` (iteration 0 of a continuing session) or `submission N`.
fn candidate_name(submission: &Value) -> String {
    if submission["incumbent"].is_object() { "the incumbent".to_string() } else { format!("submission {}", plain(&submission["iteration"])) }
}

/// The early-stop factor of the targets, when the objective sets one.
fn bar_factor(targets: &Value) -> Option<u64> {
    targets["early_stop_factor"].as_u64()
}

/// A query author's targets and results on the given database: one row per benchmark cell with the target, the bar of
/// initial synthesis, every version's official median (whole ms) and the selected version's ratio; then one line per
/// submission and, outside the step, the selection and early-stop status.
fn query_results(views: &DataViews) -> Vec<String> {
    let cells = views.targets["cells"].as_array().cloned().unwrap_or_default();
    if cells.is_empty() {
        return submission_list(views, "## Official results");
    }
    let step = generalization::is_step(views.context);
    if step {
        return step_results(views, &cells);
    }
    let factor = bar_factor(views.targets);
    let submissions = views.submissions.as_array().cloned().unwrap_or_default();
    let selected_iteration = views.objective["selected_iteration"].as_u64();
    let selected = submissions.iter().find(|s| s["iteration"].as_u64() == selected_iteration);
    let mut header = vec![("Binding", Align::Left), ("Workers", Align::Right), ("Target", Align::Right)];
    let bar_heading = factor.map(|f| format!("{f}x bar"));
    if let Some(heading) = &bar_heading {
        header.push((heading.as_str(), Align::Right));
    }
    let headings: Vec<String> = submissions.iter().map(|s| if s["incumbent"].is_object() { "Incumbent".to_string() } else { format!("Sub {}", plain(&s["iteration"])) }).collect();
    header.extend(headings.iter().map(|h| (h.as_str(), Align::Right)));
    if selected.is_some() {
        header.push(("Ratio", Align::Right));
    }
    let rows: Vec<Vec<String>> = cells
        .iter()
        .map(|cell| {
            let same_cell = |other: &&Value| other["binding"] == cell["binding"] && other["workers"] == cell["workers"];
            let mut row = vec![plain(&cell["binding"]), plain(&cell["workers"]), ms_rounded(&cell["target_ns"])];
            if factor.is_some() {
                row.push(ms_rounded(&cell["bar_ns"]));
            }
            for submission in &submissions {
                let result = submission["cells"].as_array().into_iter().flatten().find(same_cell);
                row.push(result.map_or_else(|| "-".to_string(), |r| format!("{}{}", ms_rounded(&r["median_ns"]), if r["met_bar"] == true { " *" } else { "" })));
            }
            if let Some(selected) = selected {
                row.push(ratio(selected, cell).map_or_else(|| "-".to_string(), |r| format!("{r:.3}")));
            }
            row
        })
        .collect();
    let mut blocks = vec![vec!["## Targets and results on the given database".to_string()], target_provenance(&cells, AuthorKind::Query), table(&header, &rows)];
    if submissions.iter().any(|s| s["cells"].as_array().into_iter().flatten().any(|c| c["met_bar"] == true)) {
        blocks.push(vec!["`*`: that submission's official median is at or below the bar.".to_string()]);
    }
    if submissions.iter().all(|s| s["incumbent"].is_object()) {
        blocks.push(vec!["No submission yet.".to_string()]);
    } else {
        blocks.extend(submission_blocks(views));
    }
    if !step {
        // The step's status is its own section (Step score).
        blocks.push(vec![performance_status(views, factor, cells.len())]);
    }
    paragraphs(blocks)
}

/// The step's results on the given database (every number of a row from one window): the selected version's cells in
/// the timing that decides the given-database condition (`generalization::score`, its `source`: a submission's race
/// against the version it replaced, the incumbent's own evaluation or its race against itself), per cell the target, the other side of that
/// race, the selected version's time and its ratio; the incumbent's own evaluation when no such race is recorded. Then
/// one line per submission (each its own evaluation).
fn step_results(views: &DataViews, cells: &[Value]) -> Vec<String> {
    let mut blocks = vec![vec!["## Targets and results on the given database".to_string()], target_provenance(cells, AuthorKind::Query)];
    let objective = views.objective;
    let versions = views.context["cases"]["versions"].as_array().cloned().unwrap_or_default();
    let selected = objective["selected_iteration"].as_u64();
    let version = selected.and_then(|i| versions.iter().find(|v| v["number"].as_u64() == Some(i)));
    let given = &objective["success"]["given"];
    let state_of = |list: &Value, cell: &Value| list.as_array().into_iter().flatten().find(|c| c["binding"] == cell["binding"] && c["workers"] == cell["workers"]).map(|c| c["cell"].clone()).unwrap_or(Value::Null);
    let ratio_text = |state: &Value, cell: &Value| match (number(&state["median_ns"]), number(&cell["target_ns"])) {
        (Some(a), Some(t)) if state["status"] == "finished" && t > 0.0 => format!("{:.3}", a / t),
        _ => "-".into(),
    };
    // The deciding race: its window, the other side's column and cells (none for the incumbent against itself), and the
    // selected version's cells.
    let deciding = version.and_then(|version| match given["source"].as_str() {
        Some("datasets") => {
            let race = version["step"]["datasets"].as_array().into_iter().flatten().find(|d| d["given"] == true && d["status"] == "raced")?;
            let partner = versions.iter().find(|v| v["number"] == version["step"]["head"])?;
            Some((format!("in its race against {} ({})", plain(&partner["name"]), window_text(&race["window"])), Some((plain(&partner["column"]), race["cells"]["head"].clone())), race["cells"]["candidate"].clone()))
        }
        Some("incumbent_against_itself") => {
            let measured = version["given"].as_array().into_iter().flatten().find(|m| m["status"] == "timed")?;
            Some((format!("in its race against itself ({})", window_text(&measured["window"])), None, measured["cells"].clone()))
        }
        Some("incumbent_evaluation") => {
            let measured = version["given"].as_array().into_iter().flatten().find(|m| m["status"] == "timed")?;
            Some(("in its own evaluation (each cell timed alone)".to_string(), None, measured["cells"].clone()))
        }
        _ => None,
    });
    match (version, deciding) {
        (Some(version), Some((race, partner, mine))) => {
            let (name, column) = (plain(&version["name"]), plain(&version["column"]));
            let mut title = name.clone();
            title[..1].make_ascii_uppercase();
            blocks.push(vec![format!("{title} {race}: its times decide the given-database condition.")]);
            let mut header = vec![("Binding", Align::Left), ("Workers", Align::Right), ("Target", Align::Right)];
            if let Some((other, _)) = &partner {
                header.push((other.as_str(), Align::Right));
            }
            header.extend([(column.as_str(), Align::Right), ("Ratio", Align::Right)]);
            let rows: Vec<Vec<String>> = cells.iter().map(|cell| {
                let chosen = state_of(&mine, cell);
                let mut row = vec![plain(&cell["binding"]), plain(&cell["workers"]), ms_rounded(&cell["target_ns"])];
                if let Some((_, other)) = &partner {
                    row.push(state_rounded(&state_of(other, cell)));
                }
                row.extend([state_rounded(&chosen), ratio_text(&chosen, cell)]);
                row
            }).collect();
            blocks.push(table(&header, &rows));
            blocks.push(vec![format!("Ratio: {column}'s time over the target.")]);
        }
        _ => {
            let incumbent = views.submissions.as_array().into_iter().flatten().find(|s| s["incumbent"].is_object());
            if let Some(incumbent) = incumbent.filter(|_| selected == Some(0)) {
                blocks.push(vec!["The incumbent, selected, in its own evaluation (one window). Ratio: its time over the target.".to_string()]);
                let rows: Vec<Vec<String>> = cells.iter().map(|cell| {
                    let median = incumbent["cells"].as_array().into_iter().flatten().find(|c| c["binding"] == cell["binding"] && c["workers"] == cell["workers"]).map_or(Value::Null, |c| c["median_ns"].clone());
                    vec![plain(&cell["binding"]), plain(&cell["workers"]), ms_rounded(&cell["target_ns"]), ms_rounded(&median), ratio(incumbent, cell).map_or_else(|| "-".into(), |r| format!("{r:.3}"))]
                }).collect();
                blocks.push(table(&[("Binding", Align::Left), ("Workers", Align::Right), ("Target", Align::Right), ("Incumbent", Align::Right), ("Ratio", Align::Right)], &rows));
            } else {
                blocks.push(vec![format!("No race of the selected version on the given database: {}.", plain(&given["reason"]))]);
            }
        }
    }
    if views.submissions.as_array().into_iter().flatten().all(|s| s["incumbent"].is_object()) {
        blocks.push(vec!["No submission yet.".to_string()]);
    } else {
        blocks.extend(submission_blocks(views));
    }
    paragraphs(blocks)
}

/// A recorded cell (`TargetedCell`: its state and hot calls) as `state_rounded` shows its state, marked when its time is
/// one hot call ([`ONE_HOT_CALL_NOTE`]).
fn cell_rounded(recorded: &Value) -> String {
    let state = state_rounded(&recorded["cell"]);
    if recorded["hot_calls"] == 1 && recorded["cell"]["status"] == "finished" { format!("{state} (1 hot)") } else { state }
}

/// What a cell marked `(1 hot)` means (the cliff limits, `evaluation::runner::CliffLimits`).
const ONE_HOT_CALL_NOTE: &str = "(1 hot): the time of one hot call, not the median of 3: its first hot call was above the cliff limit, so no further call ran (a cliff cell).";

/// A recorded cell state in whole ms (`ms_rounded`), `unfinished`, or above the cliff limit.
fn state_rounded(state: &Value) -> String {
    match state["status"].as_str() {
        Some("finished") => ms_rounded(&state["median_ns"]),
        Some("unfinished") => "unfinished".into(),
        Some("above_bound") => crate::evaluation::cell::above_cliff_text(state["bound_ns"].as_u64().unwrap_or(0)),
        Some(other) => other.to_string(),
        None => "-".into(),
    }
}

/// A race's window (`{start_unix_ms, end_unix_ms}`) as UTC times of day.
fn window_text(window: &Value) -> String {
    let at = |field: &str| window[field].as_u64().map(|ms| {
        let seconds = (ms / 1000) % 86_400;
        format!("{:02}:{:02}:{:02}Z", seconds / 3600, seconds / 60 % 60, seconds % 60)
    });
    match (at("start_unix_ms"), at("end_unix_ms")) {
        (Some(start), Some(end)) => format!("{start} to {end}"),
        _ => "one window".to_string(),
    }
}

/// A version's official median over the target in `cell` (both of the benchmark matrix).
fn ratio(version: &Value, cell: &Value) -> Option<f64> {
    let median = version["cells"].as_array()?.iter().find(|c| c["binding"] == cell["binding"] && c["workers"] == cell["workers"]).and_then(|c| super::format::number(&c["median_ns"]))?;
    let target = super::format::number(&cell["target_ns"]).filter(|t| *t > 0.0)?;
    Some(median / target)
}

/// The given data's profile in the step (`context["cases"]["data_profile"]`, `generalization::profiles`): the row count
/// of every table, then the unique keys, foreign keys and columns of the tables that the subject's statements read (all
/// tables when the facts name no columns), and how to read them; or why there is none. Every table and column: the file.
fn data_profile(views: &DataViews) -> Vec<String> {
    let facts = &views.context["cases"]["data_profile"];
    if !generalization::is_step(views.context) || !facts.is_object() {
        return vec![];
    }
    let given = &facts["given"];
    let file = plain(&given["file"]);
    let named = if views.context["files"]["data_profile"].as_str() == Some(file.as_str()) { "`files.data_profile`".to_string() } else { format!("`{}`", Roots::of(views.context).show(&file)) };
    let columns = given["columns"].as_array().cloned().unwrap_or_default();
    let read: Vec<String> = columns.iter().map(|c| plain(&c["table"])).collect();
    let reads = |table: &Value| read.is_empty() || read.contains(&plain(table));
    let who = if views.author == AuthorKind::Query { "the query reads" } else { "the statements read" };
    let mut blocks = vec![vec!["## Data profile".to_string()]];
    if let Some(error) = given["error"].as_str().or(facts["error"].as_str()) {
        blocks.push(vec![format!("The profile of the given database is not available: {error}.")]);
        return paragraphs(blocks);
    }
    let shown = if read.is_empty() { "Every table is shown".to_string() } else { format!("The tables that {who} are shown") };
    blocks.push(vec![format!("{} {shown}; every table and column: {named}.", generalization::DATA_PROFILE_FRAME)]);
    let rows: Vec<String> = given["tables"].as_array().into_iter().flatten().map(|t| format!("{} {}", plain(&t["table"]), profile::fact(&t["rows"]))).collect();
    if !rows.is_empty() {
        blocks.push(vec![format!("Rows: {}.", rows.join("; "))]);
    }
    let keys: Vec<Vec<String>> = given["keys"].as_array().into_iter().flatten().filter(|k| reads(&k["table"]))
        .map(|k| vec![format!("{} ({})", plain(&k["table"]), names(&k["columns"])), profile::fact(&k["range_density"]), profile::fact(&k["rows_in_key_order"])]).collect();
    if !keys.is_empty() {
        blocks.push(table(&[("Unique key", Align::Left), ("Range density", Align::Right), ("Rows in key order", Align::Left)], &keys));
    }
    let foreign: Vec<Vec<String>> = given["foreign_keys"].as_array().into_iter().flatten().filter(|f| reads(&f["child"]) && reads(&f["parent"]))
        .map(|f| {
            let c = &f["children_per_parent"];
            vec![format!("{}.{} -> {}", plain(&f["child"]), names(&f["columns"]), plain(&f["parent"])), format!("{} / {} / {}", profile::fact(&c["min"]), profile::fact(&c["median"]), profile::fact(&c["max"])),
                profile::fact(&f["parents_without_child_share"]), profile::fact(&f["top_parent_share"]), profile::fact(&f["value_runs_over_distinct"])]
        })
        .collect();
    if !foreign.is_empty() {
        blocks.push(table(&[("Foreign key", Align::Left), ("Children per parent (min / median / max)", Align::Right), ("Parents without a child", Align::Right), ("Top parent's share", Align::Right), ("Runs per parent", Align::Right)], &foreign));
    }
    let nulls = columns.iter().any(|c| c["nulls"].as_u64().is_some_and(|n| n > 0));
    if !columns.is_empty() {
        let mut header = vec![("Column", Align::Left)];
        if nulls {
            header.push(("NULLs", Align::Right));
        }
        header.extend([("Distinct (estimate)", Align::Right), ("Min", Align::Left), ("Max", Align::Left), ("Top value share", Align::Right), ("Ascending runs", Align::Right)]);
        let rows: Vec<Vec<String>> = columns.iter().map(|c| {
            let mut row = vec![plain(&c["column"])];
            if nulls {
                row.push(profile::fact(&c["nulls"]));
            }
            row.extend([profile::fact(&c["distinct_estimate"]), plain(&c["min"]), plain(&c["max"]), profile::fact(&c["top_value_share"]), profile::fact(&c["ascending_runs"])]);
            row
        }).collect();
        blocks.push(table(&header, &rows));
        if given["top_values"]["computed"] == false {
            blocks.push(vec![format!("Top value shares: not computed for the given database ({}).", plain(&given["top_values"]["reason"]))]);
        }
    }
    let no_null = if !columns.is_empty() && !nulls { format!("No column that {who} holds a NULL. ") } else { String::new() };
    blocks.push(vec![format!("{no_null}{}", generalization::DATA_PROFILE_LEGEND)]);
    paragraphs(blocks)
}

/// A list of names (`["a", "b"]`) as `a, b`.
fn names(list: &Value) -> String {
    list.as_array().map_or_else(|| plain(list), |names| names.iter().map(plain).collect::<Vec<_>>().join(", "))
}

/// The cases of a run with cases (`context["cases"]`, `generalization::StepRole`): the limits and the disk in use, the
/// schema files, each held case with its note, size, generator measurements and per cell DuckDB's, Umbra's and the
/// faster baseline's times beside every timed version's median, the other cases of the run with their state and who
/// holds them, and the latest reports of the run's other sessions.
fn cases(views: &DataViews) -> Vec<String> {
    let cases = &views.context["cases"];
    if !cases.is_object() {
        return vec![];
    }
    let roots = Roots::of(views.context);
    let limits = &cases["limits"];
    let assets = cases["disk"]["assets_bytes"].as_u64().filter(|&b| b > 0).map(|_| format!(", of which {} by storage assets", size(&cases["disk"]["assets_bytes"]))).unwrap_or_default();
    let disk = &cases["disk"];
    let share = if disk["share_bytes"].is_null() { String::new() } else {
        let sessions = if disk["sessions"].as_u64() == Some(1) { "1 session".to_string() } else { format!("{} sessions", plain(&disk["sessions"])) };
        format!(" Your session's share of that disk: {} (the limit over {sessions} at a time); your session's cases use {}.", size(&disk["share_bytes"]), size(&disk["own_bytes"]))
    };
    let mut facts = vec![format!(
        "- Limits: one case at most {} of data; all cases of the run at most {} on disk, {} used now{assets}; one query call at most {} s (the call limit).{share}",
        size(&limits["data_bytes"]), size(&limits["disk_bytes"]), size(&disk["used_bytes"]), plain(&limits["call_limit_seconds"])
    )];
    if let Some(workers) = limits["workers"].as_array().filter(|w| !w.is_empty()) {
        let counts: Vec<String> = workers.iter().map(plain).collect();
        facts.push(format!("- Worker counts of the case cells: {}. Every timing on a case and the baselines of `case_check` run at these.", counts.join(", ")));
    }
    if cases["paths"]["schema"].is_string() && cases["paths"]["tables"].is_string() {
        facts.push("- The schema of every case: `files.cases`/`schema.sql`. Its declared columns as JSON: `files.cases`/`tables.json`.".to_string());
    }
    let statements: Vec<String> = cases["statements"].as_array().into_iter().flatten().map(plain).collect();
    if views.author != AuthorKind::Query {
        facts.push(format!("- The statement names in `bindings.json`: {}.", statements.join(", ")));
    }
    // Only a subject whose versions the step times has version columns (the storage session of the step has none).
    let timed = cases["scored"] != false;
    let versions: Vec<Value> = cases["versions"].as_array().cloned().unwrap_or_default().into_iter().filter(|_| timed).collect();
    let members = cases["members"].as_array().cloned().unwrap_or_default();
    let all_others = cases["other_cases"].as_array().cloned().unwrap_or_default();
    // Another session's case is listed only when it has bindings for one of this session's statements (a case's
    // bindings are for its own statements).
    let usable = |c: &Value| c["statements"].as_array().is_some_and(|names| names.iter().any(|n| statements.iter().any(|s| *s == plain(n))));
    let shared: Vec<&Value> = all_others.iter().filter(|c| c["own"] == false && c["retired"] != true && usable(c)).collect();
    let reports: Vec<String> = cases["run_reports"].as_array().into_iter().flatten()
        .map(|r| format!("- {} (submission {}): {}; {} (`{}`)", plain(&r["session"]), plain(&r["iteration"]), plain(&r["status"]), counts_text(r), roots.show(&plain(&r["file"]))))
        .collect();
    let held = if members.is_empty() { "Cases that count: none." } else { "Cases that count: below." };
    let others = match (shared.is_empty(), reports.is_empty()) {
        (true, true) => " Cases and reports of the run's other sessions: none.",
        (true, false) => " Cases of the run's other sessions: none.",
        (false, true) => " Reports of the run's other sessions: none.",
        (false, false) => "",
    };
    facts.push(format!("- {held}{others}"));
    // A continued session (`generalization::case_continue`): the earlier session whose checked cases count from the start.
    let continued = &cases["continued"];
    if continued.is_object() {
        let copied: Vec<String> = continued["cases"].as_array().into_iter().flatten().map(|c| format!("{} ({} there)", plain(&c["name"]), plain(&c["earlier_state"]))).collect();
        facts.push(format!("- Continued: the cases checked in the earlier session `{}` count from the start: {}. Its final report: `files.earlier_report`; a reader's findings: `files.findings`.",
            roots.show(&plain(&continued["earlier_session"])), if copied.is_empty() { "none".to_string() } else { copied.join(", ") }));
    }
    let mut blocks = vec![vec!["## Cases".to_string()], facts];
    for member in &members {
        let generator = &member["generator"];
        let mut header_lines = vec![format!(
            "**{}** (`{}`): {} of data; generator {} s, peak memory {}, {} of files. Note: {}",
            plain(&member["name"]), roots.show(&plain(&member["folder"])), size(&member["data_bytes"]), decimal(&generator["wall_seconds"], 1), size(&generator["peak_group_rss_bytes"]),
            size(&generator["output_file_bytes"]), plain(&member["note"]["weakness"])
        )];
        if let Some(file) = member["data_profile"].as_str() {
            header_lines.push(format!("Its data profile: `{}`.", roots.show(file)));
        }
        // A counted case whose preparation failed: it counts, as not measured, until `case_add` prepares it.
        if member["prepared"] == false {
            header_lines.push("Its data is not prepared (`case_add` prepares it); it counts as not measured.".to_string());
        }
        blocks.push(header_lines);
        let several = statements.len() > 1;
        // The selected version's measurement on the case and, in the same window, the version it raced there.
        let selected = views.objective["selected_iteration"].as_u64().filter(|_| timed);
        let timing = selected.map_or(&Value::Null, |i| &member["timings"][i.to_string()]);
        let against = timing["against"]["iteration"].as_u64();
        let column_of = |number: Option<u64>| number.and_then(|n| versions.iter().find(|v| v["number"].as_u64() == Some(n))).map(|v| plain(&v["column"]));
        let (selected_column, against_column) = (column_of(selected), column_of(against));
        let mut header = if several { vec![("Statement", Align::Left)] } else { vec![] };
        header.extend([("Binding", Align::Left), ("Workers", Align::Right), ("DuckDB", Align::Right), ("Umbra", Align::Right), ("Target", Align::Right)]);
        let shown_selected = selected_column.clone().filter(|_| timing.is_object());
        if let Some(column) = &shown_selected {
            header.push((column.as_str(), Align::Right));
            if let Some(other) = &against_column {
                header.push((other.as_str(), Align::Right));
            }
            header.push(("Ratio", Align::Right));
        }
        // A recorded cell of a version (its state and its hot calls, `TargetedCell`).
        let cell_of = |cells: &Value, cell: &Value| -> Value {
            cells.as_array().into_iter().flatten().find(|m| m["binding"] == cell["binding"] && m["workers"] == cell["workers"]).cloned().unwrap_or(Value::Null)
        };
        let mut one_hot_call = false;
        let rows: Vec<Vec<String>> = member["cells"].as_array().into_iter().flatten()
            .map(|cell| {
                let mut row = if several { vec![plain(&cell["query"])] } else { vec![] };
                row.extend([plain(&cell["binding"]), plain(&cell["workers"]), ms_rounded(&cell["duckdb_ns"]), ms_rounded(&cell["umbra_ns"]), ms_rounded(&cell["target_ns"])]);
                if shown_selected.is_some() {
                    let recorded = if timing["status"] == "timed" { cell_of(&timing["cells"], cell) } else { json!({"cell":{"status":"unfinished"}}) };
                    let mine = recorded["cell"].clone();
                    let theirs = cell_of(&timing["against"]["cells"], cell);
                    one_hot_call |= recorded["hot_calls"] == 1 || theirs["hot_calls"] == 1;
                    row.push(cell_rounded(&recorded));
                    if against_column.is_some() {
                        row.push(cell_rounded(&theirs));
                    }
                    row.push(match (mine["status"].as_str(), number(&mine["median_ns"]), number(&cell["target_ns"])) {
                        (Some("finished"), Some(m), Some(t)) if t > 0.0 => format!("{:.3}", m / t),
                        _ => "-".into(),
                    });
                }
                row
            })
            .collect();
        if let Some(column) = &shown_selected {
            let partner = against_column.as_ref().map(|other| format!(" and, in the same window, {other} (the race that timed {column} there)")).unwrap_or_default();
            let one = if one_hot_call { format!(" {ONE_HOT_CALL_NOTE}") } else { String::new() };
            blocks.push(vec![format!("Times of {column}{partner}. Ratio: {column}'s time over the target; unfinished counts as the call limit.{one}")]);
        }
        blocks.push(table(&header, &rows));
        if let (Some(column), true) = (&selected_column, timing.is_null()) {
            blocks.push(vec![format!("- {column} is not timed on {} yet (its timing after `case_check` or `case_add` still runs, or a stopped run interrupted it): GenDB times it before the next comparison.", plain(&member["name"]))]);
        }
        if timing["status"] == "failed" {
            blocks.push(vec![format!("- {} on {}: {}", selected_column.clone().unwrap_or_default(), plain(&member["name"]), plain(&timing["error"]))]);
        }
    }
    if !members.is_empty() {
        blocks.push(vec!["Times in ms.".to_string()]);
    }
    let state = |c: &Value| {
        let held_by = c["held_by"].as_array().filter(|h| !h.is_empty()).map(|h| format!("; counted by {}", h.iter().map(plain).collect::<Vec<_>>().join(", "))).unwrap_or_default();
        if c["retired"] == true {
            "retired".to_string()
        } else {
            format!("trial {}, case size {}, check at the trial size {}, at the case size {}{}{held_by}", plain(&c["trial"]), if c["built"] == true { "built" } else { "not built" },
                plain(&c["check_trial"]), plain(&c["check_case"]), if c["released"] == true { ", data released" } else { "" })
        }
    };
    let own: Vec<String> = all_others.iter().filter(|c| c["own"] != false).map(|c| format!("- {} (`{}`): {}", plain(&c["name"]), roots.show(&plain(&c["folder"])), state(c))).collect();
    if !own.is_empty() {
        blocks.push(vec!["Your other case folders (not counted):".to_string()]);
        blocks.push(own);
    }
    if !shared.is_empty() {
        blocks.push(vec!["Cases of the run's other sessions (to add one, give its folder to `case_add` as `case`):".to_string()]);
        for c in shared {
            let statements = c["statements"].as_array().into_iter().flatten().map(plain).collect::<Vec<_>>().join(", ");
            blocks.push(vec![format!("- {} (`{}`): {}; statements {statements}. Note: {}", plain(&c["name"]), roots.show(&plain(&c["folder"])), state(c), plain(&c["note"]["weakness"]))]);
        }
    }
    if !reports.is_empty() {
        blocks.push(vec!["Latest reports of the run's other sessions:".to_string()]);
        blocks.push(reports);
    }
    paragraphs(blocks)
}

/// The step's score (`generalization::score`): the selected version with its G_given, the noise, both conditions, the
/// report and the verdict; then every submission's comparison with the version selected before it.
fn step_score(views: &DataViews) -> Vec<String> {
    if !generalization::is_step(views.context) {
        return vec![];
    }
    let objective = views.objective;
    let noise = &views.context["cases"]["noise"];
    let versions = views.context["cases"]["versions"].as_array().cloned().unwrap_or_default();
    let label_name = |label: &Value| versions.iter().find(|v| v["label"] == *label).map_or_else(|| format!("version {}", plain(label)), |v| plain(&v["name"]));
    let selected_version = objective["selected_iteration"].as_u64().and_then(|i| versions.iter().find(|v| v["number"].as_u64() == Some(i)));
    // The version the noise was measured on: the record's (older records: their datasets' one version). The noise is
    // measured only when a comparison needs it (`generalization::measurements`): shown when it is the selected version's.
    let noise_label = if noise["version"].is_string() { noise["version"].clone() } else { noise["datasets"][0]["version"].clone() };
    let noise_line = if selected_version.is_none() {
        "Noise: not measured (no selected version: the incumbent has no exact evaluation). Only fewer cliff cells or more passed success tests replace it.".to_string()
    } else if !noise.is_object() || selected_version.is_some_and(|v| v["label"] != noise_label) {
        let selected = selected_version.map_or_else(String::new, |v| plain(&v["name"]));
        let upper = crate::generalization::score::noise_band(views.context["cases"]["members"].as_array().map_or(0, Vec::len)).high;
        format!("Noise of the selected version ({selected}): not measured yet. GenDB measures it when a comparison needs it: for a submission with as many cliff cells and passed success tests whose ratio of G lies from 1 to {upper:.4} (with the cases that count now), in that submission's evaluation. A ratio below 1 replaces the selected version without it.")
    } else {
        let given = if noise["given_interval"].is_object() { noise["given_interval"].clone() } else { noise["interval"].clone() };
        let measured: Vec<String> = noise["datasets"].as_array().into_iter().flatten()
            .map(|d| format!("{} {}", if d["given"] == true && d["name"] == "given" { "the given data".to_string() } else { plain(&d["name"]) }, plain(&d["cells"])))
            .collect();
        let left: u64 = noise["datasets"].as_array().into_iter().flatten().filter_map(|d| d["left_out"].as_u64()).sum();
        let left = if left > 0 { format!(" {left} cells where a side did not finish are left out.") } else { String::new() };
        let unmeasured: Vec<String> = noise["unmeasured"].as_array().into_iter().flatten().map(|u| format!(" Not measured on {}: {}.", plain(&u["name"]), plain(&u["reason"]).replace(&plain(&u["version"]), &label_name(&u["version"])))).collect();
        let failed: Vec<String> = noise["failed"].as_array().into_iter().flatten().map(|f| plain(&f["name"])).collect();
        let failed = if failed.is_empty() { String::new() } else { format!(" The race of identical code failed on {} (left out).", failed.join(", ")) };
        let given_cells = if noise["given_cells"].is_null() { String::new() } else { format!(" ({} cells)", plain(&noise["given_cells"])) };
        // A case held after the noise was measured: added when a comparison needs it.
        let covered = |name: &Value| ["datasets", "unmeasured", "failed"].iter().any(|list| noise[*list].as_array().into_iter().flatten().any(|d| d["given"] == false && d["name"] == *name));
        let later: Vec<String> = views.context["cases"]["members"].as_array().into_iter().flatten().filter(|m| !covered(&m["name"])).map(|m| plain(&m["name"])).collect();
        let later = if later.is_empty() { String::new() } else { format!(" Not measured yet on {}: GenDB adds it when a comparison needs it.", later.join(", ")) };
        format!("Noise of {} (the selected version) timed against itself in one window, on the cells where both sides finished: G_given {} to {}{given_cells}; G {} to {} ({} cells: {}).{left}{}{failed}{later}",
            label_name(&noise_label), decimal(&given["low"], 4), decimal(&given["high"], 4), decimal(&noise["interval"]["low"], 4), decimal(&noise["interval"]["high"], 4),
            plain(&noise["cells"]), measured.join(", "), unmeasured.concat())
    };
    let version_name = |i: &Value| {
        versions.iter().find(|v| v["number"] == *i).map(|v| plain(&v["name"])).unwrap_or_else(|| if *i == 0 { "the incumbent".to_string() } else { format!("submission {}", plain(i)) })
    };
    let success = &objective["success"];
    let members = views.context["cases"]["members"].as_array().map_or(0, Vec::len);
    let selected = objective["selected_iteration"].as_u64().map_or_else(|| "none: the incumbent has no exact evaluation".to_string(), |i| version_name(&json!(i)));
    // One G_given per version per window: the selected version's is the one of the race that decides the given-database
    // condition (Targets and results), never its own evaluation's from another window.
    let g = match number(&objective["success"]["given"]["g_given"]) {
        Some(g) => format!(" G_given {g:.4} (Targets and results)."),
        None => String::new(),
    };
    let no_cases = if members == 0 { " No case counted, so no G_cases." } else { "" };
    let held = if members == 1 { "1 case counted".to_string() } else { format!("{members} cases counted") };
    let cases_detail = match condition_detail(&success["cases"]) {
        _ if members == 0 => "no case counted".to_string(),
        Some(detail) => format!("{held}; {detail}"),
        None => held.clone(),
    };
    let given = &success["given"];
    // Not measured yet is no failure (the incumbent's cells come from its own evaluation, or from its first race against
    // itself: `generalization::measurements`); "not met" only for a measured condition.
    // Each condition line names the version whose condition it is (the selected version's decide the step).
    let of_selected = objective["selected_iteration"].as_u64().map(|i| format!(" ({})", version_name(&json!(i)))).unwrap_or_default();
    let given_line = if given["measured"] == false {
        format!("- Given-database condition{of_selected}: not measured yet ({}).", plain(&given["reason"]))
    } else {
        format!("- Given-database condition{of_selected}: {} ({}).", if given["met"] == true { "met" } else { "not met" }, condition_detail(given).unwrap_or_else(|| plain(&given["reason"])))
    };
    // The selected version against the incumbent in one window: information, it decides nothing. Above the noise of
    // G_given it says so: something the selected version changed had a value on the given data.
    let information = &objective["information_against_incumbent"];
    let information_line = match number(&information["ratio_over_incumbent"]) {
        Some(ratio) => {
            let beyond = number(&information["noise_interval"]["high"]).is_some_and(|high| ratio > high);
            let meaning = if beyond { "slower than the incumbent beyond the noise" } else { "information" };
            Some(format!("- Against the incumbent, in one window: G_given {ratio:.3} of the incumbent's ({meaning})."))
        }
        // The selected version did not replace the incumbent: GenDB times it against the incumbent once, at the close.
        None if information["at_close"] == true => Some("- Against the incumbent: timed once, at the session's close, for the version selected then (information; it decides nothing).".to_string()),
        None if information["reason"].is_string() && objective["selected_iteration"].as_u64() != Some(0) => Some(format!("- Against the incumbent, in one window: not measured: {} (information).", plain(&information["reason"]))),
        None => None,
    };
    let report = &objective["report"];
    let coverage = &report["coverage"];
    let coverage_line = if coverage.is_object() {
        format!(" Coverage: {} attacked, {} cannot change cost, {} not attacked.", plain(&coverage["attacked"]), plain(&coverage["cannot_change_cost"]), plain(&coverage["not_attacked"]))
    } else {
        " Coverage: none (a report of format 1).".to_string()
    };
    // Where the selected version's code is, and whether the workspace holds it (the handoff of a fresh call compares).
    let roots = Roots::of(views.context);
    let frozen = selected_version.and_then(|v| v["frozen"].as_str()).map(|f| format!(" Its frozen files: `{}`.", roots.show(f))).unwrap_or_default();
    let code = submission_code(views.handoff);
    let workspace = match objective["selected_iteration"].as_u64().and_then(|i| code.get(&i)).map(|c| c["workspace"].as_str()) {
        Some(Some("same")) => " Your workspace holds the selected version's code.".to_string(),
        Some(Some("changed")) => match code.iter().find(|(_, c)| c["workspace"] == "same") {
            Some((other, _)) => format!(" Your workspace holds submission {other}'s code, not the selected version's."),
            None => " Your workspace differs from the selected version's code.".to_string(),
        },
        _ => String::new(),
    };
    // A held case where the selected version is not timed yet: not measured yet, never unfinished (`score::success`).
    let cases_line = if success["cases"]["measured"] == false {
        format!("- Cases condition{of_selected}: not measured yet ({held}; {}).", plain(&success["cases"]["reason"]))
    } else {
        format!("- Cases condition{of_selected}: {} ({cases_detail}).", if success["cases"]["met"] == true { "met" } else { "not met" })
    };
    // Success's two parts: no cliff cell, and the success tests (the two conditions).
    let parts = crate::generalization::score::success_part_lines(success, &of_selected).into_iter().map(|line| format!("- {line}"));
    let mut facts = vec![format!("- Selected version: {selected}.{frozen}{workspace}{g}{no_cases}"), format!("- {noise_line}"), format!("- Cliff cell: {}.", crate::evaluation::cell::cliff_rule_words())];
    facts.extend(parts);
    facts.extend([cases_line, given_line]);
    // The latest submission when it is not the selected version: its own conditions in its race (information).
    let comparisons = objective["comparisons"].as_array().cloned().unwrap_or_default();
    if let Some(last) = comparisons.last().filter(|c| c["iteration"].as_u64() != objective["selected_iteration"].as_u64() && c["conditions"].is_object()) {
        facts.push(format!("- Submission {} (not selected), in its race against {}: {}.", plain(&last["iteration"]), version_name(&last["head"]), conditions_words(&last["conditions"])));
    }
    facts.extend(information_line);
    let of_whom = report["iteration"].as_u64().map(|i| format!(" (the selected version's, handed in with submission {i})")).unwrap_or_default();
    match report["status"].as_str() {
        Some("valid") => facts.push(format!("- Report{of_whom}: valid; {}.{coverage_line}", counts_text(report))),
        Some(status) => facts.push(format!("- Report{of_whom}: {status} ({}).", plain(&report["error"]))),
        None => {}
    }
    let later = &objective["later_report"];
    if later.is_object() {
        facts.push(format!("- Later findings: the report handed in with submission {} describes submission {}, which is not the selected version; GenDB publishes it apart from the selected version's report.",
            plain(&later["iteration"]), plain(&later["describes"])));
    }
    facts.push(format!("- Step: {}.", if objective["status"] == "met" { "succeeded" } else { "not succeeded" }));
    let mut blocks = vec![vec!["## Step score".to_string()], facts];
    if !comparisons.is_empty() {
        let header = [("Submission", Align::Left), ("Against", Align::Left), ("Cliff cells", Align::Right), ("Success tests", Align::Right), ("G_given", Align::Right), ("G_cases", Align::Right), ("G", Align::Right),
            ("Ratio", Align::Right), ("Noise of Against", Align::Right), ("Replaces", Align::Left)];
        let pair = |decision: &Value, field: &str| format!("{} / {}", decimal(&decision["head_score"][field], 3), decimal(&decision["candidate_score"][field], 3));
        let rows: Vec<Vec<String>> = comparisons.iter().map(|c| {
            let d = &c["decision"];
            let tests = &d["success_tests"];
            let tests = if tests.is_object() { format!("{} / {} of {}", plain(&tests["head"]), plain(&tests["candidate"]), plain(&tests["of"])) } else { "-".to_string() };
            let cliffs = if d["cliff_cells"].is_object() { format!("{} / {}", plain(&d["cliff_cells"]["head"]), plain(&d["cliff_cells"]["candidate"])) } else { "-".to_string() };
            vec![format!("submission {}", plain(&c["iteration"])), version_name(&c["head"]), cliffs,
                tests, pair(d, "g_given"), pair(d, "g_cases"), pair(d, "g"), decimal(&d["ratio"], 3),
                if c["noise_interval"].is_object() { format!("{} to {}", decimal(&c["noise_interval"]["low"], 4), decimal(&c["noise_interval"]["high"], 4)) } else { "-".to_string() },
                if d["replaces_head"] == true { "yes".to_string() } else { "no".to_string() }]
        }).collect();
        blocks.push(vec!["Each submission against the version selected before it, in one window; each pair is Against / Submission. Cliff cells: each side's cliff cells in this race. Success tests: the tests of How GenDB decides, item 5, that each passed in this race. Ratio: the submission's G over Against's. Noise of Against: the interval of G of that version timed against itself, which the ratio was judged by.".to_string()]);
        blocks.push(table(&header, &rows));
        blocks.push(comparisons.iter().filter_map(|c| comparison_note(c).map(|note| format!("- submission {}: {note}.", plain(&c["iteration"])))).collect());
    }
    paragraphs(blocks)
}

/// A condition's facts in words (`generalization::score::success`): whether every cell finished (the counts where the
/// record has them; older records: yes or no), then the aggregate at each worker count; `None` without them.
pub(super) fn condition_detail(condition: &Value) -> Option<String> {
    let by_workers: Vec<String> = condition["by_workers"].as_array().into_iter().flatten()
        .map(|c| format!("{} at {} worker{}", decimal(&c["ratio"], 3), plain(&c["workers"]), if c["workers"] == 1 { "" } else { "s" })).collect();
    let finished = match (condition["every_cell_finished"] == true, condition["finished_cells"].as_u64(), condition["cells"].as_u64()) {
        (true, _, _) => "every cell finished".to_string(),
        (false, Some(finished), Some(cells)) => format!("{finished} of {cells} cells finished"),
        (false, _, _) => "not every cell finished".to_string(),
    };
    (!by_workers.is_empty()).then(|| format!("{finished}; {}", by_workers.join(", ")))
}

/// Both conditions of one version in words (`conditions`: `generalization::score::success` or `race_conditions`):
/// `cases condition met (2 cases; every cell finished; 0.700 at 1 worker, ...); given-database condition ...`, then its
/// cliff cells where the record has them (`no very bad test not met (1 cliff cell: ...)`).
pub(super) fn conditions_words(conditions: &Value) -> String {
    let (cases, given) = (&conditions["cases"], &conditions["given"]);
    let met = |condition: &Value| if condition["met"] == true { "met" } else { "not met" };
    let members = cases["members"].as_u64().unwrap_or(0);
    let cases_text = match condition_detail(cases) {
        _ if members == 0 => "not met (no case)".to_string(),
        Some(detail) => format!("{} ({members} case{}; {detail})", met(cases), if members == 1 { "" } else { "s" }),
        None => met(cases).to_string(),
    };
    let given_text = match (given["measured"] == false, condition_detail(given)) {
        (true, _) => "not measured yet".to_string(),
        (false, Some(detail)) => format!("{} ({detail})", met(given)),
        (false, None) => format!("{} ({})", met(given), plain(&given["reason"])),
    };
    let no_cliff = &conditions["no_cliff"];
    let cliffs = match no_cliff["cliff_cells"].as_u64() {
        Some(0) => "; no very bad test met (no cliff cell)".to_string(),
        Some(n) => format!("; no very bad test not met ({n} cliff cell{}: {})", if n == 1 { "" } else { "s" }, crate::generalization::score::cliff_names(no_cliff)),
        None => String::new(),
    };
    format!("cases condition {cases_text}; given-database condition {given_text}{cliffs}")
}

/// What decided a comparison when its row of the comparisons table cannot show it (`None` when the row shows it: as
/// many cliff cells and passed success tests, and the ratio beyond the noise of Against): a count of cliff cells (of
/// finished cells, by the earlier order) or of passed success tests, the ratio without a noise interval, the
/// newest version inside the noise, a reused interval, or a race that failed (its recorded reason).
fn comparison_note(comparison: &Value) -> Option<String> {
    let d = &comparison["decision"];
    if !d["candidate_score"].is_object() || d["ratio"].is_null() && d["head_score"]["finished"] == d["candidate_score"]["finished"] {
        return Some(plain(&d["reason"]));
    }
    match d["rule"].as_str() {
        Some("cliff_cells") => return Some("the cliff cells decide: a count, no noise applies".to_string()),
        Some("finished_cells") => return Some("the finished cells decide (the earlier order): a count, no noise applies".to_string()),
        None if d["head_score"]["finished"] != d["candidate_score"]["finished"] => return Some("the finished cells decide (the earlier order): a count, no noise applies".to_string()),
        Some("success_tests") => return Some("the passed success tests decide: a count, no noise applies".to_string()),
        _ => {}
    }
    if !comparison["noise_interval"].is_object() {
        let band = &comparison["noise"]["band"];
        let band = band["low"].as_f64().zip(band["high"].as_f64()).map(|(low, high)| crate::evaluation::noise::NoiseInterval { low, high });
        let without = (comparison["noise"]["source"] == "not_needed").then(|| d["ratio"].as_f64().zip(band.as_ref()).and_then(|(r, band)| crate::generalization::score::without_noise_words(r, band, false))).flatten();
        return Some(without.unwrap_or_else(|| "no noise interval was measured: the selected version stays until GenDB measures it".to_string()));
    }
    let newest = d["rule"] == "noise" && d["replaces_head"] == true;
    match (comparison["noise"]["source"] == "reused", newest) {
        (true, true) => Some("inside the noise of the version it was compared with (measured for an earlier comparison on the same datasets): the newest version wins".to_string()),
        (true, false) => Some("judged by the noise of the version it was compared with, measured for an earlier comparison on the same datasets".to_string()),
        (false, true) => Some("inside the noise: the newest version wins".to_string()),
        (false, false) => None,
    }
}

/// Blocks of lines separated by one empty line (empty blocks left out).
fn paragraphs(blocks: Vec<Vec<String>>) -> Vec<String> {
    blocks.into_iter().filter(|block| !block.is_empty()).collect::<Vec<_>>().join(&String::new())
}

/// The objective as the goal reads it: the early stop (the selected submission at or below the bar in every cell)
/// first, the 1x targets second.
fn performance_status(views: &DataViews, factor: Option<u64>, cells: usize) -> String {
    let objective = views.objective;
    let matrix = objective["matrix"].as_array().cloned().unwrap_or_default();
    let count = |field: &str| matrix.iter().filter(|c| c[field] == true).count();
    let Some(selected_iteration) = objective["selected_iteration"].as_u64() else {
        return match factor {
            Some(f) => format!("Early stop (the goal): not met; no exact verified submission yet. It needs one submission at or below the {f}x bar in all {cells} cells."),
            None => "Objective: no exact verified submission yet.".to_string(),
        };
    };
    let score = ms(&objective["current_best_score"]["score_ns"]);
    let below_target = format!("{} of {} cells are below the 1x target", count("met"), matrix.len());
    let selected = views
        .submissions
        .as_array()
        .into_iter()
        .flatten()
        .find(|s| s["iteration"].as_u64() == Some(selected_iteration))
        .map_or_else(|| format!("submission {selected_iteration}"), candidate_name);
    let mut name = selected.clone();
    name[..1].make_ascii_uppercase();
    match factor {
        Some(f) if objective["early_stop"]["status"] == "met" => {
            format!("Early stop (the goal): met by {selected} (selected: lowest score, {score} ms), at or below the {f}x bar in all {cells} cells.")
        }
        Some(f) => format!(
            "Early stop (the goal): not met. {name} (selected: lowest score, {score} ms) is at or below the {f}x bar in {} of {cells} cells; one submission must be in all {cells}. For reference, {below_target} (that alone is not the goal).",
            count("early_stop_met")
        ),
        None => format!("Objective ({}): {selected} (selected: lowest score, {score} ms); {below_target}.", plain(&objective["status"])),
    }
}

/// One list line per submission (status, whether it counted, score, its first error line, and its frozen code when
/// the handoff identifies it), then whether the workspace still holds a submission's code.
fn submission_blocks(views: &DataViews) -> Vec<Vec<String>> {
    let code = submission_code(views.handoff);
    let roots = Roots::of(views.context);
    let lines: Vec<String> = views
        .submissions
        .as_array()
        .into_iter()
        .flatten()
        .map(|s| {
            let iteration = s["iteration"].as_u64().unwrap_or_default();
            let mut line = if s["incumbent"].is_object() {
                format!("- Incumbent: {} (not a submission)", plain(&s["status"]))
            } else {
                let counted = if s["counted"] == false { " (framework failure: not counted)" } else { " (counted)" };
                format!("- Submission {iteration}: {}{counted}", plain(&s["status"]))
            };
            if let Some(earlier) = s["duplicate_of_iteration"].as_u64() {
                let of = if earlier == 0 && views.submissions.as_array().into_iter().flatten().any(|s| s["incumbent"].is_object()) { "the incumbent".to_string() } else { format!("submission {earlier}") };
                line.push_str(&format!("; unchanged resubmission of {of}"));
            }
            // In the step a submission's own score is from another window than the races that decide: not shown.
            if !s["score_ns"].is_null() && !generalization::is_step(views.context) {
                line.push_str(&format!("; score {} ms", ms(&s["score_ns"])));
            }
            if let Some(error) = s["error_first_line"].as_str() {
                line.push_str(&format!("; {}: {error}", plain(&s["failure_class"])));
            }
            if let Some(code) = code.get(&iteration) {
                if let Some(version) = code["crate_version"].as_str() {
                    line.push_str(&format!("; crate {version}"));
                }
                if let Some(path) = code["frozen_crate"].as_str() {
                    line.push_str(&format!(" (frozen: `{}`)", roots.show(path)));
                }
            }
            line + "."
        })
        .collect();
    vec![lines, workspace_line(&code).into_iter().collect()]
}

/// Every submission's code facts from the handoff, by iteration.
fn submission_code(handoff: &Value) -> BTreeMap<u64, Value> {
    handoff["submission_code"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|entry| Some((entry["iteration"].as_u64()?, entry["code"].clone())))
        .filter(|(_, code)| code.is_object())
        .collect()
}

/// Whether the workspace still holds a submission's code (without it, authors compared it by hand).
fn workspace_line(code: &BTreeMap<u64, Value>) -> Option<String> {
    if code.is_empty() {
        return None;
    }
    let same: Vec<String> = code.iter().filter(|(_, c)| c["workspace"] == "same").map(|(i, _)| i.to_string()).collect();
    Some(if !same.is_empty() {
        format!("Workspace now: the submitted manifest and the crate's `src/agent` files are exactly those of submission {} (workspace storages not compared).", same.join(", "))
    } else if code.values().all(|c| c["workspace"] == "changed") {
        "Workspace now: the submitted manifest or the crate's `src/agent` files differ from every submission.".to_string()
    } else {
        "Workspace now: not compared with the submissions for this prompt.".to_string()
    })
}

/// The official results without per-cell targets (the workload storage author, or a correctness objective): one line
/// per submission and the objective.
fn submission_list(views: &DataViews, heading: &str) -> Vec<String> {
    let mut blocks = vec![vec![heading.to_string()]];
    if views.submissions.as_array().is_none_or(Vec::is_empty) {
        blocks.push(vec!["No submission yet.".to_string()]);
    } else {
        blocks.extend(submission_blocks(views));
    }
    blocks.push(vec![objective_line(views.objective)]);
    paragraphs(blocks)
}

/// The objective of a correctness or storage session: met by its first exact verified (or verified and built)
/// submission.
pub fn objective_line(objective: &Value) -> String {
    match objective["iteration"].as_u64() {
        Some(iteration) if objective["status"] == "met" => format!("Objective: met by submission {iteration}."),
        _ => "Objective: not met yet (the first passing submission meets it and ends the session).".to_string(),
    }
}

/// Where the targets come from: the engines and the remark when the provenance has GenDB's baselines form
/// (`TargetSource`), any other provenance verbatim. A query author's table shows GenDB's medians in whole ms.
fn target_provenance(cells: &[Value], author: AuthorKind) -> Vec<String> {
    let mut sources: Vec<String> = vec![];
    for cell in cells {
        let source = &cell["source"];
        let what = if source.is_object() { format!("the faster of {} ({})", plain(&source["engines"]), plain(&source["remark"])) } else { plain(&cell["provenance"]) };
        if !sources.contains(&what) {
            sources.push(what);
        }
    }
    if sources.is_empty() {
        return vec![];
    }
    let target = format!("Target: {}.", sources.join("; "));
    vec![if author == AuthorKind::Query { format!("Times in ms: the median of 3 hot query calls after 1 warm query call. {target}") } else { target }]
}

/// Every workload statement (the storage author): SQL, parameters, the columns it reads, and its benchmark bindings
/// with the target per worker count and the engine that set it (`targets.by_statement[index]`).
fn statements(context: &Value, targets: &Value) -> Vec<String> {
    let statements = context["statements"].as_array().cloned().unwrap_or_default();
    let mut lines = vec![
        "## Statements".to_string(),
        String::new(),
        "Every workload statement: its SQL, parameters, the columns it reads, and per benchmark binding the runtime target in ms at each worker count, with the engine that set it. The tools' `statement` argument is the statement index. Full per-statement inputs: `workload.json`.".to_string(),
    ];
    let cells_of = |statement: &Value| -> Vec<Value> {
        statement["index"].as_u64().and_then(|i| targets["by_statement"][i as usize].as_array().cloned()).unwrap_or_default()
    };
    let all_cells: Vec<Value> = statements.iter().flat_map(cells_of).collect();
    if !all_cells.is_empty() {
        lines.push(String::new());
        lines.extend(target_provenance(&all_cells, AuthorKind::WorkloadStorage));
    }
    for statement in &statements {
        lines.push(String::new());
        let key = statement["statement_key"].as_str().map(|key| format!(" (key {})", &key[..key.len().min(12)])).unwrap_or_default();
        lines.extend([format!("### Statement {}{key}", plain(&statement["index"])), String::new()]);
        lines.extend(fenced("sql", statement["sql"].as_str().unwrap_or_default()));
        let parameters = parameters(&statement["parameters"]);
        if !parameters.is_empty() {
            lines.push(String::new());
            lines.extend(parameters);
        }
        lines.extend([String::new(), format!("Reads: {}.", demand(&statement["demand"]))]);
        lines.extend(statement_targets(statement, &cells_of(statement)));
    }
    lines
}

/// The columns a statement reads, per table (`row count only` when only its row count is read).
fn demand(demand: &Value) -> String {
    let tables: Vec<String> = demand
        .as_array()
        .into_iter()
        .flatten()
        .map(|t| {
            let columns: Vec<String> = t["columns"].as_array().into_iter().flatten().map(plain).collect();
            let read = if t["row_count_only"] == true || columns.is_empty() { "row count only".to_string() } else { columns.join(", ") };
            format!("{}({read})", plain(&t["table"]))
        })
        .collect();
    if tables.is_empty() { "-".to_string() } else { tables.join("; ") }
}

/// A statement's benchmark bindings with the target (and the engine that set it) per worker count.
fn statement_targets(statement: &Value, cells: &[Value]) -> Vec<String> {
    if cells.is_empty() {
        return vec![String::new(), format!("Objective: {} (no runtime targets).", plain(&statement["objective"]["kind"]))];
    }
    let mut workers: Vec<u64> = cells.iter().filter_map(|c| c["workers"].as_u64()).collect();
    workers.sort_unstable();
    workers.dedup();
    let mut bindings: Vec<String> = vec![];
    for cell in cells {
        let binding = plain(&cell["binding"]);
        if !bindings.contains(&binding) {
            bindings.push(binding);
        }
    }
    let arguments_of = |binding: &str| {
        statement["objective"]["benchmark_bindings"].as_array().into_iter().flatten().find(|b| b["name"] == binding).map_or_else(|| "-".to_string(), |b| arguments(&b["arguments"]))
    };
    let headings: Vec<String> = workers.iter().map(|w| format!("{w} {} ms", if *w == 1 { "worker" } else { "workers" })).collect();
    let mut header = vec![("Binding", Align::Left), ("Arguments", Align::Left)];
    header.extend(headings.iter().map(|h| (h.as_str(), Align::Right)));
    let rows: Vec<Vec<String>> = bindings
        .iter()
        .map(|binding| {
            let mut row = vec![binding.clone(), arguments_of(binding)];
            for w in &workers {
                let cell = cells.iter().find(|c| plain(&c["binding"]) == *binding && c["workers"].as_u64() == Some(*w));
                row.push(cell.map_or_else(|| "-".to_string(), |c| format!("{} ({})", ms(&c["target_ns"]), plain(&c["engine"]))));
            }
            row
        })
        .collect();
    let mut lines = vec![String::new()];
    lines.extend(table(&header, &rows));
    lines
}

/// Designed storage: the storage policy and the budget as read before this call. Plain arrays have no budget and no
/// section (their sizes are in `storages.json`).
fn storage(context: &Value) -> Vec<String> {
    let budget = &context["storage_budget"];
    if !budget.is_object() || budget["budget_bytes"].is_null() {
        return vec![];
    }
    let mut lines = vec!["## Storage".to_string(), String::new()];
    lines.push(format!(
        "- Storage policy `{}`. Storage budget: {}; used {}; left {} (bytes: {} / {} / {}), read before this author call. The counting rules: `{}`.",
        plain(&context["storage_policy"]["kind"]), size(&budget["budget_bytes"]), size(&budget["used_bytes"]), size(&budget["left_bytes"]),
        plain(&budget["budget_bytes"]), plain(&budget["used_bytes"]), plain(&budget["left_bytes"]), plain(&budget["file"])
    ));
    if let Some(error) = budget["refresh_error"].as_str() {
        lines.push(format!("- Budget refresh: {error}."));
    }
    lines
}

/// The run's declared integrity constraints, one line per table.
fn integrity_constraints(context: &Value) -> Vec<String> {
    let constraints = &context["integrity_constraints"];
    let declarations = constraints["declarations"].as_array().cloned().unwrap_or_default();
    if declarations.is_empty() {
        return vec![];
    }
    let file = constraints["details"].as_str().and_then(|p| std::path::Path::new(p).file_name()).map(|f| f.to_string_lossy().into_owned()).unwrap_or_else(|| plain(&constraints["details"]));
    let cases = if context["cases"].is_object() { " A case must meet them." } else { "" };
    let trust = if constraints["trust"] == "user_declared" { String::new() } else { format!(" Trust: {}.", plain(&constraints["trust"])) };
    let mut lines = vec!["## Integrity constraints".to_string(), String::new(), format!("The proofs assume these declarations for the whole database.{cases}{trust} Details: `{file}`."), String::new()];
    let mut tables: Vec<(String, Vec<String>)> = vec![];
    for declaration in &declarations {
        let table = plain(&declaration["table"]);
        match tables.iter_mut().find(|(name, _)| *name == table) {
            Some((_, sqls)) => sqls.push(plain(&declaration["sql"])),
            None => tables.push((table, vec![plain(&declaration["sql"])])),
        }
    }
    lines.extend(tables.into_iter().map(|(table, sqls)| format!("- {table}: {}", sqls.join("; "))));
    lines
}

/// The worker counts and the host in one line (every detail: the file that `cpu_flags_file` names).
fn host(views: &DataViews) -> Vec<String> {
    let context = views.context;
    let observed = &context["observed_hardware"];
    let workers: Vec<String> = context["hardware"]["threads"].as_array().into_iter().flatten().map(plain).collect();
    if workers.is_empty() && !observed.is_object() {
        return vec![];
    }
    let mut lines = vec!["## Host".to_string(), String::new()];
    if !workers.is_empty() {
        lines.push(format!("- Worker counts: {}. GenDB never drops cached pages; storage is read from memory in hot query calls.", workers.join(", ")));
    }
    if super::format::number(&observed["logical_cpus_in_affinity"]).is_some() {
        lines.push(format!("- {}", host_line(observed)));
        lines.push(format!("- Every detail: {}.", cpu_flags_file(views).replace(" `observed_hardware.cpu_features`", " `observed_hardware`").replace(" `hardware.observed.cpu_features`", " `hardware.observed`")));
    }
    lines
}

/// The host in one line: CPUs, cores, packages, NUMA nodes, the L2 and L3 caches, the memory and the vector extensions.
fn host_line(observed: &Value) -> String {
    let count = |field: &str| super::format::number(&observed[field]).map(|n| n as u64);
    let (logical, cores, packages) = (count("logical_cpus_in_affinity"), count("physical_cores_in_affinity"), count("packages_in_affinity"));
    let numa = observed["numa_nodes"].as_array().map_or(0, Vec::len);
    let mut parts = vec![format!("{} logical CPUs on {} cores in {} packages ({numa} NUMA nodes).", plain(&observed["logical_cpus_in_affinity"]), plain(&observed["physical_cores_in_affinity"]), plain(&observed["packages_in_affinity"]))];
    let per_core = logical.zip(cores).map(|(l, c)| l / c.max(1));
    let per_package = logical.zip(packages).map(|(l, p)| l / p.max(1));
    let caches: Vec<String> = observed["caches"].as_array().into_iter().flatten().filter(|c| super::format::number(&c["level"]).is_some_and(|l| l >= 2.0))
        .map(|c| {
            let size = c["size_per_instance"].as_str().and_then(|s| s.strip_suffix('K')).and_then(|k| k.parse::<u64>().ok()).map_or_else(|| plain(&c["size_per_instance"]), |k| format!("{} MB", k / 1024));
            let sharing = super::format::number(&c["logical_cpus_sharing_each_instance"]).map(|n| n as u64);
            let per = if sharing == per_core { "per core".to_string() } else if sharing == per_package { "per package".to_string() } else { format!("per {} logical CPUs", plain(&c["logical_cpus_sharing_each_instance"])) };
            format!("L{} cache {size} {per}", plain(&c["level"]))
        })
        .collect();
    if !caches.is_empty() {
        parts.push(format!("{}.", caches.join("; ")));
    }
    if let Some(total) = observed["host_memory_bytes"]["total"].as_f64() {
        parts.push(format!("Memory {:.0} GB.", total / 1e9));
    }
    let features = observed["cpu_features"].as_str().unwrap_or_default();
    let has = |flag: &str| features.split_whitespace().any(|f| f == flag);
    match (has("avx2"), has("avx512f")) {
        (true, true) => parts.push("AVX2 and AVX-512.".to_string()),
        (true, false) => parts.push("AVX2.".to_string()),
        _ => {}
    }
    parts.join(" ")
}

/// Where every CPU flag is listed: a query author's `performance.json` under the execution-time objective (the
/// correctness objective writes none, so its contract index), the other roles' `data.json`.
fn cpu_flags_file(views: &DataViews) -> &'static str {
    match views.author {
        AuthorKind::Query if Objective::of(views.context) == Objective::Performance => "`performance.json` `observed_hardware.cpu_features`",
        AuthorKind::Query => "`files.author_contract` `hardware.observed.cpu_features`",
        AuthorKind::WorkloadStorage | AuthorKind::Engine | AuthorKind::GeneralEngine => "`data.json` `hardware.observed.cpu_features`",
    }
}


/// The caches grouped by how many logical CPUs share each instance, with their line size once when all have the same
/// (both host sections).
fn caches_line(observed: &Value) -> Option<String> {
    let caches = observed["caches"].as_array().cloned().unwrap_or_default();
    if caches.is_empty() {
        return None;
    }
    let same_lines = caches.windows(2).all(|pair| pair[0]["line_bytes"] == pair[1]["line_bytes"]);
    let mut groups: Vec<(String, Vec<String>)> = vec![];
    for c in &caches {
        let line = if same_lines { String::new() } else { format!(", {} B lines", plain(&c["line_bytes"])) };
        let entry = format!("L{} {} {} x{}", plain(&c["level"]), plain(&c["type"]), plain(&c["size_per_instance"]), plain(&c["instances_visible_to_affinity"]));
        let shared = format!("each shared by {} logical CPUs{line}", plain(&c["logical_cpus_sharing_each_instance"]));
        match groups.last_mut().filter(|(s, _)| *s == shared) {
            Some((_, entries)) => entries.push(entry),
            None => groups.push((shared, vec![entry])),
        }
    }
    let grouped: Vec<String> = groups.into_iter().map(|(shared, entries)| format!("{} ({shared})", entries.join(", "))).collect();
    let line = if same_lines { format!("; {} B lines", plain(&caches[0]["line_bytes"])) } else { String::new() };
    Some(format!("- Caches: {}{line}.", grouped.join(", ")))
}
#[cfg(test)]
mod tests {
    use super::*;

    fn views<'a>(context: &'a Value, objective: &'a Value, submissions: &'a Value, targets: &'a Value) -> DataViews<'a> {
        static NULL: Value = Value::Null;
        DataViews { author: AuthorKind::Query, context, targets, submissions, objective, handoff: &NULL, ledger: &NULL, latest: &NULL }
    }

    /// The step's Data profile: the frame, the rows of every table, the keys, foreign keys and columns of the tables
    /// that the query reads, and one paragraph on how to read them; a profile that could not be computed says why; outside
    /// the step there is no such section.
    #[test]
    fn the_data_profile_shows_the_tables_that_the_query_reads() {
        let given = json!({"file":"/run/generalization/profiles/given-w.json","tables":[{"table":"c","rows":8,"rows_over_largest":1.0},{"table":"p","rows":4,"rows_over_largest":0.5},{"table":"x","rows":2,"rows_over_largest":0.25}],
            "keys":[{"table":"p","columns":["pk"],"range_density":1.0,"rows_in_key_order":true},{"table":"x","columns":["xk"],"range_density":1.0,"rows_in_key_order":true}],
            "foreign_keys":[{"child":"c","columns":["pk"],"parent":"p","rows_ratio":2.0,"children_per_parent":{"min":0,"median":1.5,"max":4},"parents_without_child_share":0.5,
                "top_parent_share":0.5,"value_runs_over_distinct":2.0}],
            "columns":[{"table":"c","column":"v","nulls":0,"distinct_estimate":3,"min":"5","max":"9","top_value_share":0.5,"sorted":"unsorted","ascending_runs":3,"value_runs":null},
                {"table":"p","column":"pk","nulls":0,"distinct_estimate":4,"min":"1","max":"4","top_value_share":0.25,"sorted":"ascending","ascending_runs":1,"value_runs":null}],
            "top_values":{"computed":true}});
        let context = json!({"cases":{"step":true,"data_profile":{"given":given}},"files":{"data_profile":"/run/generalization/profiles/given-w.json"}});
        let text = data_profile(&views(&context, &Value::Null, &Value::Null, &Value::Null)).join("\n");
        assert_eq!(text, format!("## Data profile\n\n{} The tables that the query reads are shown; every table and column: `files.data_profile`.\n\nRows: c 8; p 4; x 2.\n\n\
| Unique key | Range density | Rows in key order |\n|---|---:|---|\n| p (pk) | 1 | yes |\n\n\
| Foreign key | Children per parent (min / median / max) | Parents without a child | Top parent's share | Runs per parent |\n|---|---:|---:|---:|---:|\n| c.pk -> p | 0 / 1.5 / 4 | 0.5 | 0.5 | 2 |\n\n\
| Column | Distinct (estimate) | Min | Max | Top value share | Ascending runs |\n|---|---:|---|---|---:|---:|\n| v | 3 | 5 | 9 | 0.5 | 3 |\n| pk | 4 | 1 | 4 | 0.25 | 1 |\n\n\
No column that the query reads holds a NULL. {}", generalization::DATA_PROFILE_FRAME, generalization::DATA_PROFILE_LEGEND));
        let failed = json!({"cases":{"step":true,"data_profile":{"given":null,"error":"duckdb_missing: no duckdb"}}});
        assert!(data_profile(&views(&failed, &Value::Null, &Value::Null, &Value::Null)).join("\n").ends_with("The profile of the given database is not available: duckdb_missing: no duckdb."));
        assert!(data_profile(&views(&json!({"cases":{"step":false,"data_profile":{"given":given}}}), &Value::Null, &Value::Null, &Value::Null)).is_empty());
    }

    /// The step's times are shown from one window each: on the given database the race of the selected version against
    /// the incumbent that decides the given-database condition, with both G_given of that window; on a held case the
    /// selected version and the version it raced there; the noise names each dataset's version, the cells left out and
    /// the datasets not measured.
    #[test]
    fn the_step_shows_times_from_one_window() {
        let finished = |ms: u64| json!({"status":"finished","median_ns":ms * 1_000_000});
        let cell = |binding: &str, state: Value| json!({"template":"Q1","binding":binding,"workers":1,"cell":state,"target_ns":100_000_000u64});
        // Submission 2 replaced submission 1 in this race on the given data (its cells decide); its race against the
        // incumbent is information.
        let deciding = json!({"dataset":"given","given":true,"status":"raced","head":1,"candidate":2,"window":{"start_unix_ms":3_600_000u64 * 18 + 60_000,"end_unix_ms":3_600_000u64 * 18 + 120_000},
            "cells":{"head":[cell("v0", finished(45))],"candidate":[cell("v0", finished(41))]}});
        let against_e0 = json!({"dataset":"given","given":true,"status":"raced","head":0,"candidate":2,"cells":{"head":[cell("v0", finished(40))],"candidate":[cell("v0", finished(42))]}});
        let versions = json!([{"number":0,"label":"0000","name":"the incumbent","column":"Incumbent","step":null},
            {"number":1,"label":"0001","name":"submission 1","column":"Sub 1","step":null},
            {"number":2,"label":"0002","name":"submission 2","column":"Sub 2","step":{"head":1,"datasets":[deciding],"against_e0":[against_e0]}}]);
        let member = json!({"name":"skew","folder":"/r/generalization/cases/q1-skew","note":{"weakness":"w"},"generator":{},"data_bytes":1000,
            "cells":[{"query":"Q1","binding":"b1","workers":1,"duckdb_ns":300_000_000u64,"umbra_ns":200_000_000u64,"target_ns":200_000_000u64}],
            "timings":{"0":{"status":"timed","cells":[cell("b1", json!({"status":"unfinished","reason":"over_time_limit"}))]},
                "2":{"status":"timed","cells":[cell("b1", finished(150))],"against":{"iteration":1,"cells":[cell("b1", finished(180))]}}}});
        // The noise of the selected version (submission 2, label 0002), measured when it replaced the head.
        let noise = json!({"version":"0002","interval":{"low":0.98,"high":1.02},"given_interval":{"low":0.96,"high":1.04},"cells":4,"given_cells":1,
            "datasets":[{"name":"given","given":true,"version":"0002","cells":1,"left_out":0},{"name":"skew","given":false,"version":"0002","cells":3,"left_out":6}],
            "unmeasured":[{"name":"sparse","given":false,"version":"0002","reason":"0002 finished no cell of sparse on both sides of its race against itself (9 cells left out)"}],"failed":[]});
        let context = json!({"cases":{"step":true,"scored":true,"subject":"Q1","statements":["Q1"],"versions":versions,"members":[member],"noise":noise,"limits":{},"disk":{}},
            "files":{"workspace":"/r/queries/query-0000/author"}});
        let targets = json!({"cells":[{"binding":"v0","workers":1,"target_ns":100_000_000u64,"source":{"engines":"DuckDB and Umbra","remark":"untuned"}}]});
        let submissions = json!([{"iteration":0,"incumbent":{"provenance":{}},"status":"verified","cells":[{"binding":"v0","workers":1,"median_ns":30_000_000u64}]},
            {"iteration":2,"status":"verified","counted":true,"score_ns":55_000_000u64,"cells":[{"binding":"v0","workers":1,"median_ns":55_000_000u64}]}]);
        let objective = json!({"selected_iteration":2,"status":"met","success":{"cases":{"met":true},
            "given":{"met":true,"source":"datasets","against":1,"g_given":"0.410000000","every_cell_finished":true,"finished_cells":1,"cells":1,"by_workers":[{"workers":1,"ratio":0.41,"beats":true}]}},
            "information_against_incumbent":{"g_given_incumbent":"0.400000000","g_given_selected":"0.420000000","ratio_over_incumbent":1.05,"source":"against_e0"}});
        let views = views(&context, &objective, &submissions, &targets);
        let results = query_results(&views).join("\n");
        assert!(results.contains("Submission 2 in its race against submission 1 (18:01:00Z to 18:02:00Z): its times decide the given-database condition.\n\n\
| Binding | Workers | Target | Sub 1 | Sub 2 | Ratio |\n|---|---:|---:|---:|---:|---:|\n| v0 | 1 | 100 | 45 | 41 | 0.410 |\n\nRatio: Sub 2's time over the target.")
            && !results.contains("| 40 |"), "the race against the incumbent is not in this table: {results}");
        assert!(!results.contains("| 55 |") && !results.contains("| 30 |"), "no time from another window: {results}");
        let listed = submission_blocks(&views).concat().join("\n");
        assert!(listed.contains("- Submission 2: verified (counted)") && !listed.contains("score"), "the evaluation's own score is from another window: {listed}");
        let score = step_score(&views).join("\n");
        assert!(score.contains("- Selected version: submission 2. G_given 0.4100 (Targets and results).")
            && score.contains("- Noise of submission 2 (the selected version) timed against itself in one window, on the cells where both sides finished: G_given 0.9600 to 1.0400 (1 cells); G 0.9800 to 1.0200 (4 cells: the given data 1, skew 3). 6 cells where a side did not finish are left out. Not measured on sparse: submission 2 finished no cell of sparse")
            && score.contains("\n- Given-database condition (submission 2): met (every cell finished; 0.410 at 1 worker).\n- Against the incumbent, in one window: G_given 1.050 of the incumbent's (information).\n"), "{score}");
        // Above the upper bound of the noise of G_given the line says so (it still decides nothing).
        let mut slower = objective.clone();
        slower["information_against_incumbent"]["ratio_over_incumbent"] = json!(1.201);
        slower["information_against_incumbent"]["noise_interval"] = json!({"low":0.9585,"high":1.0433});
        let score_slower = step_score(&self::views(&context, &slower, &submissions, &targets)).join("\n");
        assert!(score_slower.contains("\n- Against the incumbent, in one window: G_given 1.201 of the incumbent's (slower than the incumbent beyond the noise).\n"), "{score_slower}");
        // Noise of another version (the incumbent's, before submission 2 replaced it) is not the selected version's.
        let mut older = context.clone();
        older["cases"]["noise"]["version"] = json!("0000");
        let score = step_score(&self::views(&older, &objective, &submissions, &targets)).join("\n");
        assert!(score.contains("- Noise of the selected version (submission 2): not measured yet. GenDB measures it when a comparison needs it: for a submission with as many cliff cells and passed success tests whose ratio of G lies from 1 to 1.3333 (with the cases that count now), in that submission's evaluation. A ratio below 1 replaces the selected version without it."), "{score}");
        // A case held after the selected version's noise was measured is named; no noise at all says when it is measured.
        let mut later = context.clone();
        later["cases"]["members"].as_array_mut().unwrap().push(json!({"name":"chunks","cells":[],"timings":{}}));
        assert!(step_score(&self::views(&later, &objective, &submissions, &targets)).join("\n").contains(" Not measured yet on chunks: GenDB adds it when a comparison needs it."));
        let mut none = context.clone();
        none["cases"]["noise"] = Value::Null;
        assert!(step_score(&self::views(&none, &objective, &submissions, &targets)).join("\n").contains("- Noise of the selected version (submission 2): not measured yet. GenDB measures it when a comparison needs it"));
        let mut one_session = context.clone();
        one_session["cases"]["disk"] = json!({"used_bytes":0,"share_bytes":45_000_000_000u64,"sessions":1,"own_bytes":0});
        let shared = cases(&self::views(&one_session, &objective, &submissions, &targets)).join("\n");
        assert!(shared.contains("Your session's share of that disk: 45.00 GB (the limit over 1 session at a time);"), "{shared}");
        one_session["cases"]["disk"] = json!({"used_bytes":0,"share_bytes":50_000_000_000u64,"sessions":4,"own_bytes":0});
        let shared = cases(&self::views(&one_session, &objective, &submissions, &targets)).join("\n");
        assert!(shared.contains("Your session's share of that disk: 50.00 GB (the limit over 4 sessions at a time);"), "{shared}");
        // A continued session: the earlier session and its cases, where the instructions point (Cases, `continued`).
        one_session["cases"]["continued"] = json!({"earlier_session":"/elsewhere/run/queries/query-0001","cases":[{"name":"skew","earlier_state":"held at its end","data":"hard-linked"}]});
        let continued = cases(&self::views(&one_session, &objective, &submissions, &targets)).join("\n");
        assert!(continued.contains("- Continued: the cases checked in the earlier session `/elsewhere/run/queries/query-0001` count from the start: skew (held at its end there). Its final report: `files.earlier_report`; a reader's findings: `files.findings`."), "{continued}");
        // A counted case whose data is not prepared says so.
        one_session["cases"]["members"][0]["prepared"] = json!(false);
        assert!(cases(&self::views(&one_session, &objective, &submissions, &targets)).join("\n").contains("Its data is not prepared (`case_add` prepares it); it counts as not measured."));
        let cases = cases(&views).join("\n");
        assert!(cases.contains("Times of Sub 2 and, in the same window, Sub 1 (the race that timed Sub 2 there).")
            && cases.contains("| Binding | Workers | DuckDB | Umbra | Target | Sub 2 | Sub 1 | Ratio |") && cases.contains("| b1 | 1 | 300 | 200 | 200 | 150 | 180 | 0.750 |")
            && !cases.contains("Incumbent |"), "{cases}");
        // A slow cell's time from one hot call (the slow-cell rule) is marked, and the mark explained.
        let mut slow = context.clone();
        slow["cases"]["members"][0]["timings"]["2"]["against"]["cells"][0]["hot_calls"] = json!(1);
        let slow_cases = self::cases(&self::views(&slow, &objective, &submissions, &targets)).join("\n");
        assert!(slow_cases.contains("| b1 | 1 | 300 | 200 | 200 | 150 | 180 (1 hot) | 0.750 |") && slow_cases.contains("unfinished counts as the call limit. (1 hot): the time of one hot call"), "{slow_cases}");
        // The selected version not timed on a held case yet: said so, no column of unfinished cells.
        let mut untimed = context.clone();
        untimed["cases"]["members"][0]["timings"].as_object_mut().unwrap().remove("2");
        let untimed_cases = self::cases(&self::views(&untimed, &objective, &submissions, &targets)).join("\n");
        assert!(untimed_cases.contains("- Sub 2 is not timed on skew yet (its timing after `case_check` or `case_add` still runs, or a stopped run interrupted it): GenDB times it before the next comparison.")
            && !untimed_cases.contains("unfinished"), "{untimed_cases}");
        // The incumbent selected: its cells from its own evaluation decide the given-database condition.
        let mut own = context.clone();
        own["cases"]["versions"][0]["given"] = json!([{"dataset":"given","status":"timed","source":"evaluation","cells":[cell("v0", finished(38))],"window":null}]);
        let mut by_e0 = objective.clone();
        by_e0["selected_iteration"] = json!(0);
        by_e0["success"]["given"]["source"] = json!("incumbent_evaluation");
        let results = query_results(&self::views(&own, &by_e0, &submissions, &targets)).join("\n");
        assert!(results.contains("The incumbent in its own evaluation (each cell timed alone): its times decide the given-database condition.") && results.contains("| v0 | 1 | 100 | 38 | 0.380 |"), "{results}");
    }

    /// The step score in plain words: the finished case cells as a count, the report's counts with `blocked`, under the
    /// comparisons table a line only where its row cannot show what decided (a count of finished cells, no noise
    /// interval), and the frozen crate of a submission relative to `<session>`.
    #[test]
    fn the_step_score_says_what_the_table_cannot_show() {
        let score = |finished: u64, g: &str| json!({"finished":finished,"cells":36,"g_given":"0.3","g_cases":"0.7","g":g});
        let cliffs = |head: u64, candidate: u64| json!({"head":head,"candidate":candidate});
        let comparisons = json!([
            {"iteration":1,"head":0,"noise_interval":{"low":0.97,"high":1.03},"decision":{"difference":"better","replaces_head":true,"ratio":81.8,"rule":"cliff_cells","cliff_cells":cliffs(9, 0),"head_score":score(27, "81.4"),"candidate_score":score(36, "0.995"),
                "reason":"cliff cells 9 vs 0 (base first): a count, no noise applies: the submission replaces the selected version"}},
            {"iteration":2,"head":1,"noise_interval":{"low":0.97,"high":1.03},"decision":{"difference":"better","replaces_head":true,"ratio":0.836,"rule":"score","cliff_cells":cliffs(0, 0),"head_score":score(36, "1.015"),"candidate_score":score(36, "0.849"),
                "reason":"as many cliff cells (0); success tests passed 0 vs 0 of 6 (base first); normalized time ratio 0.8363 against the noise interval [0.9700, 1.0300]: below it: the submission replaces the selected version"}},
            {"iteration":3,"head":2,"noise_interval":null,"decision":{"difference":"equal_within_noise","replaces_head":false,"ratio":1.01,"rule":"noise","cliff_cells":cliffs(0, 0),"head_score":score(36, "0.849"),"candidate_score":score(36, "0.857"),
                "reason":"as many cliff cells (0); ..."},
                "conditions":{"met":true,"cases":{"met":true,"members":1,"every_cell_finished":true,"finished_cells":27,"cells":27,"by_workers":[{"workers":1,"ratio":0.719},{"workers":32,"ratio":0.906}]},
                    "given":{"met":true,"every_cell_finished":true,"finished_cells":9,"cells":9,"by_workers":[{"workers":1,"ratio":0.419},{"workers":32,"ratio":0.428}]},
                    "no_cliff":{"met":true,"measured":true,"cells":36,"cliff_cells":0,"list":[]}}}]);
        // The selected version has one cliff cell on the case (2 s against a target of 150 ms): the step does not succeed.
        let cliff = json!({"dataset":"skew","given":false,"template":"Q18","binding":"c0","workers":1,"cell":{"status":"finished","median_ns":2_000_000_000u64},"target_ns":150_000_000u64,"cliff_limit_ns":1_500_000_000u64});
        let objective = json!({"selected_iteration":2,"status":"unmet","comparisons":comparisons,
            "success":{"met":false,"fast":{"met":false},"no_cliff":{"met":false,"measured":true,"cells":36,"cliff_cells":1,"list":[cliff]},
                "cases":{"met":false,"every_cell_finished":false,"finished_cells":25,"cells":27,"by_workers":[{"workers":1,"ratio":0.65}]},
                "given":{"met":false,"every_cell_finished":true,"finished_cells":9,"cells":9,"by_workers":[{"workers":1,"ratio":0.52},{"workers":32,"ratio":1.03}]}},
            "information_against_incumbent":{"reason":"the race against the incumbent on the given data failed: rows disagree"},
            "report":{"status":"valid","iteration":2,"open":3,"fixed":10,"blocked":2,"beyond_cases":5,"properties":4,"coverage":{"attacked":13,"cannot_change_cost":2,"not_attacked":6}}});
        let context = json!({"cases":{"step":true,"members":[{"name":"skew"}],"versions":[],"noise":null},"files":{"workspace":"/r/queries/query-0000/author"}});
        let handoff = json!({"submission_code":[{"iteration":2,"code":{"crate_version":"0f29e3318477","frozen_crate":"/r/queries/query-0000/iterations/0002/frozen/crate","workspace":"same"}}]});
        let submissions = json!([{"iteration":2,"status":"verified","counted":true}]);
        let views = DataViews { author: AuthorKind::Query, context: &context, targets: &Value::Null, submissions: &submissions, objective: &objective, handoff: &handoff, ledger: &Value::Null, latest: &Value::Null };
        let text = step_score(&views).join("\n");
        // The cliff rule, then success's two parts, each one line with the cliff cells named; each condition line names
        // its version; the latest submission, not selected, shows its own conditions in its race, its cliff cells too.
        assert!(text.contains("- Cliff cell: a cell that does not finish, or whose time is above its cliff limit, the larger of 1 s and 10 times its target. GenDB stops each hot call at the larger of 10 s and the cliff limit (the cell is then above the cliff limit), and a first hot call above the cliff limit ends the cell (its time is that call).\n\
- No very bad test (submission 2): not met (1 cliff cell among 36 cells: case skew, binding c0, 1 worker: 2000.0 ms, target 150.0 ms).\n\
- Fast (submission 2): not met (the success tests: the cases condition and the given-database condition).\n\
- Cases condition (submission 2): not met (1 case counted; 25 of 27 cells finished; 0.650 at 1 worker).\n- Given-database condition (submission 2): not met (every cell finished; 0.520 at 1 worker, 1.030 at 32 workers).\n\
- Submission 3 (not selected), in its race against submission 2: cases condition met (1 case; every cell finished; 0.719 at 1 worker, 0.906 at 32 workers); given-database condition met (every cell finished; 0.419 at 1 worker, 0.428 at 32 workers); no very bad test met (no cliff cell).\n\
- Against the incumbent, in one window: not measured: the race against the incumbent on the given data failed: rows disagree (information).")
            && text.contains("- Report (the selected version's, handed in with submission 2): valid; 3 open, 10 fixed, 2 blocked, 5 beyond cases; 4 properties."), "{text}");
        assert!(text.ends_with("| submission 3 | submission 2 | 0 / 0 | - | 0.300 / 0.300 | 0.700 / 0.700 | 0.849 / 0.857 | 1.010 | - | no |\n\n\
- submission 1: the cliff cells decide: a count, no noise applies.\n- submission 3: no noise interval was measured: the selected version stays until GenDB measures it."), "{text}");
        // Inside the noise the newest version wins; a record of the earlier order (finished cells, no rule) says so.
        let mut newest = objective.clone();
        newest["comparisons"][2]["noise_interval"] = json!({"low":0.97,"high":1.03});
        newest["comparisons"][2]["decision"]["replaces_head"] = json!(true);
        newest["comparisons"][0]["decision"] = json!({"difference":"better","replaces_head":true,"ratio":null,"head_score":score(27, "81.4"),"candidate_score":score(36, "0.995"),"reason":"finished cells 27 vs 36 (base first): a count"});
        let newest_text = step_score(&DataViews { objective: &newest, ..views }).join("\n");
        assert!(newest_text.contains("| submission 1 | the incumbent | - | - |") && newest_text.ends_with("- submission 1: the finished cells decide (the earlier order): a count, no noise applies.\n- submission 3: inside the noise: the newest version wins."), "{newest_text}");
        // A decision by the passed success tests: its counts in the row, the rule under the table.
        let mut by_tests = objective.clone();
        by_tests["comparisons"][2]["decision"] = json!({"difference":"better","replaces_head":true,"ratio":1.01,"rule":"success_tests","success_tests":{"head":5,"candidate":6,"of":6},
            "head_score":score(36, "0.849"),"candidate_score":score(36, "0.857"),"reason":"as many finished cells (36); success tests passed 5 vs 6 of 6 (base first): a count, no noise applies: the submission replaces the selected version"});
        let tests_text = step_score(&DataViews { objective: &by_tests, ..views }).join("\n");
        assert!(tests_text.ends_with("| submission 3 | submission 2 | - | 5 / 6 of 6 | 0.300 / 0.300 | 0.700 / 0.700 | 0.849 / 0.857 | 1.010 | - | yes |\n\n\
- submission 1: the cliff cells decide: a count, no noise applies.\n- submission 3: the passed success tests decide: a count, no noise applies."), "{tests_text}");
        let mut done = objective.clone();
        done["success"]["cases"]["every_cell_finished"] = json!(true);
        assert!(step_score(&DataViews { objective: &done, ..views }).join("\n").contains("(1 case counted; every cell finished; 0.650 at 1 worker)"));
        // A ratio beyond the band decided without the noise; a reused interval; the information against the incumbent
        // before the close; a held case where the selected version is not timed yet.
        let mut banded = objective.clone();
        banded["comparisons"][2]["decision"] = json!({"difference":"better","replaces_head":true,"ratio":0.6551,"rule":"score","success_tests":{"head":0,"candidate":0,"of":6},
            "head_score":score(36, "12.665"),"candidate_score":score(36, "8.297"),"reason":"as many finished cells (36); normalized time ratio 0.6551, decided without the noise: below 0.86, beyond every noise interval recorded; ..."});
        banded["comparisons"][2]["noise"] = json!({"source":"not_needed","band":{"low":0.86,"high":1.0 / 0.86}});
        banded["comparisons"][1]["noise"] = json!({"source":"reused"});
        banded["information_against_incumbent"] = json!({"at_close":true,"reason":"timed once, at the session's close"});
        banded["success"]["cases"] = json!({"met":false,"measured":false,"not_timed":["skew"],"reason":"the selected version is not timed yet on skew: GenDB times it before the next comparison"});
        let banded_text = step_score(&DataViews { objective: &banded, ..views }).join("\n");
        assert!(banded_text.contains("- submission 3: decided without the noise: below 0.86, beyond every noise interval recorded.")
            && banded_text.contains("- submission 2: judged by the noise of the version it was compared with, measured for an earlier comparison on the same datasets.")
            && banded_text.contains("- Against the incumbent: timed once, at the session's close, for the version selected then (information; it decides nothing).")
            && banded_text.contains("- Cases condition (submission 2): not measured yet (1 case counted; the selected version is not timed yet on skew: GenDB times it before the next comparison)."), "{banded_text}");
        let listed = submission_blocks(&views).concat().join("\n");
        assert!(listed.contains("- Submission 2: verified (counted); crate 0f29e3318477 (frozen: `<session>/iterations/0002/frozen/crate`)."), "{listed}");
    }

    /// The query in the compact form: the statement name, the parameters with their domains and the benchmark bindings in
    /// one line; the targets and results in whole ms with the selected version's ratio; the step score with G_given and
    /// both conditions; the incumbent in two lines.
    #[test]
    fn the_query_the_results_and_the_step_score_are_compact() {
        let context = json!({"sql":"SELECT 1","parameters":[{"index":1,"type":"integer","binding":{"free":{"min":-5,"max":5}}}],"cases":{"step":true,"subject":"Q1","members":[],"versions":[]},
            "objective":{"bindings":[{"name":"v0","origin":"benchmark","arguments":["3"]},{"name":"v1","origin":"benchmark","arguments":["4"]}]},
            "files":{"workspace":"/r/queries/query-0000/author"}});
        let query = query(&context).join("\n");
        assert!(query.starts_with("## Query\n\nStatement name: Q1.\n\n```sql\nSELECT 1\n```\n\nParameter `$1`: integer, domain [-5, 5]. Benchmark bindings (samples of the domain): v0 = 3; v1 = 4."), "{query}");
        let targets = json!({"cells":[{"binding":"v0","workers":1,"target_ns":20_000_000u64,"source":{"engines":"DuckDB and Umbra","remark":"untuned"}},{"binding":"v1","workers":1,"target_ns":10_000_000u64,"source":{"engines":"DuckDB and Umbra","remark":"untuned"}}]});
        let submissions = json!([{"iteration":0,"status":"verified","eligible":true,"incumbent":{"provenance":{"source_notes":"/r/queries/query-0000/iterations/0000/NOTES.md"}},
            "directory":"/r/queries/query-0000/iterations/0000","verus":{"detail":"9 verified, 0 errors","wall_ns":2_000_000_000u64},"answers_agree":true,
            "cells":[{"binding":"v0","workers":1,"median_ns":5_000_000u64},{"binding":"v1","workers":1,"median_ns":5_000_000u64}]}]);
        let objective = json!({"selected_iteration":0,"status":"unmet","success":{"cases":{"met":false},
            "given":{"met":true,"source":"incumbent_against_itself","every_cell_finished":true,"finished_cells":2,"cells":2,"by_workers":[{"workers":1,"ratio":0.354,"beats":true}]}},
            "information_against_incumbent":{"reason":"the selected version is the incumbent"}});
        let views = views(&context, &objective, &submissions, &targets);
        let results = query_results(&views).join("\n");
        assert!(results.contains("Times in ms: the median of 3 hot query calls after 1 warm query call. Target: the faster of DuckDB and Umbra (untuned).") && results.contains("| v0 | 1 | 20 | 5 | 0.250 |")
            && results.contains("| v1 | 1 | 10 | 5 | 0.500 |") && results.ends_with("No submission yet."), "{results}");
        let score = step_score(&views).join("\n");
        assert!(score.contains("- Selected version: the incumbent. No case counted, so no G_cases.") && score.contains("- Cases condition (the incumbent): not met (no case counted).\n- Given-database condition (the incumbent): met (every cell finished; 0.354 at 1 worker).\n")
            && !score.contains("Against the incumbent") && score.ends_with("- Step: not succeeded."), "{score}");
        // Before the incumbent's cells are recorded: not measured yet, never "not met".
        let mut before = objective.clone();
        before["success"]["given"] = json!({"met":false,"measured":false,"reason":"the incumbent's cells on each given dataset are not recorded yet"});
        let score = step_score(&self::views(&context, &before, &submissions, &targets)).join("\n");
        assert!(score.contains("\n- Given-database condition (the incumbent): not measured yet (the incumbent's cells on each given dataset are not recorded yet).\n") && !score.contains("not met (the incumbent"), "{score}");
        let incumbent = incumbent(&views, &Roots::of(&context)).join("\n");
        assert_eq!(incumbent, "## Incumbent\n\n- Source: the package that an earlier session admitted. Its notes: `<session>/iterations/0000/NOTES.md`.\n\
- Its evaluation with every number: `<session>/iterations/0000/evaluation.json`. Proof: 9 verified, 0 errors, 2.0 s. Answers: agree in every cell.");
        // An evaluation that compared no answer (an import's, `not_compared`) is not a disagreement.
        let mut uncompared = submissions.clone();
        uncompared[0]["answers_agree"] = json!(false);
        uncompared[0]["answers_not_compared"] = json!(true);
        let line = self::incumbent(&self::views(&context, &objective, &uncompared, &targets), &Roots::of(&context)).join("\n");
        assert!(line.ends_with("Answers: not compared with saved answers in that evaluation (the record)."), "{line}");
    }

    /// An incumbent whose source package was proved with an entry from before the pool (v4, v5) gets one line saying its
    /// code was written for the earlier runtime; one already on the pool (v6, v7) gets none.
    #[test]
    fn an_incumbent_from_before_the_pool_says_so_and_one_on_the_pool_does_not() {
        let context = json!({"sql":"SELECT 1","cases":{"step":true,"subject":"Q1","members":[],"versions":[]},"files":{"workspace":"/r/queries/query-0000/author"}});
        let incumbent_of = |entry: &str| {
            let submissions = json!([{"iteration":0,"status":"verified","eligible":true,"directory":"/r/queries/query-0000/iterations/0000",
                "incumbent":{"provenance":{"source_notes":"/r/queries/query-0000/iterations/0000/NOTES.md","source_entry_identity":entry}}}]);
            incumbent(&views(&context, &json!({}), &submissions, &json!({"cells":[]})), &Roots::of(&context)).join("\n")
        };
        let line = "\n- The incumbent was written for the earlier runtime: one thread per task, and a task could not allocate. \
Its task counts and its buffers on the calling thread are workarounds from then. Measure them again (`parallel.json`).";
        for before in ["gendb-verus-entry-v4", "gendb-verus-entry-v5"] {
            let shown = incumbent_of(before);
            assert!(shown.starts_with("## Incumbent\n\n- Source: ") && shown.ends_with(line), "{before}: {shown}");
        }
        for pool in ["gendb-verus-entry-v6", "gendb-verus-entry-v7"] {
            let shown = incumbent_of(pool);
            assert!(shown.starts_with("## Incumbent\n\n- Source: ") && !shown.contains("earlier runtime"), "{pool}: {shown}");
        }
    }
}
