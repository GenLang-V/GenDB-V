//! CURRENT FACTS, Paths: the folders `<workspace>`, the run's folder (`<run>` for a template session, `<records>` for
//! the engine) and the pinned toolchain's (`<tools>`) given once as absolute paths (`<session>` is the workspace's
//! parent), then the `files.<name>` of the context as paths relative to the most specific of them. The other facts
//! sections show their paths in the same relative form ([`Roots::show`]).

use super::format::{Align, table};
use serde_json::Value;
use std::path::{Path, PathBuf};

/// The folders that paths are shown relative to.
#[derive(Clone, Debug, Default)]
pub struct Roots {
    workspace: Option<PathBuf>,
    session: Option<PathBuf>,
    /// The run's folder and its name in the prompt (`<run>`, or the engine's `<records>`).
    run: Option<(&'static str, PathBuf)>,
    /// The pinned toolchain's folder (`context["toolchain_home"]`).
    tools: Option<PathBuf>,
}

impl Roots {
    /// The roots of a template session: the workspace (`files.workspace`), its parent (the session's records) and the
    /// run's folder (the session's grandparent: `<run>/queries/<session>`, `<run>/workload-storage/<session>`).
    pub fn of(context: &Value) -> Roots {
        let workspace = context["files"]["workspace"].as_str().map(PathBuf::from);
        let session = workspace.as_deref().and_then(Path::parent).map(Path::to_path_buf);
        let run = session.as_deref().and_then(Path::parent).and_then(Path::parent).map(|run| ("<run>", run.to_path_buf()));
        let tools = context["toolchain_home"].as_str().map(PathBuf::from);
        Roots { workspace, session, run, tools }
    }

    /// The roots of an engine session: the workspace, the session and the run's records (`records`).
    pub fn of_engine(context: &Value, records: Option<PathBuf>) -> Roots {
        Roots { run: records.map(|records| ("<records>", records)), ..Roots::of(context) }
    }

    /// The roots, most specific first, with their names.
    fn named(&self) -> Vec<(&'static str, &Path)> {
        let mut roots = vec![];
        roots.extend(self.workspace.as_deref().map(|p| ("<workspace>", p)));
        roots.extend(self.session.as_deref().map(|p| ("<session>", p)));
        roots.extend(self.run.as_ref().map(|(name, p)| (*name, p.as_path())));
        roots.extend(self.tools.as_deref().map(|p| ("<tools>", p)));
        roots
    }

    /// `path` relative to the most specific root (`<workspace>/verus`), or as it is.
    pub fn show(&self, path: &str) -> String {
        for (name, root) in self.named() {
            if let Ok(rest) = Path::new(path).strip_prefix(root) {
                return if rest.as_os_str().is_empty() { name.to_string() } else { format!("{name}/{}", rest.display()) };
            }
        }
        path.to_string()
    }

    /// The index of the root `path` lies in (most specific first), or the number of roots when none.
    fn rank(&self, path: &str) -> usize {
        let named = self.named();
        named.iter().position(|(_, root)| Path::new(path).starts_with(root)).unwrap_or(named.len())
    }
}

/// The `files` entry `name` as `(name, path)` pairs: a path as it is, an object (a run's `files.workloads`, by workload
/// and file) as one pair per path inside it, named by its dotted key path (`workloads.sec.templates`).
pub fn flattened_files(name: &str, value: &Value, entries: &mut Vec<(String, String)>) {
    match value {
        Value::Null => {}
        Value::Object(fields) => {
            for (key, inner) in fields {
                flattened_files(&format!("{name}.{key}"), inner, entries);
            }
        }
        other => entries.push((name.to_string(), other.as_str().map_or_else(|| other.to_string(), str::to_string))),
    }
}

/// The files of a template session that Paths leaves out: the full context and the library catalog (no decision reads
/// them), and the module root (the crate's row names the author's folder).
const NOT_SHOWN: [&str; 3] = ["full_context", "library", "agent_module_root"];

/// The contract files of a template session that the instructions name by `files.<name>`, so Paths shows them although
/// they are in the contract folder: a continued session's earlier final report and the operator's findings
/// (`generalization::case_continue`; the prompt's Your job and Where to read).
const CONTRACT_FILES_NAMED: [&str; 2] = ["earlier_report", "findings"];

/// The section Paths (module documentation). A template session's contract files are named by their file names in
/// the instructions, so they are left out here (except `author_contract`); the engine's are one row.
pub fn paths(context: &Value, roots: &Roots, engine: bool) -> Vec<String> {
    let mut lines = vec!["## Paths".to_string(), String::new()];
    lines.push(if roots.session.is_some() {
        "`files.<name>` names a path of this table. `<session>` is the parent folder of `<workspace>`; it holds GenDB's records of this session.".to_string()
    } else {
        "`files.<name>` names a path of this table.".to_string()
    });
    lines.push(String::new());
    if let Some(workspace) = &roots.workspace {
        lines.push(format!("- `<workspace>` (`files.workspace`): {}", workspace.display()));
    }
    if let Some((name, run)) = &roots.run {
        let what = if *name == "<records>" { " (the run's records)" } else { "" };
        lines.push(format!("- `{name}`: {}{what}", run.display()));
    }
    if let Some(tools) = &roots.tools {
        lines.push(format!("- `<tools>`: {}", tools.display()));
    }
    let mut entries: Vec<(String, String)> = vec![];
    for (name, path) in context["files"].as_object().into_iter().flatten().filter(|(name, _)| *name != "workspace") {
        flattened_files(name, path, &mut entries);
    }
    let contract = context["files"]["author_contract"].as_str().and_then(|p| Path::new(p).parent()).map(Path::to_path_buf);
    let in_contract = |path: &str| contract.as_deref().is_some_and(|c| Path::new(path).starts_with(c));
    let mut rows: Vec<Vec<String>> = vec![];
    if let Some(index) = context["files"]["author_contract"].as_str() {
        rows.push(vec!["`author_contract`".to_string(), format!("`{}`", roots.show(index))]);
    }
    let grouped: Vec<&(String, String)> = entries.iter().filter(|(name, path)| name != "author_contract" && in_contract(path)).collect();
    if let (true, false, Some(contract)) = (engine, grouped.is_empty(), contract.as_deref()) {
        let names: Vec<String> = grouped.iter().map(|(name, _)| format!("`{name}`")).collect();
        let files: Vec<String> = grouped.iter().map(|(_, path)| format!("`{}`", Path::new(path).strip_prefix(contract).map_or_else(|_| path.clone(), |p| p.display().to_string()))).collect();
        rows.push(vec![names.join(", "), format!("{} in the folder of `author_contract`", files.join(", "))]);
    }
    let agent = context["files"]["agent_module_root"].as_str().and_then(|p| Path::new(p).parent()).map(|dir| roots.show(&dir.display().to_string()));
    let named_in_contract = |name: &str| !engine && CONTRACT_FILES_NAMED.contains(&name);
    let mut others: Vec<(String, String)> = entries.into_iter()
        .filter(|(name, path)| name != "author_contract" && (!in_contract(path) || named_in_contract(name)) && (engine || !NOT_SHOWN.contains(&name.as_str()))).collect();
    others.sort_by_key(|(name, path)| (roots.rank(path), name.clone()));
    for (name, path) in others {
        let shown = if name == "direct_verus" { path.split(' ').map(|word| roots.show(word)).collect::<Vec<_>>().join(" ") } else { roots.show(&path) };
        let note = match name.as_str() {
            "crate" if !engine => agent.as_ref().map(|dir| format!(" (your files: `{dir}/`)")).unwrap_or_default(),
            "data_profile" => " (every table and column)".to_string(),
            _ => String::new(),
        };
        rows.push(vec![format!("`{name}`"), format!("`{shown}`{note}")]);
    }
    lines.push(String::new());
    lines.extend(table(&[("Name", Align::Left), ("Path", Align::Left)], &rows));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    /// Every file that a decision uses is shown once, relative to the most specific folder; a template session's
    /// contract files, its full context and its library catalog are left out.
    #[test]
    fn paths_are_relative_to_the_workspace_the_session_and_the_run() {
        let ws = "/r/queries/query-0000/author";
        let context = json!({"toolchain_home":"/t","files":{"workspace":ws,"author_contract":format!("{ws}/contract/verus/index.json"),"performance":format!("{ws}/contract/verus/performance.json"),
            "crate":format!("{ws}/verus"),"agent_module_root":format!("{ws}/verus/src/agent/mod.rs"),"full_context":"/r/queries/query-0000/context.json",
            "direct_verus":format!("{ws}/verus-tmp/direct-verus.sh query {ws}/verus [options]"),"vstd":"/t/verus/vstd",
            "data_profile":"/r/generalization/profiles/given-w.json","new_storages":null}});
        let roots = Roots::of(&context);
        let text = paths(&context, &roots, false).join("\n");
        assert_eq!(text, "## Paths\n\n`files.<name>` names a path of this table. `<session>` is the parent folder of `<workspace>`; it holds GenDB's records of this session.\n\n\
- `<workspace>` (`files.workspace`): /r/queries/query-0000/author\n- `<run>`: /r\n- `<tools>`: /t\n\n\
| Name | Path |\n|---|---|\n| `author_contract` | `<workspace>/contract/verus/index.json` |\n\
| `crate` | `<workspace>/verus` (your files: `<workspace>/verus/src/agent/`) |\n\
| `direct_verus` | `<workspace>/verus-tmp/direct-verus.sh query <workspace>/verus [options]` |\n\
| `data_profile` | `<run>/generalization/profiles/given-w.json` (every table and column) |\n| `vstd` | `<tools>/verus/vstd` |");
        assert_eq!((roots.show("/r/generalization/cases"), roots.show("/elsewhere/x")), ("<run>/generalization/cases".to_string(), "/elsewhere/x".to_string()));
        // A continued session's earlier report and findings are named by `files.<name>` in the instructions: shown.
        let mut continued = context.clone();
        continued["files"]["earlier_report"] = json!(format!("{ws}/contract/verus/earlier-report.md"));
        continued["files"]["findings"] = json!(format!("{ws}/contract/verus/findings.md"));
        let text = paths(&continued, &roots, false).join("\n");
        assert!(text.contains("| `earlier_report` | `<workspace>/contract/verus/earlier-report.md` |") && text.contains("| `findings` | `<workspace>/contract/verus/findings.md` |")
            && !text.contains("performance.json"), "{text}");
    }
}
