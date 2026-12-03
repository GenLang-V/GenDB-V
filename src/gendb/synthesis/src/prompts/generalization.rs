//! The step of robust code synthesis in the prompts: which phase a session is ([`StepSections`], from the case facts in
//! the context, `context["cases"]`), the approved Goal of the step and its pointer to the Method (selected by
//! `prompts::assembly::APPROVED_GOAL_AND_METHOD`; the approved Method is `prompts::texts::METHOD_APPROVED_*`), and the
//! frame of CURRENT FACTS, Data profile. The step's other texts are parts of `prompts::texts`, assembled per kind by
//! `prompts::assembly`. The step's decisions (score, order, success, stop) are `generalization::score`; its facts and
//! records are `generalization`.

use super::assembly::Phase;
use serde_json::Value;

/// Whether a prepared context is the step's: its case facts say so (`context["cases"]["step"]`).
pub fn is_step(context: &Value) -> bool {
    context["cases"]["step"] == true
}

/// Whether the step's score decides the session (selection, success, stop): the step with a timed score
/// (`context["cases"]["scored"]`, absent in records made before it existed: scored).
pub fn step_decides(context: &Value) -> bool {
    is_step(context) && context["cases"]["scored"] != false
}

/// The phase of a session as its kind's prompt reads it; the default is initial synthesis without cases.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StepSections {
    pub phase: Phase,
}

/// The phase of a prepared context (module documentation).
pub fn sections(context: &Value) -> StepSections {
    StepSections { phase: Phase::of(context) }
}

/// The approved merged Goal of the step. Slots:
/// `@GOAL_ROBUST@`, `@NO_TRICKS@` (`prompts::texts`, the same approved words), `@SUPPORTED_QUERIES@`,
/// `@STEP_METHOD_POINTER@`, `@GOAL_STEP_SUBJECT@` and `@GOAL_STEP_CLOSE@` (`prompts::assembly::approved_goal`).
pub const APPROVED_GOAL_STEP: &str = "# Goal\n\n**You did not write this code. First attack it, then make it robust.** The code is proved correct. Your subject is its speed and its structure.\n\n@GOAL_ROBUST@\n\n**Why.** After this session, GenDB measures your result on a database and on parameters that no agent has seen: not you, and not the first author. The numbers are published as they are. A result that is fast only on the data it was built on is worth nothing there.\n\n**What you do.**\n\n1. **Attack.** Read the code and the proofs. Find where the code is weaker than it looks:\n   - speed that depends on something that is true of the given database, of its generator or of the given queries, but not of every valid database@SUPPORTED_QUERIES@;\n   - limits, guesses and narrow conditions;\n   - slow general paths, and inputs that the code is not ready for;\n   - structure that makes the next change hard.\n2. **Show.** For each weakness, build the evidence: a case (Cases). No list of cases is given to you, because no list is complete. You decide what a weakness is, and which cases show it.\n3. **Fix.** Remove the limits and the over-fitting. Optimize for the general case, with code and proofs.\n4. **Report.** Report every weakness that you found and did not fix (Report).\n\n@STEP_METHOD_POINTER@\n\n@NO_TRICKS@\n@GOAL_STEP_SUBJECT@\n@GOAL_STEP_CLOSE@";
/// The approved rules of a case (slot `@ENGINEERED@`).
pub const APPROVED_CASES_RULES: &str = "**What a case may be.**\n\n- The content of the database is yours. Control everything that the schema and the declared constraints leave open.\n- GenDB checks facts only. Nothing judges if a case is likely or interesting: a valid database is a valid database.\n- The given database is not a new case. What its generator writes at another size is not a new case.\n- Only the size is limited (CURRENT FACTS, Cases).\n- One dataset should serve every query and every weakness that it can show.\n\n**Build the data fast.** Generating data is part of the cost of this step. Each minute and each gigabyte that a generator needs is taken from the attack and the fix. GenDB builds a case again when the storage changes.\n\n- Engineer each generator for speed and efficiency, as you engineer @ENGINEERED@. Produce whole columns and tables in bulk and in parallel. Keep memory bounded. Write the output one time.\n- A simple generator that is slow does not meet the goal.\n- Try a generator at a small size first. Then build the case size one time.";
/// The approved pointer to the Method in the approved Goal.
pub const STEP_METHOD_POINTER: &str = "How to find the weaknesses: section Method. The code is the fourth of four sources, not the only one.";

/// The frame of CURRENT FACTS, Data profile: the given data's facts are promised by nothing.
pub const DATA_PROFILE_FRAME: &str = "Facts of the given database only. The schema promises none of them.";
/// How to read the profile's tables (CURRENT FACTS, Data profile).
pub const DATA_PROFILE_LEGEND: &str = "A run is a longest stretch of rows, in stored order, that does not decrease. Runs per parent: the stretches in which the child rows of one parent lie; 1 means that they lie together. Range density: rows over the range of the key's values.";

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompts::texts;
    use serde_json::json;

    /// The approved words, held here as their own literals: the merged Goal of the step (`GOAL_ROBUST`, `NO_TRICKS`,
    /// the step's Goal with its slots, the rules of a case with its slot, the pointer) and the Method (its slots
    /// `@SQL_SOURCE@`, `@SQL_SCOPE@` and `@ENGINE_PLAN@`, filled per subject: `texts::METHOD_APPROVED_*`). They are the
    /// texts `prompts::assembly::APPROVED_GOAL_AND_METHOD` selects; an edit of an approved word fails here.
    #[test]
    fn the_approved_texts_keep_their_approved_words() {
        // `GOAL_ROBUST` and `NO_TRICKS` with what the code may use of the data (the block in `NO_TRICKS`).
        const APPROVED_GOAL_ROBUST: &str = "**Robust code** keeps its speed on every **valid database**: every database that the schema and its declared constraints allow.\n\n- The **given database** is one sample of the valid databases. GenDB measures on it.\n- Valid databases differ from the given database in every way that the schema and the constraints allow.\n- A database in use changes: its data changes, its distributions drift, it grows, rows are deleted, and parameters take new values.\n- You decide which differences matter for the code. Consider everything that can make the code slower.\n\nThis is **robust code synthesis**: the code must not over-fit, and it must generalize.";
        const APPROVED_NO_TRICKS: &str = "**Find properties in the data. Do not assume them.**\n\n- The code may use a property that it finds in the data: the keys are dense, a table is in key order, two tables are in the same order, a column has few values, a model that the code fits to the keys. Any database can have such a property.\n- The code proves the property on the data before it relies on it, or it checks each step.\n- The code may estimate from a sample of the data: how many rows pass, how many groups form, where a cut-off lies.\n- When a property is absent, a model fits badly or an estimate is wrong, the code loses only a little time: the cost has a bound. A case measures that path.\n- The code contains no constant and no formula that describes the data of one generator: a key formula, a row position, a count of values, a range of values that the schema does not declare. The code computes such facts from the data.\n- Do not tune the code to the benchmark bindings.\n- Ask of each line: \"If another program had written this database, would this line still have a reason to be here?\" If not, the line is a **trick**. A trick is a defect, also behind a check and a fallback.";
        const APPROVED_GOAL_STEP_WORDS: &str = "# Goal\n\n**You did not write this code. First attack it, then make it robust.** The code is proved correct. Your subject is its speed and its structure.\n\n@GOAL_ROBUST@\n\n**Why.** After this session, GenDB measures your result on a database and on parameters that no agent has seen: not you, and not the first author. The numbers are published as they are. A result that is fast only on the data it was built on is worth nothing there.\n\n**What you do.**\n\n1. **Attack.** Read the code and the proofs. Find where the code is weaker than it looks:\n   - speed that depends on something that is true of the given database, of its generator or of the given queries, but not of every valid database@SUPPORTED_QUERIES@;\n   - limits, guesses and narrow conditions;\n   - slow general paths, and inputs that the code is not ready for;\n   - structure that makes the next change hard.\n2. **Show.** For each weakness, build the evidence: a case (Cases). No list of cases is given to you, because no list is complete. You decide what a weakness is, and which cases show it.\n3. **Fix.** Remove the limits and the over-fitting. Optimize for the general case, with code and proofs.\n4. **Report.** Report every weakness that you found and did not fix (Report).\n\n@STEP_METHOD_POINTER@\n\n@NO_TRICKS@\n@GOAL_STEP_SUBJECT@\n@GOAL_STEP_CLOSE@";
        const APPROVED_CASES_STEP_RULES: &str = "**What a case may be.**\n\n- The content of the database is yours. Control everything that the schema and the declared constraints leave open.\n- GenDB checks facts only. Nothing judges if a case is likely or interesting: a valid database is a valid database.\n- The given database is not a new case. What its generator writes at another size is not a new case.\n- Only the size is limited (CURRENT FACTS, Cases).\n- One dataset should serve every query and every weakness that it can show.\n\n**Build the data fast.** Generating data is part of the cost of this step. Each minute and each gigabyte that a generator needs is taken from the attack and the fix. GenDB builds a case again when the storage changes.\n\n- Engineer each generator for speed and efficiency, as you engineer @ENGINEERED@. Produce whole columns and tables in bulk and in parallel. Keep memory bounded. Write the output one time.\n- A simple generator that is slow does not meet the goal.\n- Try a generator at a small size first. Then build the case size one time.";
        const APPROVED_METHOD: &str = "# Method

Reading the code finds what the code assumes. It does not find what the code never thought of. So analyse four sources, in this order, and write down what each one gives you. Then set them against each other. The lists below say where to look. They are not lists of cases: what you find there, and which of it matters, is your decision.

1. **Schema: what is promised, and what is free.** Read the schema and the declared constraints (CURRENT FACTS, Integrity constraints). Only what is declared is promised: types, nullability, keys, foreign keys, checks. Everything else is free. Go through every place where a freedom lives:
   - each column: which values occur, how often a value repeats, how many rows tie, how much of the type's range is used, how its values relate to the other columns of the row and to the place of the row in the table;
   - each key: which values the keys take inside their type, and in which order the rows hold them;
   - each foreign key: how many child rows one parent has, from none to very many, how unevenly, and where the child rows of one parent lie in the child table;
   - each table: the order of its rows, its size, and its size against every other table;
   - each parameter: its whole declared domain;
   - time: a database in use is loaded in parts, grows, loses rows and is rewritten. Ask what each of these does to everything above.
2. **Given data: what this one database fixes.** Read the profile of the given data (CURRENT FACTS, Data profile). For each freedom of step 1, note what this database happens to do with it. Each such fact is an **accident**: true here, promised nowhere. The profile counts only what is cheap to count. A freedom that it does not show is still a freedom.
3. **SQL: which properties of the input decide the work.** Take @SQL_SOURCE@ part by part: every filter, join, grouping, HAVING, ORDER BY and LIMIT, subquery, and every parameter. For each part ask which properties of the input decide how much work **any** implementation must do there: how many rows pass, how many rows meet in a join, how many groups form and how large they are, how many rows tie, how much must be held at one time. This question is about the query, not about this code. @SQL_SCOPE@
4. **Code: what it assumes, and what each path costs.** Now read the code and the proofs. Find its assumptions and constants; its fast paths and the conditions that select them; its fallbacks; the cost of each path as a function of the input; its memory; what runs in parallel and what does not; its structure.@ENGINE_PLAN@

**Then, across the sources.**
- Schema against given data gives the accidents (step 2).
- Accidents against SQL: keep those that change the work of some part of the SQL (step 3). An accident that no part of the SQL can feel is not a weakness. Say so in your coverage record (Report).
- Those against code: for each one, ask what this code does when the accident is gone, and when the property moves to either end of what the schema allows. A **weakness** is a place where the code leaves its fast path, or where its cost grows faster than the work that any implementation must do. Show each weakness with a case.
- **Size is part of the attack.** A case that is smaller than the given database hides the effects of data that no longer fits in a cache or in memory. For each weakness decide how large its case must be to show it, up to the size limit. Name in your report what only a larger database could show.
- **After every fix, do step 4 again on the new code.** Your fix has assumptions, constants and paths of its own. Attack your own work as you attacked the first author's, with all four sources.
- **At the end, the coverage record** (Report): every freedom that you judged relevant, and what you did about it.";
        // The step's two parts of robust (slot `ROBUST_PARTS`) are added inside the approved words; without them the
        // words are the approved ones.
        assert_eq!(texts::GOAL_ROBUST.replace("@ROBUST_PARTS@", ""), APPROVED_GOAL_ROBUST);
        assert_eq!(texts::NO_TRICKS, APPROVED_NO_TRICKS);
        assert_eq!(APPROVED_GOAL_STEP, APPROVED_GOAL_STEP_WORDS);
        assert_eq!(APPROVED_CASES_RULES, APPROVED_CASES_STEP_RULES);
        assert_eq!(STEP_METHOD_POINTER, "How to find the weaknesses: section Method. The code is the fourth of four sources, not the only one.");
        let method = |source: &str, scope: &str, plan: &str| APPROVED_METHOD.replace("@SQL_SOURCE@", source).replace(" @SQL_SCOPE@", scope).replace("@ENGINE_PLAN@", plan);
        assert_eq!(texts::METHOD_APPROVED_TEMPLATE, method("this session's template", "", ""));
        assert_eq!(texts::METHOD_APPROVED_STORAGE, method("every statement of the workload", " Your storage serves all of them: ask the question for each statement, and for the statements together.", ""));
        assert_eq!(texts::METHOD_APPROVED_ENGINE, method("the supported query class and the training templates",
            " The training templates are samples of the class. Ask the question for every construct the class allows, also in combinations that no training template has.",
            " For the engine, a path includes the plan it chooses for a query: find what decides that choice, and what happens when the choice is wrong."));
    }

    /// The method, its slots, its pointer, the profile's frame and legend name no identifier of any fixture schema (only
    /// plain English words that some fixture also uses as a name, listed) and no benchmark, generator or system.
    #[test]
    fn the_method_and_the_profile_frame_name_no_schema_and_no_benchmark() {
        let texts = [texts::METHOD, texts::METHOD_APPROVED_TEMPLATE, texts::METHOD_APPROVED_STORAGE, texts::METHOD_APPROVED_ENGINE, STEP_METHOD_POINTER, DATA_PROFILE_FRAME, DATA_PROFILE_LEGEND].join(" ").to_lowercase();
        let words: std::collections::BTreeSet<&str> = texts.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-')).filter(|w| !w.is_empty()).collect();
        let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/workload_folder");
        let mut names = std::collections::BTreeSet::new();
        for entry in std::fs::read_dir(&fixtures).unwrap().flatten() {
            let Ok(text) = std::fs::read_to_string(entry.path().join("schema.sql")) else { continue };
            let schema = crate::workload_folder::schema::parse(&text).unwrap();
            for table in &schema.tables {
                names.insert(table.name.to_lowercase());
                names.extend(table.fields.iter().map(|f| f.name.to_lowercase()));
            }
        }
        assert!(names.contains("l_orderkey") && names.len() > 100, "the fixture schemas were read: {names:?}");
        // Plain English words that the texts use as words and some fixture schema also uses as a name.
        let english = ["form", "name", "part", "report", "value"];
        let named: Vec<&String> = names.iter().filter(|n| words.contains(n.as_str()) && !english.contains(&n.as_str())).collect();
        assert!(named.is_empty(), "schema names in the method: {named:?}");
        let forbidden = ["tpc", "tpch", "tpc-h", "dbgen", "qgen", "jcc", "jcch", "jcc-h", "edgar", "sec-edgar", "sf1", "sf10", "sf100", "duckdb", "umbra"];
        let found: Vec<&&str> = forbidden.iter().filter(|f| words.contains(**f)).collect();
        assert!(found.is_empty(), "benchmark, generator or system names in the method: {found:?}");
    }

    /// The phase of a context is read from its case facts.
    #[test]
    fn the_phase_is_the_case_facts() {
        let phase = |cases: Value| sections(&json!({"cases":cases})).phase;
        assert_eq!((phase(json!({"step":true})), phase(json!({"step":false})), phase(Value::Null)), (Phase::Step, Phase::Informed, Phase::Initial));
    }
}
