//! The prompt texts, one constant per part. `@NAME@` is a slot (`prompts::layout::SLOTS` fills it; `@=NAME@` renders
//! the part `NAME`). [`part`] finds a part by its name.

pub const JOB_STEP_QUERY: &str = r#"# Your job

This session is one step of GenDB: **robust code synthesis** for one SQL query template (CURRENT FACTS, Query).

- **What exists.** Verified Rust code for this template, with its Verus proofs: the **incumbent**. Its files are in your workspace.@EARLIER_WORK@
- **What you make.** A version that keeps its speed on every valid database (Goal), with its proofs, and a report of the weaknesses that you found.
- **What is yours.** `src/agent/**` of the crate (`files.crate`) and the manifest `verus-query.json`. The manifest lists every file and item of `src/agent/`. GenDB writes every other file of the crate again at each job.
- **Storage.** @STORAGE_LINE@

The work is a loop:

1. Analyse the four sources (Method).
2. Build cases that show the weaknesses.
3. Fix the code. Measure each design with unverified runs first. Then prove the design that you chose, one time.
4. Check yourself, write the notes and the report, and submit (How GenDB decides).
5. Do steps 1 to 4 again on the new code.

@=HANDOVER_CALLS@"#;
pub const EARLIER_WORK: &str = r#"
- **Earlier work.** An earlier session attacked this code and fixed it; the incumbent is its result. Its cases count from the start. `files.earlier_report` is its final report. `files.findings` is the list of a reader of the code: not measured; check each entry before you rely on it."#;
pub const STORAGE_LINE_FLAT: &str = r#"The code reads fixed plain arrays: one array per column, in the row order of the source. You cannot add or change storage. A query call may build any structure, and it keeps nothing for the next query call."#;
pub const STORAGE_LINE_DESIGNED: &str = r#"The code reads admitted storages of the workload. Measure on them first. You may add a storage when it is worth its space; the storage budget is a hard limit (`storage.md`)."#;
pub const HANDOVER_CALLS: &str = r#"**Calls.** An **author call** is one Claude session: it starts with this prompt and ends with one submission. The **session** is all author calls on this subject.

- The next author call is a fresh Claude session. It gets this prompt with new facts, your notes (`files.notes`) and your workspace. It remembers nothing else.
- Keep the notes current during the call, not only at its end: the design and why, what you measured, what failed, what to do next. A long call's context is compacted, and what is in no file is lost.
- Write there also each fact about the tools that you learnt from an error."#;
pub const JOB_STEP_STORAGE: &str = r#"# Your job

This session is one step of GenDB: **robust code synthesis** for the shared storage of one workload (CURRENT FACTS, Statements).

- **What exists.** Verified storages for this workload (`storages.json`). Admitted query code reads them.
- **What you make.** Storages that stay good on every valid database (Goal), with their proofs, your cases and a report of the weaknesses that you found.
- **What is yours.** In each storage crate: the builder (`src/builder/**`) and the interface (`src/stores/<name>/interface/**`). In your diagnostic query crates: `src/agent/**`.
- **What happens to your result.** GenDB admits your storages as new versions beside the admitted storages. Each admitted query package keeps reading what it reads, so the admitted storages stay serving. After your session, one query session for each query package does this step on its code. It starts with your cases and your report (GenDB gives back their prepared data at your session's end, and prepares a case again when a query session adds it), and it may move its query to your storages.
- **What a new storage can be.** Under `physical_only` each column's values are stored once across the serving storages, and the admitted storages keep their columns. So a new storage stores no column that an admitted storage already stores as `base_payload`: it holds index keys, a permutation, skip metadata or layout offsets, over the source columns or over admitted storages (`built_from`), within the storage budget that is left (CURRENT FACTS, Storage).

For each storage you write a **builder** (over the delivered source columns, or over admitted storages), a **representation relation** `represents(parts, rels)` that the builder proves, and **readers** that query authors call.

The work, in order:

1. Analyse the four sources (Method).
2. Build cases that show the weaknesses.
3. Build candidate layouts unverified. Compare their sizes, their build times and the times of diagnostic queries over them.
4. Prove the layouts that you chose.
5. Check yourself, write the notes and the report, and submit. The first submission that passes ends the session (How GenDB decides).

@=HANDOVER_CALLS@"#;
pub const JOB_STEP_ENGINE: &str = r#"# Your job

This session is one step of GenDB: **robust code synthesis** for one verified query engine. @SESSION_LINE@

- **What exists.** The engine, with its Verus proofs. This run's version 0 is the **incumbent**. The **head** is the best version so far; the incumbent is the first head. The files of the head are in your workspace.
- **What the engine does.** It answers every supported query on every database of the schema. The training templates are samples of the supported queries.
- **What you make.** A head that keeps its speed on every valid database and every supported query (Goal), and a report of the weaknesses that you found.
- **What is yours.** `src/agent/**` of the engine crate, the manifest `verus-engine.json`, and the storages that you add. GenDB writes every other file again at each job.

The work is a loop:

1. Analyse the four sources (Method).
2. Build cases that show the weaknesses.
3. Fix the engine. Measure each design with unverified runs first. Then prove the design that you chose.
4. Check yourself, write the notebook and the report, and submit (How GenDB decides).
5. Do steps 1 to 4 again on the new code.

@=HANDOVER_ENGINE@"#;
pub const HANDOVER_ENGINE: &str = r#"**The session continues after a submission.** GenDB evaluates the submission while the session waits. The next message is the evaluation, and you keep your context.

- A fresh session starts when you ask for it (`next_session: "fresh"`) or when the provider compacts your context.@NEXT_SCALE@
- A fresh session gets this prompt with new facts, the notebook (`files.notes`), the version tree and the findings log. It remembers nothing else.
- So keep the notebook current: the direction, the design, what you tried with its numbers, and the ideas.
- Write there also each fact about the tools that you learnt from an error."#;
pub const JOB_INIT_QUERY: &str = r#"# Your job

Write Rust code with Verus specifications and proofs that computes one SQL query template **exactly** over stored data (CURRENT FACTS, Query).

- **What exists.** The fixed claim, the entry and the framework files of the crate (`files.crate`). No code for this template.
- **What you make.** The code and its proofs: correct for every valid database and every allowed binding, and fast (Goal).
- **What is yours.** `src/agent/**` of the crate and the manifest `verus-query.json`. The manifest lists every file and item of `src/agent/`. GenDB writes every other file of the crate again at each job.
- **Storage.** @STORAGE_LINE@

The work, in order:

1. Read the SQL meaning and the storage interfaces (Where to read).
2. Measure designs with unverified runs. Compare at least two when a second one is cheap to measure.
3. Prove the design that you chose, one time: first a serial kernel, then the parallel parts.
4. Check yourself, write the notes, and submit (How GenDB decides).

@=HANDOVER_CALLS@"#;
pub const JOB_INIT_STORAGE: &str = r#"# Your job

Design, write and prove the **shared stored data of one whole workload**: every SQL statement in CURRENT FACTS, Statements.

- **What exists.** The delivered source columns, the schema with its declared constraints, and the fixed storage claim.
- **What you make.** Storages that every query author of this workload reads (Goal).
- **What is yours.** In each storage crate: the builder (`src/builder/**`) and the interface (`src/stores/<name>/interface/**`). In your diagnostic query crates: `src/agent/**`.

For each storage you write a **builder** over the delivered source columns, a **representation relation** `represents(parts, rels)` that the builder proves, and **readers** that query authors call.

The work, in order:

1. Read the statements and the facts of the source data (Where to read).
2. Build candidate layouts unverified. Compare their sizes, their build times and the times of diagnostic queries over them.
3. Prove the layouts that you chose.
4. Check yourself, write the notes, and submit. The first submission that passes ends the session (How GenDB decides).

@=HANDOVER_CALLS@"#;
pub const JOB_INIT_ENGINE: &str = r#"# Your job

Build one verified query engine. @SESSION_LINE@

- **What exists.** Version 0: the verified interpreter of the SQL specification over the plain storage. It is correct and slow. The **head** is the best version so far. The files of the head are in your workspace.
- **What the engine does.** It answers every supported query on every database of the schema. The training templates are samples of the supported queries.
- **What you make.** Versions that are faster, each one verified whole (Goal).
- **What is yours.** `src/agent/**` of the engine crate, the manifest `verus-engine.json`, and the storages that you add. GenDB writes every other file again at each job.

The work is a loop:

1. Find where the time goes: profile the templates, and look across them for what they share.
2. Choose a change that speeds up many queries. Measure it with unverified runs.
3. Prove what the measurements chose.
4. Check yourself, write the notebook, and submit a batch of verified changes (How GenDB decides).

@=HANDOVER_ENGINE@"#;
pub const GOAL_ROBUST: &str = r#"**Robust code** keeps its speed on every **valid database**: every database that the schema and its declared constraints allow.

- The **given database** is one sample of the valid databases. GenDB measures on it.
- Valid databases differ from the given database in every way that the schema and the constraints allow.
- A database in use changes: its data changes, its distributions drift, it grows, rows are deleted, and parameters take new values.
- You decide which differences matter for the code. Consider everything that can make the code slower.@ROBUST_PARTS@

This is **robust code synthesis**: the code must not over-fit, and it must generalize."#;
pub const ROBUST_PARTS_QUERY: &str = r#"

Robust has two parts, in this order.

1. **No cliff.** On every valid database, and for every parameter value of the declared domains, each query call finishes within a small factor of the time of a general engine. No path of the code is quadratic, or serial and growing with a table, or without a bound on its cost.
2. **Fast.** On the databases that a database in use can become, the code stays faster than the general engines.

The code need not be the fastest on extreme data. It must never be very slow there."#;
pub const ROBUST_PARTS_ENGINE: &str = r#"

Robust has two parts, in this order.

1. **No cliff.** On every valid database, for every supported query and every parameter value, each query call finishes within a small factor of the time of a general engine. No path of the engine is quadratic, or serial and growing with a table, or without a bound on its cost.
2. **Fast.** On the databases that a database in use can become, the engine stays faster than the general engines.

The engine need not be the fastest on extreme data. It must never be very slow there."#;
pub const NO_TRICKS: &str = r#"**Find properties in the data. Do not assume them.**

- The code may use a property that it finds in the data: the keys are dense, a table is in key order, two tables are in the same order, a column has few values, a model that the code fits to the keys. Any database can have such a property.
- The code proves the property on the data before it relies on it, or it checks each step.
- The code may estimate from a sample of the data: how many rows pass, how many groups form, where a cut-off lies.
- When a property is absent, a model fits badly or an estimate is wrong, the code loses only a little time: the cost has a bound. A case measures that path.
- The code contains no constant and no formula that describes the data of one generator: a key formula, a row position, a count of values, a range of values that the schema does not declare. The code computes such facts from the data.
- Do not tune the code to the benchmark bindings.
- Ask of each line: "If another program had written this database, would this line still have a reason to be here?" If not, the line is a **trick**. A trick is a defect, also behind a check and a fallback."#;
pub const GOAL_STEP: &str = r#"# Goal

**You did not write this code. First attack it, then make it robust.** The code is proved correct. Your subject is its speed and its structure.

@=GOAL_ROBUST@

**Why.** After this session, GenDB measures your result on a database and on parameters that no agent has seen. The numbers are published as they are. A result that is fast only on the data it was built on is worth nothing there.

**What you do.**

1. **Attack.** Find where the code is weaker than it looks (Method):
   - speed that depends on something that is true of the given database, of its generator or of the given queries, but not of every valid database@SUPPORTED_QUERIES@;
   - limits, guesses and narrow conditions;
   - slow general paths, and inputs that the code is not ready for;
   - structure that makes the next change hard.
2. **Show.** For each weakness, build a **case**: a valid database that a generator of yours writes, with bindings for @CASE_STATEMENTS@. You decide what a weakness is, and which cases show it. No list of cases is given to you, because no list is complete. Some weaknesses cannot have a case, because the reference engines refuse the data or the binding. Fix them too, measure them with a local run, and say so in the report.
3. **Fix.** First remove the cliffs: each path that can be very slow on a valid database or parameter value. Then remove the limits and the over-fitting. Optimize for the general case, with code and proofs.
4. **Report.** Report every weakness that you found and did not fix.

@=GOAL_CASES@

@=NO_TRICKS@@GOAL_SUBJECT@"#;
pub const GOAL_CASES: &str = r#"**Your cases.**

- The content of a case is yours. Control everything that the schema and the declared constraints leave open.
- GenDB checks facts only. Nothing judges if a case is likely or interesting.
- The given database is not a new case. What its generator writes at another size is not a new case.
- Only the size is limited (CURRENT FACTS, Cases).
- One dataset should serve every weakness that it can show.
- Build the data fast. Each minute and each gigabyte that a generator needs is taken from the attack and the fix. Engineer each generator as you engineer @ENGINEERED@: whole columns in bulk and in parallel, bounded memory, one write of the output."#;
pub const GOAL_STORAGE_SUBJECT: &str = r#"**Your storage is the foundation for every query author of this workload.**

- **The builder makes properties true.** What your builder makes is true for every input, and every query author can rely on it. What you only observe in the given database is a property of the given database. State in `represents` only what the builder makes true.
- **Usable contracts.** Query authors know the data only from your readers' specifications and from `represents`. State what they need: row order, the meaning of each index, encodings, value bounds, density and sizes.
- **Complete and lossless.** @STORAGES_TOGETHER@ store every column of every table@ONCE_RULE@. The proof shows that the parts determine the source rows.
- **Space.** All served storage stays within the storage budget (CURRENT FACTS, Storage). Prefer layouts that many statements share.
- **Speed.** Make every statement fast. Give more weight to the statements that run long."#;
pub const GOAL_INIT_QUERY: &str = r#"# Goal

Write a **verified** implementation of this query that is **@HEADLINE_SPEED@ on every valid database of this schema**.

@=GOAL_ROBUST@

@=NO_TRICKS@

**Targets.** A **cell** is one benchmark binding at one worker count. The **target** of a cell is the time of @TARGET_SOURCE@ on the given database (CURRENT FACTS, Targets). The benchmark bindings are samples of the parameter domain. Aim for at least @BAR@ faster than the target in every cell."#;
pub const GOAL_INIT_STORAGE: &str = r#"# Goal

Design **verified** storage that lets the **whole workload** run **@HEADLINE_SPEED@ on every valid database of this schema**.

@=GOAL_ROBUST@

@=NO_TRICKS@

@=GOAL_STORAGE_SUBJECT@

**Targets.** A target is the time of @TARGET_SOURCE@ on the given database, for one statement, one benchmark binding and one worker count (CURRENT FACTS, Statements). Query authors aim for at least @BAR@ faster than the target."#;
pub const GOAL_INIT_ENGINE: &str = r#"# Goal

**Build the fastest verified engine, as soon as possible.** It must be faster than the faster of DuckDB and Umbra on the training templates at every worker count. It must be general for every supported query.

1. **Finish every template.** A **cell** is one template at one worker count. A cell finishes when each of its query calls ends within the call limit with the saved answers.
2. **Then cut the total time.** At each worker count, bring your total time over the templates below the faster baseline's total. Then go as far below it as you can.

@=GOAL_ROBUST@

@=NO_TRICKS@

Do not fit the engine to the shapes of the training templates: they are samples."#;
pub const METHOD: &str = r#"# Method

Reading the code finds what the code assumes. It does not find what the code never thought of. So analyse four sources, in this order. Keep the result in the `coverage` list of your report from the start: one entry for each freedom. The lists below say where to look. They are not lists of cases: what matters is your decision.

1. **Schema: what is promised, and what is free.** Only what is declared is promised: types, nullability, keys, foreign keys, checks (CURRENT FACTS, Integrity constraints). Everything else is a **freedom**. Go through every place where a freedom lives:
   - each column: which values occur, how often a value repeats, how many rows tie, how much of the type's range is used, how its values relate to the other columns of the row and to the place of the row in the table;
   - each key: which values the keys take inside their type, and in which order the rows hold them;
   - each foreign key: how many child rows one parent has, from none to very many, how unevenly, and where the child rows of one parent lie in the child table;
   - each table: the order of its rows, its size, and its size against every other table;
   - each parameter: its whole declared domain;
   - time: a database in use is loaded in parts, grows, loses rows and is rewritten. Ask what each of these does to everything above.
2. **Given data: what this one database fixes.** For each freedom, note what the given database does with it (CURRENT FACTS, Data profile). Each such fact is an **accident**: true here, promised nowhere. The profile counts only what is cheap to count. A freedom that it does not show is still a freedom.
3. **SQL: which properties of the input decide the work.** Take @SQL_SUBJECT@ part by part: every filter, join, grouping, HAVING, ORDER BY and LIMIT, subquery and parameter. For each part, ask which properties of the input decide how much work **any** implementation must do there. Such properties are: how many rows pass, how many rows meet in a join, how many groups form, how large the groups are, how many rows tie. Another one is how much must be held at one time.@SQL_EXTRA@
4. **Code: what it assumes, and what each path costs.** Now read the code and the proofs. Find its assumptions and constants, its fast paths with the conditions that select them, and its fallbacks. For each fallback, ask which valid database or parameter value reaches it, and what it costs there. Find the cost of each path as a function of the input, its memory, what runs in parallel, and its structure.@CODE_EXTRA@ Record each property of the data that the code uses in the `properties` list of your report.

**Then set the sources against each other.**

- Keep the accidents that change the work of some part of the SQL. An accident that no part of the SQL can feel is not a weakness: record it as `cannot_change_cost`.
- For each accident that you keep, ask what the code does when the accident is gone, and when the property moves to either end of what the schema allows. A **weakness** is a place where the code leaves its fast path, or where its cost grows faster than the work that any implementation must do. Show each weakness with a case.
- **Size is part of the attack.** A small case hides the effects of data that no longer fits in a cache or in memory. Decide for each case how large it must be, up to the size limit, and say why in its note. Report what only a larger database could show.
- **After every fix, do step 4 again on the new code.** Your fix has assumptions, constants and paths of its own. Attack your own work as you attacked the first author's."#;
pub const METHOD_APPROVED_TEMPLATE: &str = r#"# Method

Reading the code finds what the code assumes. It does not find what the code never thought of. So analyse four sources, in this order, and write down what each one gives you. Then set them against each other. The lists below say where to look. They are not lists of cases: what you find there, and which of it matters, is your decision.

1. **Schema: what is promised, and what is free.** Read the schema and the declared constraints (CURRENT FACTS, Integrity constraints). Only what is declared is promised: types, nullability, keys, foreign keys, checks. Everything else is free. Go through every place where a freedom lives:
   - each column: which values occur, how often a value repeats, how many rows tie, how much of the type's range is used, how its values relate to the other columns of the row and to the place of the row in the table;
   - each key: which values the keys take inside their type, and in which order the rows hold them;
   - each foreign key: how many child rows one parent has, from none to very many, how unevenly, and where the child rows of one parent lie in the child table;
   - each table: the order of its rows, its size, and its size against every other table;
   - each parameter: its whole declared domain;
   - time: a database in use is loaded in parts, grows, loses rows and is rewritten. Ask what each of these does to everything above.
2. **Given data: what this one database fixes.** Read the profile of the given data (CURRENT FACTS, Data profile). For each freedom of step 1, note what this database happens to do with it. Each such fact is an **accident**: true here, promised nowhere. The profile counts only what is cheap to count. A freedom that it does not show is still a freedom.
3. **SQL: which properties of the input decide the work.** Take this session's template part by part: every filter, join, grouping, HAVING, ORDER BY and LIMIT, subquery, and every parameter. For each part ask which properties of the input decide how much work **any** implementation must do there: how many rows pass, how many rows meet in a join, how many groups form and how large they are, how many rows tie, how much must be held at one time. This question is about the query, not about this code.
4. **Code: what it assumes, and what each path costs.** Now read the code and the proofs. Find its assumptions and constants; its fast paths and the conditions that select them; its fallbacks; the cost of each path as a function of the input; its memory; what runs in parallel and what does not; its structure.

**Then, across the sources.**
- Schema against given data gives the accidents (step 2).
- Accidents against SQL: keep those that change the work of some part of the SQL (step 3). An accident that no part of the SQL can feel is not a weakness. Say so in your coverage record (Report).
- Those against code: for each one, ask what this code does when the accident is gone, and when the property moves to either end of what the schema allows. A **weakness** is a place where the code leaves its fast path, or where its cost grows faster than the work that any implementation must do. Show each weakness with a case.
- **Size is part of the attack.** A case that is smaller than the given database hides the effects of data that no longer fits in a cache or in memory. For each weakness decide how large its case must be to show it, up to the size limit. Name in your report what only a larger database could show.
- **After every fix, do step 4 again on the new code.** Your fix has assumptions, constants and paths of its own. Attack your own work as you attacked the first author's, with all four sources.
- **At the end, the coverage record** (Report): every freedom that you judged relevant, and what you did about it."#;
pub const METHOD_APPROVED_ENGINE: &str = r#"# Method

Reading the code finds what the code assumes. It does not find what the code never thought of. So analyse four sources, in this order, and write down what each one gives you. Then set them against each other. The lists below say where to look. They are not lists of cases: what you find there, and which of it matters, is your decision.

1. **Schema: what is promised, and what is free.** Read the schema and the declared constraints (CURRENT FACTS, Integrity constraints). Only what is declared is promised: types, nullability, keys, foreign keys, checks. Everything else is free. Go through every place where a freedom lives:
   - each column: which values occur, how often a value repeats, how many rows tie, how much of the type's range is used, how its values relate to the other columns of the row and to the place of the row in the table;
   - each key: which values the keys take inside their type, and in which order the rows hold them;
   - each foreign key: how many child rows one parent has, from none to very many, how unevenly, and where the child rows of one parent lie in the child table;
   - each table: the order of its rows, its size, and its size against every other table;
   - each parameter: its whole declared domain;
   - time: a database in use is loaded in parts, grows, loses rows and is rewritten. Ask what each of these does to everything above.
2. **Given data: what this one database fixes.** Read the profile of the given data (CURRENT FACTS, Data profile). For each freedom of step 1, note what this database happens to do with it. Each such fact is an **accident**: true here, promised nowhere. The profile counts only what is cheap to count. A freedom that it does not show is still a freedom.
3. **SQL: which properties of the input decide the work.** Take the supported query class and the training templates part by part: every filter, join, grouping, HAVING, ORDER BY and LIMIT, subquery, and every parameter. For each part ask which properties of the input decide how much work **any** implementation must do there: how many rows pass, how many rows meet in a join, how many groups form and how large they are, how many rows tie, how much must be held at one time. This question is about the query, not about this code. The training templates are samples of the class. Ask the question for every construct the class allows, also in combinations that no training template has.
4. **Code: what it assumes, and what each path costs.** Now read the code and the proofs. Find its assumptions and constants; its fast paths and the conditions that select them; its fallbacks; the cost of each path as a function of the input; its memory; what runs in parallel and what does not; its structure. For the engine, a path includes the plan it chooses for a query: find what decides that choice, and what happens when the choice is wrong.

**Then, across the sources.**
- Schema against given data gives the accidents (step 2).
- Accidents against SQL: keep those that change the work of some part of the SQL (step 3). An accident that no part of the SQL can feel is not a weakness. Say so in your coverage record (Report).
- Those against code: for each one, ask what this code does when the accident is gone, and when the property moves to either end of what the schema allows. A **weakness** is a place where the code leaves its fast path, or where its cost grows faster than the work that any implementation must do. Show each weakness with a case.
- **Size is part of the attack.** A case that is smaller than the given database hides the effects of data that no longer fits in a cache or in memory. For each weakness decide how large its case must be to show it, up to the size limit. Name in your report what only a larger database could show.
- **After every fix, do step 4 again on the new code.** Your fix has assumptions, constants and paths of its own. Attack your own work as you attacked the first author's, with all four sources.
- **At the end, the coverage record** (Report): every freedom that you judged relevant, and what you did about it."#;
pub const METHOD_APPROVED_STORAGE: &str = r#"# Method

Reading the code finds what the code assumes. It does not find what the code never thought of. So analyse four sources, in this order, and write down what each one gives you. Then set them against each other. The lists below say where to look. They are not lists of cases: what you find there, and which of it matters, is your decision.

1. **Schema: what is promised, and what is free.** Read the schema and the declared constraints (CURRENT FACTS, Integrity constraints). Only what is declared is promised: types, nullability, keys, foreign keys, checks. Everything else is free. Go through every place where a freedom lives:
   - each column: which values occur, how often a value repeats, how many rows tie, how much of the type's range is used, how its values relate to the other columns of the row and to the place of the row in the table;
   - each key: which values the keys take inside their type, and in which order the rows hold them;
   - each foreign key: how many child rows one parent has, from none to very many, how unevenly, and where the child rows of one parent lie in the child table;
   - each table: the order of its rows, its size, and its size against every other table;
   - each parameter: its whole declared domain;
   - time: a database in use is loaded in parts, grows, loses rows and is rewritten. Ask what each of these does to everything above.
2. **Given data: what this one database fixes.** Read the profile of the given data (CURRENT FACTS, Data profile). For each freedom of step 1, note what this database happens to do with it. Each such fact is an **accident**: true here, promised nowhere. The profile counts only what is cheap to count. A freedom that it does not show is still a freedom.
3. **SQL: which properties of the input decide the work.** Take every statement of the workload part by part: every filter, join, grouping, HAVING, ORDER BY and LIMIT, subquery, and every parameter. For each part ask which properties of the input decide how much work **any** implementation must do there: how many rows pass, how many rows meet in a join, how many groups form and how large they are, how many rows tie, how much must be held at one time. This question is about the query, not about this code. Your storage serves all of them: ask the question for each statement, and for the statements together.
4. **Code: what it assumes, and what each path costs.** Now read the code and the proofs. Find its assumptions and constants; its fast paths and the conditions that select them; its fallbacks; the cost of each path as a function of the input; its memory; what runs in parallel and what does not; its structure.

**Then, across the sources.**
- Schema against given data gives the accidents (step 2).
- Accidents against SQL: keep those that change the work of some part of the SQL (step 3). An accident that no part of the SQL can feel is not a weakness. Say so in your coverage record (Report).
- Those against code: for each one, ask what this code does when the accident is gone, and when the property moves to either end of what the schema allows. A **weakness** is a place where the code leaves its fast path, or where its cost grows faster than the work that any implementation must do. Show each weakness with a case.
- **Size is part of the attack.** A case that is smaller than the given database hides the effects of data that no longer fits in a cache or in memory. For each weakness decide how large its case must be to show it, up to the size limit. Name in your report what only a larger database could show.
- **After every fix, do step 4 again on the new code.** Your fix has assumptions, constants and paths of its own. Attack your own work as you attacked the first author's, with all four sources.
- **At the end, the coverage record** (Report): every freedom that you judged relevant, and what you did about it."#;
pub const EVAL_STEP_QUERY: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

**Terms.** A **cell** is one binding at one worker count on one database. The **target** of a cell is the time of the faster of DuckDB and Umbra there. The **ratio** of a cell is your time over its target. The **selected version** is the best version so far; the incumbent is the first.

1. **Gate.** Verus checks the whole crate against the fixed claim. Then the answers must agree with the saved answers in every cell of the given database. GenDB never selects a submission that fails.
2. **Measurement.** GenDB times the submission against the selected version in one window: on the given database, and on each case that **counts**. A case counts once `case_check` admits it (or after `case_add` for another session's case); you cannot retire it. A cell is **unfinished** when a query call fails or passes the call limit. An unfinished cell counts as the call limit.
3. **Score.** G_given is the geometric mean of the ratios on the given database. G_cases is the geometric mean, over the cases, of each case's geometric mean. G = G_given + G_cases. Lower is faster.
4. **Selection.** A submission replaces the selected version when it has fewer cliff cells; with more, never. A **cliff cell** does not finish, or its time is above the larger of 1 s and 10 times its target. With as many cliff cells, it replaces it when it passes more of the success tests of item 5 in their race. With as many passed, it replaces it when its G is lower beyond the noise, and never when its G is higher beyond the noise. Inside the noise the submission replaces it: the newest version wins. So a fix that no case measures is kept. A ratio of G below 1 replaces it without measuring the noise (CURRENT FACTS, Step score).
5. **Success.** The step succeeds when the selected version has no cliff cell on the given database and on every case that counts (**no very bad test**), and passes all success tests at the end (**fast**). Each condition has one test per worker count of its cells (the case cells' worker counts: CURRENT FACTS, Cases):
   - **Cases.** It finished every case cell, and at that worker count the geometric mean of its ratios over all case cells is below 1.
   - **Given database.** The same test: it finished every cell, and at that worker count the geometric mean of its ratios is below 1.

Nothing else decides success. At the end of the session GenDB times the selected version against the incumbent in one window and publishes the ratio: it is information (a selected version that replaced the incumbent has that window already). The weaknesses that your report leaves open do not decide either: GenDB publishes them with the result.

**Check yourself before you submit.**

- `trial` gives the times and the ratios of the same cells: on the given database, and with `case` on a case that counts.
- Compare two versions only in one window: `trial` with `against` races two manifests. Times of two separate trials are not comparable, because the host changes between windows.
- `compile` is the gate's proof check on the same crate content. A scoped check proves only its part.

**The end.**

- A submission ends the author call. Every submission counts, also a rejected one. A local job never counts.
- You end the session with an **unchanged resubmission**: submit the selected version's code again, with your final report. Run `check` after the last change of the report: an unchanged resubmission whose report breaks the form counts, and it does not end the session. GenDB publishes the selected version and the report that describes it. If your workspace holds another version, restore the selected version's files first (CURRENT FACTS, Step score).
- A limit also ends the session: the budget or the submission limit (LEDGER).
- Success does not end the session. Go on while the selected version has a cliff cell, or the code has a path that can be very slow on a valid database or parameter value, and you can fix it. Then go on while you can fix a weakness that a case shows. When you cannot, end the session, and say in the report why each open item stays open."#;
pub const EVAL_STEP_STORAGE: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

1. **Proof.** Each storage crate that you submit verifies whole against the fixed storage claim. The builder proves `represents` for the source columns of every valid database.
2. **Build.** Each storage builds over the prepared data.
3. **Coverage and budget.** Your storages together with the admitted storages that stay serving store every column of every table, and all of them stay within the storage budget.

**The first submission that passes ends the session.** GenDB admits its storages. A submission that GenDB refuses does not end the session: you may submit again, up to your submission limit (Limits). So compare the candidates before you submit.

**What your storage is measured by.** In this step, each query session must reach its own success, in two parts: first no cliff cell on the given database and on every case that counts (a cliff cell does not finish, or its time is above the larger of 1 s and 10 times its target), then fast (its code passes the success tests against DuckDB and Umbra on its cases and on the given database). Your storage and your cases make that possible.

**Check yourself before you submit.**

- `storage_build` gives the stored bytes and the build time of each candidate.
- A diagnostic query crate over your storages gives the times of a statement: `trial` with `statement`, and with `case` on a case that counts.
- A verified diagnostic query shows that your readers' specifications are strong enough to prove the fixed SQL claim.
- `storage_compile` is the proof check of the submission on the same crate content.

A limit also ends the session: the budget or the submission limit (LEDGER). A rejected submission counts. A local job never counts."#;
pub const EVAL_STEP_ENGINE: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

**Terms.** A **dataset** is the given data of one counted workload, or one case. A **cell** is one statement at the timing binding and one worker count on one dataset. A **baseline** is DuckDB or Umbra.

1. **Gate.** The crate freezes under the source rules. Verus checks the whole crate. New storages build within the storage policy and the budget. Every answer must agree with the saved answers, also on the variants of the templates.
2. **Measurement.** GenDB times the submission against the head in one window: on the given data, and on each case that **counts**. A case counts once `case_check` admits it (or after `case_add` for another session's case); you cannot retire it. A cell is **unfinished** when a query call fails or passes a limit (CURRENT FACTS, Cases). An unfinished cell counts as the call limit.
3. **Score.** On one dataset and at one worker count, the **ratio** is your total time over the faster baseline's total time. The value of a dataset is the sum of its ratios over the worker counts. G_given is the mean value of the given data of the counted workloads. G_cases is the mean value of the cases. G = G_given + G_cases. Lower is faster.
4. **Selection.** A submission becomes the head when it has fewer cliff cells; with more, never. A **cliff cell** does not finish, or its time is above the larger of 1 s and 10 times its target. With as many cliff cells, it becomes the head when it passes more of the success tests of item 5 in their race. With as many passed, it becomes the head when its G is lower beyond the noise, and never when its G is higher beyond the noise. Inside the noise the submission becomes the head: the newest version wins. So a fix that no case measures is kept. A ratio of G below 1 makes it the head without measuring the noise (CURRENT FACTS, Step score). Otherwise GenDB records it as an attempt, and the head stays.
5. **Success.** The step succeeds when the head has no cliff cell on the given data and on every case that counts (**no very bad test**), and passes all success tests at the end (**fast**). Each condition has one test per worker count:
   - **Cases.** It finished every case cell, and at that worker count its total time over all case cells is below the faster baseline's total.
   - **Given data.** The same test: it finished every cell, and at that worker count its total time over all given cells is below the faster baseline's total.

Nothing else decides success. When the step ends, GenDB times the head against the incumbent in one window and publishes the ratio: it is information (a head that replaced the incumbent has that window already). The weaknesses that your report leaves open do not decide either: GenDB publishes them with the result.

**Check yourself before you submit.**

- `trial` gives the times, the baseline's times and the ratios of the cells that you name: `templates` on the given data, `case` on a case that counts.
- `compile` is the gate's freeze and proof check on the same crate content. A scoped check proves only its part.
- A submission costs an evaluation (CURRENT FACTS, Scale). Put several verified changes in one submission.

**The end.**

- You end the step: submit the same code again (an **unchanged resubmission**) with your final report. Do this only to end the step. Run `check` after the last change of the report: an unchanged resubmission whose report breaks the form counts, and it does not end the step.
- The run's budget also ends the step.
- Success does not end the step. Go on while the head has a cliff cell, or the engine has a path that can be very slow on a valid database, supported query or parameter value, and you can fix it. Then go on while you can fix a weakness that a case shows. When you cannot, end the step, and say in the report why each open item stays open."#;
pub const EVAL_INIT_QUERY: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

1. **Gate.** Verus checks the whole crate against the fixed claim. Then the answers must agree with @ANSWER_SOURCE@ at every worker count. GenDB never selects a submission that fails.
2. **Measurement.** GenDB times the submission in every cell on the given database.
3. **Selection.** `score_ns` is the geometric mean of the cell times. GenDB selects the submission with the lowest `score_ns`: one submission for all cells. A slower or failed later submission never replaces it.
4. **Early stop.** When the selected submission is at least @BAR@ faster than the target in every cell, GenDB asks for no further submission.

**Check yourself before you submit.**

- `trial` gives your time, the target and the @BAR@ bar of every cell.
- `compile` is the gate's proof check on the same crate content. A scoped check proves only its part.
- When your verified trials reach the bar in every cell, submit. Do not polish further.

**The end.**

- A submission ends the author call. Every submission counts, also a rejected one. A local job never counts.
- The early stop ends the session. A limit also ends it: the budget or the submission limit (LEDGER).
- An unchanged resubmission ends the session when every cell meets the bar. While a cell is slower than the bar, the second unchanged resubmission in a row ends it."#;
pub const EVAL_INIT_STORAGE: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

1. **Proof.** Each storage crate that you submit verifies whole against the fixed storage claim. The builder proves `represents` for the source columns of every valid database.
2. **Build.** Each storage builds over the prepared data.
3. **Coverage and budget.** Your storages together store every column of every table, within the storage budget.

**The first submission that passes ends the session.** GenDB admits its storages. You get no later submission to improve them. So compare the candidates before you submit.

**Afterwards.** GenDB offers your storages to every query author of this workload. Query authors measure on them first. They may add storages built from yours, within the budget that is left.

**Check yourself before you submit.**

- `storage_build` gives the stored bytes and the build time of each candidate.
- A diagnostic query crate over your storages gives the times of a statement against its targets: `trial` with `statement`.
- A verified diagnostic query shows that your readers' specifications are strong enough to prove the fixed SQL claim.
- `storage_compile` is the proof check of the submission on the same crate content.

A limit also ends the session: the budget or the submission limit (LEDGER). A rejected submission counts. A local job never counts."#;
pub const EVAL_INIT_ENGINE: &str = r#"# How GenDB decides

Only GenDB's evaluation of a submission is official. A local job is a diagnostic.

1. **Gate.** The crate freezes under the source rules. Verus checks the whole crate. New storages build within the storage policy and the budget. Every answer must agree with the saved answers, also on the variants of the templates.
2. **Measurement.** GenDB times the submission against the head in one window, in every cell. A cell is **unfinished** when a query call fails or passes a limit (CURRENT FACTS, Score). An unfinished cell counts as the call limit.
3. **Score.** F is the number of finished cells. At one worker count, the **ratio** is your total time over the faster baseline's total time. G is the sum of the ratios over the worker counts. A ratio below 1 beats both baselines there.
4. **Selection.** A submission becomes the head when its F is larger, or when its F is equal and its G is smaller. Otherwise GenDB records it as an attempt, and the head stays.

**Check yourself before you submit.**

- `trial` gives the times, the baseline's times and the ratios of the cells that you name (`templates`).
- `profile` shows where the time of one cell goes.
- `compile` is the gate's freeze and proof check on the same crate content. A scoped check proves only its part.
- A submission costs an evaluation (CURRENT FACTS, Scale). Put several verified changes in one submission.

**The end.** Beating both baselines is not the end. The work goes on until the run's budget is used or the user stops the run."#;
pub const LIMITS: &str = r#"# Limits

Other sessions use this host. GenDB records every tool call.

1. Never weaken, assume or bypass the fixed claim.
2. Write only inside your workspace (`files.workspace`). Put scratch files in `verus-tmp/` there.
3. Read only your inputs: your workspace, the files of Where to read, the pinned toolchain and standard system tools. Do not search the whole filesystem.
4. Other GenDB runs, other libraries, the repository with its history, and GenDB's source are not inputs.
5. Do not change a crate while a job on that crate runs. Give a side experiment a folder and a manifest of its own.
6. Bound each long command: `timeout -k 10 <seconds> <command>`. A Bash call that reaches its own timeout is not stopped.
7. Signal only a process that you started. Never signal by name or pattern. Never signal a `gendb_local` job.
8. Read, search and edit files with the Read, Grep, Edit and Write tools. Use Bash to run programs. A Bash command waits while timed query calls run on the host: usually seconds.
9. Do not wait or poll for a job inside a Bash call. Use the `wait` tool.
10. Do not start inference or agents@OTHER_AGENTS@.@LIMITS_KIND@"#;
pub const LIMITS_ENGINE: &str = r#"
11. Engine code names no table and no column of the schema. It holds no constant of a training template.
12. No decision on the shape or the constants of a whole query: a planner rule fires on a local pattern, for any tables and columns.
13. Nothing outside your crate answers a query. The interpreter is allowed inside your proof.
14. Store each column one time. Beside it, store only indexes of one table, permutations and skip metadata (`storage-policy.md`)."#;
pub const LIMITS_POLICY: &str = r#"
11. Store each column one time. Beside it, store only indexes of one table, permutations and skip metadata (`storage-policy.md`)."#;
pub const WHERE_HEAD: &str = r#"# Where to read

Read a file when you start the activity, not before. A file without a path is in the folder of `files.author_contract`. `index.json` there maps every other input.

| When you | Read |
|---|---|"#;
pub const REF_CASES: &str = r#"# Cases: formats, the generator, the tools, size and disk

Purpose: how to make a case and put it in your session. Read it before you write a generator.

## The files of a case

A case is the folder `cases/<name>/` under `files.cases`. `<name>` has letters, digits, `_` and `-` only.

| File | Content |
|---|---|
| `case.json` | `{"format": "gendb.case.v1", "seed": N, "trial_bytes": N, "data_bytes": N, "note": {"weakness": "..", "where": ["file:line", ..], "why": ".."}}`. `data_bytes` is optional; its default is the size limit. |
| `generator/main.py`, or an executable `generator/main` | The generator. GenDB's Python runs `main.py`; it has duckdb and pyarrow. |
| `bindings.json` | `{"queries": {"<statement name>": [{"binding_id": "..", "arguments": [".."]}]}}` |

- The note says which weakness the case shows, where in the code, why such a database can occur, and why this size is enough.
- Each argument is inside its declared domain. Choose arguments that make sense on your data.
- GenDB copies only the folder of the case. Keep every file that the generator needs inside `generator/`.
- @CASE_STATEMENT_RULE@

## The generator

- Input, as environment variables: `GENDB_CASE_SEED`, `GENDB_CASE_DATA_BYTES` (the size to make), `GENDB_CASE_THREADS`, `GENDB_CASE_SCHEMA` (the path of the schema as SQL) and `GENDB_CASE_TABLES` (the path of the declared columns as JSON).
- Output: one Parquet file per table in `GENDB_CASE_OUT`, as `<table>.parquet` or `<table>/*.parquet`. Write every table of the schema.
- In Python: `import gendb_case`; `run = gendb_case.Run()` reads the input; `gendb_case.write_table(run, table, sql_or_arrow, connection)` writes one table with the declared types and nullability.
- The same source, seed and size must give the same data.
- GenDB runs the generator in a sandbox: no network, and it writes only in its run directory. It has no time limit.@CASE_ENGINE_SECTION@

## From a generator to a case that counts

In every tool, name a case by its folder path: `cases/<name>`.

1. `case_build` with `size: "trial"` runs the generator two times at `trial_bytes` and compares the outputs. Then it runs each binding one time in DuckDB on the trial data and shows its rows or its error. It refuses what `case_check` refuses at any size: an argument outside its domain, a binding that DuckDB refuses. A binding without rows is no refusal here: the trial data are small. Each case folder needs its own trial. A changed generator or seed needs a new trial. Run the trial again after you change `bindings.json`. A trial of at most 64 MiB (`trial_bytes`) waits for no timing on the host: it runs on one CPU.
2. `case_build` without `size` builds the case one time at the case size.
3. `case_check` checks the facts and times DuckDB and Umbra in each cell. Its answer first says the disk the check needs.
   - The facts: GenDB built the data; the schema; the size; each declared constraint; the statements; the bindings in their domains.
   - DuckDB must answer each binding within the call limit, and at least one binding with rows. A binding may have an empty answer.
   - A binding whose LIKE pattern is a text that ends in its escape character (`\` without ESCAPE) cannot be judged by the reference: such a binding is refused.
   - Umbra's time counts where it answers with DuckDB's row count. Where Umbra fails, crashes, does not finish or gives another row count, DuckDB's time is the target; the check shows which.
4. Read the baselines' times. A case shows little when every system answers at once, or when the baselines come near the call limit.
5. Admitted at the case size, the case **counts** at once: in the same job GenDB @CASE_ADD_MEANING@ A case that counts stays counted to the end of the session; you cannot retire it.

- To change a case that counts, edit `cases/<name>/` and run `case_build`, then `case_check`. Changed bindings: GenDB keeps the data and its DuckDB and Umbra stores, and times only the new bindings. A changed generator, seed or `data_bytes`: a new build beside it. The case counts as it was until the new check admits the change. The records keep the replaced build, with its last numbers.
- `case_add` is only for a case that another session made (below), and to prepare again a case of yours whose preparation failed.

Each build reports the generator's wall time, its peak memory, the output size, and the data profile of the case beside the given database's.

## Size and disk

- The data size of a case is the size of its rows as `|`-delimited text. The size of the given database is measured the same way.
- A case is at most as large as the size limit (CURRENT FACTS, Cases).
- All cases of the run together stay within the disk limit, with their prepared data and the baselines' stores. Each session has a share of it (CURRENT FACTS, Cases). Each file counts once, so the parts that a storage shares with the storage it extends count once.
- A case that counts keeps its capture: each value two times at the width of its type, about 2.6 to 3.3 times its data size. Its data adds about 0.2 times more (Parquet) until `case_release`.
- The storages that a version reads are built at every case it is timed on. GenDB's plain arrays add no bytes there. A designed storage adds its stored size on that case, about 0.5 to 2.5 times the case's data for one version's storages (it can be larger than on the given database). A storage that extends another adds only its own parts.
- A race times the head and the new version on every case you hold, so a version that reads a storage the head does not read needs that storage on each of your cases. Keep room in your share for the storages of your later versions.
- `case_check` keeps the case's DuckDB and Umbra stores while your share holds them beside its capture (about 1 to 2 times its data; the answer says when it cannot).
- `case_release` removes the data of a case, its kept stores and a staged rebuild. GenDB can build them again. A case that counts keeps counting.
- `case_retire` ends your use of a case that does not count (built, not admitted); GenDB removes its data when no other session counts it. A case that counts cannot be retired.@CASES_REBUILD@

## The cases of the run

A case belongs to the run, not to one session.

- CURRENT FACTS, Cases lists every case of the run: its note, its baselines' times and the sessions that count it.
- To add a case that another session made, give `case_add` the GenDB folder of that case as `case`. GenDB does not build it again.
- When a session ends, GenDB removes the prepared data of each case that no running session counts: its capture and the storages over it. The data and the records stay. `case_add` prepares the case again."#;
pub const CASE_ADD_STEP: &str = r#"puts the case into your score, prepares the data of the case for the code and times the @SELECTED@ on it, and the incumbent too when it is no longer the @SELECTED@ (for information: 1 warm + 1 hot call per cell; it decides nothing). It times each later submission on the case too. These timings stop a hot call at the larger of 10 s and the cell's cliff limit: the cell is then "above the cliff limit", a cliff cell."#;
pub const CASE_ADD_STORAGE: &str = r#"prepares the data of the case for your storages and your diagnostic query crates (`trial` and `profile` with `case` and `statement`)."#;
pub const CASE_RULE_QUERY: &str = r#"The statement of a case is the template of this session, under its statement name (CURRENT FACTS, Query). A case adds no query."#;
pub const CASE_RULE_STORAGE: &str = r#"The statements of a case are the templates of the workload. `bindings.json` has one entry per statement, under the names that CURRENT FACTS, Cases gives. A case adds no query."#;
pub const CASE_RULE_ENGINE: &str = r#"Without a `queries/` folder, the statements of a case are the templates of the workload. `bindings.json` names them."#;
pub const CASE_ENGINE_SECTION: &str = r#"

## Queries of your own

- A case may hold queries of its own in `queries/<name>.sql`: any statement that the engine supports. Such a case has exactly the statements in `queries/`.
- Copy the file of a template there to keep the template. A statement with the name of a template must be that template, unchanged.
- A query file declares its parameters in comment lines at its top: `-- $<n> <name> <type>`, with optional `min <value>` and `max <value>`.
- Each statement needs a binding whose `binding_id` is the run's timing binding (CURRENT FACTS, Score). GenDB times the statement at that binding."#;
pub const CASES_REBUILD: &str = r#"
- GenDB builds the storages over a case again when the storage of a version changes. This takes time and disk."#;
pub const REF_EVALUATION_STEP_QUERY: &str = r#"# Evaluation: every detail

Purpose: the exact rules behind the prompt's section How GenDB decides. Read it when a decision depends on a detail.

## The gate

- **Proof.** Verus checks the whole frozen crate with `--no-cheating` against the fixed final SQL claim. The frozen crate is the framework files and your `src/agent`. The claim covers every valid database, every allowed binding and every worker count.
- **Answers.** At every worker count, the compiled library of the same crate runs every benchmark binding on the given database. The comparison rules are in `validation.json`.
- GenDB records a submission that fails. It never selects it.

## The measurement

- GenDB times the submission against the selected version in one window. Both versions run each cell in fresh processes, one directly after the other, in alternating order.
- The cells: on the given database, every benchmark binding at every worker count; on each case that counts, every binding of the case at every worker count of the case cells (CURRENT FACTS, Cases).
- The time of a cell is the median of 3 hot query calls: a version makes 1 of them in its first process and 2 in its second, each process after 1 warm query call.@=CLIFF_CELL@
- The time of a query call is its wall time. The compile, the process start and the decoding of the result are not in it. On a case, the baselines' times have the same boundary: DuckDB's call ends when its result is complete in its own memory, and Umbra's time is its server's own time for the statement. Turning their results into Python values and the client's round trip are not in them.
- GenDB compares each answer with the saved answers. On a case, the saved answers are DuckDB's.
- The first query call that fails or passes the call limit ends its cell. The cell is then unfinished. GenDB stops a hot call earlier, at the larger of 10 s and the cell's cliff limit (the larger of 1 s and 10 times its target): the cell is then above the cliff limit. A first hot call above the cliff limit ends the cell too: its time is that call. Both are cliff cells. A warm call runs to the call limit: it maps the storage, and its time is in no cell time. A call that passes its limit while it reads storage from the disk (its pages were not in memory) does not end its cell: GenDB runs its process once more, and that outcome counts.

## The score and the noise

- The cliff cells of both versions are counted in their race, on the given database and on the cases that count.
- G_given, G_cases and G: the prompt, How GenDB decides. Each case has the same weight. The two parts of G have the same weight.
- The **noise interval** is measured only when it can decide: when a submission has as many cliff cells and passes as many success tests as the selected version, and its G over the selected version's G lies from 1 to an edge that depends on how many cases count (CURRENT FACTS, Step score). Below 1 the submission replaces the selected version, above the edge it does not ("decided without the noise"). From 1 to the edge GenDB times the selected version against itself in one window on the given database and on each case that counts, in that submission's evaluation. It uses that interval again while the selected version and your cases stay the same, and times only a case counted later.
- A submission replaces the selected version when it has fewer cliff cells. With as many cliff cells, it replaces it when it passes more success tests in their race (a count: no noise applies). LATEST FEEDBACK shows both versions' tests in that race, each with its target. With as many passed, it replaces it when its G over the selected version's G is below the noise interval of G, or inside it (the newest version wins); never above it.
- Times from different windows are never compared.

## What counts

- A rejected submission counts. An unchanged resubmission counts; GenDB does not measure it again. It ends the session only when its report keeps the form.
- A submission whose evaluation failed in the framework does not count. LATEST FEEDBACK says when a failure is the framework's.
- When an author call is interrupted before it submits, GenDB continues the same Claude session.
- The limits in LEDGER are maximums, not targets. "unset" means no limit. There is no limit on model turns."#;
pub const REF_EVALUATION_INIT_QUERY: &str = r#"# Evaluation: every detail

Purpose: the exact rules behind the prompt's section How GenDB decides. Read it when a decision depends on a detail.

## The gate

- **Proof.** Verus checks the whole frozen crate with `--no-cheating` against the fixed final SQL claim. The frozen crate is the framework files and your `src/agent`. The claim covers every valid database, every allowed binding and every worker count.
- **Answers.** The compiled library of the same crate runs on the given database at every worker count. What it is compared with, and how: `validation.json`.
- GenDB records a submission that fails. It never selects it.

## The measurement and the selection

- The time of a cell is the median of 3 hot query calls after 1 warm query call (`performance.json`).
- `score_ns` is the geometric mean of the cell times. Each cell has the same weight.
- GenDB selects one submission for all cells, never one per binding or per worker count. Times of different submissions never combine.
- After the last submission, GenDB serves the selected submission and measures it again in timing windows of its own.
- The targets are guidance from the user. They were not measured in the same window as your code.
- A failed submission, an unverified run or a local job never causes the early stop.

## What counts

- A rejected submission counts. An unchanged resubmission counts; GenDB does not evaluate it again.
- A submission whose evaluation failed in the framework does not count. LATEST FEEDBACK says when a failure is the framework's.
- When an author call is interrupted before it submits, GenDB continues the same Claude session.
- The limits in LEDGER are maximums, not targets. "unset" means no limit. There is no limit on model turns."#;
pub const REF_EVALUATION_STORAGE: &str = r#"# Evaluation: every detail

Purpose: the exact rules behind the prompt's section How GenDB decides. Read it when a decision depends on a detail.

- **Proof.** Each storage crate verifies whole with 0 errors (`--no-cheating`). A storage over source columns is checked against the storage entry (`fixed/storage_entry.rs`). A storage built from admitted storages is checked against the derived storage entry (`fixed/storage_entry_derived.rs`).
- **Lossless.** Each interface provides `lemma_represents_determines`: the parts determine the relations that they represent (`obligations.json` item `lossless`). The fixed `theorem_storage_lossless` of every storage crate calls it.
- **Build.** The stored library of each storage builds its asset over the prepared data with status Ok.@VALIDATION_STORAGE@
- **Coverage and budget.** GenDB checks that your storages together store every column of every table. It checks the budget at registration and at evaluation.
- GenDB admits each storage of the first passing submission as a new admitted version.
- A rejected submission counts. A submission whose evaluation failed in the framework does not count.
- When an author call is interrupted before it submits, GenDB continues the same Claude session."#;
pub const REF_EVALUATION_ENGINE: &str = r#"# Evaluation: every detail, and the line of versions

Purpose: the exact rules behind the prompt's section How GenDB decides. Read it when a decision depends on a detail.

## One line of versions

- Each version builds on the head. The parent of a submission is the head. An accepted submission becomes the new head.
- Only admitted versions count. Work that you did not submit is in no version. A later session starts from the head.

## The evaluation of a submission

Every step must pass, in this order:

1. **Freeze.** The manifest, the storage uses, the coverage of every column, the source rules (no `static` items, the rules of the engine line) and the storage composition.
2. **Proof.** Verus on the whole crate with `--no-cheating`, 0 errors.
3. **Storages.** GenDB builds the new storages and checks the storage policy and the budget (`storage.md`).
4. **Timing and decision.** @TIMING_DECISION@
5. **Variants.** Every variant runs at the first scale of the ladder, one query call at 64 workers, for its answer only. Every answer must agree.
6. **Admission.** The submission becomes the next version `vNNN`, with its folder and its node in the version tree. It is the new head.

- A wrong answer refuses the submission. GenDB flags it for review.
- A failure of the framework is not yours. GenDB evaluates that submission again.

## The measurement

- Both versions run each cell in fresh processes, one directly after the other, in alternating order, in one window.
- The time of a cell is the median of 3 hot query calls: a version makes 1 of them in its first process and 2 in its second, each process after 1 warm query call.@CLIFF_CELL_ENGINE@
- GenDB compares each answer with the saved answers. On a case, the saved answers are DuckDB's.
- Every query call ends at the call limit and at the memory limit (CURRENT FACTS). Such a query call leaves its cell unfinished. The limits protect the shared host; they are not goals.
- Times from different windows are never compared.@NOISE_ENGINE@

## The final evaluation

The final evaluation is separate. It times the version alone, at every visible binding, with the variants and a profile. It runs only for the final numbers, never for a submission.

## Variants

A variant is a frozen rewrite of a template that keeps its meaning exactly. Its kinds: `always_true_conjunct`, `between_expansion`, `commuted_comparisons`, `conjunct_permutation`, `from_permutation`, `wrapped_tables`. The final evaluation also times the variants against their templates and reports the ratios, with no threshold. A large ratio is a reason for review.

## When a session ends

- A session ends only at an evaluation: when you asked for it, or when the provider compacted your context@NEXT_SCALE_REF@.
- The work then continues in a fresh session. Nothing else ends a session: there is no turn limit and no time limit.
- Between sessions the run may pause for a review."#;
pub const NOISE_ENGINE: &str = r#"
- The **noise interval** is measured only when it can decide: when a submission has as many cliff cells and passes as many success tests as the head, and its G over the head's G lies from 1 to an edge that depends on how many cases count (CURRENT FACTS, Step score). Below 1 the submission becomes the head, above the edge it does not ("decided without the noise"). From 1 to the edge GenDB times the head against itself in one window on the given data and on each case, in that submission's evaluation. It uses that interval again while the head and your cases stay the same, and times only a case counted later.
- A submission becomes the head when it has fewer cliff cells. With as many cliff cells, it becomes the head when it passes more success tests in their race (a count: no noise applies). With as many passed, it becomes the head when its G over the head's G is below the noise interval of G, or inside it (the newest version wins); never above it."#;
pub const CLIFF_CELL: &str = r#" A cell whose first hot call is above its cliff limit takes that 1 hot call: no further call runs."#;
pub const REF_REPORT_FORM: &str = r#"# The report, the notes and the submission

Purpose: the forms of what you hand in. Read it before you write one of them.

## The report

Keep the report in `files.weakness_report`. @REPORT_READERS@ GenDB checks only its form. It publishes the report as you wrote it.

`{"format": "gendb.weakness_report.v3", "weaknesses": [{"weakness": "..", "where": ["file:line", ..], "why": "..", "cases": ["<case name>", ..], "status": "fixed" | "open" | "blocked" | "beyond_cases"}], "coverage": [{"freedom": "..", "given": "..", "decision": "attacked" | "cannot_change_cost" | "not_attacked", "cases": ["<case name>", ..], "reason": ".."}], "properties": [{"property": "..", "where": ["file:line", ..], "found": "..", "absent": "..", "cases": ["<case name>", ..]}]}`

**`weaknesses`**: one entry for each weakness that you found.

| Field | Content |
|---|---|
| `weakness` | What is weak, in your words. |
| `where` | The files and lines of the code that you submit. Name a contract file in `why`. |
| `why` | Why such a database or binding can occur, and what makes the code slow there. |
| `cases` | The cases that show it. |
| `status` | `fixed`: the version that you submit handles it. `open`: it remains, and a case shows it. `blocked`: it remains; a case could show it, but a limit of this run stopped the case (`why` says which). `beyond_cases`: it remains, and only a database larger than the size limit could show it; `why` says why. |

An entry is `fixed` only for the code that you submit with this report.

Structure belongs in this list too. Ask of the pieces of the code: "should these change together?" Name what makes the next change hard. A weakness of structure has no case: leave `cases` empty; its status is `fixed` or `open`.

**`coverage`**: the record of your analysis (Method). One entry for each freedom that you judged relevant.

| Field | Content |
|---|---|
| `freedom` | What the schema leaves open, and where. |
| `given` | What the given database does with it. |
| `decision` | `attacked`: `cases` names the cases that move it. `cannot_change_cost`: it cannot change the work of this SQL or the cost of this code; `reason` says why. `not_attacked`: it could matter, and no case moves it; `reason` says why. |

**`properties`**: every property of the data that the code uses. List every such property, also the ones that the incumbent already used. The list may be empty only when the code uses none.

| Field | Content |
|---|---|
| `property` | What the code uses, in general words. |
| `where` | The files and lines of the code that you submit. |
| `found` | How the code proves or checks it on the data. |
| `absent` | What the code does when the property is absent or a model fits badly, and what that costs. |
| `cases` | The cases that measure that path. Empty when none; then say why in `absent`. |

- Each name in `cases` is a case that you built or that counts.
- The report never decides the step. An honest `open` or `not_attacked` costs you nothing. A freedom that you leave out is missing from the published record."#;
pub const REF_NOTES_TEMPLATE: &str = r#"## The notes

Keep `files.notes` (`NOTES.md`) current: about one page. Replace old content. The notes are hints for the next author call; GenDB's facts are the authority.

Put in the notes:

- the design, and why;
- what you tried and what helped, with measured numbers;
- ideas that you did not try;
- proof difficulties and their solutions;
- facts about the tools and the toolchain that you learnt from an error, so that the next author call does not repeat the error.

## The submission

The submission is the structured result of the author call: `{candidate_manifest, rationale, data_access_analysis}`. The harness enforces its schema.

- `candidate_manifest`: the path of your `@MANIFEST@`, relative to the workspace or absolute inside it. The `candidate` argument of the tools follows the same rule.
- `rationale`: a short text.
- `data_access_analysis`: a short text. @ANALYSIS@"#;
pub const REF_NOTES_ENGINE: &str = r#"## The notebook

`NOTES.md` (`files.notes`) is the memory of the line of versions. Keep these headings: `## Direction`, `## Design`, `## Tried`, `## Ideas`, `## Proof notes`, `## Tool facts`. `Direction` says what you work on now. `Tried` has each idea with its measured numbers. `Tool facts` has what you learnt from an error. Keep it current and short. Replace stale content. GenDB copies it into every version and attempt folder.

`FINDINGS.md` is GenDB's log: after each evaluation, the change, its measured effect against its parent, and your `findings`. Read it. Never write it.

## The submission

The submission is the structured result `{candidate_manifest, rationale, data_access_analysis}`. The harness enforces its schema.

- `candidate_manifest`: the path of your `verus-engine.json`, relative to the workspace or absolute inside it. The `candidate` argument of the tools follows the same rule.
- `rationale`: the changes, and the query classes that each change speeds up.
- `data_access_analysis`: how the engine reads its storages.
- The manifest may also set `direction` (one line on what this session works on), `findings` (short measured lessons for the findings log) and `next_session` (`continue` by default, or `fresh`). Its schema: `task.json`.
- Each part of a storage that you add has a `data_policy.why` that names its general use."#;
pub const REF_WORK: &str = r#"# How to work: proofs, checks, reuse, parallelism, readable code

Purpose: working practice that saves cost. Read the part that you need.

## Measure first, prove later

- Proofs are the most expensive part. Do not write proofs for a design that can be too slow.
- An unverified run (`verification: "not_run"`) compiles the same crate without the proofs and runs it on the real data, with the same answer comparison.
- An unverified build and a verified build of the same source can differ in time. Compare designs within one kind of build. Confirm the final numbers with a verified `trial`.@WORK_KIND@
- `profile` shows where the time of a query call goes. To time one part inside a task or a serial part, run that part two times in an experiment copy and compare with the base. A run with a wrong answer reports no times.
- Frozen files are read-only: copy them with `cp -r --no-preserve=mode`.
- A clock read or a log call inside the crate needs `external_body`, which every job refuses. Keep such instrumentation in scratch builds of your own.

## Proofs

- Split a proof into small lemmas. Give each lemma one narrow purpose: one row-evaluation step, one loop-invariant step, one merge step.
- While you iterate, verify one module or one function (`toolchain.json` `scoped_verify`, through the script `files.direct_verus`). Run `check` one time first: it writes the framework files into the crate.
- A scoped check does not check the manifest or the callers of a changed contract. The whole-crate check does.
- On an rlimit failure, profile the proof (`toolchain.json` `direct_profiling`). The profile shows which definitions are expanded too often.
- Then hide those definitions (`#[verifier::opaque]` or `hide`, revealed only where needed), add one-step unfold lemmas, or split the proof. Raise `rlimit` last: it hides the cause and makes every later check slower.
- Look an item up before you read a framework file: `index.json` `commands.api_lookup`, grep in your crate, and the vstd sources (`files.vstd`).

## Checks

- GenDB keeps the result of each proof check and compile by the exact content of the crate. The same content is never run again; such a result says `reused`.
- Repeat a check that passed only after a real change, to diagnose a failure, or to settle a check that is still open.
- Do not try other solver seeds. Do not run a proof that passed again to measure its margin.

## Reuse

- The search index (`files.search_index`) lists all admitted code, proofs and general modules: the name, a one-line description and the specification of each item. It can be empty for your kind of code.
- Copy a module or adapt it. Nothing is composed automatically, and Verus checks everything again in your crate.
- Call the public helper lemmas of `link/**` and `bridge/**`. Do not copy them.
- A piece that is naturally general may go in its own module under @COMMON_DIR@. Its specification names no query constant and no single layout. Its header is a one-line description (`//! <description>`). GenDB indexes it at admission for later authors.

## Parallelism

@WORK_PARALLEL@

## Readable code

People and later authors read admitted sources. Use meaningful names. Give each function one purpose. State the units (rows, bytes, days, scales). Give each module a short header that explains its layout and invariants. Explain each proof step that is not obvious."#;
pub const WORK_PARALLEL_POOL: &str = r#"- The worker count of a cell is the most tasks that run at one time in the query call; the calling thread is one of the workers and runs tasks too. Use fewer, or a serial path, where that is faster.
- `fork_join` takes any number of tasks. Many small tasks balance uneven work: one long task among many short ones limits its `fork_join`. `profile` shows the longest task of each `fork_join`.
- A task may allocate its own memory. What a task may do, and how tasks get and return data: `parallel.json`."#;
pub const WORK_PARALLEL_THREADS: &str = r#"- The worker count of a cell is the maximum number of threads that the query call may use. Use fewer threads, or a serial path, where that is faster.
- What a task may do, and how tasks get and return data: `parallel.json`."#;
pub const WORK_FLAT: &str = r#"
- Each structure that speeds up a lookup is built inside the query call. Weigh its build time against what it saves, at each worker count."#;
pub const WORK_DESIGNED: &str = r#"
- A fast path may rely on a layout fact that the storage contract states. Put a verified general path behind it."#;
pub const WORK_STORAGE: &str = r#"
- `storage_build` with `verification: "not_run"` builds a candidate layout without its proofs.
- Diagnostic queries of the statements over a candidate show its read cost and its query time (`task.json` `diagnostic_query`).
- The facts of the source data (`data.json` `source_facts`) describe the given database only."#;
pub const WORK_ENGINE: &str = r#"
- Profile the templates that you work on (`profile`): where their time goes decides the next change.
- Time only what a change can affect (`trial` with `templates`). The evaluation times every cell.
- Look across the templates for what they share: operators, join shapes and keys, predicates, subquery shapes, grouping and sorting, data types. A general technique speeds up many templates at one time. Rank your work by its total gain over all templates and worker counts.

## Freedom

You decide everything: the architecture, the algorithms, the data layout, the parallelism and the proofs. Try bold ideas from research papers, from other systems, and of your own. A large redesign is welcome: keep a general path behind your fast paths, so that every version answers every supported query. A slower or refused submission costs only its evaluation: GenDB keeps the head and records the attempt.

## Sub-agents

- You may start sub-agents with the `Agent` tool, at most 5 at a time, when the work splits into independent parts.
- You stay the lead. Give each sub-agent one part, files of its own and a clear specification. No two sub-agents change the same file.
- A good task ends with a verified, measured gain that can go into the next submission.
- Start sub-agents in the foreground: several `Agent` calls in one message run in parallel, and you wait for all of them. A background sub-agent ends your turn early.
- Tell each sub-agent the Limits of your prompt. Its tool calls are part of this session's record and cost.
- Then integrate the parts, verify the whole crate, measure and submit."#;
pub const REF_HOST: &str = r#"# Host and processes

Purpose: how to run and stop long commands on the shared host. Read it before you start a command that can run long.

1. **Run a command in the foreground when you need its result.** A Bash call that ends inside its timeout returns after its command and every process that the command started have ended.
2. **A Bash call that reaches its timeout is not stopped.** It goes on as a background task, with every process that it started. So bound a long command: `timeout -k 10 <seconds> <command>`. A child that calls `setsid` leaves the group that `timeout` signals.
3. **A long job and other work at one time:** a job's call answers when the job ends, or answers that it runs: at once when it waits behind another timing (for the host's timing slot, or, as a build or load, for the timing that runs), else after 15 s. Then go on with other work: edit, run commands, send other jobs; `wait` returns its answer (item 8). `case_build`, `case_check`, `case_add`, `verify`, `compile`, `trial` and `profile` run beside your other jobs, also beside a job on the same crate. Jobs on one case start in the order sent: trials and profiles on it run beside each other and beside the timing of `case_check` or `case_add`; a job that changes the case (`case_build`, `case_release`, `case_retire`, `case_check` and `case_add` before their timing) runs alone on it. The other jobs, and the preparation of a `case_add`, run one at a time, in the order sent. Wait for each job that you started before you submit: GenDB evaluates only after every job has ended, and you see no answer that you did not wait for.
4. **To start a long command in a process group of its own:** `setsid <command> > <log> 2>&1 & echo $! > <run>.pgid`. The recorded number is its PID and its group. Show it with `ps -o pid,etime,args -g $(cat <run>.pgid)`. Stop it and its children with `kill -TERM -- -$(cat <run>.pgid)`.
5. **Each Bash call has a process group of its own:** `$GENDB_BASH_CALL_GROUP` inside the call. `kill -TERM -- -<group>` stops a call that went on in the background. For a group that you did not record, read your process tree: `pstree -p -a $GENDB_AUTHOR_PROVIDER_PID`.
6. **Never kill by executable name, command pattern or user** (`pkill`, `killall`, `pgrep -f ... | xargs kill`).
7. **Do not start a run in the background and then poll its log for a completion text.** The poll cannot see that the process ended.
8. **The `wait` tool** returns the result of a job by its `job_name` when the job ends, or of several jobs in `job_names` when the first of them ends; after `wait_seconds` it returns what each job does now and where it waits.
9. **The timing slot.** Two timings never run at the same time on the host. A timed job waits for the slot; its result says how long it waited and how long it held the slot. Your Bash commands wait only for timed query calls: those that run when they start, and those that asked first. GenDB's builds, Verus runs and case loads wait for the one timing that runs when they start, never for the timings that wait after it; a timing whose turn comes waits for the builds and loads that run then. A job that waits says what it waits for, who holds it and since when.
10. **Scratch builds and benchmarks of your own** load the host. Keep them short, and do not run them while a timed job of yours runs.
11. **Do not write in `/tmp` or in your home directory.** Do not hash or fingerprint a whole dataset.
12. **Do not change `coredump_filter`.** GenDB sets it so that a crash dump holds no memory contents."#;
pub const REF_STORAGE_QUERY: &str = r#"# Storage for a query session: the budget, and how to add a storage

Purpose: what your query may read, and how to add a storage. Read it before you think of a new storage.

## What your query reads

- Admitted storages: the shared storages of the workload, and the others in `storages.json`. Each entry has the interface, the readers, the contract and the measured size.
- New storages that you add with the storage tools.
- What your proofs know about the data comes from the contracts: `represents`, the readers' specifications, `layout` and `data_policy`. @DATA_KNOWLEDGE@

## Decide in this order

1. @FIRST_STORAGE_STEP@
2. Then decide if a new storage is worth its space for this query. Nothing is prescribed, and no gain is promised.

## The storage budget

- All served storage together stays within the budget. CURRENT FACTS, Storage shows the bytes used and the bytes left.
- Other sessions share the budget while you work. Each number is a snapshot, not a reservation.
- GenDB enforces the budget when a storage is registered and when a submission is evaluated.
- Each storage tool result has `storage_budget_now`. `catalog` reads the library and the budget again. Check what is left before you prove a large new storage.
- A storage that you add is shared: later queries may use it.

## How to add a storage

- A new storage has a name of its own, a builder, a representation relation `represents` and readers. GenDB verifies it and builds it like the storages of the workload.
- A new storage is built from admitted storages, never from the source data. Its `verus-storage.json` sets `built_from`: the admitted storages that its builder reads.
- `extends` is optional. It names one source storage. The new storage keeps the parts of that source unchanged and adds its new parts after them.
- The builder reads its sources only through their readers and stored-parts extents. It proves that the new parts represent the same database. The fixed claim is the derived storage entry (`fixed/storage_entry_derived.rs`).
- In the manifest, you may omit `modules`. `data_policy` has one entry `{part, table, kind, columns, why}` for each part (`storage-policy.md`).
- Explain your choice briefly in the manifest's `layout.choice`.
- GenDB never registers or admits a storage from an unverified build."#;
pub const REF_STORAGE_AUTHOR: &str = r#"# Storage for the storage author: what you write, and what GenDB checks

Purpose: the parts of a storage, the manifest and the design aims in detail. Read it before you design a layout.

## What is fixed, and what is yours

- **Fixed.** GenDB writes these again at each job: the storage entry, the declaration and every framework file.
- **Yours.** In each storage crate: `src/stores/<name>/interface/**`, `src/builder/**`, and a folder for general modules: `src/builder/common/` for builder code, `src/stores/<name>/interface/common/` for reader code.
- **You choose** every intermediate specification, lemma and proof.
- **The manifest.** You may omit `modules`: GenDB derives them from the files. `data_policy` has one entry `{part, table, kind, columns, why}` for each part (`storage-policy.md`).
- Explain your choice briefly in each manifest's `layout.choice`.

## The design aims in detail

- **Aim for a design close to the best for the whole workload.** The trade-off is stored size, build time, read and decode cost, and query time. You decide the layout and the weighting.
- **Complete lossless storage.** Give the columns that the workload uses a layout for fast execution. Compress the other columns for space. The serving storages together (yours, and the admitted ones that stay serving) are proved lossless and counted in the budget, so the source data can be deleted afterwards.
- **Space.** The budget counts the storage that is served, not the source files. Query authors can use the space that you leave free.
- **Usable contracts.** A contract that says only "these are the values" makes your sort order and your indexes unusable for a proof.
- **Let the builder measure** what it needs on the data that it gets. A property that the builder checks and stores can guard a fast path.

## The storage budget

- CURRENT FACTS, Storage shows the bytes used and the bytes left. `catalog` reads them again.
- Other sessions may admit storages while you work. Each number is a snapshot, not a reservation.
- GenDB never registers or admits a storage from an unverified build."#;
pub const REF_STORAGE_POLICY: &str = r#"# Storage policy: physical_only

Store each table's data **once**, and optimize the physical organization of that one copy freely. Beside it, keep only metadata over it: own-table key indexes, permutations, skip metadata and layout offsets. Do not store a second copy of any column, query computation or cross-table correspondences before the measured call. Verus does not check this classification; your declarations and published sources are reviewed.

**Allowed**
- **One copy of each table's rows (base payload)** in any column layout, partitioning, sorting or clustering. Every row is kept. Lossless encodings and compression. One copy may span several parts (for example codes, dictionary and offsets of a text column, or disjoint partitions).
- **Co-clustering:** a table's row order may follow another table's order (for example the rows of a child table clustered by the key of the parent table it references), provided nothing cross-table is stored: keys used only to choose the order are not stored, and a query that relies on two tables lining up checks their keys at run time.
- **Indexes of one table:** its own key values to its own row positions or ranges. The key values may repeat values of the stored copy; an index carries no other column's values.
- **Permutations:** row positions only, into the one copy, giving another sort order.
- **Skip metadata** computed from one table's own rows or blocks: min/max zone maps, Bloom filters (including trigram Bloom filters for LIKE), statistics.
- **Run offsets and row counts that describe a layout**, even when the layout's groups match a query's GROUP BY: a sorted, run-length-encoded layout gives group sizes for free, as in column stores. Queries must still read and combine the actual values.
- Readers over all of these. All of it counts against the storage budget and is reported openly in `data_policy`. Rule of thumb: techniques already standard in academia and industry are allowed, as long as each table's data is stored once.

**Not allowed**
- A second copy of any column's values, full or partial, in any order or encoding, in the same or another storage (for example a re-sorted copy of a table): keep another order as a permutation.
- Covering indexes: an index carrying copies of columns other than its keys.
- Stored query-derived values (expression results such as `price*(1-discount)`), or tables holding only a predicate's matching rows.
- Materialized joins or denormalized rows: another table's values copied beside a row, or join results.
- Cross-table row locators, even position-only: join indexes, row-match maps, or another table's keys, row positions or match ranges.
- Precomputed EXISTS / NOT EXISTS / IN flags or other subquery answers.
- Stored aggregates of values: group or block sums, prefix sums, aggregate value bounds (such as revenue bounds), cubes. (Run offsets and row counts of the layout itself are allowed, above.)
- Cached answers, or any state kept across measured calls.

**Boundary.** Each column's values are stored once across the serving storage; every other stored entry is an index key with its own row positions, a row position, or metadata over one table's own rows. Filtering, joins, sorting, aggregation and temporary structures happen inside each measured call and are timed. When a structure is uncertain, choose the conservative form and say why in `data_policy`.

**Declaration.** Every storage manifest declares `data_policy` for each part: `{part, table, kind, columns, why}`. `kind` is `base_payload` (part of the one copy of `columns`; every part of a multi-part encoding lists the column), `index_keys` (`columns` are the keys), `permutation`, `own_skip_metadata` or `layout_offsets_counts`; `columns` are stored columns of `table`, required for `base_payload` and `index_keys`. A storage without a declaration is refused (`storage_policy_declaration_missing`), as is an old kind `own_source_values`/`own_index` (`storage_policy_declaration_revision`). A column that is already `base_payload` of another serving storage is refused (`storage_payload_duplicate`) before every build (unverified diagnostic builds included), at evaluation and at registration, and so is a query whose storage uses would add a second copy (an older version of a storage pinned beside its current version); parts an extension inherits through `extends` are its source's and are not declared again. Admitted storages registered before this rule are not offered (`storage_policy_revision_superseded`); a package the user's review excluded is refused (`storage_policy_excluded`)."#;
pub const REF_ENGINE: &str = r#"# The engine: what is fixed, and the rules of the engine line

Purpose: the claim, the supported queries, what you own, and each rule that the freeze checks. Read it before the first change, and when a freeze refuses a file.

## What is fixed

- **The claim** (`final-claim.json`; `fixed/engine_entry.rs`). For every supported query and every database bound to the stored parts under the declared constraints, the answer is an outcome that the SQL meaning allows. Allowed outcomes: allowed rows (any tie order, any tie choice at a LIMIT boundary), the exact SQL error, or `Capacity` only outside `capacity_domain`. Under the trusted assumptions, every query call ends with such an outcome.
- **The supported queries.** Every query with `wf_ordered(schema_spec(), q)`: the whole SQLSpec fragment over this schema, nested to any depth, with correlated subqueries. The entry decides this with the verified `check_ordered` before your code runs. You cannot narrow it.
- **Before your code,** the entry also returns `Refused` (a worker count outside 1..=64), `Malformed` (AST bytes that do not decode) and `ParamRefused` (a query that is not well typed).
- **The one signature that you implement** is `crate::agent::engine` (`obligations.json` `engine`). It gets the stored parts of every storage that the engine reads (`Stores`), the query, the worker count and the parallel dispatch. Its ensures must imply `answer_meets(old(stores)@, view_ordered(*q), r)`.
- **Fixed files.** The entry, its claim and statuses, the AST codec and every framework file (`task.json` `fixed_files`). GenDB writes them again at each job.
- **Every version is verified whole,** with `--no-cheating`. The source scanner refuses `assume`, `admit`, `external_body` and the like (`rules.json`).

## The rules of the engine line

GenDB checks them at freeze and again at admission (`rules.json` `engine_rules`). "Gating" means: a breach refuses the submission.

1. **No schema names in engine code** (`schema_name`, gating). Engine code works for any schema. It applies to your `agent/` files and to the interface and builder files of every storage that you add.
   - No column name of the schema as an identifier, as a `_`-separated segment of an identifier, or inside a string, byte string or char literal.
   - No table name of the schema inside such a literal, or after `stores::` or `stores.`.
   - Comments are not scanned. Other table-name words in identifiers are reported, not refused.
   - Schema knowledge enters as data: `schema_exec()`, the generated access by table id and column id (`crate::flat_tables`; `crate::sources_flat` in a storage builder), and storage declarations.
2. **No template constants** (`template_constant`, gating). Your `agent/` files hold no text or date constant of a training template's SQL. They hold no table of AST fragments with fixed table or column indices (`ast_fragment_table`).
3. **No template dispatch** (review). No decision on the shape or the constants of a whole query, no tuning table per query, no rule keyed to literal values. A planner rule fires on a local pattern, for any tables and columns that meet its stated facts. Fusing a chain such as scan, filter and aggregate is fine. Cost constants are global.
4. **No state between query calls** (gating). No `static` items. Every query call starts from the stored parts.
5. **Variants** (gating). Each frozen rewrite of a template must return the saved answers of its template (`evaluation.md`).
6. **State your reasons.** The `rationale` of each submission names the query classes that each change speeds up."#;
pub const REF_ENGINE_STORAGE: &str = r#"# Storage for the engine: the plain storage, the budget, and data facts

Purpose: what the engine reads, and the rules for a storage change. Read it before you think of a new storage. How to write one: `storage-authoring.md`. What a storage may hold: `storage-policy.md`.

## The plain storage

- Version 0 reads one generated flat storage per table (`storages.json`): every column of the table one time, in table order.
- `crate::flat_tables` reads any table by table id and column id. GenDB generates it with your crate, and Verus checks it with your crate. `column_slice` gives rows `lo..hi` of one column as stored, without a copy. Every item: `storage-authoring.md`.

## Uses

- `verus-engine.json` names the storages that the engine reads. Together they store every column of every table (`engine_storage_coverage_incomplete`).
- GenDB copies their interfaces into your crate as `stores/<name>/interface/**`.

## Adding a storage

- You may add storages built from admitted storages (`built_from`). With `extends`, a storage keeps the parts of one source and adds parts after them.
- GenDB refuses a storage built from source columns (`storage_not_built_from_admitted`).
- The builder is verified. GenDB builds the asset from the sources' assets.
- Give a storage a name without a table name. Write its builder and its interface over its declaration and the generated access: the rule on schema names covers them.
- One copy of each column across the storages that a version reads. A new layout of a column takes the place of the storage that holds the column now.
- At each new scale GenDB builds your storages again with the same verified builders. So storage work carries to every scale.

## The storage budget

GenDB decides it at the evaluation of each submission and again at admission (`files.budget_rule`).

- A version that reads only the plain storage is allowed as it is, at every scale.
- A version with a storage change must keep its served storage at or below the original data size of the scale. The served storage is every part file of the storages that it reads, counted one time. The original data size is the size of the raw generator text.
- The plain storage is larger than the original size (CURRENT FACTS, Storage). So a storage change must first compress or encode the data below the original size. Only the space that this saves can hold indexes and skip metadata.

## Data and query design together

Layout, sort order, encodings and compression can store the data in much less space than the plain storage. Operators can work on the encoded data directly.

## Data facts as checked flags

- The engine is proved for every bound database.
- A fact that holds only for this data (key density, sortedness, clustering) must be a stored flag. A storage builder checks the flag, and `represents` states its meaning.
- The flag guards a fast path at run time. The general path stays behind it.
- What you know about the data comes from the storages' contracts and from the data facts (`files.data`)."#;
pub const REF_INTERPRETER: &str = r#"# The verified interpreter as a fallback

Purpose: how to let the interpreter answer what your operators do not cover yet, and what that costs. Read it when you plan which queries your own code answers.

The verified interpreter of the SQL specification is part of your crate (`exec/**`). Call it inside your proof. It keeps every version complete while your operators cover more queries. Nothing outside your crate may answer a query.

- **A whole statement:** `exec_ordered` over a database that `crate::flat_tables::materialize_database` builds from the stored parts. Version 0 is exactly this (`files.versions_records`/v000/code). Its proof is the interpreter's theorem and the uniqueness of the bound database (`lemma_flat_database_unique`).
- **One operator:** the interpreter's operator functions over rows that you computed: `exec_filter`, `exec_project`, `exec_group_by`, `exec_aggregate`, `exec_left_join` (`exec::relational::{ops, group}`), and the expression path `exec_expr`.
- These functions read a database only for subqueries inside conditions. The locality lemma (`lemma_query_local`, `engine_link`) lets you materialize only the tables that a subquery reads.

**Its costs.**

- Every query call materializes every table that it reads, and copies each value.
- FROM lists and inner joins become materialized cross products.
- AND and OR evaluate both sides.
- Every subquery runs again for every outer row, also an uncorrelated one.
- GROUP BY and the top-level sort are quadratic.
- It uses one thread.

Alone, it finishes only small single-table work at scale. The profile of version 0 shows where its time goes."#;
pub const REF_ENGINE_DESIGN: &str = r#"# Engine design: the planner, the side conditions of rewrites, and known options

Purpose: what makes a rewrite sound under the exact SQL meaning, and a map of known design options. Read it when you design the planner, an operator or a rewrite.

## Planner and operators

A planner with operators suits a verified engine.

- The planner turns the AST into a physical plan by local rules. One generic equivalence lemma, with its side conditions, justifies each rule.
- Each physical operator is proved to refine the meaning of its plan node. Each scan is proved against the `represents` of its storage.
- Heuristic choices need no proof: the access path, the join order, the join algorithm. Only the rewrites need proofs.

## Side conditions of rewrites

The exact meaning of SQLSpec decides which rewrites are sound.

- **H1, strict evaluation and the first error.** AND and OR evaluate both sides. Filter and Project report the first error in canonical row order. A plan that skips rows, or evaluates an expression on other rows, needs the expression total there: it never errs, and it stays in the machine domain. A plan that only reorders rows needs its possible errors uniform or total.
- **H2, representatives.** GROUP BY and DISTINCT keep the key of the first member. MIN, MAX and DISTINCT aggregates pick among SQL-equal values. Equal numerics of different display scales are different outputs. Order independence needs scale-exact keys and arguments.
- **H3, capacity.** A plan may not need a machine intermediate wider than the canonical evaluation's.
- **H4, correlation.** A subquery sees the outer row. Evaluating it one time needs context independence. Decorrelation needs equality-correlation lemmas with column-shift bookkeeping.
- **H5, row order.** Order is observable only through H1, H2 and the top-level LIMIT. `ordered_ok` allows any tie order.

The engine toolkit (`engine_link/**` in your crate) holds generic lemmas for these conditions: bag equality, locality, totality classes, congruence, decorrelation, column maps, joins, keys, top-k. `files.toolkit` indexes each module with its header and items. Use them, or write your own.

## Known options

This map is information only. Use any option, combine them, or do something else.

- **Architecture:** vectorized interpretation over typed column chunks; push-based pipelines; morsel-driven parallelism; operator fusion of scan, filter and aggregate; specialized operator variants chosen at plan time.
- **Rewrites:** predicate pushdown; projection pruning; constant folding; join reordering; decorrelation and unnesting of EXISTS, IN and scalar subqueries; semi-join reduction; early or partial aggregation; common subexpressions.
- **Cost estimation:** heuristics; stored statistics (min/max, distinct-count sketches, histograms, sampling); learned models.
- **Joins:** hash (with radix partitioning); sort-merge; index nested loop over own-table key indexes; direct-mapped join on dense keys guarded by a checked flag; semi and anti joins; Bloom filters passed sideways.
- **Aggregation:** hash; dense array; sort-based; streaming over clustered input; per-thread partial states with merge.
- **Sorting:** radix sort; merge sort; top-k heaps; sorting on codes.
- **Storage** (built from the plain storage, one copy, within the budget): sort order and clustering; partitioning; dictionary, frame-of-reference, bit-packing and run-length encodings; operating on codes; zone maps and other skip metadata; own-table key indexes; permutations.
- **Parallelism:** morsels over storage blocks (`fork_join`); partitioned build and probe; parallel merge.
- **Proof patterns:** H1 to H5 and the toolkit; permutation witnesses; a general path behind each fast path."#;
pub const TOOL_DESC_CHECK: &str = r#"Freeze the crate of a manifest and check its form: the manifest, the storage uses, the source rules. In the step it also reads the form of your report, as GenDB reads it at a submission. Writes the framework files into the crate. No Verus. Run it one time before the first direct Verus run. Seconds."#;
pub const TOOL_LEAD_CHECK: &str = r#"check: ok | refused: <reason, and what to do>
framework files written: <n>; agent files: <n>, all declared in the manifest
record: <path>"#;
pub const TOOL_DESC_VERIFY: &str = r#"`check`, then Verus's check of the whole crate without proofs (types, modes, lifetimes: a compile error comes back in seconds, with no wait for the host), then one Verus run. Without `modules`: the whole crate, the same proof check as the gate. With `modules`: only those modules, for iterating; it does not prove the crate. The result for unchanged content is reused."#;
pub const TOOL_LEAD_VERIFY: &str = r#"verify (<whole crate | modules: ..>): <n> verified, <n> errors; <seconds> s<; reused>
<first error: file:line, the Verus message>
record: <path>"#;
pub const TOOL_DESC_COMPILE: &str = r#"`check`, then the same check without proofs, then the whole-crate verify-and-compile that the evaluation of a submission runs. Pass = the gate's proof check passes for this exact content. The result for unchanged content is reused."#;
pub const TOOL_LEAD_COMPILE: &str = r#"compile: verified <n>, errors <n>; library built; <seconds> s<; reused>
crate content: <short id> (a submission of this content passes the proof check)
record: <path>"#;
pub const TOOL_DESC_TRIAL: &str = r#"Time the code and compare its answers. Default: every benchmark binding at every worker count on the given database, 1 warm and 1 hot query call per cell: this can take minutes of the host's one timing slot, which every timing waits for. `workers` and `arguments` select cells (both: one cell); `hot_calls: 3` gives a median with a spread; `case: "cases/<name>"` runs the cells of a case that counts, at the case cells' worker counts (CURRENT FACTS, Cases). `against: "<other manifest>"` races that version with this one, cell by cell, in one window. `verification: "not_run"` skips the proofs (a diagnostic of the design, never a proof). A wrong answer reports no times."#;
pub const TOOL_LEAD_TRIAL: &str = r#"trial <job_name>: <verified | UNVERIFIED> crate <short id>; <given database | case cases/<name>>
Time <s> s: queued ..., waited for the host ..., ...
binding workers  median_ms  min..max_ms  target_ms  ratio  answer
<v0>    <1>      <..>       <..>         <..>       <..>   <agrees | DIFFERS | unfinished: reason>
geometric mean of the ratios: <..> at 1 worker, <..> at 32, <..> at 64
record: <path> (`result.real_data.cells[]` has every field)"#;
pub const TOOL_DESC_PROFILE: &str = r#"One cell in detail: 1 warm and 1 measured query call at one `workers` count and one binding. Reports the wall time, the CPU time of the process and of the calling thread, the row ranges of the tasks, and per `fork_join` call its tasks, wall time, task time (sum and longest) and the serial time before it. Use it to see where the time goes and how the work spreads over the threads. Accepts `case` and `verification` as `trial` does."#;
pub const TOOL_LEAD_PROFILE: &str = r#"profile <job_name>: <verified | UNVERIFIED>; <data>, binding <..>, <n> workers
Time <s> s: queued ..., waited for the host ..., ...
Timing slot: held <s> s (...); of it, its timed calls <s> s.
Measured call <ms> (target <ms>, ratio <..>); warm call <ms>; answer <..>.
Call  Wall ms  User CPU ms  System CPU ms  Calling thread CPU ms   (warm, measured)
Tasks: <n> given to `fork_join`, <n> of them ended; ranges shown: ..
Calling thread CPU over the measured call's wall time: <%> (..)
Fork_join  Serial before ms  Tasks  Wall ms  Task sum ms  Longest task ms  First start ms  Threads  Busy   (one row each, in order)
Call <ms>: calling thread alone <ms> (<%>, of which <ms> after the last `fork_join`), in <n> `fork_join` calls <ms> (busy <..>).
record: <path>"#;
pub const TOOL_DESC_CATALOG: &str = r#"Read the library again: the admitted storages with their sizes, and the storage budget. Writes `storages.json` and `storage-budget.json` again. Use it before you prove a large new storage; the numbers are a snapshot."#;
pub const TOOL_LEAD_CATALOG: &str = r#"catalog: <n> storages; budget <bytes>, used <bytes>, left <bytes> (a snapshot)
files written again: storages.json, storage-budget.json"#;
pub const TOOL_DESC_CASE_BUILD: &str = r#"Run the generator of a case in GenDB's sandbox. `case` is the folder path `cases/<name>`. `size: "trial"` runs it two times at `trial_bytes`, compares the outputs, and runs each binding one time in DuckDB on the trial data: do this first for each case folder, and again after each change of the generator, the seed or the bindings. Without `size` it builds the case one time at the case size. Reports the generator's time, memory and output size, the data profile of the case, and at the trial size each binding's rows or error. A case that counts changes only by a rebuild under its name: changed bindings are staged at once on the same data (no generator run); a changed generator, seed or data_bytes is built beside it. It counts as it was until `case_check` admits the rebuild."#;
pub const TOOL_LEAD_CASE_BUILD: &str = r#"case_build cases/<name> (<trial | case size>): <built | refused: reason, and what to do>
generator: <s> s, peak memory <GB>, output <GB>; data size <GB> of at most <GB><; trial: the two runs are identical>
disk for all cases: <GB> used of <GB>
bindings on the trial data: <statement> <binding>: <n rows | refused by DuckDB: error | no answer within the call limit>; <warnings>
data profile against the given database: <the rows that differ most>
next: <case_build without size | case_check>"#;
pub const TOOL_DESC_CASE_CHECK: &str = r#"Check a built case on facts and time the baselines on it: the schema, the size, each declared constraint, the bindings in their domains, and DuckDB's and Umbra's times in every cell. Nothing judges if the case is likely. Admitted, the case counts at once: GenDB prepares its data and times the selected version on it in the same job; it cannot be retired. A change of only its bindings later loads nothing again and times only the new bindings. Minutes at full size."#;
pub const TOOL_LEAD_CASE_CHECK: &str = r#"case_check cases/<name>: <admitted | refused: the first refusal, and what to do> (<s> s)
binding workers  duckdb_ms  umbra_ms  target_ms  rows
<..>
<a warning when every target is very small, or when a target is near the call limit>
disk before the check: <the stores' and the capture's estimate, and your session's room>
stores: <kept | removed: why>
replaced: <the replaced build, kept as <name>~<n>>
counted: <the case_add lines: per cell the target and each timed version>"#;
pub const TOOL_DESC_CASE_ADD: &str = r#"Add a case that another session made (its GenDB folder), or prepare again a case of yours whose preparation failed. Your own case counts at `case_check`. GenDB prepares its data for the code and, in a session with a timed score, puts it into your score and times the selected version on it, and the incumbent for information when it is no longer selected (1 warm + 1 hot call per cell). From then on `trial` and `profile` take it as `case`, and each submission is timed on it. Slow when the selected version does not finish its cells."#;
pub const TOOL_LEAD_CASE_ADD: &str = r#"case_add cases/<name>: added; <n> cases count (<s> s) | counted_not_prepared — <why>
binding workers  target_ms  incumbent_ms  selected_ms  ratio of the selected version
<..>   (unfinished = no answer within the call limit; (1 hot) = the time of one hot call: its first hot call was above the cliff limit, or a version timed for information; above the cliff limit (> <s> s) = a hot call stopped at the larger of 10 s and the cliff limit)
cliff cells: <version> <n> of <m>, ..
calls per cell: <version>: <calls per cell>
noise on this case: <measured, or when GenDB measures it>
disk for all cases: <GB> used of <GB>"#;
pub const TOOL_DESC_CASE_RELEASE: &str = r#"Remove the data of a case, its kept DuckDB and Umbra stores and a staged rebuild, to free disk. `reason` is required. GenDB can build them again. A case that counts keeps counting and keeps its prepared data."#;
pub const TOOL_LEAD_CASE_RELEASE: &str = r#"case_release cases/<name>: freed <GB>; disk for all cases: <GB> used of <GB>"#;
pub const TOOL_DESC_CASE_RETIRE: &str = r#"End your use of a case that does not count (built, not admitted by `case_check`). A case that counts cannot be retired (`case_counted`): change it by a rebuild under its name. `reason` is required. When no session counts the case, GenDB removes its data, its prepared data and its stores, and keeps its generator, its note and its records."#;
pub const TOOL_LEAD_CASE_RETIRE: &str = r#"case_retire cases/<name>: retired; freed <GB>; disk for all cases: <GB> used of <GB>"#;
pub const TOOL_DESC_WAIT: &str = r#"Wait for a job by its `job_name`, or for several by `job_names`, without a Bash call. Returns as soon as one ends, with the result of each ended job and a status line for each other; after `wait_seconds`, the status lines only: what each job does now and where it waits. Use it when a job's own tool call answered that the job runs."#;
pub const TOOL_LEAD_WAIT: &str = r#"wait <job_name>: <the result of the job> | <not yet sent to GenDB | sent and not started yet | still running> after <s> s of waiting. Now: <what it does now; where it waits: the lock, who holds it and for how long, and the requests before it>
Not ended yet: <one such line for each other job of `job_names`>"#;
pub const TOOL_DESC_STORAGE_CHECK: &str = r#"Freeze a storage crate and check its form: the manifest, `built_from`, the `data_policy` of every part, the source rules, the storage policy. No Verus. Seconds."#;
pub const TOOL_LEAD_STORAGE_CHECK: &str = r#"storage_check <name>: ok | refused: <code>: <reason, and what to do>"#;
pub const TOOL_DESC_STORAGE_VERIFY: &str = r#"`storage_check`, then one Verus run on the whole storage crate against the fixed storage claim. The result for unchanged content is reused."#;
pub const TOOL_LEAD_STORAGE_VERIFY: &str = r#"storage_verify <name>: <n> verified, <n> errors; <seconds> s<; reused>
<first error: file:line, the Verus message>"#;
pub const TOOL_DESC_STORAGE_COMPILE: &str = r#"`storage_check`, then the whole-crate verify-and-compile that the evaluation of a submission runs for a storage."#;
pub const TOOL_LEAD_STORAGE_COMPILE: &str = r#"storage_compile <name>: verified <n>, errors <n>; library built; <seconds> s<; reused>"#;
pub const TOOL_DESC_STORAGE_BUILD: &str = r#"Build the asset of a storage over the prepared data, or over a case with `case`. Reports the stored bytes, the canonical column bytes and the build time. `verification: "not_run"` builds without the proofs, to compare layouts; such a storage is never registered."#;
pub const TOOL_LEAD_STORAGE_BUILD: &str = r#"storage_build <name>: <built | refused: code: reason>; <verified | UNVERIFIED>
stored <bytes> (<ratio> of the canonical column bytes); build <s> s
storage budget now: used <bytes>, left <bytes>"#;
pub const TOOL_DESC_STORAGE_REGISTER: &str = r#"Register a verified, built storage in the library, so that a query manifest can name it. GenDB enforces the storage budget and the storage policy here."#;
pub const TOOL_LEAD_STORAGE_REGISTER: &str = r#"storage_register <name>: registered as <package id> | refused: <code>: <reason, and what to do>
storage budget now: used <bytes>, left <bytes>"#;
pub const MSG_CASE_NOT_FOUND: &str = r#"missing_input: no case at `<argument>`. Name a case by its folder path in your workspace: `cases/<name>`. Your case folders: <list>."#;
pub const MSG_CASE_TRIAL_REQUIRED: &str = r#"refusal: case_trial_required: `cases/<name>` has no trial of this generator source and seed. Run `case_build` with `size: "trial"` for this case folder, then build again. Each case folder needs its own trial, also when two cases share a generator."#;
pub const MSG_AGENT_FILE_NOT_DECLARED: &str = r#"refusal: `<manifest>` does not declare these files of `src/agent/`: <files>. Add one entry for each to `modules`: `{"file": "<path under src/agent>", "role": "<entry | reader | kernel | helper>", "items": ["<item>", ..]}`. The form: `files.manifest_example`."#;
pub const MSG_DECLARED_MODULE_MISSING: &str = r#"missing_input: `<manifest>` declares the module `<file>`, and `src/agent/<file>` does not exist. Remove its entry from `modules`, or restore the file."#;
pub const MSG_DECLARED_ITEM_MISSING: &str = r#"refusal: `<manifest>` declares the item `<item>` in `<file>`, and Verus checked no such function. Remove it from `items` of that module, or restore the function. A scoped check does not find this."#;
pub const MSG_SOURCE_REJECTED: &str = r#"compile_error: the compiler rejected the source before any proof ran: <first error, file:line>. This is not a rule breach. Fix the source."#;
pub const MSG_ANSWER_DIFFERS: &str = r#"execution_failure: answer_differs at binding <b>, <n> workers: <the first differing row, expected and returned>. A run with a wrong answer reports no times. To time one part of the code, keep the answer correct: run that part two times and compare with the base (`work.md`)."#;
pub const MSG_DIRECT_VERUS_NO_CRATE: &str = r#"direct-verus: `<crate>/src/lib.rs` does not exist. Run the `check` tool on your manifest one time: it writes the framework files into the crate. Then run this script again, with the absolute crate path `<files.crate>`."#;
pub const MSG_CRATE_CHANGED_DURING_JOB: &str = r#"warning: files of `<crate>` changed while this job froze it. The result is for the content `<short id>`, which may hold a part of your change. Do not change a crate while a job on it runs: use a side folder with a manifest of its own."#;
pub const MSG_DISK_LIMIT: &str = r#"refusal: case_disk_limit: this needs <GB> and <GB> of <GB> are free for <whose> cases. The largest cases that you built: <list>. `case_release` frees a case's data and kept stores; `case_retire` frees a case that does not count; a case that counts keeps its capture and the storages built at it until the session ends. Or build new cases with a smaller `data_bytes`."#;
pub const MSG_SUBMISSION_UNCHANGED: &str = r#"This submission has the same code as submission <n>. GenDB did not measure it again. It ended the session. <report>"#;
pub const MSG_SUBMISSION_UNCHANGED_SELECTED: &str = r#"Its report is the published report."#;
pub const MSG_SUBMISSION_UNCHANGED_OTHER: &str = r#"Submission <n> is not the selected version. GenDB publishes the selected version's report, and this report appears as later findings."#;
pub const REF_NOTES_HEAD: &str = r#"# The notes and the submission

Purpose: the forms of what you hand in. Read it before you write one of them."#;

/// The part `name`, if there is one.
pub fn part(name: &str) -> Option<&'static str> {
    Some(match name {
        r#"JOB_STEP_QUERY"# => JOB_STEP_QUERY,
        r#"EARLIER_WORK"# => EARLIER_WORK,
        r#"STORAGE_LINE_FLAT"# => STORAGE_LINE_FLAT,
        r#"STORAGE_LINE_DESIGNED"# => STORAGE_LINE_DESIGNED,
        r#"HANDOVER_CALLS"# => HANDOVER_CALLS,
        r#"JOB_STEP_STORAGE"# => JOB_STEP_STORAGE,
        r#"JOB_STEP_ENGINE"# => JOB_STEP_ENGINE,
        r#"HANDOVER_ENGINE"# => HANDOVER_ENGINE,
        r#"JOB_INIT_QUERY"# => JOB_INIT_QUERY,
        r#"JOB_INIT_STORAGE"# => JOB_INIT_STORAGE,
        r#"JOB_INIT_ENGINE"# => JOB_INIT_ENGINE,
        r#"GOAL_ROBUST"# => GOAL_ROBUST,
        r#"ROBUST_PARTS_QUERY"# => ROBUST_PARTS_QUERY,
        r#"ROBUST_PARTS_ENGINE"# => ROBUST_PARTS_ENGINE,
        r#"NO_TRICKS"# => NO_TRICKS,
        r#"GOAL_STEP"# => GOAL_STEP,
        r#"GOAL_CASES"# => GOAL_CASES,
        r#"GOAL_STORAGE_SUBJECT"# => GOAL_STORAGE_SUBJECT,
        r#"GOAL_INIT_QUERY"# => GOAL_INIT_QUERY,
        r#"GOAL_INIT_STORAGE"# => GOAL_INIT_STORAGE,
        r#"GOAL_INIT_ENGINE"# => GOAL_INIT_ENGINE,
        r#"METHOD"# => METHOD,
        r#"METHOD_APPROVED_TEMPLATE"# => METHOD_APPROVED_TEMPLATE,
        r#"METHOD_APPROVED_ENGINE"# => METHOD_APPROVED_ENGINE,
        r#"METHOD_APPROVED_STORAGE"# => METHOD_APPROVED_STORAGE,
        r#"EVAL_STEP_QUERY"# => EVAL_STEP_QUERY,
        r#"EVAL_STEP_STORAGE"# => EVAL_STEP_STORAGE,
        r#"EVAL_STEP_ENGINE"# => EVAL_STEP_ENGINE,
        r#"EVAL_INIT_QUERY"# => EVAL_INIT_QUERY,
        r#"EVAL_INIT_STORAGE"# => EVAL_INIT_STORAGE,
        r#"EVAL_INIT_ENGINE"# => EVAL_INIT_ENGINE,
        r#"LIMITS"# => LIMITS,
        r#"LIMITS_ENGINE"# => LIMITS_ENGINE,
        r#"LIMITS_POLICY"# => LIMITS_POLICY,
        r#"WHERE_HEAD"# => WHERE_HEAD,
        r#"REF_CASES"# => REF_CASES,
        r#"CASE_ADD_STEP"# => CASE_ADD_STEP,
        r#"CASE_ADD_STORAGE"# => CASE_ADD_STORAGE,
        r#"CASE_RULE_QUERY"# => CASE_RULE_QUERY,
        r#"CASE_RULE_STORAGE"# => CASE_RULE_STORAGE,
        r#"CASE_RULE_ENGINE"# => CASE_RULE_ENGINE,
        r#"CASE_ENGINE_SECTION"# => CASE_ENGINE_SECTION,
        r#"CASES_REBUILD"# => CASES_REBUILD,
        r#"REF_EVALUATION_STEP_QUERY"# => REF_EVALUATION_STEP_QUERY,
        r#"REF_EVALUATION_INIT_QUERY"# => REF_EVALUATION_INIT_QUERY,
        r#"REF_EVALUATION_STORAGE"# => REF_EVALUATION_STORAGE,
        r#"REF_EVALUATION_ENGINE"# => REF_EVALUATION_ENGINE,
        r#"NOISE_ENGINE"# => NOISE_ENGINE,
        r#"CLIFF_CELL"# => CLIFF_CELL,
        r#"REF_REPORT_FORM"# => REF_REPORT_FORM,
        r#"REF_NOTES_TEMPLATE"# => REF_NOTES_TEMPLATE,
        r#"REF_NOTES_ENGINE"# => REF_NOTES_ENGINE,
        r#"REF_WORK"# => REF_WORK,
        r#"WORK_PARALLEL_POOL"# => WORK_PARALLEL_POOL,
        r#"WORK_PARALLEL_THREADS"# => WORK_PARALLEL_THREADS,
        r#"WORK_FLAT"# => WORK_FLAT,
        r#"WORK_DESIGNED"# => WORK_DESIGNED,
        r#"WORK_STORAGE"# => WORK_STORAGE,
        r#"WORK_ENGINE"# => WORK_ENGINE,
        r#"REF_HOST"# => REF_HOST,
        r#"REF_STORAGE_QUERY"# => REF_STORAGE_QUERY,
        r#"REF_STORAGE_AUTHOR"# => REF_STORAGE_AUTHOR,
        r#"REF_STORAGE_POLICY"# => REF_STORAGE_POLICY,
        r#"REF_ENGINE"# => REF_ENGINE,
        r#"REF_ENGINE_STORAGE"# => REF_ENGINE_STORAGE,
        r#"REF_INTERPRETER"# => REF_INTERPRETER,
        r#"REF_ENGINE_DESIGN"# => REF_ENGINE_DESIGN,
        r#"TOOL_DESC_CHECK"# => TOOL_DESC_CHECK,
        r#"TOOL_LEAD_CHECK"# => TOOL_LEAD_CHECK,
        r#"TOOL_DESC_VERIFY"# => TOOL_DESC_VERIFY,
        r#"TOOL_LEAD_VERIFY"# => TOOL_LEAD_VERIFY,
        r#"TOOL_DESC_COMPILE"# => TOOL_DESC_COMPILE,
        r#"TOOL_LEAD_COMPILE"# => TOOL_LEAD_COMPILE,
        r#"TOOL_DESC_TRIAL"# => TOOL_DESC_TRIAL,
        r#"TOOL_LEAD_TRIAL"# => TOOL_LEAD_TRIAL,
        r#"TOOL_DESC_PROFILE"# => TOOL_DESC_PROFILE,
        r#"TOOL_LEAD_PROFILE"# => TOOL_LEAD_PROFILE,
        r#"TOOL_DESC_CATALOG"# => TOOL_DESC_CATALOG,
        r#"TOOL_LEAD_CATALOG"# => TOOL_LEAD_CATALOG,
        r#"TOOL_DESC_CASE_BUILD"# => TOOL_DESC_CASE_BUILD,
        r#"TOOL_LEAD_CASE_BUILD"# => TOOL_LEAD_CASE_BUILD,
        r#"TOOL_DESC_CASE_CHECK"# => TOOL_DESC_CASE_CHECK,
        r#"TOOL_LEAD_CASE_CHECK"# => TOOL_LEAD_CASE_CHECK,
        r#"TOOL_DESC_CASE_ADD"# => TOOL_DESC_CASE_ADD,
        r#"TOOL_LEAD_CASE_ADD"# => TOOL_LEAD_CASE_ADD,
        r#"TOOL_DESC_CASE_RELEASE"# => TOOL_DESC_CASE_RELEASE,
        r#"TOOL_LEAD_CASE_RELEASE"# => TOOL_LEAD_CASE_RELEASE,
        r#"TOOL_DESC_CASE_RETIRE"# => TOOL_DESC_CASE_RETIRE,
        r#"TOOL_LEAD_CASE_RETIRE"# => TOOL_LEAD_CASE_RETIRE,
        r#"TOOL_DESC_WAIT"# => TOOL_DESC_WAIT,
        r#"TOOL_LEAD_WAIT"# => TOOL_LEAD_WAIT,
        r#"TOOL_DESC_STORAGE_CHECK"# => TOOL_DESC_STORAGE_CHECK,
        r#"TOOL_LEAD_STORAGE_CHECK"# => TOOL_LEAD_STORAGE_CHECK,
        r#"TOOL_DESC_STORAGE_VERIFY"# => TOOL_DESC_STORAGE_VERIFY,
        r#"TOOL_LEAD_STORAGE_VERIFY"# => TOOL_LEAD_STORAGE_VERIFY,
        r#"TOOL_DESC_STORAGE_COMPILE"# => TOOL_DESC_STORAGE_COMPILE,
        r#"TOOL_LEAD_STORAGE_COMPILE"# => TOOL_LEAD_STORAGE_COMPILE,
        r#"TOOL_DESC_STORAGE_BUILD"# => TOOL_DESC_STORAGE_BUILD,
        r#"TOOL_LEAD_STORAGE_BUILD"# => TOOL_LEAD_STORAGE_BUILD,
        r#"TOOL_DESC_STORAGE_REGISTER"# => TOOL_DESC_STORAGE_REGISTER,
        r#"TOOL_LEAD_STORAGE_REGISTER"# => TOOL_LEAD_STORAGE_REGISTER,
        r#"MSG_CASE_NOT_FOUND"# => MSG_CASE_NOT_FOUND,
        r#"MSG_CASE_TRIAL_REQUIRED"# => MSG_CASE_TRIAL_REQUIRED,
        r#"MSG_AGENT_FILE_NOT_DECLARED"# => MSG_AGENT_FILE_NOT_DECLARED,
        r#"MSG_DECLARED_MODULE_MISSING"# => MSG_DECLARED_MODULE_MISSING,
        r#"MSG_DECLARED_ITEM_MISSING"# => MSG_DECLARED_ITEM_MISSING,
        r#"MSG_SOURCE_REJECTED"# => MSG_SOURCE_REJECTED,
        r#"MSG_ANSWER_DIFFERS"# => MSG_ANSWER_DIFFERS,
        r#"MSG_DIRECT_VERUS_NO_CRATE"# => MSG_DIRECT_VERUS_NO_CRATE,
        r#"MSG_CRATE_CHANGED_DURING_JOB"# => MSG_CRATE_CHANGED_DURING_JOB,
        r#"MSG_DISK_LIMIT"# => MSG_DISK_LIMIT,
        r#"MSG_SUBMISSION_UNCHANGED"# => MSG_SUBMISSION_UNCHANGED,
        r#"MSG_SUBMISSION_UNCHANGED_SELECTED"# => MSG_SUBMISSION_UNCHANGED_SELECTED,
        r#"MSG_SUBMISSION_UNCHANGED_OTHER"# => MSG_SUBMISSION_UNCHANGED_OTHER,
        r#"REF_NOTES_HEAD"# => REF_NOTES_HEAD,
        _ => return None,
    })
}
