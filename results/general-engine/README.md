# General engine

One verified engine answers every supported SQL query over any schema. The schema and the query are inputs: the engine gets each statement when it is called. The same code is verified for three schemas: TPC-H, SEC-EDGAR and the check workload [`anyschema`](../../benchmarks/anyschema/README.md). It has no code for one workload. GenDB-V synthesized it in [engine mode](../../GUIDE.md#engine-mode), on TPC-H and SEC-EDGAR.

## The storage plan

One storage code stores every table of any schema ([`storages/colpack/`](storages/colpack/)). A workload can add a small storage plan. A plan is data only: integer widths, text encodings and the key columns that get a key index, like index and encoding choices in a database. The builder checks each choice against the data and skips a choice that does not apply. The engine reads the layout of each column from the store, so the engine code is the same for every plan.

A workload without a plan uses the default plan ([`default_plan.rs`](storages/colpack/default_plan.rs)): the declared widths, every text column as a sorted dictionary, and no key index. SEC-EDGAR and `anyschema` use it. TPC-H has its own plan ([`plans/tpch/colpack.rs`](plans/tpch/colpack.rs)):

- `narrow: true`: a NOT NULL `bigint` or `numeric` column uses 32 bits when every value fits.
- `text: 1`: a NOT NULL text column with at most 256 distinct values is a small dictionary with one-byte codes; every other text column is plain text.
- `tables`: `nation` and `region` keep their declared widths and plain text.
- `key_indexes`: key indexes on the first key columns of `lineitem` (3), `orders` (2) and `partsupp` (2), and on the key of `customer`, `part` and `supplier`. A key index gives the rows of each key value.
- `columns`: `o_clerk` is a sorted dictionary with integer codes.

A workload gets the plan in `plans/<name>/`, where `<name>` is the `name` in its `gendb.toml` (TPC-H: `tpch`).

## Results

Each template at binding `v0`, with 1, 32 and 64 workers. Each cell is the median of 3 hot calls after 1 warm call. The total is the sum over the templates. DuckDB and Umbra are the [TPC-H](../tpch-sf100/duckdb-umbra-baselines/README.md) and [SEC-EDGAR](../sec-edgar-sf3/duckdb-umbra-baselines/README.md) baselines of this repository.

| Total, 1 / 32 / 64 workers (s) | GenDB-V engine | DuckDB 1.5.6 | Umbra |
|---|---:|---:|---:|
| TPC-H SF100, 22 templates | 93.645 / 8.352 / 7.392 | 375.456 / 21.566 / 16.353 | 165.849 / 9.987 / 11.647 |
| SEC-EDGAR SF3, 6 templates | 5.568 / 0.708 / 0.657 | 27.926 / 1.830 / 1.593 | 11.411 / 0.772 / 1.131 |

| Speedup of the engine, 1 / 32 / 64 workers | vs DuckDB | vs Umbra |
|---|---:|---:|
| TPC-H SF100 | 4.01 / 2.58 / 2.21 | 1.77 / 1.20 / 1.58 |
| SEC-EDGAR SF3 | 5.02 / 2.59 / 2.42 | 2.05 / 1.09 / 1.72 |

The templates are the queries in [`benchmarks/tpc-h`](../../benchmarks/tpc-h/README.md) and [`benchmarks/sec-edgar`](../../benchmarks/sec-edgar/README.md). The time of every template is in [`times.json`](times.json).

## What is proved

Verus checks the engine crate of each workload whole, with 0 errors: 6,978 verified items for TPC-H, SEC-EDGAR and `anyschema` each. The claim and the trusted base are in [What is proved, and what is trusted](../../GUIDE.md#what-is-proved-and-what-is-trusted). On `anyschema`, every answer agrees with DuckDB: its 31 templates at both bindings, with 1 and 64 workers (124 of 124 calls).

## Start a run from it

This folder is an exported engine: an engine run can start from it, on any schema. GenDB-V builds the storage for the run's data, verifies the whole engine crate again with Verus and checks its answers against DuckDB. The engine is then version 0 of the run. No agent is called.

An example with `anyschema`, from the repository root. Write the settings file `start.toml`:

```toml
mode = "engine"
budget_usd = "100"                      # the limit of the agents' calls if the run goes on
storage_budget_bytes = 100000           # the data of anyschema is 40 KB: room for the storage's layout parts
start_from = "results/general-engine"   # relative to this file
```

```sh
W=$HOME/anyschema-engine                                                        # a new folder for the run
gendb run benchmarks/anyschema --config start.toml --until preflight --out $W   # free: the data, DuckDB, the storage, version 0
gendb serve-engine benchmarks/anyschema --out $W                                # every template at every binding on version 0
```

Without `--until`, the run goes on: the agents improve the engine from version 0 (paid).

## Files

| Path | Content |
|---|---|
| [`engine/`](engine/) | The engine: its code and proofs. Inside the code its module is named `agent`, the name GenDB-V gives to synthesized code. |
| [`storages/colpack/`](storages/colpack/) | The storage: the builder, the interface (the `represents` relation and the readers), the default plan and the layout (`verus-family.json`) |
| [`workloads/default/`](workloads/default/) | The module that opens the stored tables of any schema for the engine |
| [`plans/tpch/colpack.rs`](plans/tpch/colpack.rs) | The TPC-H storage plan |
| [`manifest.json`](manifest.json) | The engine's modules, its compiler options and its storage |
| [`times.json`](times.json) | Per workload, template and worker count: the time of the engine, DuckDB and Umbra (ms) |

## Map of the engine

The engine's files by topic, in reading order. The entry is [`engine/mod.rs`](engine/mod.rs): top-k over groups first, else the fast path, else the verified interpreter. Each folder's `mod.rs` names its files and subfolders.

The folders are layers. From the lowest: `support`, `values`, `storage_access`, `relations`, `expressions`, `planning`, `filters`, the operators (`joins`, `aggregation`, `subqueries`), `execution`. A file uses its own folder and the layers below it, and the operators use each other in that order, with two exceptions, both recursion: an operator evaluates a nested query (a subquery, a derived table, an input of a join) through the recursive entry of `execution/query_evaluator.rs`, and a FROM block (`joins/from_block.rs`, and the one scanned by `aggregation/eager_aggregation.rs`) plans or evaluates its conjuncts with subqueries through `subqueries`. `storage_access/base_tables.rs` opens the stored tables through the workload module.

### [`execution/`](engine/execution/)

Statement execution: the query evaluator (the dispatcher, also the recursive entry of the operators for nested queries), ORDER BY and LIMIT, top-k over groups, the interpreter fallback.

| File | Content |
|---|---|
| [`query_evaluator.rs`](engine/execution/query_evaluator.rs) | Evaluates a statement body bottom-up into materialized relations, choosing a fast operator for each node; None means fall back. Its `eval_q`, `eval_src`, `eval_block_q`, `eval_leaves` and `block_rows` are the recursive entry of the operators. |
| [`order_by_limit.rs`](engine/execution/order_by_limit.rs) | ORDER BY, OFFSET and LIMIT: a merge sort or top-k selection of row indices with a proved comparator. |
| [`top_k_groups.rs`](engine/execution/top_k_groups.rs) | ORDER BY ... LIMIT over GROUP BY results: the first groups are chosen before their other columns are built. |
| [`interpreter_fallback.rs`](engine/execution/interpreter_fallback.rs) | The general path: SQLSpec's verified interpreter over only the tables the statement reads. |

### [`subqueries/`](engine/subqueries/)

Subqueries: planning and evaluating conjuncts with subqueries, and the special plan kinds. Batched answers are in `batched`.

| File | Content |
|---|---|
| [`subquery_plans.rs`](engine/subqueries/subquery_plans.rs) | Plans for conjuncts with subqueries (constants, IN sets, decorrelated lookups, lazy index scans) and their evaluator `ev_conj`. |
| [`in_subquery_sets.rs`](engine/subqueries/in_subquery_sets.rs) | The value set of an uncorrelated IN (SELECT column ...) read straight from the typed column. |
| [`derived_table_reuse.rs`](engine/subqueries/derived_table_reuse.rs) | An uncorrelated MIN/MAX subquery over a derived table the block already holds (a CTE read twice). |
| [`single_input_subqueries.rs`](engine/subqueries/single_input_subqueries.rs) | A subquery conjunct that reads one input filters that input before the joins. |
| [`memoized_subqueries.rs`](engine/subqueries/memoized_subqueries.rs) | A correlated scalar subquery evaluated once per group of rows with equal outer values. |
| [`indexed_correlated_aggregates.rs`](engine/subqueries/indexed_correlated_aggregates.rs) | A correlated scalar aggregate: the inner block evaluated once, indexed by key, aggregated per outer key. |
| [`semi_join_reduction.rs`](engine/subqueries/semi_join_reduction.rs) | The inner block of a correlated aggregate restricted to the outer keys present (semi-join reduction). |

### [`subqueries/batched/`](engine/subqueries/batched/)

Subquery conjuncts answered for many tuples at once on worker tasks.

| File | Content |
|---|---|
| [`batched_subquery_conjuncts.rs`](engine/subqueries/batched/batched_subquery_conjuncts.rs) | A subquery conjunct answered for a whole tuple list; typed EXISTS scans run on worker tasks. |
| [`batched_scan_subqueries.rs`](engine/subqueries/batched/batched_scan_subqueries.rs) | Subquery conjuncts of a one-input block's filter answered for all candidates at once. |
| [`batched_join_residuals.rs`](engine/subqueries/batched/batched_join_residuals.rs) | Residual subquery conjuncts of a join step answered for all pairs at once. |
| [`deferred_exists.rs`](engine/subqueries/batched/deferred_exists.rs) | Correlated EXISTS / NOT EXISTS deferred until after the joins, then checked in one batch. |
| [`candidate_row_answers.rs`](engine/subqueries/batched/candidate_row_answers.rs) | Subquery answers computed once for the candidate rows of one base input. |
| [`index_bucket_rows.rs`](engine/subqueries/batched/index_bucket_rows.rs) | The rows of the key-index buckets of an integer set's members, on worker tasks. |
| [`batched_scalar_comparisons.rs`](engine/subqueries/batched/batched_scalar_comparisons.rs) | A correlated comparison e op (SELECT agg ...) answered for a whole tuple list on worker tasks, from scalars computed once per outer key. |

### [`aggregation/`](engine/aggregation/)

GROUP BY in general: the hash path, routing, HAVING, eager aggregation, GROUP BY over a LEFT JOIN. The parallel forms are in `dense`, `hash`, `scan` and `count_distinct`.

| File | Content |
|---|---|
| [`general_group_by.rs`](engine/aggregation/general_group_by.rs) | General GROUP BY, aggregation and DISTINCT by hashing key values, for any key type. |
| [`group_by_key_columns.rs`](engine/aggregation/group_by_key_columns.rs) | GROUP BY on key columns of the source rows, for decorrelated subqueries. |
| [`aggregation_routing.rs`](engine/aggregation/aggregation_routing.rs) | Routes GROUP BY (also through a SELECT list) to the computed-key dense path when every expression compiles. |
| [`derived_table_counts.rs`](engine/aggregation/derived_table_counts.rs) | GROUP BY one small-range integer key with only COUNT(*) over a derived table, by a counting array. |
| [`having_recognition.rs`](engine/aggregation/having_recognition.rs) | HAVING recognised as one aggregate compared with a constant, the aggregate a select column names, and the value of a one-row relation. |
| [`fused_having.rs`](engine/aggregation/fused_having.rs) | HAVING aggregate-versus-constant tested inside the dense grouping; only passing groups are built. |
| [`having_subquery_reuse.rs`](engine/aggregation/having_subquery_reuse.rs) | HAVING compared with a subquery that groups the same FROM block: the block is evaluated once for both. |
| [`eager_aggregation.rs`](engine/aggregation/eager_aggregation.rs) | GROUP BY over a two-input join aggregated inside the big input's scan (eager aggregation). |
| [`eager_aggregation_correctness.rs`](engine/aggregation/eager_aggregation_correctness.rs) | Proof lemmas for groupings over a tuple list that is never written. |
| [`left_join_match_counts.rs`](engine/aggregation/left_join_match_counts.rs) | GROUP BY the left key over an index LEFT JOIN: matches counted per left row, no pairs built. |

### [`aggregation/dense/`](engine/aggregation/dense/)

Parallel GROUP BY by a dense group index (no hashing), over tuple lists.

| File | Content |
|---|---|
| [`dense_group_by.rs`](engine/aggregation/dense/dense_group_by.rs) | Parallel GROUP BY over a tuple list by a dense group index computed from key digits. |
| [`computed_key_group_by.rs`](engine/aggregation/dense/computed_key_group_by.rs) | Dense GROUP BY with computed keys (expressions, years, CASE) and arguments, also through a SELECT list. |
| [`columnar_accumulation.rs`](engine/aggregation/dense/columnar_accumulation.rs) | Block-at-a-time accumulation into per-group cells, one pass per aggregate. |
| [`chunked_accumulation.rs`](engine/aggregation/dense/chunked_accumulation.rs) | Rounds of chunk tasks for many groups, their results chained in chunk order. |
| [`range_partitioning.rs`](engine/aggregation/dense/range_partitioning.rs) | A tuple list range-partitioned by dense group index (scatter and gather tasks). |
| [`partition_local_grouping.rs`](engine/aggregation/dense/partition_local_grouping.rs) | Grouping inside each range partition: gather, sort by group, accumulate as runs. |
| [`radix_sort_pass.rs`](engine/aggregation/dense/radix_sort_pass.rs) | One stable LSD radix pass of (key, value) pairs, callable on worker tasks. |
| [`injective_row_id_keys.rs`](engine/aggregation/dense/injective_row_id_keys.rs) | Row-id group keys used directly when the key is checked injective, skipping the merge of equal keys. |
| [`clustered_key_runs.rs`](engine/aggregation/dense/clustered_key_runs.rs) | Aggregation over a stored key column whose equal values are contiguous, one run per group. |
| [`parallel_having.rs`](engine/aggregation/dense/parallel_having.rs) | HAVING decided on chunk tasks for tuple lists in key order. |
| [`clustered_key_having.rs`](engine/aggregation/dense/clustered_key_having.rs) | HAVING over a clustered key with one aggregate, decided while scanning runs. |
| [`case_argument_check.rs`](engine/aggregation/dense/case_argument_check.rs) | A check for CASE in aggregate arguments before a dense grouping takes the tuple list. |

### [`aggregation/hash/`](engine/aggregation/hash/)

Hash-partitioned parallel GROUP BY in two passes.

| File | Content |
|---|---|
| [`partitioned_hash_group_by.rs`](engine/aggregation/hash/partitioned_hash_group_by.rs) | Hash-partitioned parallel GROUP BY with up to one COUNT(DISTINCT): plan and pass 1. |
| [`hash_group_by_driver.rs`](engine/aggregation/hash/hash_group_by_driver.rs) | Runs both passes and links the groups to SQLSpec's GROUP BY. |
| [`stored_key_hashing.rs`](engine/aggregation/hash/stored_key_hashing.rs) | Hash and equality of key rows read straight from the stored columns, on worker tasks. |
| [`sorted_partition_pass.rs`](engine/aggregation/hash/sorted_partition_pass.rs) | Pass 2: each partition radix-sorted by hash, then runs of equal hashes grouped. |
| [`hash_table_partition_pass.rs`](engine/aggregation/hash/hash_table_partition_pass.rs) | Pass 2 without COUNT(DISTINCT): an open-addressing table per partition. |
| [`few_groups_aggregation.rs`](engine/aggregation/hash/few_groups_aggregation.rs) | Few groups: one table per chunk, merged per partition. |
| [`partition_radix_sort.rs`](engine/aggregation/hash/partition_radix_sort.rs) | The radix passes of pass 2 (only the rearrangement is proved; the order is checked). |
| [`hash_group_top_k.rs`](engine/aggregation/hash/hash_group_top_k.rs) | Hash groups for a top-k caller: key values decoded only for the groups selected. |

### [`aggregation/scan/`](engine/aggregation/scan/)

Scan, filter and GROUP BY of one base table fused into one parallel pass.

| File | Content |
|---|---|
| [`fused_scan_aggregation.rs`](engine/aggregation/scan/fused_scan_aggregation.rs) | Scan, filter and GROUP BY of one base table in one parallel pass, without a row list. |
| [`dense_block_accumulation.rs`](engine/aggregation/scan/dense_block_accumulation.rs) | Blocks where most rows pass: every row evaluated from contiguous slices and summed with masks. |
| [`interleaved_lane_sums.rs`](engine/aggregation/scan/interleaved_lane_sums.rs) | Few groups: sums kept in four interleaved i64 lanes per group to break dependency chains. |
| [`partitioned_accumulation.rs`](engine/aggregation/scan/partitioned_accumulation.rs) | Many groups: entries partitioned by group range, then accumulated per partition in cache. |
| [`direct_partitioned_accumulation.rs`](engine/aggregation/scan/direct_partitioned_accumulation.rs) | Partitioned accumulation that writes each entry straight into its partition's region. |
| [`accumulator_tree_merge.rs`](engine/aggregation/scan/accumulator_tree_merge.rs) | The scan tasks' accumulators merged pairwise in parallel rounds. |
| [`min_max_accumulators.rs`](engine/aggregation/scan/min_max_accumulators.rs) | MIN and MAX per group in the fused scan. |
| [`group_key_ranges.rs`](engine/aggregation/scan/group_key_ranges.rs) | Value ranges of the GROUP BY keys (sampled or exact) that size the dense group space. |

### [`aggregation/count_distinct/`](engine/aggregation/count_distinct/)

COUNT(DISTINCT) without hashing.

| File | Content |
|---|---|
| [`count_distinct_by_sorting.rs`](engine/aggregation/count_distinct/count_distinct_by_sorting.rs) | GROUP BY with one COUNT(DISTINCT) over a tuple list: counting sort by group, then a stamp array. |
| [`count_distinct_bitmaps.rs`](engine/aggregation/count_distinct/count_distinct_bitmaps.rs) | COUNT(DISTINCT) with one bitmap per task when groups times values are few. |
| [`count_distinct_with_aggregates.rs`](engine/aggregation/count_distinct/count_distinct_with_aggregates.rs) | One COUNT(DISTINCT) beside plain aggregates, sharing the dense group index. |
| [`scan_count_distinct.rs`](engine/aggregation/count_distinct/scan_count_distinct.rs) | COUNT(DISTINCT) inside the fused single-table scan, by task bitmaps. |

### [`joins/`](engine/joins/)

Inner joins of a FROM block: the join planner, its estimates and loop, hash and index join steps, lazy candidates, tuple lists, and JOIN ... ON trees evaluated as FROM blocks. LEFT JOIN is in `left`, anti-joins in `anti`.

| File | Content |
|---|---|
| [`from_block.rs`](engine/joins/from_block.rs) | FROM-block evaluation: per-input filters, then a greedy left-deep plan of hash and index join steps. |
| [`from_block_correctness.rs`](engine/joins/from_block_correctness.rs) | Proof that a FROM block's tuple list is, as a bag, SQLSpec's filtered product. |
| [`join_cost_estimates.rs`](engine/joins/join_cost_estimates.rs) | Join step size estimates for composite keys, with sampled fan-out through a key index. |
| [`join_loop.rs`](engine/joins/join_loop.rs) | The join loop: each step adds the cheapest connected input, on flat or chunked tuple lists. |
| [`deferred_filters.rs`](engine/joins/deferred_filters.rs) | An input's filter kept as a per-row test that join steps apply only to the rows they reach. |
| [`chunked_tuple_lists.rs`](engine/joins/chunked_tuple_lists.rs) | Joined tuples kept as blocks that worker tasks extend by index probes without a gather. |
| [`tuple_list_flattening.rs`](engine/joins/tuple_list_flattening.rs) | A chunked tuple list copied into flat id columns by whole-slice appends. |
| [`unfiltered_first_input.rs`](engine/joins/unfiltered_first_input.rs) | The first join input without a filter, as blocks of consecutive row ids. |
| [`filtered_first_input.rs`](engine/joins/filtered_first_input.rs) | The first join input with a deferred filter, as one block of candidates per scan task. |
| [`tuple_locality_sort.rs`](engine/joins/tuple_locality_sort.rs) | Joined tuples radix-sorted by one input's row ids, so later reads of that input are sequential. |
| [`scan_fused_join.rs`](engine/joins/scan_fused_join.rs) | The first join step fused into the first input's scan, through a direct-address table of small distinct keys. |
| [`fact_last_join.rs`](engine/joins/fact_last_join.rs) | Star joins: the small dimensions joined first, then one parallel scan of the fact table probes them. |
| [`hash_join_keys.rs`](engine/joins/hash_join_keys.rs) | Build keys of a hash join step in the probe side's key space (dictionary codes translated once). |
| [`parallel_build_keys.rs`](engine/joins/parallel_build_keys.rs) | Build keys and hash buckets of a hash join step, computed on worker tasks. |
| [`parallel_hash_table.rs`](engine/joins/parallel_hash_table.rs) | The chained hash table of a hash join step, built in three parallel rounds. |
| [`typed_key_join.rs`](engine/joins/typed_key_join.rs) | Hash join of generic key values (for example a derived table's) with typed stored key columns, by translating keys. |
| [`parallel_key_translation.rs`](engine/joins/parallel_key_translation.rs) | Text keys of a typed key join looked up in the column's dictionary on worker tasks. |
| [`wide_key_probe.rs`](engine/joins/wide_key_probe.rs) | Parallel hash join probe with 128-bit keys and build entries that match nothing. |
| [`few_probe_index_join.rs`](engine/joins/few_probe_index_join.rs) | Index join for a handful of probe tuples whose key is not a typed column. |
| [`join_chain_flattening.rs`](engine/joins/join_chain_flattening.rs) | JOIN ... ON chains rewritten as one FROM block, with the proof of equal outcome. |
| [`join_tree_flattening.rs`](engine/joins/join_tree_flattening.rs) | Inner JOIN ... ON trees evaluated as one FROM block when every ON reads only its left side. |

### [`joins/left/`](engine/joins/left/)

LEFT JOIN: hash, index and dictionary-key forms, and the exact-code key machinery.

| File | Content |
|---|---|
| [`left_join.rs`](engine/joins/left/left_join.rs) | LEFT JOIN as a NULL-padded tuple list: hash join on ON equalities, the rest of ON on candidate pairs. |
| [`index_left_join.rs`](engine/joins/left/index_left_join.rs) | LEFT JOIN through a key index of the right table, probed by the left rows on worker tasks. |
| [`right_row_pass_flags.rs`](engine/joins/left/right_row_pass_flags.rs) | One pass bit per right-table row (kernel results and LIKE conditions), built in parallel segments. |
| [`left_side_conditions.rs`](engine/joins/left/left_side_conditions.rs) | Laws for WHERE conjuncts over a LEFT JOIN that read only the left row: left-nested conjunctions, `keep` and `flat_by`. |
| [`dictionary_join_keys.rs`](engine/joins/left/dictionary_join_keys.rs) | Composite text join keys over sorted dictionaries packed into one exact integer per row. |
| [`partitioned_code_set.rs`](engine/joins/left/partitioned_code_set.rs) | A partitioned hash set of the build side's exact codes, built in parallel. |
| [`dense_code_ids.rs`](engine/joins/left/dense_code_ids.rs) | Dense ids 0..D of the build side's distinct codes. |
| [`dictionary_key_left_join.rs`](engine/joins/left/dictionary_key_left_join.rs) | LEFT JOIN on dictionary-coded text keys through packed codes and dense ids. |

### [`joins/anti/`](engine/joins/anti/)

Anti-joins: a LEFT JOIN whose WHERE keeps only unmatched left rows.

| File | Content |
|---|---|
| [`anti_join.rs`](engine/joins/anti/anti_join.rs) | WHERE right_key IS NULL over a LEFT JOIN on dictionary keys, run as a parallel anti-join. |
| [`scan_fused_anti_join.rs`](engine/joins/anti/scan_fused_anti_join.rs) | The anti-join with the left filter fused into the probe scan. |
| [`anti_join_correctness.rs`](engine/joins/anti/anti_join_correctness.rs) | Proof that the anti-join's rows are the statement's outcome. |
| [`unmatched_rows.rs`](engine/joins/anti/unmatched_rows.rs) | The unmatched rows an anti-join emits: their specification and range lemmas. |
| [`open_addressing_code_set.rs`](engine/joins/anti/open_addressing_code_set.rs) | A partitioned open-addressing hash set of codes built in parallel, and its anti probe. |

### [`filters/`](engine/filters/)

Filters and scans: compiled single-input conditions (kernels), the WHERE of a one-table block, and how kernels are applied.

| File | Content |
|---|---|
| [`scan_kernels.rs`](engine/filters/scan_kernels.rs) | Single-input conditions compiled once into kernels over stored columns, and parallel filter scans. |
| [`nullable_kernel_leaves.rs`](engine/filters/nullable_kernel_leaves.rs) | Kernel leaves over dictionary-coded and nullable columns: code ranges, truth tables, validity. |
| [`kernel_bitmasks.rs`](engine/filters/kernel_bitmasks.rs) | A kernel's pass bits for 64 rows at once, branch-free on 32-bit columns. |
| [`block_selection.rs`](engine/filters/block_selection.rs) | The rows of a block that pass a kernel: integer-range passes first, into a preallocated buffer. |
| [`single_table_filter.rs`](engine/filters/single_table_filter.rs) | The WHERE of a one-table block compiled into one kernel, and the proof that a kernel scan keeps SQLSpec's rows. |
| [`materialized_input_filter.rs`](engine/filters/materialized_input_filter.rs) | A materialized input filtered by one column-constant comparison in one typed pass. |

### [`planning/`](engine/planning/)

Analyses before evaluation: the plan kinds of conjuncts with subqueries, totality, column references, implied predicates and AST equality.

| File | Content |
|---|---|
| [`subquery_conjunct_plans.rs`](engine/planning/subquery_conjunct_plans.rs) | The plan kinds of a conjunct with subqueries (`SubEntry`) and what each plan must satisfy; built and evaluated in `subqueries`. |
| [`conjunct_totality.rs`](engine/planning/conjunct_totality.rs) | A static check that a conjunct never errs (value classes), so the engine may skip tuples it never forms. |
| [`column_references.rs`](engine/planning/column_references.rs) | Whether an expression, condition or query reads no environment position in a range, or only positions below a bound and no subquery (with the prefix theorem). |
| [`allowed_column_references.rs`](engine/planning/allowed_column_references.rs) | The same check against an explicit set of allowed positions. |
| [`implied_predicates.rs`](engine/planning/implied_predicates.rs) | Structural AST equality (also with the positions of a derived table shifted), conjuncts implied by OR branches, and transitive column equalities. |

### [`expressions/`](engine/expressions/)

Expression evaluation: per row, compiled, per block of tuples, group-key expressions and SELECT lists. Text functions are in `text`.

| File | Content |
|---|---|
| [`row_evaluation.rs`](engine/expressions/row_evaluation.rs) | A subquery-free expression or condition evaluated on one tuple, as SQLSpec defines it. |
| [`compiled_expressions.rs`](engine/expressions/compiled_expressions.rs) | Integer and numeric expressions compiled once into exact integer trees, evaluated without allocation. |
| [`key_expressions.rs`](engine/expressions/key_expressions.rs) | Group-key expressions (`KFn`): how a key maps a tuple to an exact key integer, and what the integer means. |
| [`bounded_block_evaluation.rs`](engine/expressions/bounded_block_evaluation.rs) | Compiled numeric expressions over i64 blocks with per-block magnitude bounds, so most loops skip overflow checks; the stack spans of block evaluation. |
| [`block_evaluation.rs`](engine/expressions/block_evaluation.rs) | Compiled expressions, conditions and CASE values evaluated over a block of tuples at once. |
| [`projection.rs`](engine/expressions/projection.rs) | SELECT lists over a tuple list into a materialized relation, compiled columns on worker tasks. |

### [`expressions/text/`](engine/expressions/text/)

Text functions: LIKE matchers and SUBSTRING.

| File | Content |
|---|---|
| [`like_and_substring.rs`](engine/expressions/text/like_and_substring.rs) | LIKE and SUBSTRING on borrowed ASCII text, proved equal to SQLSpec; the SUBSTRING bounds kernels and keys share. |
| [`like_matcher.rs`](engine/expressions/text/like_matcher.rs) | The general allocation-free LIKE matcher on a byte range, callable on worker tasks. |
| [`literal_like_matcher.rs`](engine/expressions/text/literal_like_matcher.rs) | LIKE on a byte range: patterns of literal bytes and % searched a word at a time, other patterns through `like_matcher`. |
| [`prefix_like.rs`](engine/expressions/text/prefix_like.rs) | LIKE 'literal%' as one ASCII check and one prefix comparison per row. |
| [`substring_keys.rs`](engine/expressions/text/substring_keys.rs) | SUBSTRING of a stored text column as an exact integer key (base 257), for grouping. |

### [`relations/`](engine/relations/)

Relations and tuples: materialized relations, the inputs of a FROM block, tuple lists of row ids, the evaluation environment, evaluated sources and the shape of a FROM block.

| File | Content |
|---|---|
| [`inputs_and_tuples.rs`](engine/relations/inputs_and_tuples.rs) | Materialized relations, FROM-block inputs, row-id tuples and the evaluation environment. |
| [`tuple_lists.rs`](engine/relations/tuple_lists.rs) | Tuple lists as id columns: the tuple they stand for, loading and copying them, one-input and NULL tuples. |
| [`conjunct_reads.rs`](engine/relations/conjunct_reads.rs) | Which inputs a conjunct reads, and the environment lemmas of column reads. |
| [`sources.rs`](engine/relations/sources.rs) | A node's rows as a tuple list over its inputs (`Src`), and a materialized relation built from rows. |
| [`from_block_shape.rs`](engine/relations/from_block_shape.rs) | The leaves and WHERE conjuncts of a FROM block, its column positions and the arity of its leaves. |

### [`storage_access/`](engine/storage_access/)

Reading the store: base tables, key indexes, sorted text dictionaries and typed views of integer columns.

| File | Content |
|---|---|
| [`base_tables.rs`](engine/storage_access/base_tables.rs) | Base tables by table and column id: whole-column slices of the store and the proved cell reader. |
| [`key_indexes.rs`](engine/storage_access/key_indexes.rs) | Key indexes of integer columns: the rows of each key value, in row order. |
| [`dictionary_search.rs`](engine/storage_access/dictionary_search.rs) | Binary search of a text in a sorted dictionary, and the code range on which a comparison holds. |
| [`dictionary_translation.rs`](engine/storage_access/dictionary_translation.rs) | The codes of one sorted dictionary translated into another's by one merge walk. |
| [`parallel_dictionary_translation.rs`](engine/storage_access/parallel_dictionary_translation.rs) | Dictionary translation on worker tasks, in ranges of entries. |
| [`typed_column_reads.rs`](engine/storage_access/typed_column_reads.rs) | Typed views of stored integer-family columns: integer slices (`NCol`) and integer keys, callable on worker tasks. |
| [`parallel_row_index.rs`](engine/storage_access/parallel_row_index.rs) | A key index over many rows of a typed column built on worker tasks. |

### [`values/`](engine/values/)

SQL values: the borrowed value type every layer reads, and its scalar operations.

| File | Content |
|---|---|
| [`sql_values.rs`](engine/values/sql_values.rs) | Borrowed SQL values (text not copied) and their scalar operations, proved against SQLSpec. |

### [`support/`](engine/support/)

Helpers with no topic of their own, used by several topics.

| File | Content |
|---|---|
| [`chunk_bounds.rs`](engine/support/chunk_bounds.rs) | The bounds of the chunks that parallel tasks take, with their order lemmas. |
| [`radix_digits.rs`](engine/support/radix_digits.rs) | The digits of a radix sort pass and the lemmas about its output segments. |
| [`zeroed_buffers.rs`](engine/support/zeroed_buffers.rs) | Zeroed buffers, and the thresholds from which a buffer is a fresh mapping (glibc's mmap threshold). |
| [`bit_words.rs`](engine/support/bit_words.rs) | Bit `y` of an array of 64-bit words, the bits of a 64-row mask, and their bit-vector lemmas. |
| [`checked_arithmetic.rs`](engine/support/checked_arithmetic.rs) | Checked 128-bit integer arithmetic and the product facts its proofs use. |
| [`worker_counts.rs`](engine/support/worker_counts.rs) | How many workers a parallel pass runs on. |
| [`hash_mixing.rs`](engine/support/hash_mixing.rs) | The multiply-xor mixing step shared by the join-key and grouping-key hashes. |
