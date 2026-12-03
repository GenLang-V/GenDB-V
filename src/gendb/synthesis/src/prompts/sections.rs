//! The fixed Markdown texts that are not parts of `prompts::texts`: the `physical_only` storage policy, shared by every
//! kind (the engine renders it as a subsection of its Storage section). Every other instruction text is a part of
//! `prompts::texts`, assembled by `prompts::assembly`.

/// The physical_only storage policy (revision 2), shared by both roles, with the user's clarifications (the current
/// revision replaced revision 1's covering indexes). `storage::policy` holds the structured wording.
pub const PHYSICAL_ONLY_POLICY: &str = "\
# Storage policy: physical_only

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

**Declaration.** Every storage manifest declares `data_policy` for each part: `{part, table, kind, columns, why}`. `kind` is `base_payload` (part of the one copy of `columns`; every part of a multi-part encoding lists the column), `index_keys` (`columns` are the keys), `permutation`, `own_skip_metadata` or `layout_offsets_counts`; `columns` are stored columns of `table`, required for `base_payload` and `index_keys`. A storage without a declaration is refused (`storage_policy_declaration_missing`), as is an old kind `own_source_values`/`own_index` (`storage_policy_declaration_revision`). A column that is already `base_payload` of another serving storage is refused (`storage_payload_duplicate`) before every build (unverified diagnostic builds included), at evaluation and at registration, and so is a query whose storage uses would add a second copy (an older version of a storage pinned beside its current version); parts an extension inherits through `extends` are its source's and are not declared again. Admitted storages registered before this rule are not offered (`storage_policy_revision_superseded`); a package the user's review excluded is refused (`storage_policy_excluded`).";
