//! The builder identity of a storage build: exactly what the toolchain compiles into the builder library, and the
//! inputs it runs over (asset identity from builder-relevant content only). Two checked builds of
//! equal builder identity compile the same source files, byte for byte up to the bodies of generated proofs, with the
//! same toolchain, options and environment, and their builders read the same inputs; an asset one of them built is
//! therefore an output of the other's library too (the compiler is already in the trusted base), and the other's
//! proof covers it. Such an asset is reused by hard links instead of being rebuilt (`storage::build`).
//!
//! The identity covers: the declaration and stored tables, the check configuration (toolchain identity, options,
//! environment) and code generation options, the admitted source packages and the extended source of a storage built
//! from admitted storages, and every source file of the build by the content id of its identity form
//! (`gendb_artifacts::verus::identity_form`): its exact bytes, except that a generated shared file with proofs (a
//! storage's `declaration.rs`) counts without the bodies of its generated proofs. A proof body is ghost code that
//! Verus erases before code generation, so it never reaches the compiled library and cannot change what the builder
//! writes; each build's own proofs are checked by Verus in that build (whole crate, `--no-cheating`), and a build
//! whose proofs do not verify is never admitted. Any other byte change in any file (a comment, an author's proof or a
//! definition included) gives a new identity and a rebuild. The identity is never stored for a later comparison: both
//! sides are computed from their stored build records when compared, so assets built under an earlier generated proof
//! text are found again.

use gendb_artifacts::verus::{self as records, VerusBuildV1, VerusSourceFileV1, VerusStoragePackageV1, has_generated_proofs, identity_form_id};
use gendb_artifacts::{ContentId, ObjectStore, content_id};
use gendb_verification::admission::AdmissionError;
use serde_json::json;

/// The builder identity of admitted or published storage package `package`.
pub fn builder_identity(store: &ObjectStore, package: &VerusStoragePackageV1) -> Result<ContentId, AdmissionError> {
    let build: VerusBuildV1 = records::storage_build(store, package).map_err(AdmissionError::tool)?;
    let files: Vec<(&String, ContentId)> =
        build.sources.iter().map(|source| Ok((&source.path, source_identity(store, source)?))).collect::<Result<_, AdmissionError>>()?;
    let sources: Vec<(&String, ContentId)> =
        package.derived_from.iter().flat_map(|d| d.sources.iter()).map(|source| (&source.name, source.package)).collect();
    let codegen: Vec<&String> = build.argv.iter().filter(|a| a.starts_with("opt-level=") || a.starts_with("target-cpu=")).collect();
    let configuration = build.check_configuration().map_err(AdmissionError::tool)?;
    let identity = json!({"declaration":package.declaration,"tables":package.tables,"configuration":configuration,"codegen":codegen,
        "sources":sources,"extends":package.derived_from.as_ref().and_then(|d| d.extends),"files":files});
    content_id(1, "gendb.storage-builder-identity.v3", &identity).map_err(AdmissionError::tool)
}

/// The content id a build source counts with: its blob, or for a generated shared file with proofs the content id of
/// its identity form (read from the stored text).
fn source_identity(store: &ObjectStore, source: &VerusSourceFileV1) -> Result<ContentId, AdmissionError> {
    if !has_generated_proofs(&source.path) {
        return Ok(source.blob);
    }
    let bytes = store.read_blob(source.blob, Some(source.bytes)).map_err(AdmissionError::tool)?;
    let text = String::from_utf8(bytes).map_err(|e| AdmissionError::tool(format!("build source {}: {e}", source.path)))?;
    Ok(identity_form_id(&source.path, &text))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::storage::engine_library::tests::{Fixture, schema};
    use gendb_artifacts::verus::{VerusSourceOwnerV1, VerusStoredTableV1};
    use gendb_verification::obligations::{DeclaredSource, StorageName, storage_crate_files};
    use std::collections::{BTreeMap, BTreeSet};

    const DECLARATION: &str = "stores/s/declaration.rs";
    /// A fixture builder: executable code and an author's proof.
    const BUILDER: &str = "fn build() { write(1); }\nproof fn lemma_built() { lemma_a(); }\n";

    /// The builder identity of a fixture build of storage `s` with `declaration` as its generated `declaration.rs` and
    /// `builder` as its author's builder.
    fn identity(f: &mut Fixture, declared: &DeclaredSource, declaration: &str, builder: &str) -> ContentId {
        let files = vec![
            (DECLARATION.to_string(), declaration.to_string(), VerusSourceOwnerV1::Framework),
            ("schema.rs".to_string(), "SCHEMA".to_string(), VerusSourceOwnerV1::Framework),
            ("builder/mod.rs".to_string(), builder.to_string(), VerusSourceOwnerV1::Agent),
        ];
        let build = f.build(&files);
        let record: VerusBuildV1 = f.store.read(build).unwrap().decode().unwrap();
        let package = VerusStoragePackageV1 {
            name: "s".into(),
            build,
            entry_identity: records::VERUS_STORAGE_ENTRY_V1_IDENTITY.into(),
            assumed_constraints: None,
            tables: declared.tables.iter().map(|t| VerusStoredTableV1 { table: t.name.clone(), table_id: t.table_id, ordinals: t.columns.iter().map(|c| c.ordinal).collect() }).collect(),
            declaration: serde_json::to_value(declared).unwrap(),
            schema_ddl: f.store.put_blob(b"DDL").unwrap(),
            frontend: json!({"identity": "fixture"}),
            closure: vec![],
            configuration: record.check_configuration().unwrap(),
            readers: vec![],
            theorems: vec![],
            workers: (1, 64),
            tcb: f.tcb,
            derived_from: None,
        };
        builder_identity(&f.store, &package).unwrap()
    }

    /// An asset built under the earlier generated proof of `lemma_stored_relations` (no `hide` lines) is reusable by a
    /// build of the current generator; a change of a definition, of a lemma's statement, of executable code or of an
    /// author's proof is not.
    #[test]
    fn the_builder_identity_counts_definitions_and_code_not_generated_proof_bodies() {
        let root = crate::controller::test_support::scratch_root("builder-identity");
        let mut f = Fixture::new(&root, "library");
        let declared = DeclaredSource::for_storage(&schema(), &BTreeMap::from([(0, BTreeSet::from([0, 1]))])).unwrap();
        let generated = storage_crate_files(&schema(), &StorageName::new("s").unwrap(), &declared, false).unwrap();
        let current = generated.iter().find(|file| file.path == DECLARATION).unwrap().text.clone();
        let earlier = current.replace("    hide(cols_in_table);\n    hide(rows_in_columns);\n", "");
        assert_ne!(earlier, current, "the earlier generator's body differs");
        let base = identity(&mut f, &declared, &current, BUILDER);
        assert_eq!(identity(&mut f, &declared, &earlier, BUILDER), base, "the earlier proof body: the same identity");
        assert_eq!(identity(&mut f, &declared, &current, BUILDER), base, "another build of the same files");
        let changed = [
            ("a definition", current.replacen("-> nat {\n    0\n}", "-> nat {\n    1\n}", 1), BUILDER.to_string()),
            ("a lemma's statement", current.replacen("stored_relations(db).len() == 1,", "stored_relations(db).len() == 2,", 1), BUILDER.to_string()),
            ("executable code", current.clone(), BUILDER.replace("write(1)", "write(2)")),
            ("an author's proof", current.clone(), BUILDER.replace("lemma_a()", "lemma_b()")),
        ];
        for (what, declaration, builder) in changed {
            assert!((declaration.as_str(), builder.as_str()) != (current.as_str(), BUILDER), "{what}: the fixture changes");
            assert_ne!(identity(&mut f, &declared, &declaration, &builder), base, "{what} changes the identity");
        }
    }
}
