//! The identity form of a generated shared source file: its text without the bodies of its generated proofs.
//!
//! The rule. An identity covers what determines the thing it names. For the meaning a storage build shares with every
//! build that reads it (`storage_spec_identity`): the definitions and the statements of the generated lemmas. For built
//! data (the builder identity that decides asset reuse, `gendb_synthesis::storage::identity`): the definitions, the
//! executable code that builds it, the configuration and code generation options, and the inputs. Proof text is never
//! part of an identity. Verus checks every proof in every crate that contains it (one whole-crate verification under
//! `--no-cheating`, a required flag of every build record, [`super::check_build_evidence`]), and a crate whose proofs do
//! not verify is refused. So data built under an earlier proof text stays usable only because both hold: its
//! definitions and statements are byte-identical, and each crate's proof verifies in that crate. A proof body is ghost
//! code that Verus erases before code generation, so it never reaches the compiled builder.
//!
//! Which files. The generated files of a storage's dependency closure are `schema.rs`, `stores/<name>/mod.rs` and
//! `stores/<name>/declaration.rs` (`gendb_registry`, origin `Generated`); only the declaration module has proofs, the
//! lemmas `lemma_declared_schema` and `lemma_stored_relations` (`gendb_verification::obligations::declaration_module`,
//! which also writes this form from the declaration alone, `declaration_identity_form`). Every other file, fixed or
//! author-written, is its own identity form and is compared whole.
//!
//! The reading. Identity forms are compared between stored texts (closure files of admitted packages, sources of build
//! records), and texts written by earlier generators carry nothing but their text, so the form is read from the text by
//! the one layout every version of the declaration generator writes for a proof: a line starting `pub proof fn `, its
//! statement on indented lines, the line `{`, its body on indented lines, the line `}`. The form keeps every line and
//! drops only the body lines. A body is dropped only when its braces balance without going below zero, it has no `/`,
//! `"` or `'` (so no comment, string or character literal can hide a brace), and it names none of `assume`, `admit` and
//! `verifier` (no proof escape and no verifier attribute is ever outside the comparison; Verus refuses `assume` and
//! `admit` under `--no-cheating` in any case). Such a body cannot close its proof or start an item after it, so
//! whatever is dropped lies inside one proof's block (where no generator writes an item). A file in which any proof
//! does not have this layout is its own identity form (compared whole). The files are never an author's: every build
//! generates them, admission compares each with a fresh generation (`check_framework_files`,
//! `publish_storage_package`), and a closure file is carried only as a framework file ([`carries_closure_file`]).

use super::build::{VerusBuildV1, VerusSourceOwnerV1};
use super::storage::VerusClosureFileV1;
use super::{RecordError, rejected};
use crate::content_id::ContentId;
use crate::object_store::{ObjectStore, blob_id};
use std::borrow::Cow;
use std::ops::Range;

/// The first word of every generated proof's header line.
const PROOF_HEADER: &str = "pub proof fn ";
/// Names a dropped body never contains.
const KEPT_NAMES: [&str; 3] = ["assume", "admit", "verifier"];

/// Whether `path` (relative to `src/`) is a generated shared file with proofs: a storage's declaration module
/// `stores/<name>/declaration.rs`.
pub fn has_generated_proofs(path: &str) -> bool {
    path.strip_prefix("stores/").and_then(|rest| rest.strip_suffix("/declaration.rs")).is_some_and(|name| !name.is_empty() && !name.contains('/'))
}

/// The identity form of file `path` with text `text`: `text` without the bodies of its generated proofs, or `text`
/// itself for every other file and for a text not of the generators' layout (module documentation).
pub fn identity_form<'a>(path: &str, text: &'a str) -> Cow<'a, str> {
    let bodies = if has_generated_proofs(path) { proof_bodies(text).unwrap_or_default() } else { vec![] };
    if bodies.is_empty() {
        return Cow::Borrowed(text);
    }
    let mut form = String::with_capacity(text.len());
    let mut kept_from = 0;
    for body in bodies {
        form.push_str(&text[kept_from..body.start]);
        kept_from = body.end;
    }
    form.push_str(&text[kept_from..]);
    Cow::Owned(form)
}

/// The content id of the identity form of file `path` with text `text` (its blob id when that is the text itself).
pub fn identity_form_id(path: &str, text: &str) -> ContentId {
    blob_id(identity_form(path, text).as_bytes())
}

/// Whether two texts of file `path` have the same identity form.
pub fn same_identity_form(path: &str, a: &str, b: &str) -> bool {
    a == b || identity_form(path, a) == identity_form(path, b)
}

/// Whether `build` carries closure file `file` of a storage package: a framework file at its path with the same
/// identity form (the same blob, or for a generated file with proofs, stored texts of the same identity form).
pub fn carries_closure_file(store: &ObjectStore, build: &VerusBuildV1, file: &VerusClosureFileV1) -> Result<bool, RecordError> {
    let Some(carried) = build.sources.iter().find(|s| s.path == file.path).filter(|s| s.owner == VerusSourceOwnerV1::Framework) else {
        return Ok(false);
    };
    if carried.blob == file.blob && carried.bytes == file.bytes {
        return Ok(true);
    }
    if !has_generated_proofs(&file.path) {
        return Ok(false);
    }
    let text = |blob: ContentId, bytes: u64| -> Result<String, RecordError> {
        String::from_utf8(store.read_blob(blob, Some(bytes))?).map_err(|error| rejected(format!("closure file {} is not UTF-8: {error}", file.path)))
    };
    Ok(same_identity_form(&file.path, &text(carried.blob, carried.bytes)?, &text(file.blob, file.bytes)?))
}

/// The byte ranges of the bodies of every proof in `text`, or `None` when one of them is not of the layout.
fn proof_bodies(text: &str) -> Option<Vec<Range<usize>>> {
    let mut lines = text.split_inclusive('\n').scan(0, |start, line| {
        let span = (*start, *start + line.len(), line.strip_suffix('\n').unwrap_or(line));
        *start += line.len();
        Some(span)
    });
    let mut bodies = vec![];
    while let Some((_, _, line)) = lines.next() {
        if !line.starts_with(PROOF_HEADER) {
            continue;
        }
        let body_start = loop {
            match lines.next()? {
                (_, end, "{") => break end,
                (_, _, statement) if statement.starts_with(' ') => {}
                _ => return None,
            }
        };
        let body_end = loop {
            match lines.next()? {
                (start, _, "}") => break start,
                (_, _, body) if body.starts_with(' ') => {}
                _ => return None,
            }
        };
        if !is_droppable_body(&text[body_start..body_end]) {
            return None;
        }
        bodies.push(body_start..body_end);
    }
    Some(bodies)
}

/// A body whose braces balance without going below zero, with no comment, string or character literal, naming none
/// of [`KEPT_NAMES`].
fn is_droppable_body(body: &str) -> bool {
    let mut depth = 0usize;
    for c in body.chars() {
        match c {
            '{' => depth += 1,
            '}' if depth == 0 => return false,
            '}' => depth -= 1,
            '/' | '"' | '\'' => return false,
            _ => {}
        }
    }
    depth == 0 && !body.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).any(|word| KEPT_NAMES.contains(&word))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A declaration module in the generator's layout, with `schema_body` and `relations_body` as the proofs' bodies.
    fn declaration(schema_body: &str, relations_body: &str) -> String {
        format!(
            "// FRAMEWORK FILE, GENERATED\nuse vstd::prelude::*;\n\nverus! {{\n\n/// Table id.\npub open spec fn stored_table_t0() -> nat {{\n    0\n}}\n\n\
             /// Schema.\npub proof fn lemma_declared_schema()\n    ensures\n        schema_spec().len() == 4,\n{{\n{schema_body}}}\n\n\
             /// Relations.\npub proof fn lemma_stored_relations(db: Database)\n    requires db.schema == schema_spec(), db_wf(db),\n    ensures\n        stored_relations(db).len() == 1,\n{{\n{relations_body}}}\n\n}} // verus!\n"
        )
    }

    const PATH: &str = "stores/s/declaration.rs";
    const SCHEMA_BODY: &str = "    assert(schema_spec().len() == 4) by (compute);\n    assert forall|k: int| 0 <= k < 2 implies #[trigger] f(k) by {\n        if k == 0 {} else if k == 1 {}\n    }\n";
    const OLD_BODY: &str = "    lemma_declared_schema();\n    lemma_source_in_domain(db, stored_table_t0(), stored_cols_t0());\n";
    const NEW_BODY: &str = "    hide(cols_in_table);\n    hide(rows_in_columns);\n    lemma_declared_schema();\n    lemma_source_in_domain(db, stored_table_t0(), stored_cols_t0());\n";

    #[test]
    fn the_identity_form_drops_exactly_the_proof_bodies() {
        let text = declaration(SCHEMA_BODY, NEW_BODY);
        assert_eq!(identity_form(PATH, &text), declaration("", ""));
        assert!(same_identity_form(PATH, &text, &text));
        assert!(same_identity_form(PATH, &declaration(SCHEMA_BODY, OLD_BODY), &text), "another body of lemma_stored_relations");
        assert!(same_identity_form(PATH, &declaration("    assert(true);\n", NEW_BODY), &text), "another body of lemma_declared_schema");
        // A wrong or an empty proof has the same identity form too: whether it proves the statement is Verus's check,
        // in every crate that contains it (a crate whose proof fails is refused), never the comparison's.
        assert!(same_identity_form(PATH, &declaration(SCHEMA_BODY, "    assert(false);\n"), &text));
        assert!(same_identity_form(PATH, &declaration(SCHEMA_BODY, ""), &text));
        assert_eq!(identity_form_id(PATH, &text), blob_id(declaration("", "").as_bytes()));
        // Every other file is compared whole, a declaration module of another depth too.
        for other in ["schema.rs", "stores/s/mod.rs", "stores/s/interface/mod.rs", "stores/declaration.rs", "stores/a/b/declaration.rs", "builder/mod.rs"] {
            assert_eq!(identity_form(other, &text), text, "{other}");
            assert_eq!(identity_form_id(other, &text), blob_id(text.as_bytes()), "{other}");
        }
    }

    #[test]
    fn definitions_statements_order_and_items_stay_in_the_identity_form() {
        let text = declaration(SCHEMA_BODY, NEW_BODY);
        let changed = [
            ("a spec function's body", text.replace("nat {\n    0\n}", "nat {\n    1\n}")),
            ("a requires clause", text.replace("requires db.schema == schema_spec(), db_wf(db),", "requires db_wf(db),")),
            ("an ensures clause", text.replace("stored_relations(db).len() == 1,", "stored_relations(db).len() == 2,")),
            ("a doc comment", text.replace("/// Relations.", "/// Relations of db.")),
            ("an attribute on a lemma", text.replace("/// Relations.\n", "/// Relations.\n#[verifier::external_body]\n")),
            ("an added item", text.replace("\n} // verus!", "pub open spec fn extra() -> nat {\n    0\n}\n\n} // verus!")),
            ("the order of the lemmas", {
                let (head, lemmas) = text.split_at(text.find("/// Schema.").unwrap());
                let (schema, relations) = lemmas.split_at(lemmas.find("/// Relations.").unwrap());
                let relations = relations.strip_suffix("} // verus!\n").unwrap();
                format!("{head}{relations}{schema}}} // verus!\n")
            }),
        ];
        for (what, other) in changed {
            assert_ne!(other, text, "{what}: the fixture changes");
            assert!(!same_identity_form(PATH, &text, &other), "{what} is part of the identity form");
        }
    }

    #[test]
    fn a_body_cannot_widen_what_is_dropped() {
        let text = declaration(SCHEMA_BODY, NEW_BODY);
        let bodies = [
            // Closes the proof and adds an item before the line `}`: the braces go below zero.
            "    lemma_declared_schema();\n    }\n    pub open spec fn extra() -> nat { 0 }\n    proof fn rest() {\n",
            // An end-of-body look-alike inside a comment or string.
            "    // }\n    lemma_declared_schema();\n",
            "    let s = \"}\";\n",
            // A proof escape or a verifier attribute.
            "    assume(false);\n",
            "    admit();\n",
            "    #[verifier::external_body] proof fn inner() {}\n",
            // An unindented line or a missing end: the text is not of the layout.
            "    lemma_declared_schema();\nlemma_declared_schema();\n",
        ];
        for body in bodies {
            let other = declaration(SCHEMA_BODY, body);
            assert_eq!(identity_form(PATH, &other), other, "{body:?}: compared whole");
            assert!(!same_identity_form(PATH, &text, &other), "{body:?}");
        }
        let unterminated = text.replace("\n}\n\n} // verus!\n", "\n");
        assert_eq!(identity_form(PATH, &unterminated), unterminated);
    }
}
