//! The data tools on a tiny workload folder written here (`workload_folder::data`): the constraint validation passes on
//! valid data and finds planted violations by name; every transformation of the data variants (V1 to V4, and a recipe
//! of all four) gives a folder whose files pass the footer check and the constraint test, with the same bytes when run
//! twice; a key remap keeps every foreign key's partners and leaves a parameter-compared domain alone; a row-order
//! variant keeps the answers of the fixture queries as bags.
//!
//! These tests run the DuckDB helper (`baselines/duckdb_data.py`) and the SQL frontend, so they are ignored by default:
//! run them with `-- --ignored` where the frontend's Python has duckdb 1.5.6 and pyarrow (for example with
//! `PYTHONPATH` naming a folder that holds duckdb 1.5.6).

use arrow::array::{ArrayRef, Date32Array, Decimal128Array, Int32Array, Int64Array, StringArray};
use arrow::datatypes::{DataType, Field, Schema};
use arrow::record_batch::RecordBatch;
use gendb_frontend::parser::SqlParser;
use gendb_synthesis::workload_folder::WorkloadFolder;
use gendb_synthesis::workload_folder::data::FileFacts;
use gendb_synthesis::workload_folder::data::constraint_validation::{refusal, validate};
use gendb_synthesis::workload_folder::data::constraints::Declared;
use gendb_synthesis::workload_folder::data::duckdb::{DuckdbHelper, Job, ident, input_views};
use gendb_synthesis::workload_folder::data::variant::data_variant;
use gendb_synthesis::workload_folder::settings::Settings;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::sync::Arc;

const SCALE: &str = "tiny";

const SCHEMA: &str = "\
CREATE TABLE owner (id bigint NOT NULL, name text NOT NULL, credit numeric(15,2) NOT NULL, born date);
CREATE TABLE kind (code text NOT NULL, grp text NOT NULL);
CREATE TABLE item (owner bigint NOT NULL, line integer NOT NULL, kind text NOT NULL, qty numeric(12,4) NOT NULL, day date NOT NULL);
CREATE TABLE event (seq bigint NOT NULL, owner bigint, line integer, memo text);
CREATE TABLE note (owner bigint NOT NULL, body text NOT NULL);
ALTER TABLE owner ADD PRIMARY KEY (id);
ALTER TABLE kind ADD PRIMARY KEY (code);
ALTER TABLE item ADD PRIMARY KEY (owner, line);
ALTER TABLE event ADD PRIMARY KEY (seq);
ALTER TABLE item ADD FOREIGN KEY (owner) REFERENCES owner (id);
ALTER TABLE item ADD FOREIGN KEY (kind) REFERENCES kind (code);
ALTER TABLE event ADD FOREIGN KEY (owner, line) REFERENCES item (owner, line);
ALTER TABLE note ADD FOREIGN KEY (owner) REFERENCES owner (id);
ALTER TABLE owner ADD CONSTRAINT credit_ok CHECK (credit >= 0);
";

/// The fixture's concrete queries, whose answers a row-order variant keeps (as bags).
const QUERIES: [(&str, &str); 2] = [
    ("Q1", "SELECT o.name, sum(i.qty) AS total, count(*) AS lines FROM owner o JOIN item i ON i.owner = o.id GROUP BY o.name"),
    ("Q2", "SELECT k.grp, count(*) AS n, min(e.memo) AS first_memo FROM event e JOIN item i ON i.owner = e.owner AND i.line = e.line JOIN kind k ON k.code = i.kind GROUP BY k.grp"),
];

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("gendb-data-tools-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(path: &Path, fields: Vec<Field>, columns: Vec<ArrayRef>) {
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    let batch = RecordBatch::try_new(Arc::new(Schema::new(fields)), columns).unwrap();
    let mut writer = parquet::arrow::ArrowWriter::try_new(std::fs::File::create(path).unwrap(), batch.schema(), None).unwrap();
    writer.write(&batch).unwrap();
    writer.close().unwrap();
}

fn int64(values: Vec<Option<i64>>) -> ArrayRef {
    Arc::new(Int64Array::from(values))
}

fn int32(values: Vec<Option<i32>>) -> ArrayRef {
    Arc::new(Int32Array::from(values))
}

fn text(values: Vec<Option<String>>) -> ArrayRef {
    Arc::new(StringArray::from(values))
}

fn decimal(values: Vec<i128>, p: u8, s: i8) -> ArrayRef {
    Arc::new(Decimal128Array::from(values).with_precision_and_scale(p, s).unwrap())
}

fn date(values: Vec<Option<i32>>) -> ArrayRef {
    Arc::new(Date32Array::from(values))
}

/// The fixture folder under `root`: 40 owners (dense keys in key order), 4 kinds, 1 to 4 lines per owner, 60 events
/// (every fifth without an item: MATCH SIMPLE), 50 notes. `plant` adds one violation of each kind to `owner`: a
/// duplicate key, a negative credit (the CHECK), a NULL name (NOT NULL), and an item of an absent owner.
fn fixture(root: &Path, plant: bool) -> PathBuf {
    std::fs::create_dir_all(root).unwrap();
    std::fs::write(root.join("schema.sql"), SCHEMA).unwrap();
    std::fs::create_dir_all(root.join("queries")).unwrap();
    for (name, sql) in QUERIES {
        std::fs::write(root.join("queries").join(format!("{name}.sql")), format!("{sql};\n")).unwrap();
    }
    std::fs::write(root.join("queries/Q3.sql"), "-- $1 last bigint\nSELECT count(*) AS n FROM event WHERE seq < $1;\n").unwrap();
    std::fs::write(root.join("bindings.json"), r#"{"queries": {"Q3": [{"binding_id": "v0", "arguments": ["30"]}]}}"#).unwrap();
    let data = root.join("data").join(SCALE);
    let field = |name: &str, ty: DataType, nullable: bool| Field::new(name, ty, nullable);

    let mut ids: Vec<i64> = (1..=40).collect();
    let mut names: Vec<Option<String>> = ids.iter().map(|i| Some(format!("owner-{i:02}"))).collect();
    let mut credits: Vec<i128> = ids.iter().map(|&i| i128::from(i) * 125).collect();
    let mut born: Vec<Option<i32>> = ids.iter().map(|&i| (i % 3 != 0).then_some(7000 + i as i32)).collect();
    if plant {
        ids.extend([5, 41, 42]);
        names.extend([Some("again".into()), Some("negative".into()), None]);
        credits.extend([10, -1, 10]);
        born.extend([None, None, None]);
    }
    let name_field = field("name", DataType::Utf8, plant);
    write(
        &data.join("owner.parquet"),
        vec![field("id", DataType::Int64, false), name_field, field("credit", DataType::Decimal128(15, 2), false), field("born", DataType::Date32, true)],
        vec![int64(ids.into_iter().map(Some).collect()), text(names), decimal(credits, 15, 2), date(born)],
    );
    let codes = ["a", "b", "c", "d"];
    write(
        &data.join("kind.parquet"),
        vec![field("code", DataType::Utf8, false), field("grp", DataType::Utf8, false)],
        vec![text(codes.iter().map(|c| Some(c.to_string())).collect()), text(["x", "y", "x", "y"].iter().map(|g| Some(g.to_string())).collect())],
    );
    let mut items: Vec<(i64, i32)> = (1..=40i64).flat_map(|o| (1..=(o % 4 + 1) as i32).map(move |l| (o, l))).collect();
    if plant {
        items.push((999, 1));
    }
    write(
        &data.join("item.parquet"),
        vec![
            field("owner", DataType::Int64, false),
            field("line", DataType::Int32, false),
            field("kind", DataType::Utf8, false),
            field("qty", DataType::Decimal128(12, 4), false),
            field("day", DataType::Date32, false),
        ],
        vec![
            int64(items.iter().map(|(o, _)| Some(*o)).collect()),
            int32(items.iter().map(|(_, l)| Some(*l)).collect()),
            text(items.iter().map(|(o, l)| Some(codes[(*o as usize + *l as usize) % 4].to_string())).collect()),
            decimal(items.iter().map(|(o, l)| i128::from(*o) * 10_000 + i128::from(*l)).collect(), 12, 4),
            date(items.iter().map(|(o, l)| Some(18_000 + (*o as i32) * 3 + l)).collect()),
        ],
    );
    let events: Vec<(i64, Option<(i64, i32)>)> = (1..=60i64).map(|s| (s, (s % 5 != 0).then(|| items[(s as usize * 7) % 100]))).collect();
    write(
        &data.join("event.parquet"),
        vec![field("seq", DataType::Int64, false), field("owner", DataType::Int64, true), field("line", DataType::Int32, true), field("memo", DataType::Utf8, true)],
        vec![
            int64(events.iter().map(|(s, _)| Some(*s)).collect()),
            int64(events.iter().map(|(_, k)| k.map(|k| k.0)).collect()),
            int32(events.iter().map(|(_, k)| k.map(|k| k.1)).collect()),
            text(events.iter().map(|(s, _)| (s % 4 != 0).then(|| format!("memo {s}"))).collect()),
        ],
    );
    write(
        &data.join("note.parquet"),
        vec![field("owner", DataType::Int64, false), field("body", DataType::Utf8, false)],
        vec![int64((0..50).map(|k| Some(k % 40 + 1)).collect()), text((0..50).map(|k| Some(format!("note {k}"))).collect())],
    );
    root.to_path_buf()
}

fn folder(root: &Path) -> WorkloadFolder {
    WorkloadFolder::read(root, Settings { scale: Some(SCALE.into()), ..Settings::default() }).unwrap()
}

fn tools() -> (SqlParser, DuckdbHelper) {
    (SqlParser::from_environment().unwrap(), DuckdbHelper::from_environment(None).unwrap())
}

/// The rows of `queries` over the folder's data at the fixture scale, each table a view named as the table.
fn rows_of(folder: &WorkloadFolder, queries: Vec<String>, work: &Path) -> Vec<Vec<Vec<Option<String>>>> {
    let files = FileFacts::of_dataset(&folder.schema.dataset(&folder.locations(SCALE).unwrap())).unwrap();
    let statements = input_views(&folder.schema, &files, |i| ident(&folder.schema.tables[i].name)).unwrap();
    let result = DuckdbHelper::from_environment(None).unwrap().run(&Job { statements, queries, outputs: vec![] }, work).unwrap();
    result.queries.into_iter().map(|q| q.rows).collect()
}

fn sorted(mut rows: Vec<Vec<Option<String>>>) -> Vec<Vec<Option<String>>> {
    rows.sort();
    rows
}

fn recipe(dir: &Path, name: &str, steps: Value) -> PathBuf {
    let path = dir.join(format!("{name}.json"));
    std::fs::write(&path, json!({"format": "gendb.data_variant_recipe.v1", "steps": steps}).to_string()).unwrap();
    path
}

#[test]
#[ignore = "needs DuckDB 1.5.6, pyarrow and the SQL frontend"]
fn validation_passes_and_names_planted_violations() {
    let (parser, helper) = tools();
    let dir = scratch("validation");
    let good = folder(&fixture(&dir.join("good"), false));
    good.check_data(SCALE).unwrap();
    let declared = Declared::read(&good, &parser, &dir.join("frontend")).unwrap();
    let record = validate(&good, SCALE, &declared, &helper, &dir.join("work-good")).unwrap();
    assert_eq!(record["status"], "passed", "{record:#}");
    assert_eq!(record["tests"].as_array().unwrap().len(), 5 + 9, "one NOT NULL test per table and one per declaration");
    assert!(refusal(&record).is_none() && !dir.join("work-good").exists());

    let bad = folder(&fixture(&dir.join("bad"), true));
    let record = validate(&bad, SCALE, &declared, &helper, &dir.join("work-bad")).unwrap();
    assert_eq!(record["status"], "violated");
    let violations = |constraint: &str, table: &str| {
        record["tests"].as_array().unwrap().iter().find(|t| t["constraint"] == constraint && t["table"] == table).map(|t| (t["violations"].as_u64().unwrap(), t["sample"].clone())).unwrap()
    };
    let (count, sample) = violations("primary_key", "owner");
    assert_eq!((count, &sample["rows"]), (1, &json!([["5", "2"]])), "the duplicated key and its row count");
    let (count, sample) = violations("check", "owner");
    assert_eq!((count, sample["rows"][0][1].as_str()), (1, Some("negative")));
    assert_eq!(violations("not_null", "owner").0, 1);
    let (count, sample) = violations("foreign_key", "item");
    assert_eq!((count, sample["rows"][0][0].as_str()), (1, Some("999")), "the item of an absent owner");
    let error = refusal(&record).unwrap();
    assert_eq!(error.reason, "constraint_violation");
    assert!(error.detail.contains("owner CONSTRAINT credit_ok CHECK (credit >= 0): 1 violating rows") && error.detail.contains("PRIMARY KEY (id)"), "{error}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
#[ignore = "needs DuckDB 1.5.6, pyarrow and the SQL frontend"]
fn every_transformation_gives_a_valid_variant_with_the_same_bytes_twice() {
    let (parser, helper) = tools();
    let dir = scratch("variants");
    let input = folder(&fixture(&dir.join("input"), false));
    let recipes = [
        ("v1", json!([{"kind": "row_order", "seed": 11}])),
        ("v2", json!([{"kind": "delete_and_append", "delete": 0.2, "append": 0.3, "seed": 12}])),
        ("v2-copy-all", json!([{"kind": "delete_and_append", "delete": 0, "append": 1, "seed": 12}])),
        ("v3-sparse", json!([{"kind": "key_remap", "form": "sparse", "factor": 1000, "offset": 7}])),
        ("v3-permuted", json!([{"kind": "key_remap", "form": "permuted", "seed": 13}])),
        ("v4", json!([{"kind": "other_scale", "fraction": 0.3, "seed": 14}])),
        ("all", json!([{"kind": "row_order", "seed": 1}, {"kind": "delete_and_append", "delete": 0.1, "append": 0.1, "seed": 2},
            {"kind": "key_remap", "form": "permuted", "seed": 3}, {"kind": "key_remap", "form": "sparse", "factor": 3, "offset": 1}, {"kind": "other_scale", "fraction": 0.5, "seed": 4}])),
    ];
    for (name, steps) in recipes {
        let file = recipe(&dir, name, steps);
        let first = data_variant(&input, SCALE, &file, &dir.join(format!("{name}-a")), &parser, &helper).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(first["status"], "valid", "{name}: {first:#}");
        assert_eq!(first["constraint_validation"]["status"], "passed");
        let second = data_variant(&input, SCALE, &file, &dir.join(format!("{name}-b")), &parser, &helper).unwrap();
        let variant = folder(&dir.join(format!("{name}-a")));
        variant.check_data(SCALE).unwrap();
        assert!(variant.check_queries(&parser, &dir.join(format!("{name}-queries"))).is_ok(), "{name}: the copied queries translate");
        for table in &input.schema.tables {
            let file = format!("data/{SCALE}/{}.parquet", table.name);
            let (a, b) = (std::fs::read(dir.join(format!("{name}-a")).join(&file)).unwrap(), std::fs::read(dir.join(format!("{name}-b")).join(&file)).unwrap());
            assert!(a == b, "{name} {file}: the same recipe on the same input gives the same bytes");
        }
        assert_eq!(first["tables"], second["tables"]);
        assert!(variant.bindings_file(SCALE).is_some() && dir.join(format!("{name}-a/variant.json")).is_file() && !dir.join(format!("{name}-a/work")).exists());
        let rows = |table: &str| (first["tables"][table]["input_rows"].as_u64().unwrap(), first["tables"][table]["output_rows"].as_u64().unwrap());
        match name {
            "v1" | "v3-sparse" | "v3-permuted" => assert!(input.schema.tables.iter().all(|t| rows(&t.name).0 == rows(&t.name).1), "{name}: same rows"),
            "v2" => {
                assert_eq!(first["steps"][0]["no_appends"], json!([]), "every table of the fixture takes copies: {first:#}");
                let keys = rows_of(&variant, vec!["SELECT count(*) FILTER (WHERE id <= 40), max(id) FROM owner".into()], &dir.join("v2-keys"));
                let kept: u64 = keys[0][0][0].as_deref().unwrap().parse().unwrap();
                let fresh: i64 = keys[0][0][1].as_deref().unwrap().parse().unwrap();
                assert!(kept < 40 && fresh > 40, "rows were deleted and copies took fresh keys: {keys:?}");
            }
            "v2-copy-all" => {
                assert!(input.schema.tables.iter().all(|t| rows(&t.name).1 == 2 * rows(&t.name).0), "{name}: every row copied once");
                let keys = rows_of(&variant, vec!["SELECT max(id) FROM owner".into(), "SELECT code FROM kind ORDER BY gendb__row".into(), "SELECT max(line) FROM item".into()], &dir.join("copy-keys"));
                assert_eq!(keys[0], [[Some("80".to_string())]], "integer keys: the maximum plus the rank");
                let codes: Vec<&str> = keys[1].iter().map(|r| r[0].as_deref().unwrap()).collect();
                assert_eq!(codes, ["a", "b", "c", "d", "d-1", "d-2", "d-3", "d-4"], "text keys: the largest followed by -<rank>, at the end");
                assert_eq!(keys[2], [[Some("104".to_string())]], "the line number is the origin of item's key");
            }
            "v4" => assert!(input.schema.tables.iter().all(|t| rows(&t.name).1 <= rows(&t.name).0) && rows("note").1 < rows("note").0),
            _ => {}
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
#[ignore = "needs DuckDB 1.5.6, pyarrow and the SQL frontend"]
fn key_remap_keeps_foreign_key_partners_and_leaves_a_compared_domain_alone() {
    let (parser, helper) = tools();
    let dir = scratch("remap");
    let input = folder(&fixture(&dir.join("input"), false));
    let joins = vec![
        "SELECT count(*) FROM item i JOIN owner o ON o.id = i.owner".to_string(),
        "SELECT count(*) FROM event e JOIN item i ON i.owner = e.owner AND i.line = e.line".to_string(),
        "SELECT count(*) FROM note n JOIN owner o ON o.id = n.owner".to_string(),
        "SELECT count(*) FROM item i JOIN kind k ON k.code = i.kind".to_string(),
        "SELECT min(id), max(id), min(seq), max(seq) FROM owner, event".to_string(),
    ];
    let before = rows_of(&input, joins.clone(), &dir.join("before"));
    for (name, step) in [
        ("sparse", json!({"kind": "key_remap", "form": "sparse", "factor": 1000, "offset": 7})),
        ("permuted", json!({"kind": "key_remap", "form": "permuted", "seed": 5})),
    ] {
        let record = data_variant(&input, SCALE, &recipe(&dir, name, json!([step])), &dir.join(name), &parser, &helper).unwrap();
        let compared = json!({"columns": ["event.seq"], "reason": "Q3 compares event.seq with a parameter"});
        let skipped = match name {
            "sparse" => json!([{"columns": ["kind.code", "item.kind"], "reason": "type Utf8: the sparse form maps integers"}, compared]),
            _ => json!([compared]),
        };
        assert_eq!(record["steps"][0]["skipped"], skipped, "{name}");
        let after = rows_of(&folder(&dir.join(name)), joins.clone(), &dir.join(format!("{name}-after")));
        assert_eq!(after[..4], before[..4], "{name}: every foreign key keeps its partners");
        assert_eq!((after[4][0][2].clone(), after[4][0][3].clone()), (before[4][0][2].clone(), before[4][0][3].clone()), "{name}: event.seq untouched");
        if name == "sparse" {
            assert_eq!((after[4][0][0].as_deref(), after[4][0][1].as_deref()), (Some("1007"), Some("40007")));
        } else {
            let ids = rows_of(&folder(&dir.join(name)), vec!["SELECT id FROM owner ORDER BY gendb__row".into()], &dir.join("ids"));
            let ids: Vec<i64> = ids[0].iter().map(|r| r[0].as_deref().unwrap().parse().unwrap()).collect();
            let mut set = ids.clone();
            set.sort();
            assert_eq!(set, (1..=40).collect::<Vec<_>>(), "permuted: the same values");
            assert_ne!(ids, set, "permuted: no longer in row order");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
#[ignore = "needs DuckDB 1.5.6, pyarrow and the SQL frontend"]
fn row_order_keeps_the_answers_as_bags() {
    let (parser, helper) = tools();
    let dir = scratch("row-order");
    let input = folder(&fixture(&dir.join("input"), false));
    data_variant(&input, SCALE, &recipe(&dir, "v1", json!([{"kind": "row_order", "seed": 99}])), &dir.join("v1"), &parser, &helper).unwrap();
    let variant = folder(&dir.join("v1"));
    let queries: Vec<String> = QUERIES.iter().map(|(_, sql)| sql.to_string()).collect();
    let (before, after) = (rows_of(&input, queries.clone(), &dir.join("a")), rows_of(&variant, queries, &dir.join("b")));
    for (q, (b, a)) in before.into_iter().zip(after).enumerate() {
        assert!(!b.is_empty(), "Q{} has rows", q + 1);
        assert_eq!(sorted(a), sorted(b), "Q{}: the same bag of rows", q + 1);
    }
    let order = rows_of(&variant, vec!["SELECT id FROM owner ORDER BY gendb__row".into()], &dir.join("order"));
    let ids: Vec<i64> = order[0].iter().map(|r| r[0].as_deref().unwrap().parse().unwrap()).collect();
    assert!(ids.windows(2).any(|w| w[0] > w[1]), "the rows are in another order: {ids:?}");
    std::fs::remove_dir_all(&dir).unwrap();
}
