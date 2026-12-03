//! The cases' disk limit: one rule for every step that writes case data (a case's build at either size, the baselines'
//! stores of its check, its capture and the storage assets built at it).
//!
//! The limit is the run's `case_disk_bytes`; a session's **share** is that limit over the run's sessions that hold
//! cases at the same time (`generalization::subjects::template`: template mode the query sessions that run at once,
//! `max_concurrent_queries`, at most the run's count `controller::request::CasesRequest::sessions`, and the workload
//! storage session alone, since it runs before them; engine mode one, the engine), so a session that builds cases
//! first does not take the others' room; a session's close gives back the prepared data of the cases that no open
//! session holds (`generalization::case_set`, release at close). A session's **own use** is every byte of the case
//! folders it made (`<key>-<name>`: data, prepared data, stores, records) and of the recorded storage assets at their
//! captures (`assets`), each file once by its inode ([`blocks_once`]: an extension's inherited parts are hard links of
//! its base's, so they are counted once, as the disk holds them). A write first estimates its bytes and goes on when the estimate fits the writer's **room**: a
//! session's share less its own use, and never more than the limit less the run's use (the second bound); for the operator's
//! commands (no session) the limit less the run's use. Otherwise it is refused (`case_disk_limit`,
//! `prompts::texts::MSG_DISK_LIMIT`) with the estimate, the room, the run's use and limit, the session's own use and
//! share, and the largest cases it made and does not hold. While every session stays within its share, the run's cases
//! stay within the limit and another session's data never refuses a write that fits the share.
//!
//! **Estimates**, from the case's own data (its statistics and its Parquet files), of what each step of a case's path
//! writes:
//! - a build: its Parquet data (the generator's run is also bounded by the room: the sandbox stops it there);
//! - a check: its stores (DuckDB's, then Umbra's, one at a time, each removed before the next step);
//! - `case_add`: the capture ([`capture_bytes`]): every value twice, in the Arrow IPC streams and the native column
//!   files (`gendb_storage::io`). Per row and column: the native width (I64 and U64 8, I32, U32 and Date32 4, Decimal
//!   16, Bool 1, a string's offset 8) and the IPC width (the same, but Bool one bit and a string's offset 4); a nullable
//!   column one byte and one bit more; every string's bytes twice. The flat storages over the capture are hard links of
//!   its column files (no byte more). `prepared/` is about 1.01 times this (IPC padding,
//!   the preparation's records), so every estimate adds [`MARGIN_PERCENT`].
//!
//! A held case keeps its Parquet data and its capture: **its whole path** ([`CasePath`]), typically 2.4 to 4.3 times its data
//! size (more for many short values, less for long strings). The check's stores come before the capture and are
//! smaller (Umbra's store about 0.7 of its case's capture at most; DuckDB's compressed store less, inference), so a
//! room that holds the capture holds them. The whole path is tested at a case-size `case_build` (from its trial's data
//! scaled to its data size), again before `case_check` loads anything (from the built data) and at `case_add`; a
//! refusal there names the largest `data_bytes` that fits ([`Sizing`]).
//!
//! Trust: host code. Bytes are allocated blocks, each inode once ([`blocks_once`]).

use super::assets;
use super::sandbox::disk_use;
use crate::workload_folder::FolderError;
use crate::workload_folder::schema::Schema;
use gendb_artifacts::ColType;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// The margin every estimate adds (module documentation), in percent.
pub const MARGIN_PERCENT: u64 = 5;

/// The session a write belongs to: its case folders' prefix (`<key>-`), the number of the run's sessions that can hold
/// cases (its share is the limit over them), and the case folders it holds (they are not offered for release).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiskShare {
    pub key: String,
    pub sessions: u64,
    pub held: Vec<PathBuf>,
}

/// The cases' disk as a write sees it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiskUse {
    pub run_bytes: u64,
    pub limit_bytes: u64,
    /// The session's own use and share (none for the operator's commands).
    pub own: Option<(u64, u64)>,
}

impl DiskUse {
    /// The disk of the cases under `cases_root` against `limit_bytes`, with the session `share` when there is one.
    pub fn of(cases_root: &Path, limit_bytes: u64, share: Option<&DiskShare>) -> DiskUse {
        let run_bytes = run_bytes(cases_root);
        let own = share.map(|s| (own_bytes(cases_root, &s.key), limit_bytes / s.sessions.max(1)));
        DiskUse { run_bytes, limit_bytes, own }
    }

    /// What a write may use (module documentation): a session's share less its own use, at most the limit less the run's
    /// use; the operator's commands the latter.
    pub fn room(&self) -> u64 {
        let run_room = self.limit_bytes.saturating_sub(self.run_bytes);
        match self.own {
            Some((own, share)) => share.saturating_sub(own).min(run_room),
            None => run_room,
        }
    }

    /// As tool results and facts show it.
    pub fn view(&self) -> Value {
        let (own, share) = self.own.map_or((Value::Null, Value::Null), |(own, share)| (json!(own), json!(share)));
        json!({"used_bytes":self.run_bytes,"limit_bytes":self.limit_bytes,"own_bytes":own,"share_bytes":share,"room_bytes":self.room()})
    }
}

/// The bytes of the case folders under `cases_root` named `<key>-...` and of the recorded assets at their captures,
/// each file's blocks once ([`blocks_once`]).
fn own_bytes(cases_root: &Path, key: &str) -> u64 {
    let prefix = format!("{key}-");
    let own = |name: &str| name.starts_with(&prefix);
    let mut directories: Vec<PathBuf> = std::fs::read_dir(cases_root).into_iter().flatten().flatten().filter(|e| e.file_name().to_str().is_some_and(own)).map(|e| e.path()).collect();
    directories.extend(assets::recorded(cases_root).into_iter().filter(|a| own(&a.case)).map(|a| a.directory));
    blocks_once(&directories)
}

/// Every byte the run's cases use: under the cases' directory `cases_root` and in the recorded assets at their
/// captures, each file once ([`blocks_once`]).
pub fn run_bytes(cases_root: &Path) -> u64 {
    let mut directories: Vec<PathBuf> = vec![cases_root.to_path_buf()];
    directories.extend(assets::recorded(cases_root).into_iter().map(|a| a.directory));
    blocks_once(&directories)
}

/// The allocated blocks of every file under `directories` (those that exist), each file once by its inode: a
/// storage that extends another stores its inherited parts as hard links of the other's part files, and a directory
/// named twice adds nothing, so the count is what the disk holds (counting each asset directory in full would count
/// the shared blocks more than once).
pub fn blocks_once(directories: &[PathBuf]) -> u64 {
    use std::os::unix::fs::MetadataExt;
    let mut seen = std::collections::HashSet::new();
    let mut bytes = 0u64;
    let mut pending: Vec<PathBuf> = directories.iter().filter(|d| d.is_dir()).cloned().collect();
    while let Some(next) = pending.pop() {
        let Ok(entries) = std::fs::read_dir(&next) else { continue };
        for entry in entries.flatten() {
            let Ok(meta) = entry.metadata() else { continue };
            if meta.is_dir() {
                pending.push(entry.path());
            } else if seen.insert((meta.dev(), meta.ino())) {
                bytes = bytes.saturating_add(meta.blocks() * 512);
            }
        }
    }
    bytes
}

/// The case folders the session made (held or not), largest first (at most three), with their bytes. The refusal
/// says what each tool frees of them.
fn largest_own(cases_root: &Path, share: &DiskShare) -> Vec<(String, u64)> {
    let prefix = format!("{}-", share.key);
    let mut folders: Vec<(String, u64)> = std::fs::read_dir(cases_root)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.file_name().to_str().is_some_and(|n| n.starts_with(&prefix)))
        .map(|e| (e.file_name().to_string_lossy().trim_start_matches(&prefix).to_string(), disk_use(&e.path()).0))
        .filter(|(_, bytes)| *bytes > 0)
        .collect();
    folders.sort_by(|a, b| b.1.cmp(&a.1));
    folders.truncate(3);
    folders
}

/// Bytes as the facts show them (GB, MB or bytes).
fn gb(bytes: u64) -> String {
    crate::prompts::data_sections::format::size(&json!(bytes))
}

/// How a refusal names the largest data size that fits ([`check_room`]): the case's path, and the bytes of the case
/// that a rebuild at another size frees first (its data on disk now; 0 before a build).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sizing {
    pub path: CasePath,
    pub freed_bytes: u64,
}

/// The rule (module documentation): `Ok` with the disk as it stands when `estimate` bytes of `what` fit the room, else
/// the refusal; with `sizing`, the refusal also names the largest `data_bytes` of the case that fits.
pub fn check_room(cases_root: &Path, limit_bytes: u64, share: Option<&DiskShare>, what: &str, estimate: u64, sizing: Option<&Sizing>) -> Result<DiskUse, FolderError> {
    let disk = DiskUse::of(cases_root, limit_bytes, share);
    if estimate <= disk.room() {
        return Ok(disk);
    }
    let largest = share.map(|s| largest_own(cases_root, s)).unwrap_or_default();
    Err(refusal(&disk, share.map(|s| s.sessions), &largest, what, estimate, sizing))
}

/// The refusal of a write of `estimate` bytes of `what` that does not fit the room of `disk` (module documentation):
/// the run's `sessions` when a session writes, the largest cases it made (`largest`: names and bytes; the text says what
/// each tool frees of them),
/// and with `sizing` the largest data size of the case that fits.
pub fn refusal(disk: &DiskUse, sessions: Option<u64>, largest: &[(String, u64)], what: &str, estimate: u64, sizing: Option<&Sizing>) -> FolderError {
    let limit_bytes = disk.limit_bytes;
    let list = if largest.is_empty() { "none".to_string() } else { largest.iter().map(|(name, bytes)| format!("`cases/{name}` ({})", gb(*bytes))).collect::<Vec<_>>().join(", ") };
    let (free, total) = match disk.own {
        Some((_, share)) => (disk.room(), share),
        None => (disk.room(), limit_bytes),
    };
    let mut text = crate::prompts::texts::MSG_DISK_LIMIT.to_string();
    for value in [gb(estimate), gb(free), gb(total)] {
        text = text.replacen("<GB>", &value, 1);
    }
    let whose = if disk.own.is_some() { "your session's" } else { "the run's" };
    let message = crate::prompts::assembly::message(&text, &[("<list>", &list), ("<whose>", whose)]);
    // The write named as a sentence's subject (`what`: "a capture" -> "A capture").
    let what = what.char_indices().next().map_or_else(String::new, |(_, first)| first.to_uppercase().collect::<String>() + &what[first.len_utf8()..]);
    let facts = match (disk.own, sessions) {
        (Some((own, share_bytes)), Some(sessions)) => format!(" {what}: about {} (an estimate). Your session's share is the case disk limit ({}) over {} at a time: {}; your session's cases use {}; the run's cases use {}.",
            gb(estimate), gb(limit_bytes), if sessions == 1 { "1 session".to_string() } else { format!("{sessions} sessions") }, gb(share_bytes), gb(own), gb(disk.run_bytes)),
        _ => format!(" {what}: about {} (an estimate). The run's cases use {} of the case disk limit {}.", gb(estimate), gb(disk.run_bytes), gb(limit_bytes)),
    };
    let largest = sizing.map(|sizing| {
        let path = &sizing.path;
        let times = path.whole_need() as f64 / path.data_bytes.max(1) as f64;
        format!(" The largest `data_bytes` of this case that fits now: about {} (its data and its capture need about {times:.1} times its data size, with a {MARGIN_PERCENT}% margin).",
            gb(path.largest_fitting(disk.room().saturating_add(sizing.freed_bytes))))
    }).unwrap_or_default();
    FolderError::new("case_disk_limit", format!("{message}{facts}{largest}"))
}

/// The bits one row of a column of `ty` takes in the capture's two copies (module documentation), without a string's
/// own bytes and without a nullable column's validity.
fn capture_bits(ty: ColType) -> u64 {
    match ty {
        ColType::I64 | ColType::U64 => 64 + 64,
        ColType::I32 | ColType::U32 | ColType::Date32 => 32 + 32,
        ColType::Decimal { .. } => 128 + 128,
        ColType::Bool => 8 + 1,
        ColType::Utf8 | ColType::Binary => 64 + 32,
    }
}

/// The bytes a case's capture writes (module documentation), from the data's statistics `statistics` (the `statistics`
/// of a build record or a generator run's record): each string column's bytes are its recorded text bytes; a record
/// made before those has the table's text less its delimiters instead, an upper bound of its strings' bytes. `None`
/// without the tables' statistics.
pub fn capture_bytes(schema: &Schema, statistics: &Value) -> Option<u64> {
    let tables = statistics["tables"].as_object()?;
    let mut bytes = 0u64;
    for table in &schema.tables {
        let Some(stats) = tables.get(&table.name) else { continue };
        let rows = stats["rows"].as_u64().unwrap_or(0);
        let bits: u64 = table.fields.iter().map(|f| capture_bits(f.ty) + if f.nullable { 8 + 1 } else { 0 }).sum();
        let strings = table.fields.iter().filter(|f| matches!(f.ty, ColType::Utf8 | ColType::Binary));
        let measured: Option<u64> = strings.map(|f| stats["columns"][&f.name]["text_bytes"].as_u64()).sum();
        let string_bytes = measured.unwrap_or_else(|| stats["text_bytes"].as_u64().unwrap_or(0).saturating_sub(rows.saturating_mul(table.fields.len() as u64 + 1)));
        bytes = bytes.saturating_add(rows.saturating_mul(bits).div_ceil(8)).saturating_add(string_bytes.saturating_mul(2));
    }
    Some(bytes)
}

/// `bytes` with the estimates' margin ([`MARGIN_PERCENT`]).
pub fn with_margin(bytes: u64) -> u64 {
    bytes.saturating_add(bytes.div_ceil(100).saturating_mul(MARGIN_PERCENT))
}

/// A case's whole path on disk (module documentation) at `data_bytes` of data size: its Parquet data and its capture.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CasePath {
    pub data_bytes: u64,
    pub parquet_bytes: u64,
    pub capture_bytes: u64,
}

impl CasePath {
    /// The path of data with the statistics `statistics`, the data size `data_bytes` and `parquet_bytes` of Parquet
    /// files; `None` without the tables' statistics.
    pub fn of(schema: &Schema, statistics: &Value, data_bytes: u64, parquet_bytes: u64) -> Option<CasePath> {
        Some(CasePath { data_bytes, parquet_bytes, capture_bytes: capture_bytes(schema, statistics)? })
    }

    /// The path of a generator run's output (a record of `runs/`, or one of a trial's two runs in `determinism.json`:
    /// its `statistics`, `data_bytes` and `files`); `None` when the run kept no data.
    pub fn of_run(schema: &Schema, run: &Value) -> Option<CasePath> {
        let parquet = run["files"].as_object()?.values().flat_map(|files| files.as_array().into_iter().flatten()).filter_map(|f| f["bytes"].as_u64()).sum();
        Self::of(schema, &run["statistics"], run["data_bytes"].as_u64()?, parquet)
    }

    /// The same data's path at `data_bytes` of data size: each part in proportion (an estimate from a smaller run of
    /// the same generator; the margin and the later tests cover the difference).
    pub fn scaled(&self, data_bytes: u64) -> CasePath {
        let scale = |bytes: u64| u64::try_from(u128::from(bytes) * u128::from(data_bytes) / u128::from(self.data_bytes.max(1))).unwrap_or(u64::MAX);
        CasePath { data_bytes, parquet_bytes: scale(self.parquet_bytes), capture_bytes: scale(self.capture_bytes) }
    }

    /// What `case_add` writes, with the margin.
    pub fn capture_need(&self) -> u64 {
        with_margin(self.capture_bytes)
    }

    /// What the whole path writes (the data and the capture), with the margin.
    pub fn whole_need(&self) -> u64 {
        with_margin(self.parquet_bytes.saturating_add(self.capture_bytes))
    }

    /// The largest data size of the same data whose whole path fits `room` bytes.
    pub fn largest_fitting(&self, room: u64) -> u64 {
        u64::try_from(u128::from(room) * u128::from(self.data_bytes) / u128::from(self.whole_need().max(1))).unwrap_or(u64::MAX)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A session's write goes on when it fits the session's share, whatever other sessions hold; it is refused with the
    /// use, the limit, the session's own use and share and the largest cases it made and does not hold; the operator's commands
    /// (no session) are bounded by the run's limit.
    /// A session's share is the limit over the sessions that hold cases at the same time, less its own use; the limit
    /// less the run's use is the second bound; the operator's commands have the latter only. The refusals name the estimate, the
    /// room, the largest cases to free, the share over those sessions, the session's use and the run's use.
    #[test]
    fn a_session_writes_within_its_share() {
        let root = crate::controller::test_support::scratch_root("case-disk-share");
        let cases = root.join("generalization/cases");
        let write = |folder: &str, bytes: usize| {
            std::fs::create_dir_all(cases.join(folder)).unwrap();
            std::fs::write(cases.join(folder).join("data.bin"), vec![1u8; bytes]).unwrap();
        };
        for (folder, bytes) in [("q02-a", 3_000_000usize), ("q02-b", 1_000_000), ("q03-x", 9_000_000)] {
            write(folder, bytes);
        }
        let share = DiskShare { key: "q02".into(), sessions: 2, held: vec![cases.join("q02-b")] };
        // Limit 20 MB over the run's 2 sessions: a share of 10 MB; the session uses 4 MB, the run 13 MB.
        let disk = check_room(&cases, 20_000_000, Some(&share), "a trial build", 1_000_000, None).expect("a small write fits the share and the run's limit");
        assert!(disk.own.is_some_and(|(own, share)| own >= 4_000_000 && own < 4_200_000 && share == 10_000_000) && disk.run_bytes >= 13_000_000, "{disk:?}");
        assert!(disk.room() <= 6_000_000 && disk.room() > 5_700_000, "the share less the session's use: {disk:?}");
        let refused = check_room(&cases, 20_000_000, Some(&share), "a capture", 7_000_000, None).unwrap_err();
        assert_eq!(refused.reason, "case_disk_limit");
        // The refusal as the author reads it (shown with `--nocapture`): the estimate, the room in the share, the largest
        // cases to free, the share, the session's use and the run's use.
        println!("{}", refused.detail);
        // The run's use is what the disk holds (allocated blocks): at least the bytes written, and a file system may
        // hold more for a file just written (blocks past its end, freed later), so the texts are compared with it.
        let run_use = |at_least: u64| {
            let bytes = run_bytes(&cases);
            assert!(bytes >= at_least, "the run's cases hold {bytes} bytes, less than the {at_least} written");
            gb(bytes)
        };
        assert!(refused.detail.starts_with("this needs 7.00 MB and ") && refused.detail.contains(" of 10.00 MB are free for your session's cases.")
            && refused.detail.contains(" A capture: about 7.00 MB (an estimate).") && refused.detail.contains(&format!("the run's cases use {}.", run_use(13_000_000))),
            "{}", refused.detail);
        assert!(refused.detail.contains("The largest cases that you built: `cases/a` (") && refused.detail.contains(", `cases/b` (")
            && refused.detail.contains("a case that counts keeps its capture and the storages built at it until the session ends")
            && refused.detail.contains("Your session's share is the case disk limit (20.00 MB) over 2 sessions at a time: 10.00 MB; your session's cases use 4.")
            && !refused.detail.contains("cases/x"), "{}", refused.detail);
        // The second bound: another session's data past its share leaves the run over its limit; nothing more is written.
        write("q03-y", 11_000_000);
        let over = check_room(&cases, 20_000_000, Some(&share), "a trial build", 1_000_000, None).expect_err("the run's limit bounds every share");
        assert!(over.detail.starts_with("this needs 1.00 MB and 0 B of 10.00 MB are free for your session's cases.") && over.detail.contains(&format!("the run's cases use {}.", run_use(24_000_000))), "{}", over.detail);
        let root_refusal = check_room(&cases, 20_000_000, None, "an operator's build", 1, None).expect_err("the operator's commands keep the run's limit");
        assert!(root_refusal.detail.contains(" of 20.00 MB are free for the run's cases.") && root_refusal.detail.contains(&format!("The run's cases use {} ", run_use(24_000_000))), "{}", root_refusal.detail);
        let one = DiskShare { key: "q02".into(), sessions: 1, held: vec![] };
        let alone = check_room(&cases, 20_000_000, Some(&one), "a capture", 7_000_000, None).unwrap_err();
        assert!(alone.detail.contains("over 1 session at a time: 20.00 MB"), "{}", alone.detail);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Every file counts once: a storage that extends another holds its inherited parts as hard links
    /// of the other's part files, so the session's and the run's use count those blocks once, as the disk holds them,
    /// wherever the two asset directories are and however often a directory is named.
    #[test]
    fn a_hard_linked_part_counts_once() {
        let root = crate::controller::test_support::scratch_root("case-disk-inodes");
        let cases = root.join("generalization/cases");
        let (base, extension) = (root.join("library/assets/base"), root.join("library/assets/extension"));
        for dir in [&cases.join("q02-a"), &base, &extension] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(cases.join("q02-a/capture.bin"), vec![1u8; 2_000_000]).unwrap();
        std::fs::write(base.join("part-0000.bin"), vec![2u8; 3_000_000]).unwrap();
        std::fs::hard_link(base.join("part-0000.bin"), extension.join("part-0000.bin")).unwrap();
        std::fs::write(extension.join("part-0001.bin"), vec![3u8; 100_000]).unwrap();
        let both = blocks_once(&[base.clone(), extension.clone(), extension.clone()]);
        assert!((3_100_000..3_200_000).contains(&both), "the linked part once, the extension's own part once: {both}");
        for storage in ["base", "extension"] {
            super::assets::record(&cases, super::assets::CaseAsset { case: "q02-a".into(), capture: cases.join("q02-a"), storage: storage.into(), package: "p".into(), asset: "a".into(),
                directory: root.join("library/assets").join(storage), storage_bytes: 0, kind: "library".into(), built_unix_ms: 0 }).unwrap();
        }
        let disk = DiskUse::of(&cases, 100_000_000, Some(&DiskShare { key: "q02".into(), sessions: 1, held: vec![] }));
        assert!((5_100_000..5_300_000).contains(&disk.run_bytes) && disk.own.is_some_and(|(own, _)| own == disk.run_bytes), "{disk:?}");
        std::fs::remove_dir_all(&root).unwrap();
    }

    fn schema() -> Schema {
        let field = |name: &str, ty: ColType, nullable: bool| gendb_artifacts::ColumnSpec { name: name.into(), ty, nullable };
        Schema { tables: vec![crate::workload_folder::schema::TableShape { name: "t".into(), fields: vec![field("k", ColType::I64, false), field("p", ColType::Decimal { p: 15, s: 2 }, false),
            field("d", ColType::Date32, false), field("f", ColType::Bool, true), field("s", ColType::Utf8, false)] }], constraints: None }
    }

    /// The capture holds every value twice: per row the native and the IPC width of each column (a string's offsets 8
    /// and 4 bytes, Bool 1 byte and 1 bit, a nullable column's validity 1 byte and 1 bit) and every string's bytes twice;
    /// a record without the columns' text bytes bounds the strings by the table's text less its delimiters.
    #[test]
    fn the_capture_estimate_counts_both_copies_at_their_widths() {
        // 10 rows: bits per row 128 + 256 + 64 + (9 + 9) + 96 = 562; strings 70 bytes.
        let measured = json!({"tables":{"t":{"rows":10,"text_bytes":900,"columns":{"s":{"text_bytes":70}}},"absent":{"rows":5,"text_bytes":5}}});
        assert_eq!(capture_bytes(&schema(), &measured), Some((10 * 562u64).div_ceil(8) + 2 * 70));
        let older = json!({"tables":{"t":{"rows":10,"text_bytes":900,"columns":{"s":{}}}}});
        assert_eq!(capture_bytes(&schema(), &older), Some((10 * 562u64).div_ceil(8) + 2 * (900 - 10 * 6)), "the text less one delimiter per value and per line");
        assert_eq!(capture_bytes(&schema(), &json!({})), None);
        assert_eq!(with_margin(1_000), 1_050);
    }

    /// A case's path is its data and its capture; a smaller run's path scales in proportion; the largest data size that
    /// fits a room follows the path's bytes per byte of data, with the margin; a refusal with a sizing names it.
    #[test]
    fn the_whole_path_scales_and_names_the_largest_size_that_fits() {
        let run = json!({"data_bytes":1_000,"statistics":{"tables":{"t":{"rows":10,"text_bytes":900,"columns":{"s":{"text_bytes":70}}}}},
            "files":{"t":[{"bytes":300},{"bytes":100}]}});
        let path = CasePath::of_run(&schema(), &run).unwrap();
        assert_eq!(path, CasePath { data_bytes: 1_000, parquet_bytes: 400, capture_bytes: 843 });
        let big = path.scaled(1_000_000);
        assert_eq!((big.parquet_bytes, big.capture_bytes), (400_000, 843_000));
        assert_eq!((big.capture_need(), big.whole_need()), (885_150, 1_305_150));
        assert_eq!(big.largest_fitting(1_305_150), 1_000_000);
        assert!(big.largest_fitting(652_575).abs_diff(500_000) <= 1);
        assert_eq!(CasePath::of_run(&schema(), &json!({"data_bytes":1})), None, "a run that kept no data");
        let root = crate::controller::test_support::scratch_root("case-disk-sizing");
        let cases = root.join("generalization/cases");
        std::fs::create_dir_all(cases.join("q02-a")).unwrap();
        std::fs::write(cases.join("q02-a/data.bin"), vec![1u8; 300_000]).unwrap();
        let share = DiskShare { key: "q02".into(), sessions: 1, held: vec![] };
        let sizing = Sizing { path: big, freed_bytes: 0 };
        let refused = check_room(&cases, 1_000_000, Some(&share), "the case's whole path", big.whole_need(), Some(&sizing)).unwrap_err();
        println!("{}", refused.detail);
        assert!(refused.detail.contains(" The largest `data_bytes` of this case that fits now: about ") && refused.detail.contains("(its data and its capture need about 1.3 times its data size, with a 5% margin)."),
            "{}", refused.detail);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
