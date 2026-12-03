//! The sandbox a case generator runs in: no network, writes only into one
//! directory, a hard limit on that directory's disk use, and the measurements of the run.
//!
//! The child process, before it executes the generator ([`run`]):
//! 1. leads a process group of its own, so the whole group is stopped at a limit and after the run;
//! 2. enters a new user namespace (its own user and group id mapped to themselves) and a new network namespace, which
//!    has no interface but a loopback that is down: no connection leaves the process tree;
//! 3. sets `no_new_privs` and restricts itself with Landlock (Linux 5.13 and later, unprivileged): every write access
//!    the kernel's Landlock ABI knows (write a file, make or remove a file, directory, link, socket, pipe or device;
//!    with ABI 2 renames across directories, with ABI 3 truncation) is denied outside the writable directory, except
//!    writing `/dev/null`. Reads and execution are not restricted (the author's own shell reads the same files).
//!    The restriction is inherited by every descendant and cannot be lifted.
//! 4. for small work only (a trial-size build, `query::host_locks`), runs on one CPU ([`Sandboxed::cpu`], its affinity,
//!    inherited by every descendant and thread).
//!
//! A host without Landlock, or whose kernel refuses the namespaces, refuses the run before the generator starts
//! (`case_sandbox_unavailable`); there is no unsandboxed fallback.
//!
//! While the generator runs, the parent polls every [`POLL`]: the writable directory's disk use (its files' allocated
//! blocks) against the disk limit, and the resident memory of every process in the group. A run past the disk limit is
//! stopped at once (SIGKILL to the group) and recorded as [`Exit::DiskLimit`]. There is no time limit.
//!
//! Measured ([`Measured`]): the wall time from the start to the group's end; the peak of the group's summed resident
//! memory, sampled at every poll (a peak shorter than one poll can be missed); the largest single process's peak
//! resident memory since the generator started: each group process's own high-water mark (`VmHWM` of
//! `/proc/<pid>/status`, which an exec starts anew), read at every poll (growth in a process's last poll interval
//! before it ends can be missed); and the writable directory's disk use at the end. `wait4`'s `ru_maxrss` is not used:
//! it also counts the image of GenDB's own process that the fork copied before the exec (a generator whose group held a
//! few GB would read as tens of GB, the session's process at the fork).
//!
//! Trust: this is host code, nothing here is proved. A process that leaves the group (a new session) is not stopped by
//! the group signal, but it stays in the namespaces and under Landlock.

use crate::workload_folder::FolderError;
use serde::Serialize;
use std::ffi::CString;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

/// How often the parent polls the disk use and the memory of a running generator.
pub const POLL: Duration = Duration::from_millis(200);

/// One sandboxed command: its program, arguments and environment (only these variables, plus `PATH`, `HOME`, `LANG`
/// and `LC_ALL` when set), its working directory and the one writable directory with its disk limit.
#[derive(Clone, Debug)]
pub struct Sandboxed {
    pub program: PathBuf,
    pub arguments: Vec<String>,
    pub environment: Vec<(String, String)>,
    pub working_directory: PathBuf,
    /// The only directory (and its subtree) the command may write.
    pub writable: PathBuf,
    /// The most bytes the writable directory may hold on disk while the command runs.
    pub disk_limit_bytes: u64,
    /// Where the command's standard output and error go (inside or outside `writable`; written by the parent).
    pub log: PathBuf,
    /// The one CPU the command and every process and thread it starts run on (small work, `query::host_locks`); `None`:
    /// every CPU.
    pub cpu: Option<usize>,
}

/// How a sandboxed run ended.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Exit {
    /// The command exited with this code.
    Code { code: i32 },
    /// A signal ended the command (not one the sandbox sent).
    Signal { signal: i32 },
    /// The sandbox stopped it: the writable directory held `used_bytes` on disk, above `limit_bytes`.
    DiskLimit { used_bytes: u64, limit_bytes: u64 },
}

impl Exit {
    pub fn succeeded(&self) -> bool {
        *self == Exit::Code { code: 0 }
    }
}

/// What one sandboxed run measured (module documentation).
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Measured {
    pub exit: Exit,
    pub wall_seconds: f64,
    /// The peak of the group's summed resident memory over the polls.
    pub peak_group_rss_bytes: u64,
    /// The largest single process's peak resident memory since the generator started (module documentation).
    pub max_process_rss_bytes: u64,
    /// The writable directory's disk use (allocated blocks) when the run ended.
    pub disk_bytes: u64,
    /// The sizes of its files when the run ended.
    pub file_bytes: u64,
}

// ------------------------------------------------------------------------------------------------ Landlock (ABI 1-3)

const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1;
const LANDLOCK_RULE_PATH_BENEATH: libc::c_int = 1;
const ACCESS_WRITE_FILE: u64 = 1 << 1;
/// Every write access of ABI 1: write a file, remove a directory or file, make a character device, directory,
/// regular file, socket, pipe, block device or symbolic link.
const ABI1_WRITES: u64 = (1 << 1) | (1 << 4) | (1 << 5) | (1 << 6) | (1 << 7) | (1 << 8) | (1 << 9) | (1 << 10) | (1 << 11) | (1 << 12);
/// ABI 2: link or rename a file into another directory.
const ACCESS_REFER: u64 = 1 << 13;
/// ABI 3: truncate a file.
const ACCESS_TRUNCATE: u64 = 1 << 14;

#[repr(C)]
struct RulesetAttr {
    handled_access_fs: u64,
}

#[repr(C, packed)]
struct PathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

/// The write accesses this kernel's Landlock ABI handles, or why Landlock cannot be used.
fn handled_writes() -> Result<u64, String> {
    // SAFETY: the version query takes no attribute (null, size 0) and returns the ABI version or -1.
    let abi = unsafe { libc::syscall(libc::SYS_landlock_create_ruleset, std::ptr::null::<RulesetAttr>(), 0usize, LANDLOCK_CREATE_RULESET_VERSION) };
    if abi < 1 {
        return Err(format!("Landlock is not available on this kernel ({}); the generator sandbox needs Linux 5.13 or later with Landlock enabled", std::io::Error::last_os_error()));
    }
    let mut handled = ABI1_WRITES;
    if abi >= 2 {
        handled |= ACCESS_REFER;
    }
    if abi >= 3 {
        handled |= ACCESS_TRUNCATE;
    }
    Ok(handled)
}

/// Everything the child needs between fork and exec, prepared before the fork (no allocation after it).
struct ChildSetup {
    uid_map: Vec<u8>,
    gid_map: Vec<u8>,
    handled: u64,
    /// `(path, allowed accesses)`: the writable directory with every handled access, `/dev/null` with writing.
    rules: Vec<(CString, u64)>,
}

/// Write `bytes` to the file `path` (a `/proc/self` map), with raw calls only.
fn write_proc(path: &[u8], bytes: &[u8]) -> std::io::Result<()> {
    // SAFETY: `path` is NUL-terminated; open, write and close take no Rust memory beyond the borrowed slices.
    unsafe {
        let fd = libc::open(path.as_ptr().cast(), libc::O_WRONLY | libc::O_CLOEXEC);
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        let written = libc::write(fd, bytes.as_ptr().cast(), bytes.len());
        libc::close(fd);
        if written != bytes.len() as isize {
            return Err(std::io::Error::last_os_error());
        }
    }
    Ok(())
}

impl ChildSetup {
    /// Steps 1-3 of the module documentation, in the child after fork (async-signal-safe calls only).
    fn apply(&self) -> std::io::Result<()> {
        let fail = || Err(std::io::Error::last_os_error());
        // SAFETY: each call below is a plain system call on values prepared before the fork.
        unsafe {
            if libc::setpgid(0, 0) != 0 {
                return fail();
            }
            if libc::unshare(libc::CLONE_NEWUSER | libc::CLONE_NEWNET) != 0 {
                return fail();
            }
        }
        write_proc(b"/proc/self/setgroups\0", b"deny")?;
        write_proc(b"/proc/self/uid_map\0", &self.uid_map)?;
        write_proc(b"/proc/self/gid_map\0", &self.gid_map)?;
        // SAFETY: as above; the attribute structs live in this frame for the calls that read them.
        unsafe {
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                return fail();
            }
            let attr = RulesetAttr { handled_access_fs: self.handled };
            let ruleset = libc::syscall(libc::SYS_landlock_create_ruleset, &attr as *const RulesetAttr, std::mem::size_of::<RulesetAttr>(), 0u32) as libc::c_int;
            if ruleset < 0 {
                return fail();
            }
            for (path, allowed) in &self.rules {
                let fd = libc::open(path.as_ptr(), libc::O_PATH | libc::O_CLOEXEC);
                if fd < 0 {
                    return fail();
                }
                let beneath = PathBeneathAttr { allowed_access: *allowed, parent_fd: fd };
                let added = libc::syscall(libc::SYS_landlock_add_rule, ruleset, LANDLOCK_RULE_PATH_BENEATH, &beneath as *const PathBeneathAttr, 0u32);
                libc::close(fd);
                if added != 0 {
                    return fail();
                }
            }
            let restricted = libc::syscall(libc::SYS_landlock_restrict_self, ruleset, 0u32);
            libc::close(ruleset);
            if restricted != 0 {
                return fail();
            }
        }
        Ok(())
    }
}

// ------------------------------------------------------------------------------------------------ the run

/// The disk use (allocated blocks) and the file sizes under `dir` (0 when it does not exist).
pub fn disk_use(dir: &Path) -> (u64, u64) {
    use std::os::unix::fs::MetadataExt;
    let (mut blocks, mut sizes) = (0u64, 0u64);
    let mut pending = vec![dir.to_path_buf()];
    while let Some(next) = pending.pop() {
        let Ok(entries) = std::fs::read_dir(&next) else { continue };
        for entry in entries.flatten() {
            let Ok(meta) = entry.metadata() else { continue };
            if meta.is_dir() {
                pending.push(entry.path());
            } else {
                blocks += meta.blocks() * 512;
                sizes += meta.len();
            }
        }
    }
    (blocks, sizes)
}

/// The memory of process group `group` now: the summed resident memory of its processes (`/proc/<pid>/stat`), and the
/// largest high-water mark of one of them (`VmHWM` of `/proc/<pid>/status`: its peak since its last exec).
fn group_memory(group: libc::pid_t) -> (u64, u64) {
    // SAFETY: sysconf has no preconditions.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(1) as u64;
    let (mut total, mut largest) = (0u64, 0u64);
    for entry in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
        let name = entry.file_name();
        if !name.as_bytes().iter().all(u8::is_ascii_digit) {
            continue;
        }
        let Ok(stat) = std::fs::read_to_string(entry.path().join("stat")) else { continue };
        // After the command name in parentheses: state, ppid, pgrp, ... with rss the 22nd field after it.
        let Some(rest) = stat.rfind(')').map(|i| &stat[i + 1..]) else { continue };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if fields.get(2).and_then(|g| g.parse::<libc::pid_t>().ok()) == Some(group) {
            total += fields.get(21).and_then(|r| r.parse::<u64>().ok()).unwrap_or(0) * page;
            let status = std::fs::read_to_string(entry.path().join("status")).unwrap_or_default();
            let hwm_kib = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).and_then(|v| v.trim().trim_end_matches("kB").trim().parse::<u64>().ok()).unwrap_or(0);
            largest = largest.max(hwm_kib * 1024);
        }
    }
    (total, largest)
}

/// Run `command` in the sandbox (module documentation) to its end; returns what it measured. A failure to set up the
/// sandbox or to start the command is a refusal (`case_sandbox_unavailable`, `case_generator_failed`).
pub fn run(command: &Sandboxed) -> Result<Measured, FolderError> {
    let unavailable = |why: String| FolderError::new("case_sandbox_unavailable", why);
    let handled = handled_writes().map_err(unavailable)?;
    std::fs::create_dir_all(&command.writable).map_err(|e| unavailable(format!("{}: {e}", command.writable.display())))?;
    let writable = command.writable.canonicalize().map_err(|e| unavailable(format!("{}: {e}", command.writable.display())))?;
    let path_text = |p: &Path| CString::new(p.as_os_str().as_bytes()).map_err(|_| unavailable(format!("{}: a path with a NUL byte", p.display())));
    // SAFETY: getuid and getgid cannot fail.
    let (uid, gid) = unsafe { (libc::getuid(), libc::getgid()) };
    let setup = ChildSetup {
        uid_map: format!("{uid} {uid} 1").into_bytes(),
        gid_map: format!("{gid} {gid} 1").into_bytes(),
        handled,
        rules: vec![(path_text(&writable)?, handled), (path_text(Path::new("/dev/null"))?, ACCESS_WRITE_FILE)],
    };
    if let Some(parent) = command.log.parent() {
        std::fs::create_dir_all(parent).map_err(|e| unavailable(format!("{}: {e}", parent.display())))?;
    }
    let log = std::fs::File::create(&command.log).map_err(|e| unavailable(format!("{}: {e}", command.log.display())))?;
    let mut child = Command::new(&command.program);
    child.args(&command.arguments).current_dir(&command.working_directory).env_clear();
    for name in ["PATH", "HOME", "LANG", "LC_ALL"] {
        if let Some(value) = std::env::var_os(name) {
            child.env(name, value);
        }
    }
    child.envs(command.environment.iter().map(|(k, v)| (k, v)));
    child.stdin(std::process::Stdio::null()).stdout(log.try_clone().map_err(|e| unavailable(e.to_string()))?).stderr(log);
    // SAFETY: the closure makes only system calls on memory prepared before the fork (`ChildSetup::apply`).
    unsafe {
        child.pre_exec(move || setup.apply());
    }
    if let Some(cpu) = command.cpu {
        crate::workload_folder::data::duckdb::confine_to_cpu(&mut child, cpu);
    }
    let started = Instant::now();
    let spawned = child.spawn().map_err(|e| {
        let detail = format!("{}: {e} (the sandbox: a process group, a user and a network namespace, Landlock)", command.program.display());
        if e.kind() == std::io::ErrorKind::PermissionDenied || e.raw_os_error().is_some_and(|c| c == libc::EPERM || c == libc::EINVAL || c == libc::ENOSYS) {
            unavailable(detail)
        } else {
            FolderError::new("case_generator_failed", detail)
        }
    })?;
    let pid = spawned.id() as libc::pid_t;
    let (mut peak_group, mut peak_process, mut stopped) = (0u64, 0u64, None);
    let mut status: libc::c_int = 0;
    loop {
        // SAFETY: waitpid on our own child's pid with a valid out-pointer.
        let waited = unsafe { libc::waitpid(pid, &mut status, libc::WNOHANG) };
        if waited == pid {
            break;
        }
        if waited < 0 {
            return Err(FolderError::new("case_generator_failed", format!("waiting for {}: {}", command.program.display(), std::io::Error::last_os_error())));
        }
        let (group, process) = group_memory(pid);
        peak_group = peak_group.max(group);
        peak_process = peak_process.max(process);
        let (used, _) = disk_use(&writable);
        if stopped.is_none() && used > command.disk_limit_bytes {
            stopped = Some(Exit::DiskLimit { used_bytes: used, limit_bytes: command.disk_limit_bytes });
            // SAFETY: the child leads its own process group `pid`.
            unsafe { libc::killpg(pid, libc::SIGKILL) };
        }
        std::thread::sleep(POLL);
    }
    // Whatever is left of the group ends with the run.
    // SAFETY: as above; an empty group makes killpg fail harmlessly.
    unsafe { libc::killpg(pid, libc::SIGKILL) };
    let wall_seconds = started.elapsed().as_secs_f64();
    let exit = stopped.unwrap_or_else(|| {
        if libc::WIFEXITED(status) { Exit::Code { code: libc::WEXITSTATUS(status) } } else { Exit::Signal { signal: libc::WTERMSIG(status) } }
    });
    let (disk_bytes, file_bytes) = disk_use(&writable);
    Ok(Measured { exit, wall_seconds, peak_group_rss_bytes: peak_group, max_process_rss_bytes: peak_process, disk_bytes, file_bytes })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("gendb-case-sandbox-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn shell(dir: &Path, script: &str, limit: u64) -> Sandboxed {
        Sandboxed { cpu: None, program: "/bin/sh".into(), arguments: vec!["-c".into(), script.into()], environment: vec![("OUTSIDE".into(), dir.join("outside").display().to_string())],
            working_directory: dir.join("w"), writable: dir.join("w"), disk_limit_bytes: limit, log: dir.join("log.txt") }
    }

    /// Writes inside the writable directory succeed; writes outside it and to the network fail; the measurements are
    /// recorded.
    #[test]
    fn a_generator_writes_only_its_directory_and_reaches_no_network() {
        let dir = scratch("writes");
        std::fs::create_dir_all(dir.join("w")).unwrap();
        let script = "echo inside > data.txt && echo ok > /dev/null && (echo outside > \"$OUTSIDE\" 2>/dev/null && echo WROTE-OUTSIDE || echo outside-refused) \
            && (mkdir \"$OUTSIDE.d\" 2>/dev/null && echo MADE-OUTSIDE || echo mkdir-refused) && (cat /proc/net/dev | grep -c : )";
        let measured = run(&shell(&dir, script, 1 << 30)).unwrap();
        let log = std::fs::read_to_string(dir.join("log.txt")).unwrap();
        assert!(measured.exit.succeeded(), "{measured:?} {log}");
        assert_eq!(std::fs::read_to_string(dir.join("w/data.txt")).unwrap(), "inside\n");
        assert!(log.contains("outside-refused") && log.contains("mkdir-refused") && !dir.join("outside").exists(), "{log}");
        // A new network namespace lists only the loopback interface.
        assert_eq!(log.lines().last(), Some("1"), "{log}");
        assert!(measured.wall_seconds > 0.0 && measured.disk_bytes > 0 && measured.file_bytes == 7, "{measured:?}");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// The generator's own memory: a large GenDB process (here the test's, holding 256 MB) does not count in the largest
    /// process's peak, though the fork copied it before the exec.
    #[test]
    fn the_peak_memory_is_the_generators_own() {
        let dir = scratch("memory");
        let held: Vec<u8> = (0..256usize << 20).map(|i| (i % 251) as u8).collect();
        let measured = run(&shell(&dir, "sleep 0.5", 1 << 30)).unwrap();
        assert!(measured.max_process_rss_bytes > 0 && measured.max_process_rss_bytes < 64 << 20 && measured.peak_group_rss_bytes < 64 << 20, "{measured:?} (held {} bytes)", held.len());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A run that writes past the disk limit is stopped and recorded as such; a failing command keeps its code.
    #[test]
    fn a_run_past_the_disk_limit_is_stopped() {
        let dir = scratch("limit");
        let measured = run(&shell(&dir, "while true; do head -c 1048576 /dev/zero >> big; done", 4 << 20)).unwrap();
        assert!(matches!(measured.exit, Exit::DiskLimit { limit_bytes, used_bytes } if limit_bytes == 4 << 20 && used_bytes > limit_bytes), "{measured:?}");
        let failed = run(&shell(&dir, "exit 7", 1 << 30)).unwrap();
        assert_eq!(failed.exit, Exit::Code { code: 7 });
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
