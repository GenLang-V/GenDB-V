//! A child process under a wall-time limit, with its output captured (host code outside every claim).
//!
//! The child leads a process group of its own, which the user's stop owns while the child runs
//! (`process_stop::own_group`, SIGTERM). [`output_within`] waits for the child at most the limit; then every process
//! still in that group is killed with SIGKILL: at the limit the child and its descendants (a stopped job leaves nothing
//! behind), and after a child that ended in time the descendants it left in its group. The leader is reaped only after
//! that kill, so the group's id cannot have been reused by then. A descendant that leaves the group (`setsid`: a daemon
//! such as PostgreSQL's postmaster, which `pg_ctl` starts in a session of its own) is the caller's to stop.

use crate::process_stop;
use std::io::{self, Read};
use std::os::unix::process::CommandExt;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

/// How often the wait looks at the child.
const POLL: Duration = Duration::from_millis(10);

/// The output of a child run by [`output_within`].
#[derive(Debug)]
pub struct LimitedOutput {
    /// The exit status and everything the child wrote to stdout and stderr (up to the limit).
    pub output: Output,
    /// The child had not ended at the limit: its process group was killed then.
    pub over_limit: bool,
    /// From the start of the child to its end (at the limit: to the kill).
    pub elapsed: Duration,
}

/// Run `command` as the leader of a process group of its own (stdin empty, stdout and stderr captured), registered as
/// an owned group named `what` while it runs, and wait for it at most `limit`; then kill what is left of its group
/// (module documentation). An `Err` only when the child cannot be started or waited for.
pub fn output_within(command: &mut Command, limit: Duration, what: &'static str) -> io::Result<LimitedOutput> {
    command.process_group(0).stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let start = Instant::now();
    let mut child = command.spawn()?;
    let group = child.id() as libc::pid_t;
    let _owned = process_stop::own_group(child.id(), libc::SIGTERM, what);
    let (stdout, stderr) = (child.stdout.take(), child.stderr.take());
    std::thread::scope(|scope| {
        let stdout = scope.spawn(move || read_all(stdout));
        let stderr = scope.spawn(move || read_all(stderr));
        let ended = ended_within(group, limit);
        let elapsed = start.elapsed();
        // SAFETY: killpg takes the group id and the signal by value. The leader is not reaped yet (`child.wait` below),
        // so the id still names this child's group.
        unsafe { libc::killpg(group, libc::SIGKILL) };
        let status = child.wait();
        let (stdout, stderr) = (stdout.join().unwrap_or_default(), stderr.join().unwrap_or_default());
        Ok(LimitedOutput { output: Output { status: status?, stdout, stderr }, over_limit: !ended?, elapsed })
    })
}

/// Whether the child `pid` ends within `limit`, without reaping it (`waitid` with `WNOWAIT`).
fn ended_within(pid: libc::pid_t, limit: Duration) -> io::Result<bool> {
    let deadline = Instant::now() + limit;
    loop {
        // SAFETY: an all-zero siginfo_t is a valid value; waitid writes it and reads only its arguments.
        let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
        // SAFETY: as above; WNOWAIT leaves the child waitable, WNOHANG returns at once.
        let result = unsafe { libc::waitid(libc::P_PID, pid as libc::id_t, &mut info, libc::WEXITED | libc::WNOWAIT | libc::WNOHANG) };
        if result == -1 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                continue;
            }
            return Err(error);
        }
        // SAFETY: waitid filled `info`; with WNOHANG its si_pid is 0 while the child runs.
        if unsafe { info.si_pid() } != 0 {
            return Ok(true);
        }
        let now = Instant::now();
        if now >= deadline {
            return Ok(false);
        }
        std::thread::sleep(POLL.min(deadline - now));
    }
}

fn read_all(stream: Option<impl Read>) -> Vec<u8> {
    let mut bytes = vec![];
    if let Some(mut stream) = stream {
        let _ = stream.read_to_end(&mut bytes);
    }
    bytes
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::process_stop::ProcessStat;

    /// The pid a shell child printed on its first output line.
    fn first_pid(output: &Output) -> i32 {
        String::from_utf8_lossy(&output.stdout).lines().next().and_then(|l| l.trim().parse().ok()).expect("a pid line")
    }

    /// The process `pid` is gone or a zombie within 5 s (a SIGKILL is delivered asynchronously).
    fn gone(pid: i32) -> bool {
        let start = Instant::now();
        while start.elapsed() < Duration::from_secs(5) {
            if ProcessStat::read(pid).is_none_or(|stat| matches!(stat.state, 'Z' | 'X' | 'x')) {
                return true;
            }
            std::thread::sleep(POLL);
        }
        false
    }

    /// At the limit the child and a descendant in its group are killed, and what the child wrote so far is kept.
    #[test]
    fn a_child_over_its_limit_is_killed_with_its_group() {
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 30 & echo $!; echo started >&2; wait"]);
        let limited = output_within(&mut command, Duration::from_millis(300), "test child").unwrap();
        assert!(limited.over_limit);
        assert!(limited.elapsed >= Duration::from_millis(300) && limited.elapsed < Duration::from_secs(10), "{:?}", limited.elapsed);
        assert_eq!(limited.output.status.code(), None, "killed by a signal");
        assert_eq!(String::from_utf8_lossy(&limited.output.stderr), "started\n");
        let descendant = first_pid(&limited.output);
        assert!(gone(descendant), "the background sleep {descendant} was left running");
    }

    /// A child that ends in time is not over its limit; a descendant it left in its group is killed.
    #[test]
    fn a_child_within_its_limit_keeps_its_status_and_leaves_nothing() {
        let mut command = Command::new("sh");
        command.args(["-c", "sleep 30 >/dev/null 2>&1 & echo $!; exit 3"]);
        let limited = output_within(&mut command, Duration::from_secs(20), "test child").unwrap();
        assert!(!limited.over_limit);
        assert_eq!(limited.output.status.code(), Some(3));
        assert!(limited.elapsed < Duration::from_secs(10));
        let descendant = first_pid(&limited.output);
        assert!(gone(descendant), "the leftover sleep {descendant} was left running");
    }
}
