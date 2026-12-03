#!/usr/bin/python3
"""GenDB's Bash guardian for one author call (Linux). Arguments, stdout and stderr belong to /bin/bash; its stdin is
/dev/null (a command that reads the stdin Claude Code hands its shell, a socket that never closes, would wait forever
in the background and keep the host's shell lease, so every timing on the host would wait).

Claude Code runs every Bash tool call through this file (CLAUDE_CODE_SHELL). Three processes cooperate:

- the proxy: the process Claude Code starts. It dies with the provider (PR_SET_PDEATHSIG), forwards the shell's exit
  status, and on SIGTERM/SIGINT/SIGHUP (or its own death) cancels the guardian through a pipe;
- the guardian: in its own session (a process-group kill of the provider's shell does not reach it) and a child
  subreaper, so background grandchildren that close inherited descriptors or call setsid stay its descendants. It
  queues for a SHARED lease on the host's shell lock (GenDB's `query::host_locks`, lock protocol 7: a timed cell holds
  it exclusively), first come, first served on the host (its ticket in `<shell lock>.queue`: it waits only for the timed
  cells that hold the lock or asked before it, and a cell that asks after it waits for it; while it holds the lease,
  its record in `<shell lock>.holders` names its session's shell command and since when) and behind the earlier
  waiting commands of the same author call (`queue/`: they start in the order issued). It says on stderr how long it
  waited when that was longer than `wait_notice_seconds` (activity-config.json). A command that waited
  `give_up_seconds` without starting (its Bash call is then about to reach its timeout, after which Claude Code moves it
  to the background and nobody reads it) never starts: it says so on stderr and exits 124. Otherwise it runs the shell,
  reaps every descendant, and only then releases the lease. On cancellation (the proxy's pipe closing, or SIGTERM to
  the guardian itself, for example `kill -TERM -- -<group>` of the call's process group) it never starts the shell, or
  kills and reaps every descendant first;
- the shell: /bin/bash with the original arguments, in the guardian's process group, with GENDB_BASH_CALL_GROUP (that
  group, which a call moved to the background by the provider keeps) and GENDB_AUTHOR_PROVIDER_PID (the provider
  process: the author's own process tree starts there).

Crash dumps: the guardian writes 0 to /proc/self/coredump_filter before the shell starts (inherited across fork and
exec, this process tree only), so a crash is still reported by the host's crash handler but its dump holds no memory
mappings. The value read back, or the error, is recorded in the `acquired` event.

Bash is an untyped subprocess boundary: it always holds the shared shell lease and never gains scheduling authority
from its command text. Structured local jobs use the sibling MCP transport and take their own leases.
Only lifecycle metadata is recorded, never shell arguments or environment.
"""
import ctypes
import fcntl
import json
import os
from pathlib import Path
import select
import signal
import sys
import time

PR_SET_PDEATHSIG = 1
PR_SET_CHILD_SUBREAPER = 36
EXIT_GUARDIAN_FAILURE = 125
EXIT_CANCELLED = 143
EXIT_NOT_STARTED = 124
LIBC = ctypes.CDLL(None, use_errno=True)


def exit_like(code):
    """Exit with a shell-style status: a negative code re-raises that signal."""
    if code < 0:
        signal.signal(-code, signal.SIG_DFL)
        os.kill(os.getpid(), -code)
    os._exit(code if code >= 0 else 128 - code)


def main():
    # Kill this proxy with the provider even though Claude Code detaches its shell from the provider's process group
    # (the outer author wall guard kills only that group). Fork clears PDEATHSIG, so the guardian survives the proxy.
    provider = os.getppid()
    if LIBC.prctl(PR_SET_PDEATHSIG, signal.SIGKILL, 0, 0, 0) != 0:
        return EXIT_GUARDIAN_FAILURE
    if os.getppid() != provider:  # the provider died before the death signal was armed
        return EXIT_CANCELLED
    shell_dir = Path(__file__).resolve().parent
    config = json.loads((shell_dir / 'activity-config.json').read_text())
    watch, alive = os.pipe2(os.O_CLOEXEC)
    guardian = os.fork()
    if guardian:
        os.close(watch)
        return proxy(guardian, alive)
    os.close(alive)
    guard(shell_dir, config['shell_lock'], watch, provider)


def proxy(guardian, alive):
    """Wait for the guardian and return its status. Closing `alive` cancels it: the kernel closes it when this
    process is killed; ordinary termination signals close it here."""
    open_fds = [alive]

    def cancel(signum, frame):
        if open_fds:
            os.close(open_fds.pop())
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, cancel)
    _, status = os.waitpid(guardian, 0)
    if open_fds:
        os.close(open_fds.pop())
    return os.waitstatus_to_exitcode(status)


class EventLog:
    """One JSON-lines file of lifecycle events for this Bash invocation."""

    def __init__(self, directory):
        path = directory / ('%d-%d.jsonl' % (os.getpid(), time.time_ns()))
        self.file = path.open('x', buffering=1)

    def record(self, phase, **fields):
        self.file.write(json.dumps(dict(phase=phase, unix_ns=time.time_ns(), monotonic_ns=time.monotonic_ns(),
                                        pid=os.getpid(), **fields)) + '\n')

    def close(self):
        self.file.close()


TERMINATED = []


def on_terminate(signum, frame):
    TERMINATED.append(signum)


def cancelled(watch):
    return bool(TERMINATED) or bool(select.select([watch], [], [], 0)[0])


def contain_crash_dumps():
    """Dump no memory mappings on a crash of this process tree; returns (value read back, error)."""
    path = Path('/proc/self/coredump_filter')
    try:
        path.write_text('0')
        return path.read_text().strip(), None
    except OSError as error:
        return None, str(error)


def guard(shell_dir, shell_lock, watch, provider):
    os.setsid()  # a process-group kill of the provider's shell must not release the lease early
    if LIBC.prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
        os._exit(EXIT_GUARDIAN_FAILURE)
    signal.signal(signal.SIGTERM, on_terminate)  # a TERM to this call's group stops the call like a cancellation
    coredump_filter, coredump_error = contain_crash_dumps()
    log = EventLog(shell_dir / 'tool-activity')
    queued = time.monotonic_ns()
    log.record('queued')
    lease, record = acquire_shared_lease(shell_lock, watch, log, queued, take_ticket(shell_dir), config_give_up_seconds(shell_dir), holder_of(shell_dir))
    acquired = time.monotonic_ns()
    log.record('acquired', wait_ns=acquired - queued, scheduling_owner='bash_shared_activity',
               coredump_filter=coredump_filter, coredump_filter_error=coredump_error)
    notice_wait(acquired - queued, config_notice_seconds(shell_dir))
    # The inherited descriptor is an additional safeguard; the guardian owns the lease lifetime even when a
    # Python/compiler child closes unrelated descriptors.
    os.set_inheritable(lease, True)
    shell = os.fork()
    if shell == 0:
        os.close(watch)
        log.close()
        exec_bash(sys.argv[1:], provider)
    shell_status, stopped = reap_all_descendants(shell, watch)
    result = EXIT_CANCELLED if stopped else shell_status if shell_status is not None else EXIT_GUARDIAN_FAILURE
    log.record('finished', execution_ns=time.monotonic_ns() - acquired,
               shell_exit_code=shell_status, exit_code=result, cancelled=stopped)
    # Closing (never an explicit LOCK_UN) releases the lease only when every inherited owner has exited too; every
    # descendant has been reaped above. The holder record goes first.
    leave_queue(record)
    os.close(lease)
    exit_like(result)


def config_notice_seconds(shell_dir):
    """The wait after which a command says that it waited (activity-config.json `wait_notice_seconds`)."""
    try:
        return float(json.loads((shell_dir / 'activity-config.json').read_text()).get('wait_notice_seconds', 5.0))
    except (OSError, ValueError):
        return 5.0


def config_give_up_seconds(shell_dir):
    """The wait after which a command that has not started never starts (activity-config.json `give_up_seconds`: its
    Bash call's default timeout less a margin); None without one."""
    try:
        value = json.loads((shell_dir / 'activity-config.json').read_text()).get('give_up_seconds')
        return None if value is None else float(value)
    except (OSError, ValueError):
        return None


def give_up(wait_ns, log, ticket, host_ticket):
    """The command never starts: its wait reached `give_up_seconds` (module documentation). One line on stderr says what
    happened and what to do."""
    log.record('gave_up_before_acquire', wait_ns=wait_ns)
    leave_queue(ticket)
    leave_queue(host_ticket)
    message = ('GenDB: this command did not run: it waited %.0f s for the host\'s shell lock (timed cells of some session '
               'held it or asked first), and its Bash call is about to reach its timeout, after which it would start unseen. '
               'Nothing ran; run it again.\n' % (wait_ns / 1e9))
    try:
        os.write(2, message.encode())
    except OSError:
        pass
    os._exit(EXIT_NOT_STARTED)


def notice_wait(wait_ns, notice_seconds):
    """One line on the command's stderr when it waited longer than `notice_seconds` for the shell lease: how long, and
    for what. Only a timed cell holds the shell lock exclusively (GenDB's `query::host_locks`)."""
    seconds = wait_ns / 1e9
    if seconds > notice_seconds:
        message = ('GenDB: this command waited %.1f s for the host\'s shell lock before it started: a timed cell (a trial, '
                   'profile, evaluation or baseline timing of some session) held it.\n' % seconds)
        try:
            os.write(2, message.encode())
        except OSError:
            pass


def take_ticket(shell_dir):
    """This call's place in the queue of the author call's Bash commands (`queue/<monotonic ns>-<pid>`): commands that
    wait for the shell lease start in the order they were issued (first come, first served)."""
    queue = shell_dir / 'queue'
    queue.mkdir(exist_ok=True)
    ticket = queue / ('%020d-%d' % (time.monotonic_ns(), os.getpid()))
    ticket.touch(exist_ok=False)
    return ticket


def alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def first_in_queue(ticket):
    """Whether no earlier ticket of a live guardian is waiting (a dead guardian's ticket is removed)."""
    for entry in sorted(ticket.parent.iterdir()):
        if entry.name >= ticket.name:
            return True
        if alive(int(entry.name.rsplit('-', 1)[1])):
            return False
        try:
            entry.unlink()
        except FileNotFoundError:
            pass
    return True


def leave_queue(ticket):
    try:
        ticket.unlink()
    except FileNotFoundError:
        pass


def process_start(pid):
    """The start time of process `pid` (`/proc/<pid>/stat` field 22); None when it is gone."""
    try:
        stat = Path('/proc/%d/stat' % pid).read_text()
        return int(stat.rsplit(')', 1)[1].split()[19])
    except (OSError, ValueError, IndexError):
        return None


def holder_of(shell_dir):
    """Who this command is, as GenDB's `query::host_locks::Holder`: its session (the folder of `<session>/calls/<call>/
    author-shell`) and the words "shell command"."""
    return {'session': shell_dir.parent.parent.parent.name, 'what': 'shell command', 'job': None}


def take_host_ticket(shell_lock, holder):
    """This command's ticket in the host's queue of the shell lock (`<shell_lock>.queue/<monotonic ns>-<pid>-<start>-0-s`,
    GenDB's `query::host_locks` lock protocol 7): its place among every request for that lock on the host; the file holds
    who asks (`holder`) and when."""
    queue = Path(shell_lock + '.queue')
    queue.mkdir(exist_ok=True)
    ticket = queue / ('%020d-%d-%d-0-s' % (time.monotonic_ns(), os.getpid(), process_start(os.getpid()) or 0))
    with ticket.open('x') as f:
        f.write(json.dumps(dict(holder, since_unix_ms=time.time_ns() // 1_000_000)))
    return ticket


def hold_record(shell_lock, host_ticket, holder):
    """The record of this command holding the shell lease (`<shell_lock>.holders/<its ticket's name>`: who, since when),
    removed when it releases the lease."""
    holders = Path(shell_lock + '.holders')
    holders.mkdir(exist_ok=True)
    record = holders / host_ticket.name
    record.write_text(json.dumps(dict(holder, since_unix_ms=time.time_ns() // 1_000_000)))
    return record


def behind_a_cell(host_ticket):
    """Whether an earlier live exclusive ticket (a timed cell that asked before this command) is in the host's queue; a
    ticket of a process that is gone is removed."""
    for entry in host_ticket.parent.iterdir():
        if entry.name >= host_ticket.name:
            continue
        fields = entry.name.split('-')
        if len(fields) != 5 or fields[4] not in ('s', 'x'):
            continue
        try:
            pid, start = int(fields[1]), int(fields[2])
        except ValueError:
            continue
        if process_start(pid) != start:
            leave_queue(entry)
            continue
        if fields[4] == 'x':
            return True
    return False


def acquire_shared_lease(shell_lock, watch, log, queued, ticket, give_up_seconds, holder):
    """Block until the shared lease is held: after every earlier command of this author call that still waits (`ticket`)
    and after every timed cell that holds the lock or asked before this command (the host's queue, lock protocol 7), never
    after a cell that asks later (it waits for this command's ticket). A cancellation while queued exits without starting
    the shell; a wait of `give_up_seconds` gives up ([`give_up`]). Returns the lease's descriptor and its holder record."""
    host_ticket = take_host_ticket(shell_lock, holder)
    lease = os.open(shell_lock, os.O_RDWR | os.O_CREAT, 0o600)
    while True:
        if cancelled(watch):
            log.record('cancelled_before_acquire', wait_ns=time.monotonic_ns() - queued)
            leave_queue(ticket)
            leave_queue(host_ticket)
            os._exit(EXIT_CANCELLED)
        waited = time.monotonic_ns() - queued
        if give_up_seconds is not None and waited >= give_up_seconds * 1e9:
            give_up(waited, log, ticket, host_ticket)
        if first_in_queue(ticket) and not behind_a_cell(host_ticket):
            try:
                fcntl.flock(lease, fcntl.LOCK_SH | fcntl.LOCK_NB)
                break
            except BlockingIOError:
                pass
        select.select([watch], [], [], 0.05)
    record = hold_record(shell_lock, host_ticket, holder)
    leave_queue(host_ticket)
    leave_queue(ticket)
    return lease, record


def exec_bash(arguments, provider):
    for key in ('CLAUDE_CODE_SHELL', 'CLAUDE_CODE_SHELL_PREFIX'):
        os.environ.pop(key, None)  # nested shells are ordinary Bash, inside this lease
    os.environ['SHELL'] = '/bin/bash'
    os.environ['GENDB_AUTHOR_ACTIVITY_HELD'] = '1'
    os.environ['GENDB_BASH_CALL_GROUP'] = str(os.getpgrp())
    os.environ['GENDB_AUTHOR_PROVIDER_PID'] = str(provider)
    # Match subprocess restore_signals: Python ignores these internally, but Bash and pipelines need ordinary
    # signal and exit semantics.
    for name in ('SIGPIPE', 'SIGXFZ', 'SIGXFSZ'):
        if hasattr(signal, name):
            signal.signal(getattr(signal, name), signal.SIG_DFL)
    # A command reads end of file at once from its stdin: Claude Code's stdin of the shell is a socket that stays open.
    null = os.open(os.devnull, os.O_RDONLY)
    os.dup2(null, 0)
    os.close(null)
    os.execv('/bin/bash', ['/bin/bash', *arguments])


def kill_descendants(pid):
    try:
        children = Path('/proc/%d/task/%d/children' % (pid, pid)).read_text().split()
    except FileNotFoundError:
        return
    for value in children:
        descendant = int(value)
        kill_descendants(descendant)
        try:
            os.kill(descendant, signal.SIGKILL)
        except ProcessLookupError:
            pass


def reap_all_descendants(shell, watch):
    """Reap the shell and every adopted descendant; after a cancellation, kill them first.
    Returns (shell exit status or None, whether cancelled)."""
    shell_status = None
    stopping = False
    while True:
        if cancelled(watch):
            stopping = True
        if stopping:
            kill_descendants(os.getpid())
        try:
            pid, status = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return shell_status, stopping
        if pid == shell:
            shell_status = os.waitstatus_to_exitcode(status)
        if pid == 0:
            time.sleep(0.01)  # do not spin on a readable EOF during cancellation


if __name__ == '__main__':
    exit_like(main())
