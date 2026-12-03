#!/usr/bin/env python3
"""DuckDB baselines of a GenDB workload: runtime targets and saved answers (`compare_with = "duckdb"`, README.md).

Usage: duckdb_baselines.py REQUEST.json BINDINGS.json OUT_DIR [--timed all|none|BINDING] [--threads 1,8]
                           [--call-limit-seconds S] [--keep-going] [--lock-protocol 7] [--small-work] [--store-dir DIR]
                           [--status FILE]

REQUEST.json is a GenDB request (format 2): its `dataset` (tables, column types, NOT NULL, Parquet `locations`), its
`integrity_constraints` (declared keys and CHECKs), its `queries` (`name`, `sql`, `parameters`), `hardware.threads`
(unless `--threads`) and `barriers` (the host's three lock files; a request without them takes no lock). BINDINGS.json
lists the example bindings per query name (`{"queries": {NAME: [{"binding_id": "v0", "arguments": [...]}]}}`, argument
texts of the free parameters in `$n` order); a statement without parameters needs no entry (its one binding is `v0`,
without arguments).

`--timed` says which bindings are timed: `all` (default), `none` (answers only) or one binding name (the engine's
timing binding). Each timed (query, binding, thread count) is one block: a fresh read-only connection, `SET threads`,
`PREPARE`, 1 warm and 3 hot calls, the median of the hot calls.
**Timed interval** (`TIMED_INTERVAL`), equal in kind to GenDB's (one library call, until the answer exists in memory
in the library's own result form, decoding excluded): one call is `connection.sql("EXECUTE q")`, which runs the
statement to completion into DuckDB's own materialized result (a MaterializedRelation over the result's
ColumnDataCollection: every value of every row produced, in DuckDB's vectors) and returns it; the clock stops there.
Converting values into Python objects is outside the interval: the warm call's rows are fetched from its result after
its clock stopped (for the block's digest), and the hot calls' results are dropped untimed. (`execute` alone is not
complete: it returns a streaming result whose last pipeline runs while the client fetches.)
**LIKE** (`for_duckdb`): GenDB's meaning is PostgreSQL's, where `s LIKE p` without ESCAPE has the escape `\\`; DuckDB
has no default escape. A LIKE without ESCAPE whose pattern is not a constant free of `\\` gets ` ESCAPE '\\'` in the
statement text DuckDB runs (with it, DuckDB's LIKE agrees with the specification's matcher on every subject and pattern
of up to 3 characters over a, b, %, _, \\, é); a constant pattern that ends in a dangling escape is refused as a binding
the reference engine cannot judge (PostgreSQL raises 22025 only when a row reaches the dangling escape, and DuckDB does
not always: `'a' LIKE '%_\\' ESCAPE '\\'` is false there), and so is a statement whose LIKE the helper cannot place
ESCAPE after. A statement without such a LIKE runs unchanged.
**Host leases** (lock protocol 7, section "host leases" below; the lock files are the request's `barriers`; without
them no lock is taken): the load and the untimed answers hold the long-work lease (the long-work lock shared); every
missing block is timed in one timing window (the activity lock exclusively, then the build and race locks, then the
long-work lock exclusively, so no long work runs during the window), each block in one cell of it (the shell lock
exclusively, so no author shell command runs beside it, and those that asked during a block run before the next one).
Before the window, every timed binding's answer is run once untimed at the largest thread count (under the load's
lease): a refusal or a call over the limit of a timed binding, or a statement whose every binding answers with no row,
stops the helper there (exit 1, no block timed). A binding whose answer is empty is timed like any other.
`--keep-going` (a benchmark's run): nothing stops the helper before timing; every binding whose answer ran is timed (an
empty answer included), and a binding whose answer failed or ran over the limit is listed and not timed.
`--call-limit-seconds S` stops every call (warm, hot or untimed) that runs longer than S seconds; its record has
`ok: false` and `unfinished` (the `call`, `limit_seconds`, how it was `stopped` and the seconds it ran, `ran_seconds`).
DuckDB's `connection.interrupt()` at the limit stops most calls (`stopped: "interrupted"`), but DuckDB looks at an
interrupt only between the chunks and tasks of a query, not inside one expression's evaluation of a chunk: a LIKE
pattern such as '%' + '_%' * 35 makes its backtracking matcher take about 2^n steps on each subject of n < 35
characters, so such a call can run for hours past its limit. So with a limit, every untimed answer and every block runs
in a child process of its own (`isolated`), which tells the helper when each call starts and ends; a call still running
KILL_MARGIN_SECONDS after the limit has its process killed (`stopped: "killed"`; the process also ends when the helper
ends). A first call (the warm call of a block, or an untimed call) that reaches the limit is run once more, in a new
process when its own was killed, before the block is unfinished: the first call after a load touches the store first,
which a later call of the same statement does not (`warm_retried` records it). Without the option no call is limited
and nothing runs in a child process. `--lock-protocol N` is the caller's lock protocol; the helper runs only its own (an
outdated helper then fails at its usage instead of timing beside author shell commands). `--small-work` (with
`--timed none`): answers only, without any lease (the caller confines the helper to one CPU). The summary's `waits`
also give the timing window's and its cells' held seconds.
`--store-dir DIR` keeps the store in DIR instead of OUT_DIR (a store whose load.json exists is not loaded again).
`--status FILE`: what the helper does now, rewritten at each change (`report`): `phase` waiting (with the `lock` it
waits for, `ahead`: the earlier requests in that lock's queue, and `holder_runs`), loading, answering or timing
(`block` k of `blocks`).

Writes, in OUT_DIR (existing blocks and answers of the same statement text, arguments and timed interval are kept, so a
rerun only does what is missing; a record of another statement text or other arguments under the same binding name is
done again):
- duckdb.db and load.json: the store (in `--store-dir` when given; deletable; loaded again when load.json is missing);
- blocks/duckdb/<query>/<binding>-t<threads>.json: one block's times (`interval`: the timed interval's name), the
  statement text DuckDB ran (`sql`) and the digest of its warm result (`run.digest`: row count, bytes and SHA-256 of the
  rows' compact JSON text); the rows themselves (`run.result`) only when they differ from the binding's answer and from
  every earlier block of the binding written in this run, and their text is at most KEPT_ROWS_TEXT_MAX_BYTES (`run.kept`
  says which: `in_full`, `as_answer`, `as_earlier_block`, `digest_only`: each distinct answer once per record, only
  small ones);
- answers/duckdb/<query>/<binding>.json: the answer at each binding (rows at `/run/result`), one untimed run (a timed
  binding's at the largest thread count, before its blocks);
- targets.json: `{query: {binding: {threads: {duckdb_ms, target_ms, agreement: "single_engine"}}}}` and
  `baseline_setting`, the form `gendb benchmark-inputs` reads;
- baselines.json: the targets file and, per engine, its name, description and answers path pattern (the form GenDB's
  workload folders read, `workload_folder::requests::Baselines`).

The last line on stdout is a JSON summary with the helper's waits for the host (`waits`: seconds for the activity
lease; the timing windows taken, 0 or 1, and the seconds waited for the window and for its cells).

Exit 0 when every query ran at every binding, 1 when DuckDB refused some (each listed on stderr, its record kept with
`ok: false`), 2 for a usage error. Requires the Python package duckdb 1.5.6 exactly.
"""
import argparse
import datetime as dt
import decimal
import fcntl
import hashlib
import json
import os
import re
import statistics
import sys
import time

DUCKDB_VERSION = "1.5.6"
# PostgreSQL's meaning, which SQLSpec follows: `/` of two integers truncates, NULLs sort last ascending and first
# descending, and text compares by its bytes (`nfc`: the NFC normal form's bytes; equal to the byte order on NFC text).
SETTINGS = {"integer_division": "true", "default_null_order": "'postgres'", "default_collation": "'nfc'"}
# The timed interval of a call (module documentation); a block record of another interval is timed again.
TIMED_INTERVAL = "complete_materialized_result"
SETTING_TEXT = (f"DuckDB {DUCKDB_VERSION} (integer_division, default_null_order postgres, default_collation nfc), keys declared, "
                "timed until the complete result is materialized in DuckDB (no Python objects)")
DESCRIPTION = (f"DuckDB {DUCKDB_VERSION} (Python), integer_division, default_null_order 'postgres', default_collation 'nfc', "
               "LIKE with PostgreSQL's default escape, declared keys, tables loaded from the workload's Parquet files; "
               "answer of one untimed run (GenDB baselines/duckdb_baselines.py)")
HOT_CALLS = 3
# The largest compact JSON text of a block's warm rows that its block file keeps (module documentation): 4 MiB.
KEPT_ROWS_TEXT_MAX_BYTES = 4 << 20
# The host lock protocol that the leases below implement (section "host leases").
LOCK_PROTOCOL = 7
# How often a waiting request reads its lock's queue again (seconds).
QUEUE_POLL = 0.01
# How long a limited call may run past its limit before its process is killed (seconds; module documentation): DuckDB
# stops an interrupted call within milliseconds when it looks at the interrupt between small chunks (Umbra a cancelled
# one: `umbra_baselines.Watchdog`). A call DuckDB stops later (inside one expression's evaluation; or a nested-loop join
# under a condition few pairs meet, which reads a whole side for each chunk of the other) is killed: the same outcome,
# over the limit.
KILL_MARGIN_SECONDS = 1.0
# How long a call's child process that sent its outcome may take to exit before it is killed (seconds; `_reaped`).
CHILD_EXIT_SECONDS = 5.0
# This file's directory, from which a call's child process imports this module (`isolated`).
HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- live status (`--status`) ------------------------
# The status file and what it last said (module documentation); none: nothing is written.
_STATUS = {"file": None, "engine": "duckdb", "last": None}


def set_status(path, engine):
    """Write this helper's live status to `path` (None: nowhere) as `engine`."""
    _STATUS.update(file=path, engine=engine, last=None)


def report(phase, lock=None, ahead=0, holder_runs=False, block=0, blocks=0):
    """What the helper does now (module documentation), written when it changed."""
    if _STATUS["file"] is None:
        return
    now = {"engine": _STATUS["engine"], "phase": phase, "lock": lock, "ahead": ahead, "holder_runs": holder_runs, "block": block, "blocks": blocks}
    if now == _STATUS["last"]:
        return
    _STATUS["last"] = now
    try:
        write_json(_STATUS["file"], {**now, "updated_unix_ms": int(time.time() * 1000)})
    except OSError:
        pass
SQL_TYPES = {"I32": "INTEGER", "I64": "BIGINT", "Date32": "DATE", "Utf8": "VARCHAR", "Bool": "BOOLEAN"}


class Refused(Exception):
    """An input this helper cannot use, with the reason."""


class OverCallLimit(Exception):
    """A call stopped at the call limit: `call` (0 the warm or untimed call, 1.. the hot ones), the limit, how it was
    `stopped` ("interrupted": DuckDB stopped at its interrupt; "killed": its process was killed, module documentation)
    and the seconds it ran until then."""

    def __init__(self, call, seconds, stopped="interrupted", ran_seconds=None):
        how = "interrupted" if stopped == "interrupted" else \
            f"stopped (DuckDB did not stop at its interrupt within {KILL_MARGIN_SECONDS} s; its process was killed)"
        super().__init__(f"{how}: call {call} ran longer than the call limit of {seconds} s")
        self.unfinished = {"call": call, "limit_seconds": seconds, "stopped": stopped, "ran_seconds": ran_seconds}


def rows_of(connection, sql):
    """The rows of `sql` as Python values (an untimed answer)."""
    return connection.execute(sql).fetchall()


def complete_result(connection, sql):
    """`sql` run to completion into DuckDB's materialized result, which is returned (the timed call: module
    documentation, **Timed interval**); no value becomes a Python object."""
    return connection.sql(sql)


# In a call's child process (`call_worker`): how it tells the helper that a limited call starts or ends (`isolated`).
_CALL_EVENTS = {"send": None}


def limited_call(connection, sql, seconds, call, run=rows_of, attempt=0):
    """`(run(connection, sql), its milliseconds)`, interrupted after `seconds` (None: no limit) as OverCallLimit. The
    milliseconds span the run and, with a limit, its interrupt timer's start and cancel. In a call's child process the
    call's start and end are sent to the helper outside that span (`isolated`, which kills the process when the interrupt
    does not stop the call)."""
    if seconds is None:
        started = time.perf_counter_ns()
        result = run(connection, sql)
        return result, (time.perf_counter_ns() - started) / 1e6
    import threading
    tell = _CALL_EVENTS["send"]
    if tell is not None:
        tell(("call", call, attempt))
    started = time.perf_counter_ns()
    fired = threading.Event()

    def interrupt():
        fired.set()
        connection.interrupt()

    timer = threading.Timer(seconds, interrupt)
    timer.start()
    try:
        result = run(connection, sql)
    except Exception:
        if fired.is_set():
            raise OverCallLimit(call, seconds, "interrupted", round((time.perf_counter_ns() - started) / 1e9, 3)) from None
        raise
    finally:
        timer.cancel()
        ms = (time.perf_counter_ns() - started) / 1e6
        if tell is not None:
            tell(("ended", call, attempt))
    return result, ms


# ---------------------------------------------------------------- limited runs in a child process -------------------
# With a call limit, an untimed answer or a block runs in a child process (module documentation): the helper starts it
# (`_call_process`), sends it the task (pickle on its stdin: the run's name in CALL_WORKS, its arguments, the attempts of
# its first call, the helper's sys.path) and reads its messages (`multiprocessing.connection` on a pipe): ("call", call,
# attempt) and ("ended", call, attempt) around each limited call (`limited_call`), then its outcome. While a call runs,
# the helper waits for the next message at most until the call's limit + KILL_MARGIN_SECONDS, measured from the call's
# start message; then it kills the process (SIGKILL). The child asks the kernel to kill it when the helper ends
# (prctl PR_SET_PDEATHSIG), so no call outlives its helper. Outside the calls (connecting, PREPARE, turning rows into
# Python values) the helper waits without a bound, as before.

def _die_with_parent(parent_pid):
    """Linux: the kernel kills this process (SIGKILL) when its parent ends (prctl PR_SET_PDEATHSIG = 1); a parent that
    ended already ends it now."""
    import ctypes
    import signal
    try:
        ctypes.CDLL(None, use_errno=True).prctl(1, ctypes.c_ulong(signal.SIGKILL), ctypes.c_ulong(0), ctypes.c_ulong(0), ctypes.c_ulong(0))
    except (OSError, AttributeError):
        pass
    if os.getppid() != parent_pid:
        os._exit(1)


def call_worker(messages_fd, parent_pid):
    """A call's child process (section comment): its task from stdin, its calls' starts and ends and its outcome to the
    helper through `messages_fd`: ("result", value), ("over", call, ran seconds) for a call DuckDB stopped at its
    interrupt, ("duckdb_error", text) or ("failure", traceback text)."""
    import pickle
    import traceback
    from multiprocessing.connection import Connection
    _die_with_parent(parent_pid)
    messages = Connection(messages_fd, readable=False)
    try:
        task = pickle.load(sys.stdin.buffer)
        sys.path[:] = task["sys_path"]
        _CALL_EVENTS["send"] = messages.send
        import duckdb
    except Exception:
        messages.send(("failure", traceback.format_exc()))
        return
    try:
        outcome = ("result", CALL_WORKS[task["work"]](duckdb, *task["args"], attempts=tuple(task["attempts"])))
    except OverCallLimit as error:
        outcome = ("over", error.unfinished["call"], error.unfinished["ran_seconds"])
    except duckdb.Error as error:
        outcome = ("duckdb_error", str(error))
    except Exception:
        outcome = ("failure", traceback.format_exc())
    messages.send(outcome)
    messages.close()


def _call_process(work, args, attempts, limit):
    """Run `work` (a name in CALL_WORKS) on `args` with its first call's `attempts` in one child process (section
    comment); its outcome: the child's own (`call_worker`), ("killed", call, attempt, ran seconds) when a call ran past
    its limit + KILL_MARGIN_SECONDS, or ("ended", exit status) when the process ended without an outcome."""
    import pickle
    import subprocess
    from multiprocessing.connection import Connection
    read_fd, write_fd = os.pipe()
    messages = Connection(read_fd, writable=False)
    code = f"import sys; sys.path.insert(0, {HERE!r}); import duckdb_baselines; duckdb_baselines.call_worker({write_fd}, {os.getpid()})"
    try:
        child = subprocess.Popen([sys.executable, "-B", "-c", code], stdin=subprocess.PIPE, stdout=subprocess.DEVNULL, pass_fds=(write_fd,))
    except BaseException:
        messages.close()
        raise
    finally:
        os.close(write_fd)
    try:
        try:
            child.stdin.write(pickle.dumps({"work": work, "args": args, "attempts": list(attempts), "sys_path": list(sys.path)}))
            child.stdin.close()
        except BrokenPipeError:
            pass  # the child ended at once: its outcome below
        running = None  # the limited call that runs: (call, attempt, started, deadline)
        while True:
            wait = None if running is None else max(0.0, running[3] - time.monotonic())
            if not messages.poll(wait):
                child.kill()
                return ("killed", running[0], running[1], round(time.monotonic() - running[2], 3))
            try:
                message = messages.recv()
            except EOFError:
                return ("ended", _reaped(child))
            if message[0] == "call":
                now = time.monotonic()
                running = (message[1], message[2], now, now + limit + KILL_MARGIN_SECONDS)
            elif message[0] == "ended":
                running = None
            else:
                return message
    finally:
        messages.close()
        _reaped(child)


def _reaped(child):
    """The exit status of `child`, a call's process that sent its outcome or closed its pipe: it ends on its own within
    CHILD_EXIT_SECONDS (its connection is closed before its outcome is sent), else it is killed."""
    import subprocess
    try:
        return child.wait(timeout=CHILD_EXIT_SECONDS)
    except subprocess.TimeoutExpired:
        child.kill()
        return child.wait()


def isolated(work, args, limit):
    """`work` (a name in CALL_WORKS) on `args` with the call limit `limit`, in a child process (section comment): its
    value; a call over the limit raises OverCallLimit (a first call killed at its first attempt is run once more in a new
    process, `first_call`), a DuckDB error duckdb.Error (also for a process that ended without an answer, as one the
    kernel killed for memory), and a failure of the child itself RuntimeError with its traceback."""
    import duckdb
    attempts = (0, 1)
    while True:
        outcome = _call_process(work, args, attempts, limit)
        kind = outcome[0]
        if kind == "result":
            return outcome[1]
        if kind == "over":
            raise OverCallLimit(outcome[1], limit, "interrupted", outcome[2])
        if kind == "killed":
            _, call, attempt, ran = outcome
            if call == 0 and attempt == 0:
                attempts = (1,)
                continue
            raise OverCallLimit(call, limit, "killed", ran)
        if kind == "duckdb_error":
            raise duckdb.Error(outcome[1])
        if kind == "ended":
            status = outcome[1]
            how = f"by signal {-status}" if status < 0 else f"with exit code {status}"
            raise duckdb.Error(f"DuckDB's process ended {how} without an answer")
        raise RuntimeError(f"DuckDB's call process failed:\n{outcome[1]}")


# ---------------------------------------------------------------- host leases -------------------------------------
# Lock protocol 7: long work holds the long-work lock (`<activity_lock>.long`) shared: it waits for the timing
# window that holds it or asked for it before; a timing's window holds the activity lock exclusively, then the build and
# race locks (one timing on the host at a time), then the long-work lock exclusively until its end (it waits for the long
# work that runs when its turn comes; later long work waits for the window's end, so no long work runs between its
# blocks); each timed block inside the window holds the shell lock (`<activity_lock>.shell`, which every author shell
# command holds shared) exclusively. First come, first served: a request puts its ticket into the lock's queue
# (`<lock>.queue/<monotonic ns>-<pid>-<process start>-<sequence>-<s|x>`, the file holding who asks, `holder`, and
# when), takes the lock once no earlier live ticket conflicts with it
# (an exclusive request: any; a shared one: an exclusive one), then waits for the lock's holders, writes its holder record
# (`<lock>.holders/<ticket name>`: who, since when; removed when it releases the lock) and removes its ticket. A ticket or
# record of a process that is gone is removed by the next request that reads it. Lock order: activity, build, race,
# long-work, shell.

_SEQUENCE = iter(range(1 << 62))


def process_start(pid):
    """The start time of process `pid` (`/proc/<pid>/stat` field 22); None when it is gone."""
    try:
        with open(f"/proc/{pid}/stat") as f:
            return int(f.read().rsplit(")", 1)[1].split()[19])
    except (OSError, ValueError, IndexError):
        return None


def holder():
    """Who this helper's leases are for (session, what, job): the JSON object in GENDB_LOCK_HOLDER when the caller set
    it, else this helper by its name and pid."""
    try:
        named = json.loads(os.environ.get("GENDB_LOCK_HOLDER", ""))
        if isinstance(named, dict) and isinstance(named.get("what"), str):
            return {"session": named.get("session") or "", "what": named["what"], "job": named.get("job")}
    except ValueError:
        pass
    return {"session": "", "what": "%s (pid %d)" % (os.path.basename(sys.argv[0]) or "baselines helper", os.getpid()), "job": None}


def behind_another(queue, name, mode):
    """Whether an earlier live ticket in `queue` conflicts with ticket `name` of `mode` (stale tickets removed)."""
    return ahead_of(queue, name, mode) > 0


def ahead_of(queue, name, mode):
    """The earlier live tickets in `queue` that conflict with ticket `name` of `mode` (stale tickets removed)."""
    ahead = 0
    for entry in os.listdir(queue):
        if entry >= name:
            continue
        fields = entry.split("-")
        if len(fields) != 5 or fields[4] not in ("s", "x"):
            continue
        try:
            pid, start = int(fields[1]), int(fields[2])
        except ValueError:
            continue
        if process_start(pid) != start:
            try:
                os.remove(os.path.join(queue, entry))
            except FileNotFoundError:
                pass
            continue
        if mode == "x" or fields[4] == "x":
            ahead += 1
    return ahead


class _Held:
    """Held flock locks, released in reverse order on exit; `waited` is the seconds it waited for them, `held` the
    seconds it held them. While it waits it reports which lock and its place in that lock's queue (`report`), as
    `status_lock`, within block `block` of `blocks` (a timing's)."""

    status_lock = None

    def __init__(self, block=0, blocks=0):
        self.files, self.records, self.waited, self.held = [], [], 0.0, 0.0
        self.block, self.blocks = block, blocks

    def _lock(self, path, mode):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        f = open(path, "a+")
        fcntl.flock(f.fileno(), mode)
        self.files.append(f)
        return f

    def _in_turn(self, lock, mode):
        """`lock` in `mode` ("s" or "x"), first come, first served (the section's protocol)."""
        queue = lock + ".queue"
        os.makedirs(queue, exist_ok=True)
        name = "%020d-%d-%d-%d-%s" % (time.monotonic_ns(), os.getpid(), process_start(os.getpid()) or 0, next(_SEQUENCE), mode)
        ticket = os.path.join(queue, name)
        who = holder()
        with open(ticket, "x") as f:
            f.write(json.dumps({**who, "since_unix_ms": int(time.time() * 1000)}))
        try:
            while True:
                ahead = ahead_of(queue, name, mode)
                report("waiting", self.status_lock, ahead, ahead == 0, self.block, self.blocks)
                if ahead == 0:
                    break
                time.sleep(QUEUE_POLL)
            self._lock(lock, fcntl.LOCK_SH if mode == "s" else fcntl.LOCK_EX)
            holders = lock + ".holders"
            os.makedirs(holders, exist_ok=True)
            record = os.path.join(holders, name)
            with open(record, "w") as f:
                f.write(json.dumps({**who, "since_unix_ms": int(time.time() * 1000)}))
            self.records.append(record)
        finally:
            try:
                os.remove(ticket)
            except FileNotFoundError:
                pass

    def _take(self):
        raise NotImplementedError

    def __enter__(self):
        started = time.monotonic()
        self._take()
        self._taken = time.monotonic()
        self.waited = self._taken - started
        return self

    def __exit__(self, *_):
        for record in self.records:
            try:
                os.remove(record)
            except FileNotFoundError:
                pass
        self.records = []
        for f in reversed(self.files):
            f.close()
        self.files = []
        self.held = time.monotonic() - getattr(self, "_taken", time.monotonic())


class Lease(_Held):
    """The long-work lease (a load, untimed answers, a data job): the long-work lock shared, after the timed blocks that
    run or asked before it; a timed block that asks later waits for it. Never held together with a window's cell. Without
    `barriers` (a request without lock files, or `--small-work`) it takes nothing."""

    status_lock = "long_work"

    def __init__(self, barriers):
        super().__init__()
        self.barriers = barriers

    def _take(self):
        if self.barriers:
            self._in_turn(self.barriers["activity_lock"] + ".long", "s")


class TimingWindow(_Held):
    """A timing's window of `blocks` blocks: no other timing and no long work runs while it is held (lock protocol 7: it
    takes the long-work lock exclusively at its turn, after the long work that runs then, until its end). `cell(k)` is
    block k inside it. Without `barriers` (a request without lock files) it takes nothing."""

    status_lock = "timing_window"

    def __init__(self, barriers, blocks=0):
        super().__init__(0, blocks)
        self.barriers = barriers

    def _take(self):
        if not self.barriers:
            return
        self._in_turn(self.barriers["activity_lock"], "x")
        self._lock(self.barriers["build_lock"], fcntl.LOCK_EX)
        self._lock(self.barriers["race_lock"], fcntl.LOCK_EX)
        self._in_turn(self.barriers["activity_lock"] + ".long", "x")

    def cell(self, block=0):
        return Cell(self.barriers, block, self.blocks)


class Cell(_Held):
    """One timed block (block `block` of `blocks`) inside a window: the shell lock exclusively, after the author shell
    commands that run or asked before it (the window keeps long work out; without `barriers` it takes nothing); then it
    reports its timing."""

    status_lock = "cell"

    def __init__(self, barriers, block=0, blocks=0):
        super().__init__(block, blocks)
        self.barriers = barriers

    def _take(self):
        if self.barriers:
            self._in_turn(self.barriers["activity_lock"] + ".shell", "x")
        report("timing", None, 0, False, self.block, self.blocks)


# ---------------------------------------------------------------- the store ----------------------------------------

def column_type(ty):
    if isinstance(ty, dict) and "Decimal" in ty:
        return f"DECIMAL({ty['Decimal']['p']},{ty['Decimal']['s']})"
    if ty in SQL_TYPES:
        return SQL_TYPES[ty]
    raise Refused(f"column type {ty!r} has no DuckDB type here")


def references(clause):
    """The table a FOREIGN KEY clause references (None for other clauses)."""
    words = clause.replace("(", " ( ").split()
    upper = [w.upper() for w in words]
    return words[upper.index("REFERENCES") + 1] if "FOREIGN" in upper and "REFERENCES" in upper else None


def create_statements(request):
    """CREATE TABLE per table with its declared clauses as table constraints, every referenced table first (DuckDB
    accepts foreign keys only in CREATE TABLE)."""
    tables = request["dataset"]["tables"]
    clauses = {t["name"]: [] for t in tables}
    for declaration in (request.get("integrity_constraints") or {}).get("declarations", []):
        if declaration["table"] not in clauses:
            raise Refused(f"integrity constraint on unknown table {declaration['table']}")
        clauses[declaration["table"]].append(declaration["sql"])
    ordered, placed = [], set()
    while len(ordered) < len(tables):
        ready = [t for t in tables if t["name"] not in placed
                 and all(r in placed or r == t["name"] for r in filter(None, map(references, clauses[t["name"]])))]
        if not ready:
            raise Refused("the foreign keys form a cycle; DuckDB needs every referenced table created first")
        for t in ready:
            placed.add(t["name"])
            ordered.append(t)
    statements = []
    for t in ordered:
        columns = [f"{f['name']} {column_type(f['ty'])}{'' if f['nullable'] else ' NOT NULL'}" for f in t["fields"]]
        statements.append((t, f"CREATE TABLE {t['name']} ({', '.join(columns + clauses[t['name']])})"))
    return statements


def configure(connection, threads):
    connection.execute(f"SET threads = {threads}")
    connection.execute("SET enable_progress_bar = false")
    for name, value in SETTINGS.items():
        connection.execute(f"SET {name} = {value}")


def load(duckdb, request, out):
    """The store OUT/duckdb.db, loaded once (load.json written last marks it complete)."""
    store, record = os.path.join(out, "duckdb.db"), os.path.join(out, "load.json")
    if os.path.exists(record) and os.path.exists(store):
        return store
    report("loading")
    for stale in (store, store + ".wal"):
        if os.path.exists(stale):
            os.remove(stale)
    os.makedirs(out, exist_ok=True)
    started = time.time()
    connection = duckdb.connect(store)
    try:
        configure(connection, os.cpu_count() or 1)
        rows = {}
        for table, create in create_statements(request):
            connection.execute(create)
            names = ", ".join(f["name"] for f in table["fields"])
            files = ", ".join("'" + p.replace("'", "''") + "'" for p in table["locations"])
            connection.execute(f"INSERT INTO {table['name']} ({names}) SELECT {names} FROM read_parquet([{files}])")
            rows[table["name"]] = connection.execute(f"SELECT COUNT(*) FROM {table['name']}").fetchone()[0]
        connection.execute("CHECKPOINT")
    finally:
        connection.close()
    write_json(record, {"engine": "duckdb", "version": duckdb.__version__, "rows": rows, "seconds": round(time.time() - started, 3)})
    return store


# ---------------------------------------------------------------- statements and bindings --------------------------

def literal(text, sql_type):
    """The SQL literal of one argument text of a parameter of `sql_type`."""
    sql_type = sql_type.lower()
    if sql_type == "date":
        dt.date.fromisoformat(text)
        return f"DATE '{text}'"
    if sql_type in ("integer", "int", "int4", "bigint", "int8"):
        value = str(int(text))
    elif sql_type.startswith(("numeric", "decimal")):
        decimal.Decimal(text)
        value = text
    elif sql_type == "text":
        return "'" + text.replace("'", "''") + "'"
    else:
        raise Refused(f"parameter type {sql_type} is not supported")
    return f"({value})" if value.startswith("-") else value


def bind(sql, parameters, arguments):
    """`sql` with every `$k` outside quotes replaced by the typed literal of its value: a fixed parameter's own value,
    a free one's argument (free parameters in ascending `$k` order)."""
    by_index = {p["index"]: p for p in parameters}
    free = sorted(i for i, p in by_index.items() if "free" in p["binding"])
    if len(free) != len(arguments):
        raise Refused(f"{len(arguments)} arguments for {len(free)} free parameters")
    values = {i: arguments[free.index(i)] if i in free else by_index[i]["binding"]["fixed"] for i in by_index}
    out, i, quote = [], 0, None
    while i < len(sql):
        c = sql[i]
        if quote:
            out.append(c)
            quote = None if c == quote else quote
            i += 1
        elif c in "'\"":
            quote = c
            out.append(c)
            i += 1
        elif c == "$" and i + 1 < len(sql) and sql[i + 1].isdigit():
            j = i + 1
            while j < len(sql) and sql[j].isdigit():
                j += 1
            k = int(sql[i + 1:j])
            if k not in values:
                raise Refused(f"${k} is not a declared parameter")
            out.append(literal(values[k], by_index[k]["type"]))
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out).strip().rstrip(";")


class CannotJudge(Exception):
    """A bound statement whose meaning DuckDB cannot be made to evaluate as GenDB's (module documentation, **LIKE**)."""


# Tokens that may continue a LIKE's pattern operand at parenthesis depth 0: operands and the operators that bind more
# tightly than LIKE (PostgreSQL's precedence); any other token ends the operand.
_PATTERN_TOKENS = {"STRING", "NATIONAL_STRING", "BYTE_STRING", "RAW_STRING", "HEREDOC_STRING", "UNICODE_STRING", "NUMBER", "VAR",
                   "IDENTIFIER", "PARAMETER", "PLACEHOLDER", "DOT", "DPIPE", "PLUS", "DASH", "STAR", "SLASH", "MOD", "CARET",
                   "L_BRACKET", "R_BRACKET", "COLLATE"}


def dangling_escape(pattern, escape):
    """Whether `pattern` ends in an escape character with nothing after it (an empty escape never dangles)."""
    if not escape:
        return False
    k = 0
    while k < len(pattern):
        if pattern[k] == escape:
            if k + 1 == len(pattern):
                return True
            k += 2
        else:
            k += 1
    return False


def for_duckdb(sql):
    """The text DuckDB runs for the bound statement `sql` with GenDB's meaning of LIKE (module documentation, **LIKE**):
    ` ESCAPE '\\'` after the pattern of each LIKE without ESCAPE whose pattern is not a constant free of `\\`; raises
    CannotJudge for a constant pattern with a dangling escape. The placement is checked: the statement read back must be
    the given one with exactly those LIKEs under ESCAPE '\\'."""
    if not re.search(r"(?<![A-Za-z0-9_$])like(?![A-Za-z0-9_$])", sql, re.IGNORECASE):
        return sql
    import sqlglot
    from sqlglot import exp
    tokens = sqlglot.tokenize(sql, read="postgres")
    inserts = []
    for at, token in enumerate(tokens):
        if token.token_type.name != "LIKE":
            continue
        # The pattern operand: tokens[at + 1 : end].
        depth, end = 0, at + 1
        while end < len(tokens):
            kind = tokens[end].token_type.name
            if kind == "L_PAREN":
                depth += 1
            elif kind == "R_PAREN":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and kind == "DCOLON":
                end += 1  # `::` and its type name
            elif depth == 0 and kind not in _PATTERN_TOKENS:
                break
            end += 1
        operand = tokens[at + 1:end]
        constant = bool(operand) and all(t.token_type.name in ("STRING", "DPIPE", "L_PAREN", "R_PAREN") for t in operand)
        pattern = "".join(t.text for t in operand if t.token_type.name == "STRING") if constant else None
        has_escape = end < len(tokens) and tokens[end].token_type.name == "ESCAPE"
        if has_escape:
            escape_token = tokens[end + 1] if end + 1 < len(tokens) else None
            escape = escape_token.text if escape_token is not None and escape_token.token_type.name == "STRING" else None
        else:
            escape = "\\"
        if pattern is not None and escape is not None and dangling_escape(pattern, escape):
            raise CannotJudge(f"the LIKE pattern {pattern!r} ends in its escape character {escape!r}: PostgreSQL raises 22025 only when a row "
                              "reaches it, DuckDB does not always (for example 'a' LIKE '%_\\' is false there)")
        if not has_escape and (pattern is None or "\\" in pattern):
            if not operand:
                raise CannotJudge("a LIKE without a pattern operand that the helper can read")
            inserts.append(operand[-1].end + 1)
    if not inserts:
        return sql
    text = sql
    for position in sorted(inserts, reverse=True):
        text = text[:position] + " ESCAPE '\\'" + text[position:]
    # The check: the given statement with the chosen LIKEs (pattern not a constant free of `\`, no ESCAPE) under
    # ESCAPE '\' must read back as the new text.

    def constant_free_of_backslash(node):
        while isinstance(node, exp.Paren):
            node = node.this
        if isinstance(node, exp.Literal) and node.is_string:
            return "\\" not in node.this
        if isinstance(node, exp.DPipe):
            return constant_free_of_backslash(node.this) and constant_free_of_backslash(node.expression)
        return False

    def escaped(node):
        if isinstance(node, exp.Like) and not isinstance(node.parent, exp.Escape) and not constant_free_of_backslash(node.expression):
            return exp.Escape(this=node.copy(), expression=exp.Literal.string("\\"))
        return node

    expected = sqlglot.parse_one(sql, read="postgres").transform(escaped)
    if sqlglot.parse_one(text, read="postgres") != expected:
        raise CannotJudge("the helper could not place ESCAPE '\\' after a LIKE pattern of this statement")
    return text


def encoded(value):
    """A DuckDB value in GenDB's saved-answer encoding."""
    if isinstance(value, decimal.Decimal):
        return {"dec": str(value)}
    if isinstance(value, float):
        return {"f64": repr(value)}
    if isinstance(value, (dt.date, dt.datetime)):
        return {"date": value.isoformat()}
    return value


def bindings_of(query, listed):
    if query["name"] in listed:
        return listed[query["name"]]
    if not any("free" in p["binding"] for p in query.get("parameters", [])):
        return [{"binding_id": "v0", "arguments": []}]
    raise Refused(f"no bindings for {query['name']} in the bindings file")


# ---------------------------------------------------------------- runs ---------------------------------------------

def first_call(connection, sql, limit, run=rows_of, attempts=(0, 1)):
    """The first call of a block or an untimed run (module documentation), run once more when it reaches the call limit
    (the first touch of the store after a load): `(result, ms of the call that returned, retried)`. A second call over the
    limit raises OverCallLimit. `attempts` (1,): the call's first attempt was killed in another process (`isolated`),
    this is its second."""
    for attempt in attempts:
        try:
            result, ms = limited_call(connection, sql, limit, 0, run, attempt)
            return result, ms, attempt == 1
        except OverCallLimit:
            if attempt == 1:
                raise


def block(duckdb, store, sql, threads, limit=None):
    """One timed block: (warm_ms, hot_ms, warm rows, warm retried); each call timed over `complete_result` (module
    documentation, **Timed interval**); a call over `limit` seconds raises OverCallLimit (the warm call only when it
    reaches the limit twice). With a limit it runs in a child process (`isolated`)."""
    if limit is not None:
        return isolated("block", (store, sql, threads, limit), limit)
    return block_calls(duckdb, store, sql, threads, None)


def block_calls(duckdb, store, sql, threads, limit, attempts=(0, 1)):
    """The calls of `block` in this process (`attempts`: `first_call`)."""
    connection = duckdb.connect(store, read_only=True)
    try:
        configure(connection, threads)
        connection.execute("PREPARE q AS " + sql)
        result, warm, retried = first_call(connection, "EXECUTE q", limit, complete_result, attempts)
        # Untimed: the warm call's values as Python objects, for the block's digest.
        rows = [[encoded(v) for v in row] for row in result.fetchall()]
        del result
        hot = []
        for call in range(1, 1 + HOT_CALLS):
            result, ms = limited_call(connection, "EXECUTE q", limit, call, complete_result)
            hot.append(ms)
            del result
        return warm, hot, rows, retried
    finally:
        connection.close()


def untimed(duckdb, store, sql, threads, limit=None):
    """The answer of one untimed run (rows in GenDB's value encoding); a call over `limit` seconds raises OverCallLimit
    (when it reaches the limit twice: `first_call`). With a limit it runs in a child process (`isolated`)."""
    if limit is not None:
        return isolated("untimed", (store, sql, threads, limit), limit)
    return untimed_calls(duckdb, store, sql, threads, None)


def untimed_calls(duckdb, store, sql, threads, limit, attempts=(0, 1)):
    """The call of `untimed` in this process (`attempts`: `first_call`)."""
    connection = duckdb.connect(store, read_only=True)
    try:
        configure(connection, threads)
        result, _, _ = first_call(connection, sql, limit, rows_of, attempts)
        return [[encoded(v) for v in row] for row in result]
    finally:
        connection.close()


# The runs a call's child process can do (`isolated`), by name.
CALL_WORKS = {"block": block_calls, "untimed": untimed_calls}


def write_json(path, doc):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    partial = path + ".partial"
    with open(partial, "w") as f:
        json.dump(doc, f, ensure_ascii=False)
        f.write("\n")
    os.replace(partial, path)


def rows_digest(rows):
    """The digest of an answer's rows: row count, and the bytes and SHA-256 of their compact JSON text (UTF-8)."""
    text = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).encode()
    return {"rows": len(rows), "text_bytes": len(text), "sha256": hashlib.sha256(text).hexdigest()}


def kept_run(rows, answer_sha256, stored):
    """A block's `run` for its warm `rows`: their digest, and the rows only when they differ from the answer
    (`answer_sha256`) and from every rows set already stored (`stored`, SHA-256s; updated) and are small."""
    digest = rows_digest(rows)
    if digest["sha256"] == answer_sha256:
        return {"digest": digest, "kept": "as_answer"}
    if digest["sha256"] in stored:
        return {"digest": digest, "kept": "as_earlier_block"}
    if digest["text_bytes"] > KEPT_ROWS_TEXT_MAX_BYTES:
        return {"digest": digest, "kept": "digest_only"}
    stored.add(digest["sha256"])
    return {"digest": digest, "kept": "in_full", "result": rows}


def read_ok(path, base, interval=None):
    """An existing record with `ok: true` of the statement and arguments of `base` (its `sql` and `arguments`) and, for a
    block, of the timed `interval`, else None: a missing or refused record, one of another statement text or other
    arguments under the same binding name (the binding was changed since), or a block timed over another interval, is
    done again."""
    try:
        with open(path) as f:
            doc = json.load(f)
    except FileNotFoundError:
        return None
    if not doc.get("ok") or doc.get("sql") != base["sql"] or doc.get("arguments") != base["arguments"]:
        return None
    if interval is not None and doc.get("interval") != interval:
        return None
    return doc


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("request")
    parser.add_argument("bindings")
    parser.add_argument("out")
    parser.add_argument("--timed", default="all")
    parser.add_argument("--threads")
    parser.add_argument("--call-limit-seconds", type=float)
    parser.add_argument("--lock-protocol", type=int, default=LOCK_PROTOCOL, choices=[LOCK_PROTOCOL])
    parser.add_argument("--small-work", action="store_true",
                        help="answers only (--timed none) without any host lease (the caller confines the helper to one CPU)")
    parser.add_argument("--keep-going", action="store_true",
                        help="a benchmark's run: time every binding whose answer ran (an empty one included); a failed answer stops nothing")
    parser.add_argument("--store-dir", help="keep the store (duckdb.db, load.json) in this directory instead of OUT_DIR")
    parser.add_argument("--status", help="write what the helper does now to this file")
    args = parser.parse_args(argv)
    set_status(args.status, "duckdb")
    if args.small_work and args.timed != "none":
        parser.error("--small-work runs answers only: --timed none")
    limit = args.call_limit_seconds
    try:
        import duckdb
    except ImportError:
        print(f"duckdb_baselines: the Python package duckdb {DUCKDB_VERSION} is missing (pip install duckdb=={DUCKDB_VERSION})", file=sys.stderr)
        return 2
    if duckdb.__version__ != DUCKDB_VERSION:
        print(f"duckdb_baselines: duckdb {duckdb.__version__} found, {DUCKDB_VERSION} required (pip install duckdb=={DUCKDB_VERSION})", file=sys.stderr)
        return 2
    with open(args.request) as f:
        request = json.load(f)
    with open(args.bindings) as f:
        listed = json.load(f)["queries"]
    threads = [int(t) for t in args.threads.split(",")] if args.threads else request["hardware"]["threads"]
    out = os.path.abspath(args.out)
    barriers = None if args.small_work else request.get("barriers")
    session = {"engine": "duckdb", "version": duckdb.__version__, "settings": SETTINGS}
    targets, failures = {"baseline_setting": SETTING_TEXT}, []
    waits = {"activity_lease_seconds": 0.0, "timing_windows": 0, "timing_window_seconds": 0.0, "cells_seconds": 0.0, "window_held_seconds": 0.0,
             "cells_held_seconds": 0.0}
    answer_path = lambda name, b: os.path.join(out, "answers", "duckdb", name, f"{b}.json")
    block_path = lambda name, b, workers: os.path.join(out, "blocks", "duckdb", name, f"{b}-t{workers}.json")
    # Every (query, binding) with the statement text DuckDB runs (`for_duckdb`) and whether it is timed; a binding that
    # cannot be bound is a failure, and one the reference cannot judge (CannotJudge) is recorded as such and stops a
    # timed binding like a refusal.
    planned, stopped = [], []
    for query in request["queries"]:
        name = query["name"]
        for binding in bindings_of(query, listed):
            b = binding["binding_id"]
            timed = args.timed == "all" or args.timed == b
            base = {"engine": "duckdb", "query": name, "binding_id": b, "arguments": binding["arguments"], "session": session}
            try:
                base["sql"] = bind(query["sql"], query.get("parameters", []), binding["arguments"])
            except (Refused, ValueError) as error:
                failures.append(f"{name} {b}: {error}")
                continue
            try:
                base["sql"] = for_duckdb(base["sql"])
            except CannotJudge as error:
                reason = f"the reference engine cannot judge this binding: {error}"
                write_json(answer_path(name, b), {**base, "ok": False, "error": reason, "cannot_judge": True})
                failures.append(f"{name} {b}: {reason}")
                if timed:
                    stopped.append(f"{name} {b}: {reason}")
                continue
            planned.append((name, b, base, timed))
    # The load and the answers, one untimed run each (a timed binding's at the largest thread count, before its blocks):
    # long work under the long-work lease.
    # Per statement: whether some binding answered with rows (a statement whose every answer is empty is refused).
    with_rows = {}
    # Per (statement, binding) with an answer: the SHA-256 of its rows (`rows_digest`), which its blocks need not repeat.
    answer_sha256 = {}
    with Lease(barriers) as lease:
        store = load(duckdb, request, os.path.abspath(args.store_dir) if args.store_dir else out)
        report("answering")
        for name, b, base, timed in planned:
            kept = read_ok(answer_path(name, b), base)
            if kept is not None:
                with_rows[name] = with_rows.get(name, False) or bool(kept["run"]["result"])
                answer_sha256[(name, b)] = rows_digest(kept["run"]["result"])["sha256"]
                continue
            workers = max(threads) if timed else threads[0]
            try:
                rows = untimed(duckdb, store, base["sql"], workers, limit)
                write_json(answer_path(name, b), {**base, "ok": True, "error": None, "threads": workers, "run": {"result": rows}})
                with_rows[name] = with_rows.get(name, False) or bool(rows)
                answer_sha256[(name, b)] = rows_digest(rows)["sha256"]
            except OverCallLimit as error:
                write_json(answer_path(name, b), {**base, "ok": False, "error": str(error), "unfinished": error.unfinished})
                failures.append(f"{name} {b}: {error}")
                if timed:
                    stopped.append(f"{name} {b}: {error}")
            except duckdb.Error as error:
                write_json(answer_path(name, b), {**base, "ok": False, "error": str(error)})
                failures.append(f"{name} {b}: {error}")
                if timed:
                    stopped.append(f"{name} {b}: {error}")
    waits["activity_lease_seconds"] = round(lease.waited, 3)
    if args.keep_going:
        # A benchmark's run (module documentation): a binding without an answer is not timed; nothing else stops.
        planned = [(name, b, base, timed and (name, b) in answer_sha256) for name, b, base, timed in planned]
        stopped = []
    else:
        stopped += [f"{name}: every binding's answer is empty" for name, rows in with_rows.items() if not rows]
    if stopped:
        # A failed answer of a timed binding, or a statement with no answer with rows, stops the helper: no block is
        # timed (module documentation).
        for reason in stopped:
            print(f"duckdb_baselines: stopped before timing: {reason}", file=sys.stderr)
        write_json(os.path.join(out, "targets.json"), targets)
        print(json.dumps({"out": out, "queries": len(request["queries"]), "failures": len(failures), "stopped_before_timing": stopped,
                          "lock_protocol": LOCK_PROTOCOL, "waits": waits}))
        return 1
    # The timed blocks: a kept block stays; every missing one in one timing window, each in a cell of it.
    records = {(name, b, workers): read_ok(block_path(name, b, workers), base, TIMED_INTERVAL) for name, b, base, timed in planned if timed for workers in threads}
    missing = [(name, b, base, workers) for name, b, base, timed in planned if timed for workers in threads if records[(name, b, workers)] is None]
    if missing:
        # Per (statement, binding): the SHA-256s of the warm rows its blocks of this run store in full.
        stored_rows = {}
        with TimingWindow(barriers, len(missing)) as window:
            for k, (name, b, base, workers) in enumerate(missing, 1):
                cell = window.cell(k)
                try:
                    with cell:
                        warm, hot, rows, retried = block(duckdb, store, base["sql"], workers, limit)
                    run = kept_run(rows, answer_sha256.get((name, b)), stored_rows.setdefault((name, b), set()))
                    del rows
                    record = {**base, "threads": workers, "ok": True, "error": None, "interval": TIMED_INTERVAL, "warm_ms": round(warm, 3),
                              "hot_ms": [round(t, 3) for t in hot], "median_ms": round(statistics.median(hot), 3), "run": run,
                              "warm_retried": retried}
                except OverCallLimit as error:
                    record = {**base, "threads": workers, "ok": False, "error": str(error), "unfinished": error.unfinished}
                except duckdb.Error as error:
                    record = {**base, "threads": workers, "ok": False, "error": str(error)}
                waits["cells_seconds"] += cell.waited
                waits["cells_held_seconds"] += cell.held
                write_json(block_path(name, b, workers), record)
                records[(name, b, workers)] = record
        waits["timing_windows"], waits["timing_window_seconds"] = 1, round(window.waited, 3)
        waits["cells_seconds"] = round(waits["cells_seconds"], 3)
        waits["window_held_seconds"], waits["cells_held_seconds"] = round(window.held, 3), round(waits["cells_held_seconds"], 3)
    for name, b, base, timed in planned:
        for workers in threads if timed else []:
            record = records[(name, b, workers)]
            if not record["ok"]:
                failures.append(f"{name} {b} at {workers} threads: {record['error']}")
                continue
            cell = {"duckdb_ms": record["median_ms"], "target_ms": record["median_ms"], "agreement": "single_engine"}
            targets.setdefault(name, {}).setdefault(b, {})[str(workers)] = cell
            if read_ok(answer_path(name, b), base) is None and "result" in record["run"]:
                write_json(answer_path(name, b), {**base, "ok": True, "error": None, "threads": workers, "run": {"result": record["run"]["result"]}})
    write_json(os.path.join(out, "targets.json"), targets)
    write_json(os.path.join(out, "baselines.json"), {
        "targets": "targets.json", "engines": [{"name": "duckdb", "description": DESCRIPTION, "answers": "answers/duckdb/{query}/{binding}.json"}]})
    for failure in failures:
        print(f"duckdb_baselines: {failure}", file=sys.stderr)
    print(json.dumps({"out": out, "queries": len(request["queries"]), "failures": len(failures), "lock_protocol": LOCK_PROTOCOL, "waits": waits}))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    try:
        sys.exit(main(sys.argv[1:]))
    except Refused as error:
        print(f"duckdb_baselines: {error}", file=sys.stderr)
        sys.exit(2)
