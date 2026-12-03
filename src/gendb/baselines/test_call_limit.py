#!/usr/bin/env python3
"""Test of the call limit of the baselines helpers (README, `--call-limit-seconds`): a call is stopped at its limit,
also when DuckDB does not look at its interrupt, and the run without a limit is unchanged.

- the normal path: an untimed answer and a block with a limit (in a child process) give the rows of the run without a
  limit (in this process); the block's warm call is not retried;
- a call DuckDB stops at its interrupt (a cross join into a sum, checked between chunks): `OverCallLimit`, `stopped:
  "interrupted"`,
  each attempt within the limit + 0.5 s;
- a call DuckDB does not stop at its interrupt (for example `s LIKE '%' || '_%' * 35` on a subject of 34
  characters, about 2^n steps inside one row): `OverCallLimit`, `stopped: "killed"`, each attempt within the limit +
  KILL_MARGIN_SECONDS + 0.5 s; no process is left;
- a call's child process ends when its helper is killed;
- `isolated`'s answer to each outcome of a call's process (scripted outcomes, no DuckDB);
- the helper's entry with a call limit (scratch data and locks): a binding over the limit stops it before timing with
  its answer record unfinished (`stopped: "killed"`); a statement within the limit is timed in child processes;
- Umbra (stand-ins, no server): the watchdog cancels at the limit and kills the server KILL_MARGIN_SECONDS later; the
  block's outcome is unfinished as before for a call that stops at the cancel (the warm call run once more), and
  `stopped: "killed"` for one that does not.

Usage: python3 test_call_limit.py   (needs duckdb 1.5.6, as the helper; one DuckDB thread; about 30 s; a scratch store
under TMPDIR, removed at the end). Exit 0 when it passes.
"""
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

sys.dont_write_bytecode = True
import duckdb_baselines as h  # noqa: E402
import umbra_baselines as u  # noqa: E402

LIMIT = 2.0
# The pattern of such a call: it needs 35 characters, so a subject of 34 never matches and the matcher backtracks.
SLOW_LIKE = "SELECT count(*) FROM names WHERE s LIKE '%" + "_%" * 35 + "'"
# A cross join of 10^10 pairs into a sum: DuckDB looks at the interrupt between its chunks of 2048 pairs. (A cross join
# under a condition no pair meets is not used: DuckDB's nested-loop join reads a whole side for each chunk of the other
# before it returns, and under load that took longer than KILL_MARGIN_SECONDS once: the call was killed, the same
# outcome.)
SLOW_JOIN = "SELECT sum(a.x + b.y) FROM range(100000) a(x), range(100000) b(y)"
FAST = "SELECT k, s FROM t ORDER BY k"


def children(pid):
    """The pids of the live processes whose parent is `pid`."""
    found = []
    for entry in os.listdir("/proc"):
        if entry.isdigit():
            try:
                with open(f"/proc/{entry}/stat") as f:
                    fields = f.read().rsplit(")", 1)[1].split()
                if int(fields[1]) == pid and fields[0] != "Z":
                    found.append(int(entry))
            except (OSError, IndexError, ValueError):
                pass
    return found


def make_store(directory):
    import duckdb
    store = os.path.join(directory, "test.db")
    connection = duckdb.connect(store)
    connection.execute("CREATE TABLE t (k INTEGER, s VARCHAR)")
    connection.execute("INSERT INTO t SELECT range, 'v' || range FROM range(1000)")
    connection.execute("CREATE TABLE names (s VARCHAR)")
    connection.execute("INSERT INTO names VALUES (repeat('a', 34))")
    connection.close()
    return store


def over_limit(run):
    """`run()`'s OverCallLimit and the seconds it took (it must raise one)."""
    started = time.monotonic()
    try:
        run()
    except h.OverCallLimit as error:
        return error, time.monotonic() - started
    raise AssertionError("expected OverCallLimit")


def test_normal_path(duckdb, store):
    unlimited = h.untimed(duckdb, store, FAST, 1)
    limited = h.untimed(duckdb, store, FAST, 1, 30.0)
    assert limited == unlimited and len(limited) == 1000 and limited[0] == [0, "v0"], limited[:2]
    warm, hot, rows, retried = h.block(duckdb, store, FAST, 1, 30.0)
    assert rows == unlimited and len(hot) == h.HOT_CALLS and warm > 0 and all(t > 0 for t in hot) and retried is False, (warm, hot, retried)
    assert children(os.getpid()) == [], children(os.getpid())
    return f"untimed and block with a limit give the rows without one ({len(rows)} rows); warm {warm:.1f} ms, hot {[round(t, 1) for t in hot]} ms"


def test_interrupted(duckdb, store):
    error, took = over_limit(lambda: h.block(duckdb, store, SLOW_JOIN, 1, LIMIT))
    unfinished = error.unfinished
    assert unfinished["call"] == 0 and unfinished["limit_seconds"] == LIMIT and unfinished["stopped"] == "interrupted", unfinished
    assert unfinished["ran_seconds"] <= LIMIT + 0.5, unfinished
    # Two attempts of the warm call in one process, each stopped at the limit.
    assert took <= 2 * (LIMIT + 0.5) + 2.0, took
    assert str(error).startswith("interrupted: call 0 ran longer than the call limit of 2.0 s"), str(error)
    assert children(os.getpid()) == [], children(os.getpid())
    return f"cross join, block: {unfinished}, two attempts in {took:.1f} s"


def test_killed(duckdb, store):
    error, took = over_limit(lambda: h.untimed(duckdb, store, SLOW_LIKE, 1, LIMIT))
    unfinished = error.unfinished
    assert unfinished["call"] == 0 and unfinished["limit_seconds"] == LIMIT and unfinished["stopped"] == "killed", unfinished
    assert unfinished["ran_seconds"] <= LIMIT + h.KILL_MARGIN_SECONDS + 0.5, unfinished
    # Two attempts of the first call, each in its own process, each killed at the limit + the margin.
    assert took <= 2 * (LIMIT + h.KILL_MARGIN_SECONDS + 0.5) + 2.0, took
    assert children(os.getpid()) == [], children(os.getpid())
    # The answer record the helper writes for it (`main`): the existing "over the limit" outcome.
    record = {"ok": False, "error": str(error), "unfinished": unfinished}
    return f"exponential LIKE, untimed: {unfinished}, two attempts in {took:.1f} s; record {record}"


def test_child_ends_with_helper(store):
    code = (f"import sys; sys.path.insert(0, {h.HERE!r}); import duckdb, duckdb_baselines as h; "
            f"h.untimed(duckdb, {store!r}, {SLOW_LIKE!r}, 1, 60.0)")
    helper = subprocess.Popen([sys.executable, "-B", "-c", code])
    call_process = None
    try:
        deadline = time.monotonic() + 15
        while not children(helper.pid):
            assert time.monotonic() < deadline and helper.poll() is None, "the helper started no call process"
            time.sleep(0.05)
        (call_process,) = children(helper.pid)
        time.sleep(0.5)
        helper.send_signal(signal.SIGKILL)
        helper.wait()
        killed = time.monotonic()
        while alive(call_process):
            assert time.monotonic() < killed + 3, f"call process {call_process} still runs after its helper was killed"
            time.sleep(0.01)
        return f"call process {call_process} ended {time.monotonic() - killed:.2f} s after its helper {helper.pid} was killed"
    finally:
        if helper.poll() is None:
            helper.kill()
            helper.wait()
        if call_process is not None and alive(call_process):
            os.kill(call_process, signal.SIGKILL)


def test_isolated_decisions():
    """`isolated`'s answer to each outcome of a call's process (`_call_process` replaced by a script of outcomes)."""
    import duckdb
    real = h._call_process
    asked = []

    def scripted(*outcomes):
        def run(work, args, attempts, limit):
            asked.append(tuple(attempts))
            return outcomes[len(asked) - 1]
        return run

    def outcome_of(*outcomes):
        asked.clear()
        h._call_process = scripted(*outcomes)
        try:
            return h.isolated("untimed", (), LIMIT), list(asked)
        except (h.OverCallLimit, duckdb.Error, RuntimeError) as error:
            return error, list(asked)
        finally:
            h._call_process = real

    value, attempts = outcome_of(("killed", 0, 0, 3.0), ("result", [[1]]))
    assert value == [[1]] and attempts == [(0, 1), (1,)], (value, attempts)
    error, attempts = outcome_of(("killed", 0, 0, 3.0), ("killed", 0, 1, 3.0))
    assert isinstance(error, h.OverCallLimit) and error.unfinished["stopped"] == "killed" and attempts == [(0, 1), (1,)], (error, attempts)
    error, attempts = outcome_of(("killed", 2, 0, 3.0))
    assert isinstance(error, h.OverCallLimit) and error.unfinished["call"] == 2 and attempts == [(0, 1)], (error, attempts)
    error, attempts = outcome_of(("over", 0, 2.0))
    assert isinstance(error, h.OverCallLimit) and error.unfinished["stopped"] == "interrupted" and attempts == [(0, 1)], (error, attempts)
    error, _ = outcome_of(("ended", -9))
    assert isinstance(error, duckdb.Error) and "signal 9" in str(error), error
    error, _ = outcome_of(("duckdb_error", "Binder Error: x"))
    assert isinstance(error, duckdb.Error) and str(error) == "Binder Error: x", error
    error, _ = outcome_of(("failure", "Traceback ..."))
    assert isinstance(error, RuntimeError), error
    return "isolated: a first call killed at its first attempt runs once more in a new process; a second kill, a hot call's kill, an interrupt, an ended process, a DuckDB error and a failure end as stated"


def test_helper_end_to_end(scratch):
    """The helper's entry (`main`) with a call limit on scratch locks: a binding over the limit stops it before timing
    with its answer record unfinished; without it, the blocks are timed in child processes."""
    import duckdb
    import json
    data = os.path.join(scratch, "data")
    os.makedirs(data)
    connection = duckdb.connect()
    connection.execute(f"COPY (SELECT range::INTEGER AS k, 'v' || range AS s FROM range(1000)) TO '{data}/t.parquet' (FORMAT parquet)")
    connection.execute(f"COPY (SELECT repeat('a', 34) AS s) TO '{data}/names.parquet' (FORMAT parquet)")
    connection.close()
    locks = os.path.join(scratch, "locks")
    os.makedirs(locks)
    tables = [{"name": "t", "fields": [{"name": "k", "ty": "I32", "nullable": False}, {"name": "s", "ty": "Utf8", "nullable": False}], "locations": [f"{data}/t.parquet"]},
              {"name": "names", "fields": [{"name": "s", "ty": "Utf8", "nullable": False}], "locations": [f"{data}/names.parquet"]}]
    fast = {"name": "fast", "sql": FAST, "parameters": []}
    slow = {"name": "slow", "sql": "SELECT count(*) FROM names WHERE s LIKE $1", "parameters": [{"index": 1, "type": "text", "binding": {"free": {}}}]}
    bindings = {"queries": {"slow": [{"binding_id": "long_under", "arguments": ["%" + "_%" * 35]}]}}

    def run(name, queries):
        out = os.path.join(scratch, name)
        request = {"dataset": {"tables": tables}, "queries": queries, "hardware": {"threads": [1]},
                   "barriers": {"activity_lock": f"{locks}/activity.lock", "build_lock": f"{locks}/build.lock", "race_lock": f"{locks}/race.lock"}}
        for path, doc in ((f"{out}.request.json", request), (f"{out}.bindings.json", bindings)):
            with open(path, "w") as f:
                json.dump(doc, f)
        started = time.monotonic()
        done = subprocess.run([sys.executable, "-B", os.path.join(h.HERE, "duckdb_baselines.py"), f"{out}.request.json", f"{out}.bindings.json", out,
                               "--timed", "all", "--threads", "1", "--call-limit-seconds", str(LIMIT), "--lock-protocol", str(h.LOCK_PROTOCOL)],
                              capture_output=True, text=True)
        return out, done, time.monotonic() - started

    out, done, took = run("stopped", [fast, slow])
    with open(os.path.join(out, "answers", "duckdb", "slow", "long_under.json")) as f:
        answer = json.load(f)
    assert done.returncode == 1 and "stopped before timing: slow long_under: stopped" in done.stderr, (done.returncode, done.stderr)
    assert answer["ok"] is False and answer["unfinished"]["stopped"] == "killed" and answer["unfinished"]["call"] == 0, answer
    assert not os.path.exists(os.path.join(out, "blocks")), "nothing is timed after a binding over the limit"
    stopped = f"slow binding: exit 1 in {took:.1f} s, answer record {answer['unfinished']}"
    out, done, took = run("timed", [fast])
    with open(os.path.join(out, "blocks", "duckdb", "fast", "v0-t1.json")) as f:
        block = json.load(f)
    with open(os.path.join(out, "targets.json")) as f:
        targets = json.load(f)
    assert done.returncode == 0 and block["ok"] is True and block["interval"] == h.TIMED_INTERVAL and block["run"]["kept"] == "as_answer", (done.returncode, done.stderr, block)
    assert targets["fast"]["v0"]["1"]["duckdb_ms"] == block["median_ms"], targets
    assert children(os.getpid()) == [], children(os.getpid())
    return f"helper end to end: {stopped}; fast statement timed, exit 0 in {took:.1f} s (median {block['median_ms']} ms)"


def alive(pid):
    """Whether process `pid` runs (exists and is not a zombie)."""
    try:
        with open(f"/proc/{pid}/stat") as f:
            return f.read().rsplit(")", 1)[1].split()[0] != "Z"
    except (OSError, IndexError):
        return False


# ---------------------------------------------------------------- Umbra, with stand-ins --------------------------------

class FakeError(Exception):
    pass


class FakePsycopg2:
    """The parts of psycopg2 that `umbra_baselines.block` uses; EXECUTE runs until a cancel (when `honours_cancel`)
    or the server's kill."""

    Error = FakeError

    def __init__(self, server, honours_cancel):
        self.server, self.honours_cancel, self.cancels = server, honours_cancel, 0

    def connect(self, dsn, connect_timeout=None):
        return FakeConnection(self)


class FakeConnection:
    def __init__(self, fake):
        self.fake, self.autocommit, self.cancelled = fake, False, threading.Event()

    def cursor(self):
        return FakeCursor(self)

    def cancel(self):
        self.fake.cancels += 1
        if self.fake.honours_cancel:
            self.cancelled.set()

    def close(self):
        pass


class FakeCursor:
    rowcount = 1

    def __init__(self, connection):
        self.connection, self.one = connection, None

    def execute(self, sql):
        if sql.startswith("SHOW debug.parallel"):
            self.one = (4,)
        elif sql.startswith("SHOW debug.compilationmode"):
            self.one = ("o",)
        elif sql.startswith("SELECT version()"):
            self.one = ("stand-in",)
        elif sql == "EXECUTE q":
            server, cancelled = self.connection.fake.server, self.connection.cancelled
            while not (server.killed.is_set() or cancelled.is_set()):
                time.sleep(0.01)
            cancelled.clear()
            raise FakeError("canceling statement due to user request" if not server.killed.is_set() else "server closed the connection unexpectedly")

    def fetchone(self):
        return self.one


class FakeServer:
    dsn = "stand-in"

    def __init__(self):
        self.killed, self.kills = threading.Event(), 0

    def statement_lines(self):
        return []

    def kill(self):
        self.kills += 1
        self.killed.set()


def test_umbra():
    # A server that does not stop at the cancel: killed KILL_MARGIN_SECONDS after it; no retry (the server is gone).
    server = FakeServer()
    fake = FakePsycopg2(server, honours_cancel=False)
    started = time.monotonic()
    _, outcome = u.block(fake, server, "SELECT 1", 4, LIMIT)
    took = time.monotonic() - started
    unfinished = outcome["unfinished"]
    assert outcome["ok"] is False and unfinished["call"] == 0 and unfinished["stopped"] == "killed" and outcome["warm_retried"] is False, outcome
    assert server.kills == 1 and fake.cancels == 1, (server.kills, fake.cancels)
    assert LIMIT + h.KILL_MARGIN_SECONDS - 0.1 <= took <= LIMIT + h.KILL_MARGIN_SECONDS + 0.5, took
    killed = f"killed: {unfinished} in {took:.1f} s"
    # A server that stops at the cancel: the warm call run once more, then unfinished as before; no kill.
    server = FakeServer()
    fake = FakePsycopg2(server, honours_cancel=True)
    started = time.monotonic()
    _, outcome = u.block(fake, server, "SELECT 1", 4, LIMIT)
    took = time.monotonic() - started
    unfinished = outcome["unfinished"]
    assert outcome["ok"] is False and unfinished["call"] == 0 and unfinished["stopped"] == "interrupted" and outcome["warm_retried"] is True, outcome
    assert outcome["error"] == f"cancelled at the call limit of {LIMIT} s", outcome
    assert server.kills == 0 and fake.cancels == 2, (server.kills, fake.cancels)
    assert took <= 2 * (LIMIT + 0.5), took
    return f"Umbra stand-ins: {killed}; cancelled: {unfinished}, warm retried, in {took:.1f} s"


if __name__ == "__main__":
    import duckdb
    assert duckdb.__version__ == h.DUCKDB_VERSION, duckdb.__version__
    scratch = tempfile.mkdtemp(prefix="test_call_limit-")
    try:
        store = make_store(scratch)
        for test in (lambda: test_normal_path(duckdb, store), lambda: test_interrupted(duckdb, store), lambda: test_killed(duckdb, store),
                     lambda: test_child_ends_with_helper(store), test_isolated_decisions, lambda: test_helper_end_to_end(scratch), test_umbra):
            print(f"test_call_limit: {test()}", flush=True)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    print("test_call_limit: passed")
