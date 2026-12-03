#!/usr/bin/env python3
"""Umbra times on a GenDB workload's data: one load of the data into a new Umbra store, the timing protocol of the
DuckDB baselines (`duckdb_baselines.py`), then the store is deleted.

Usage: umbra_baselines.py REQUEST.json BINDINGS.json OUT_DIR --store DIR [--timed all|none|BINDING] [--threads 1,8]
                          [--call-limit-seconds S] [--memory 144g] [--load-memory 180g] [--load-buffer-size 64G]
                          [--lock-protocol 7] [--keep-store] [--status FILE]

REQUEST.json and BINDINGS.json are the files the DuckDB helper read (`duckdb_baselines.py`); OUT_DIR holds its
`targets.json` and answers, which this helper completes with Umbra's times. DIR is the store's directory: it must not
exist, it is created, and it is removed at the end whatever happens (one run at a time in a store).
**`--keep-store`**: DIR is kept at the end; a DIR whose load completed (`loaded.json` in it, written after the load) is
not loaded again, and one without it is removed and loaded anew; a block already in OUT_DIR for the same statement text,
thread count and timed interval is not timed again (its outcome is reused, marked `reused`), so a later run of new
bindings on the same data times only those. `--status FILE`: what the helper does now (`duckdb_baselines.report`).

The procedure:
- Image `umbradb/umbra` pinned by its image id IMAGE (v0.2-2931-gdd2374de2, the 26.08 release), run with
  `docker run --pull=never` as the calling user, every processor (`--cpuset-cpus`), COMPILATIONMODE=o.
- Store: `umbra-sql -createdb` with the dataset's tables and declared keys and foreign keys in CREATE TABLE, every
  referenced table first (`duckdb_baselines.create_statements`: the DuckDB store's DDL), and a login role for the
  client. This Umbra refuses CHECK constraints ("check constraints not implemented yet"): they are left out and listed
  in umbra.json (the DuckDB store declares them, so its load checks that they hold on the data).
- Load: one writable load server (USEURING=0, plain I/O instead of io_uring; PARALLEL = the processor count; memory
  `--load-memory`, default 180g, and BUFFERSIZE `--load-buffer-size`, default 64G). Per table, DuckDB 1.5.6 reads the
  Parquet files and writes '|'-delimited CSV into a pipe, and the client sends it with COPY t FROM STDIN (FORMAT csv,
  DELIMITER '|', QUOTE '"'); no text copy on disk. Every table's row count is checked against the Parquet footers. The
  load holds the host's long-work lease (`duckdb_baselines.Lease`; none without lock files).
- Timing: a read-only server (`-readonly`, memory `--memory`, default 144g, io_uring at its default) on the store;
  one block = statement x binding x thread count in a fresh connection (TCP on 127.0.0.1, no TLS: `sslmode=disable`):
  SET debug.parallel = N, both `debug.parallel` and `debug.compilationmode` read back, PREPARE the statement with the
  binding's literals (`duckdb_baselines.bind`), 1 warm and 3 hot `EXECUTE q`, the median of the hot calls; every
  execution is cancelled at the call limit (`connection.cancel()` from a watchdog), and a warm call cancelled there is
  run once more before the block is unfinished (the first call after the server's start reads the store, which later
  calls do not; `warm_retried` records it, as `duckdb_baselines.first_call` does). A call that still runs
  `duckdb_baselines.KILL_MARGIN_SECONDS` after the cancel (a server that does not stop at it) has its server killed
  (`docker kill`): the block is unfinished (`unfinished.stopped: "killed"`; not run again, its server is gone), the
  stop is recorded (`killed_servers` in umbra.json: the block, the call, the server's record) and a new read-only server
  is started on the same store for the next cells, as after a crash; every block in one timing window,
  each block in one cell of it (`duckdb_baselines.TimingWindow`). `--lock-protocol N` as in `duckdb_baselines.py`.
- **Timed interval** (`TIMED_INTERVAL`), equal in kind to GenDB's (one library call in its own process, until the answer
  exists in memory, decoding excluded): a call's time is the server's own time for the EXECUTE statement, from the line
  Umbra logs for it (`INFO: N rows (P s parsing, C s compilation, T s transmission, E s execution)`; the sum P + C +
  T + E). It covers all of Umbra's work for the call, the result written to the client's connection included. The 4 calls
  of a block run back to back and the log is read after them (a pause between calls lets the server's threads and cores
  idle and slows the next call). The client reads the whole result with `cursor.execute` (libpq holds every row; no row
  becomes a Python object), and its wall time is recorded beside (`client_ms`): the difference is the loopback round
  trip and the client's reading of the result, which an in-process engine does not pay. A call whose log line is
  missing, or names another row count than the client received, leaves the cell failed (DuckDB's time is its target).
- Umbra gives times only: its warm answer's row count is compared with DuckDB's answer at that binding, and a cell
  where they differ, or where Umbra failed, crashed or did not finish, keeps DuckDB's time as its target.
- **A crash** (the server is gone or takes no connection after a block failed) is recorded (`crashes` in umbra.json: the
  block, the client's error, the server's exit code, the signal, whether the kernel killed it for memory, its log
  tail), the block's cell is `crashed`, and a new read-only server is started on the same store for the next cells
  (the store is read-only, so it is unchanged); the crashed cell is not run again. A server that cannot be started
  again leaves every remaining cell `not_run`.

Writes OUT_DIR/umbra.json (the load: steps, seconds, store bytes, image, settings; every block's outcome; the crashes;
the servers killed at a call that did not stop at its cancel),
OUT_DIR/blocks/umbra/<query>/<binding>-t<threads>.json, and OUT_DIR/targets.json with `umbra_ms` (when Umbra finished
with DuckDB's row count), `target_ms` the faster of both, and `umbra_status` (`timed`, `unfinished`, `failed`,
`crashed`, `not_run` or `rows_differ (...)`). Exit 0 when every block finished, 1 when some did not (recorded), 2 for a
usage error or a missing tool (docker, the image, psycopg2, duckdb 1.5.6), 3 when the load failed (recorded; no time is
used). The last line on stdout is a JSON summary with the helper's waits for the host (`waits`: seconds for the load's
long-work lease; the timing windows taken, 0 or 1, and the seconds waited for the window and for its cells) and the
numbers of crashes and of killed servers; umbra.json's load `seconds` is the load's own time, without its wait.
"""
import argparse
import json
import os
import re
import shutil
import socket
import statistics
import subprocess
import sys
import threading
import time

sys.dont_write_bytecode = True

from duckdb_baselines import (DUCKDB_VERSION, HOT_CALLS, KILL_MARGIN_SECONDS, LOCK_PROTOCOL, Lease, Refused, TimingWindow, bind, bindings_of, create_statements, report,
                              set_status, write_json)

IMAGE = "sha256:4ef513ffa6018bd9e48adf48d681ac37af9bc266af9879b707d8018f5d760425"
IMAGE_TEXT = "umbradb/umbra:latest, image id sha256:4ef513ff... (v0.2-2931-gdd2374de2, the 26.08 release)"
ROLE = "ALTER ROLE postgres WITH LOGIN SUPERUSER PASSWORD 'postgres';"
COPY_SQL = "COPY {table} FROM STDIN WITH (FORMAT csv, DELIMITER '|', QUOTE '\"')"
STOP_SECONDS = 900
# The timed interval of a call (module documentation).
TIMED_INTERVAL = "server_statement_time"
# Umbra's log line of a statement (module documentation, **Timed interval**).
STATEMENT_LINE = re.compile(r"INFO:\s+(?:(\d+) rows?|\w+) \(([\d.]+) s parsing, ([\d.]+) s compilation, ([\d.]+) s transmission, ([\d.]+) s execution\)")
# How long the helper waits for a block's log lines after its last call (seconds).
LOG_LINE_WAIT = 2.0
# The lines of a crashed server's log kept in its crash record.
CRASH_LOG_LINES = 40
# The marker of a complete load in a kept store (`--keep-store`).
LOADED_MARKER = "loaded.json"


def kept_block(out, query, binding, threads, sql):
    """A block of an earlier run in OUT_DIR for the same statement text, thread count and timed interval (`--keep-store`),
    else None; a block that was not run (no server after a crash) is run again."""
    try:
        with open(os.path.join(out, "blocks", "umbra", query, f"{binding}-t{threads}.json")) as f:
            record = json.load(f)
    except (OSError, ValueError):
        return None
    if record.get("sql") != sql or record.get("threads") != threads or record.get("interval") != TIMED_INTERVAL or str(record.get("error", "")).startswith("not run"):
        return None
    return record


def block_status(outcome, rows):
    """A block's outcome as its cell's status (module documentation): timed with DuckDB's row count, or why not."""
    if outcome["ok"] and outcome.get("rows") == rows:
        return "timed"
    if "crashed" in outcome:
        return "crashed"
    if "unfinished" in outcome:
        return "unfinished"
    if not outcome["ok"]:
        return "failed"
    return f"rows_differ ({outcome.get('rows')} vs DuckDB {rows})"


def docker(*args, **kwargs):
    return subprocess.run(["docker", *args], capture_output=True, text=True, **kwargs)


def free_port():
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Server:
    """One Umbra server container on the store (`readonly` for timing), on a free port of 127.0.0.1, with at most
    `memory` (a docker size, e.g. 144g) and, for the load, Umbra's buffer of `buffer_size` (e.g. 64G)."""

    def __init__(self, store, name, readonly, cpus, memory, buffer_size=None):
        self.store, self.name, self.readonly, self.cpus = store, name, readonly, cpus
        self.memory, self.buffer_size = memory, buffer_size
        self.port = free_port()
        self.dsn = f"host=127.0.0.1 port={self.port} dbname=postgres user=postgres password=postgres sslmode=disable"

    def start(self, psycopg2):
        task = os.path.join(self.store, "task")
        os.makedirs(os.path.join(task, "scratch"), exist_ok=True)
        os.makedirs(os.path.join(task, "sockets"), exist_ok=True)
        load_env = [] if self.readonly else ["--env", "USEURING=0", "--env", f"BUFFERSIZE={self.buffer_size}", "--env", f"PARALLEL={self.cpus}"]
        memory = self.memory
        command = ["run", "--detach", "--name", self.name, "--pull=never", "--network=host", f"--cpuset-cpus=0-{self.cpus - 1}",
                   f"--memory={memory}", f"--memory-swap={memory}", "--security-opt=seccomp=unconfined", "--ulimit=memlock=-1:-1",
                   "--user", f"{os.getuid()}:{os.getgid()}", "--log-driver=json-file",
                   "--mount", f"type=bind,source={os.path.join(self.store, 'db')},target=/var/db",
                   "--mount", f"type=bind,source={task},target=/task", "--workdir=/task",
                   "--env", "TMPDIR=/task/scratch", "--env", "COMPILATIONMODE=o", *load_env, IMAGE,
                   "/usr/local/bin/umbra-server", *(["-readonly"] if self.readonly else []), "-createSSLFiles", "-address=127.0.0.1",
                   f"-port={self.port}", "-pgSocketDir=/task/sockets", "-certFile=/task/umbra.cert", "-keyFile=/task/umbra.pem",
                   "/var/db/umbra.db"]
        started = docker(*command)
        if started.returncode != 0:
            raise Refused(f"the Umbra server did not start: {started.stderr.strip()}")
        for _ in range(300):
            try:
                psycopg2.connect(self.dsn, connect_timeout=3).close()
                return
            except psycopg2.OperationalError:
                if not self.running():
                    raise Refused(f"the Umbra server exited: {docker('logs', self.name).stderr[-800:]}")
                time.sleep(1)
        raise Refused("the Umbra server did not accept connections in 300 s")

    def running(self):
        return docker("inspect", "-f", "{{.State.Running}}", self.name).stdout.strip() == "true"

    def kill(self):
        """Kill the server's container at once (a call that did not stop at its cancel: `Watchdog`); `ended` removes it."""
        docker("kill", self.name)

    def alive(self, psycopg2):
        """Whether the container runs and takes a connection."""
        if not self.running():
            return False
        try:
            psycopg2.connect(self.dsn, connect_timeout=10).close()
            return True
        except psycopg2.OperationalError:
            return False

    def log_lines(self):
        logs = docker("logs", self.name)
        return (logs.stdout + logs.stderr).splitlines()

    def statement_lines(self):
        """Umbra's log lines of finished statements, in order (module documentation, **Timed interval**)."""
        return [line for line in self.log_lines() if STATEMENT_LINE.match(line)]

    def ended(self):
        """A server that is gone or hung, as its crash record (exit code, signal, memory kill, log tail); the container is
        removed."""
        state = docker("inspect", "-f", "{{.State.Running}} {{.State.ExitCode}} {{.State.OOMKilled}} {{.State.Error}}", self.name).stdout.strip().split(" ", 3)
        tail = self.log_lines()[-CRASH_LOG_LINES:]
        docker("rm", "-f", self.name)
        running, code, oom, error = (state + ["", "", "", ""])[:4]
        exit_code = int(code) if code.lstrip("-").isdigit() else None
        return {"server": self.name, "was_running": running == "true", "exit_code": exit_code,
                "signal": exit_code - 128 if exit_code is not None and exit_code > 128 else None, "oom_killed": oom == "true",
                "docker_error": error or None, "server_log_tail": tail}

    def stop(self):
        """A clean stop (up to STOP_SECONDS for the server's own shutdown), its log returned, the container removed."""
        docker("stop", "-t", str(STOP_SECONDS), self.name)
        logs = docker("logs", self.name)
        docker("rm", "-f", self.name)
        return (logs.stdout + logs.stderr)[-2000:]


def umbra_request(request):
    """The request with the declarations this Umbra can take: its keys and foreign keys. It refuses CHECK constraints
    ("check constraints not implemented yet"), so they are left out and listed; the DuckDB store declares them, so its
    load checks that they hold on the data."""
    declarations = (request.get("integrity_constraints") or {}).get("declarations", [])
    is_check = lambda d: " CHECK " in f" {d['sql'].upper()} " or d["sql"].upper().startswith("CHECK")
    kept = dict(request, integrity_constraints={**(request.get("integrity_constraints") or {}), "declarations": [d for d in declarations if not is_check(d)]})
    return kept, [d for d in declarations if is_check(d)]


def create_store(request, store, cpus, memory):
    """`umbra-sql -createdb` with the dataset's DDL (module documentation; `request` as `umbra_request` gives it), in a
    container of at most `memory`; returns the DDL."""
    db, task = os.path.join(store, "db"), os.path.join(store, "task")
    os.makedirs(db)
    os.makedirs(task, exist_ok=True)
    ddl = ROLE + "\n" + "\n".join(statement + ";" for _, statement in create_statements(request)) + "\n"
    with open(os.path.join(task, "create.sql"), "w") as f:
        f.write(ddl)
    created = docker("run", "--rm", "--pull=never", "--network=none", f"--cpuset-cpus=0-{cpus - 1}", f"--memory={memory}", f"--memory-swap={memory}",
                     "--security-opt=seccomp=unconfined",
                     "--user", f"{os.getuid()}:{os.getgid()}", "--mount", f"type=bind,source={db},target=/var/db",
                     "--mount", f"type=bind,source={task},target=/task", "--workdir=/task", "--env", "TMPDIR=/task",
                     "--env", "COMPILATIONMODE=o", IMAGE, "/usr/local/bin/umbra-sql", "-createdb", "/var/db/umbra.db", "/task/create.sql")
    errors = [line for line in (created.stdout + created.stderr).splitlines() if line.startswith("ERROR")]
    if created.returncode != 0 or errors:
        raise Refused(f"umbra-sql -createdb refused the schema: {errors or created.stderr.strip()[-800:]}")
    return ddl


def load_table(duckdb, psycopg2, server, table):
    """One table (module documentation): DuckDB writes its CSV into a pipe, COPY FROM STDIN reads it; returns the row
    count Umbra holds afterwards and the seconds."""
    started = time.monotonic()
    read_end, write_end = os.pipe()
    failure = []
    names = ", ".join('"' + f["name"].replace('"', '""') + '"' for f in table["fields"])
    files = ", ".join("'" + str(p).replace("'", "''") + "'" for p in table["locations"])

    def write():
        con = duckdb.connect()
        try:
            con.execute("SET preserve_insertion_order = true")
            con.execute(f"COPY (SELECT {names} FROM read_parquet([{files}])) TO '/dev/fd/{write_end}' (FORMAT csv, DELIMITER '|', HEADER false, USE_TMP_FILE false)")
        except Exception as error:  # the reader sees the end of the pipe; the failure is reported
            failure.append(str(error))
        finally:
            con.close()
            os.close(write_end)

    writer = threading.Thread(target=write)
    writer.start()
    con = psycopg2.connect(server.dsn, connect_timeout=10)
    con.autocommit = True
    try:
        with os.fdopen(read_end, "rb") as source, con.cursor() as cur:
            cur.copy_expert(COPY_SQL.format(table=table["name"]), source, size=1 << 20)
            cur.execute(f"SELECT count(*) FROM {table['name']}")
            rows = cur.fetchone()[0]
    finally:
        con.close()
        writer.join()
    if failure:
        raise Refused(f"DuckDB could not write {table['name']} as CSV: {failure[0]}")
    return rows, round(time.monotonic() - started, 3)


def footer_rows(table):
    import pyarrow.parquet as pq
    return sum(pq.ParquetFile(p).metadata.num_rows for p in table["locations"])


class Watchdog:
    """Stops the connection's running execution at the call limit: a cancel request at the limit (`fired`, sent from a
    thread of its own, so a cancel that hangs delays nothing); when the call still runs KILL_MARGIN_SECONDS after the
    limit, `kill()` (the server's container killed, which ends the call: `killed`, the call it stopped `killed_call`;
    both kept for the rest of the block, since the server is gone)."""

    def __init__(self, con, seconds, kill):
        self.con, self.seconds, self.kill = con, seconds, kill
        self.started, self.call, self.fired, self.killed, self.killed_call = None, None, False, False, None
        self.lock, self.stop = threading.Lock(), threading.Event()
        self.thread = threading.Thread(target=self.watch, daemon=True)
        self.thread.start()

    def arm(self, call):
        with self.lock:
            self.fired, self.started, self.call = False, time.monotonic(), call

    def disarm(self):
        with self.lock:
            self.started = None

    def _cancel(self):
        try:
            self.con.cancel()
        except Exception:
            pass

    def watch(self):
        while not self.stop.wait(0.02):
            action = None
            with self.lock:
                if self.started is not None and not self.killed:
                    elapsed = time.monotonic() - self.started
                    if not self.fired and elapsed >= self.seconds:
                        self.fired, action = True, "cancel"
                    elif self.fired and elapsed >= self.seconds + KILL_MARGIN_SECONDS:
                        self.killed, self.killed_call, action = True, self.call, "kill"
            if action == "cancel":
                threading.Thread(target=self._cancel, daemon=True).start()
            elif action == "kill":
                self.kill()


def statement_times(server, seen, rows):
    """The server's times (ms) of a block's calls (module documentation, **Timed interval**), read from its log after the
    calls: the last `len(rows)` statement lines after the block's PREPARE, the first PREPARE after the first `seen` lines
    (one connection runs on the server at a time; a line a cancelled call may have logged comes before them), each
    naming the row count its call received (`rows`, in call order); waits up to LOG_LINE_WAIT seconds for them (the log
    reaches docker a moment after the client's answer). None when they do not come or a row count differs."""
    deadline = time.monotonic() + LOG_LINE_WAIT
    while True:
        lines = server.statement_lines()[seen:]
        marks = [k for k, line in enumerate(lines) if " PREPARE (" in line]
        after = lines[marks[0] + 1:] if marks else []
        if len(after) >= len(rows) or time.monotonic() >= deadline:
            break
        time.sleep(0.05)
    if len(after) < len(rows):
        return None
    times = []
    for line, received in zip(after[-len(rows):], rows):
        match = STATEMENT_LINE.match(line)
        if match.group(1) is None or int(match.group(1)) != received:
            return None
        times.append(round(sum(float(match.group(k)) for k in (2, 3, 4, 5)) * 1000, 3))
    return times


def block(psycopg2, server, sql, threads, limit):
    """One timed block (module documentation): (session readbacks, record)."""
    seen = len(server.statement_lines())
    con = psycopg2.connect(server.dsn, connect_timeout=10)
    con.autocommit = True
    dog = Watchdog(con, limit, server.kill) if limit else None

    def unfinished(call, stopped, started, retried):
        ran = round((time.perf_counter_ns() - started) / 1e9, 3)
        error = f"cancelled at the call limit of {limit} s" if stopped == "interrupted" else \
            f"stopped at the call limit of {limit} s: the server did not stop at the cancel within {KILL_MARGIN_SECONDS} s and was killed"
        return {"ok": False, "unfinished": {"call": call, "limit_seconds": limit, "stopped": stopped, "ran_seconds": ran}, "error": error, "warm_retried": retried}

    try:
        cur = con.cursor()
        cur.execute(f"SET debug.parallel = {threads}")
        cur.execute("SHOW debug.parallel")
        parallel = cur.fetchone()[0]
        cur.execute("SHOW debug.compilationmode")
        mode = cur.fetchone()[0]
        cur.execute("SELECT version()")
        session = {"version": cur.fetchone()[0], "debug.parallel": parallel, "debug.compilationmode": mode}
        if str(parallel) != str(threads) or mode != "o":
            raise Refused(f"Umbra's read-back settings differ: parallel={parallel} compilationmode={mode}")
        cur.execute("PREPARE q AS " + sql)
        client_ms, received, retried = [], [], False
        call = 0
        # The calls run back to back; the log is read after them (a pause between calls would let the server's threads
        # and cores idle and slow the next call).
        while call < 1 + HOT_CALLS:
            if dog:
                dog.arm(call)
            started = time.perf_counter_ns()
            try:
                # Returns when libpq holds every row of the result (module documentation, **Timed interval**).
                cur.execute("EXECUTE q")
            except psycopg2.Error:
                if dog and dog.killed:
                    # The call did not stop at its cancel: its server was killed (module documentation).
                    return session, unfinished(dog.killed_call, "killed", started, retried)
                if dog and dog.fired:
                    if call == 0 and not retried:
                        # The warm call is run once more (module documentation).
                        retried = True
                        continue
                    return session, unfinished(call, "interrupted", started, retried)
                raise
            finally:
                if dog:
                    dog.disarm()
            if dog and dog.killed:
                # The call ended after the server's kill was decided: it ran past the limit, and the server is gone.
                return session, unfinished(dog.killed_call, "killed", started, retried)
            client_ms.append(round((time.perf_counter_ns() - started) / 1e6, 3))
            received.append(cur.rowcount)
            call += 1
        server_ms = statement_times(server, seen, received)
        if server_ms is None:
            return session, {"ok": False, "error": f"no log lines of Umbra for the block's {len(received)} calls with their row counts (module documentation, Timed interval)",
                             "client_ms": client_ms, "warm_retried": retried}
        return session, {"ok": True, "interval": TIMED_INTERVAL, "warm_ms": server_ms[0], "hot_ms": server_ms[1:], "median_ms": round(statistics.median(server_ms[1:]), 3),
                         "client_ms": client_ms, "client_median_ms": round(statistics.median(client_ms[1:]), 3), "rows": received[0], "warm_retried": retried}
    finally:
        if dog:
            dog.stop.set()
        con.close()


def start_again(server, event, psycopg2):
    """`server`, a new read-only server on the store after a crash or a kill (`event`, its record: `restarted_as` its
    name, or `restart_error`), started; None when it could not be (the remaining cells are not run)."""
    try:
        server.start(psycopg2)
        event["restarted_as"] = server.name
        return server
    except (Refused, psycopg2.Error) as error:
        event["restart_error"] = str(error)[:1000]
        server.ended()
        return None


def duckdb_rows(out, query, binding):
    try:
        with open(os.path.join(out, "answers", "duckdb", query, f"{binding}.json")) as f:
            answer = json.load(f)
        return len(answer["run"]["result"]) if answer.get("ok") else None
    except (FileNotFoundError, KeyError, TypeError):
        return None


def complete_targets(out, cells):
    """targets.json with Umbra's times added (module documentation)."""
    path = os.path.join(out, "targets.json")
    with open(path) as f:
        targets = json.load(f)
    for (query, binding, workers), outcome in cells.items():
        cell = targets.get(query, {}).get(binding, {}).get(str(workers))
        if cell is None:
            continue
        cell["umbra_status"] = outcome["status"]
        if outcome["status"] == "timed":
            cell["umbra_ms"] = outcome["median_ms"]
            cell["target_ms"] = min(cell["duckdb_ms"], outcome["median_ms"])
            cell["agreement"] = "row_counts_agree"
    targets["baseline_setting"] = targets.get("baseline_setting", "") + f"; Umbra {IMAGE_TEXT} (COMPILATIONMODE=o, keys declared, the server's own time of each call)"
    write_json(path, targets)


class _KeptStore(Exception):
    """The store is kept from an earlier check of the same data: no load (`--keep-store`)."""


class _NoWindow:
    """No timing window: every block was reused (`--keep-store`)."""

    waited = held = 0.0

    def __enter__(self):
        return self

    def __exit__(self, *_):
        return False


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("request")
    parser.add_argument("bindings")
    parser.add_argument("out")
    parser.add_argument("--store", required=True)
    parser.add_argument("--timed", default="all")
    parser.add_argument("--threads")
    parser.add_argument("--call-limit-seconds", type=float)
    parser.add_argument("--lock-protocol", type=int, default=LOCK_PROTOCOL, choices=[LOCK_PROTOCOL])
    parser.add_argument("--memory", default="144g", help="the timing server's memory limit (docker --memory)")
    parser.add_argument("--load-memory", default="180g", help="the load's memory limit (docker --memory)")
    parser.add_argument("--load-buffer-size", default="64G", help="the load server's buffer (Umbra's BUFFERSIZE)")
    parser.add_argument("--keep-store", action="store_true", help="keep the store at the end and reuse a complete one and its timed blocks")
    parser.add_argument("--status", help="write what the helper does now to this file")
    args = parser.parse_args(argv)
    set_status(args.status, "umbra")
    try:
        import duckdb
        import psycopg2
    except ImportError as error:
        print(f"umbra_baselines: {error} (needs duckdb {DUCKDB_VERSION} and psycopg2)", file=sys.stderr)
        return 2
    if duckdb.__version__ != DUCKDB_VERSION:
        print(f"umbra_baselines: duckdb {duckdb.__version__} found, {DUCKDB_VERSION} required", file=sys.stderr)
        return 2
    if not shutil.which("docker") or docker("image", "inspect", IMAGE).returncode != 0:
        print(f"umbra_baselines: docker or the image {IMAGE_TEXT} is not available here", file=sys.stderr)
        return 2
    store, out = os.path.abspath(args.store), os.path.abspath(args.out)
    loaded = args.keep_store and os.path.exists(os.path.join(store, LOADED_MARKER))
    if os.path.exists(store) and not loaded:
        if not args.keep_store:
            print(f"umbra_baselines: {store} exists: one store at a time, the caller removes a stale one", file=sys.stderr)
            return 2
        # A kept store whose load did not complete: removed and loaded anew (module documentation).
        shutil.rmtree(store, ignore_errors=True)
    with open(args.request) as f:
        request = json.load(f)
    with open(args.bindings) as f:
        listed = json.load(f)["queries"]
    threads = [int(t) for t in args.threads.split(",")] if args.threads else request["hardware"]["threads"]
    cpus = os.cpu_count() or 1
    barriers = request.get("barriers")
    name = f"gendb-umbra-{os.getpid()}"
    record = {"engine": "umbra", "image": IMAGE_TEXT, "store": store, "settings": {"COMPILATIONMODE": "o", "load": {"USEURING": 0, "PARALLEL": cpus, "BUFFERSIZE": args.load_buffer_size,
              "memory": args.load_memory}, "timing": {"readonly": True, "memory": args.memory, "useuring": "default", "tls": False, "interval": TIMED_INTERVAL}},
              "call_limit_seconds": args.call_limit_seconds, "load": {"tables": []}, "blocks": [], "crashes": [],
              "killed_servers": []}
    cells, status = {}, 0
    waits = {"activity_lease_seconds": 0.0, "timing_windows": 0, "timing_window_seconds": 0.0, "cells_seconds": 0.0}
    lease = Lease(barriers)
    try:
        if loaded:
            record["load"] = {"kept": True, "seconds": 0.0, "tables": [], "meaning": "the store kept from an earlier check of the same data (--keep-store): not loaded again"}
            raise _KeptStore()
        with lease:
            report("loading")
            started = time.monotonic()
            declared, left_out = umbra_request(request)
            record["load"]["checks_not_declared"] = [d["sql"] for d in left_out]
            record["load"]["ddl"] = create_store(declared, store, cpus, args.load_memory)
            loader = Server(store, name + "-load", readonly=False, cpus=cpus, memory=args.load_memory, buffer_size=args.load_buffer_size)
            loader.start(psycopg2)
            try:
                for table in [t for t, _ in create_statements(request)]:
                    rows, seconds = load_table(duckdb, psycopg2, loader, table)
                    expected = footer_rows(table)
                    record["load"]["tables"].append({"table": table["name"], "rows": rows, "footer_rows": expected, "seconds": seconds})
                    if rows != expected:
                        raise Refused(f"{table['name']}: Umbra holds {rows} rows, the Parquet footers {expected}")
            finally:
                record["load"]["server_log_tail"] = loader.stop()
        record["load"]["seconds"] = round(time.monotonic() - started, 3)
        record["load"]["store_bytes"] = sum(os.path.getsize(os.path.join(d, f)) for d, _, fs in os.walk(store) for f in fs)
        if args.keep_store:
            write_json(os.path.join(store, LOADED_MARKER), {"tables": record["load"]["tables"], "store_bytes": record["load"]["store_bytes"], "image": IMAGE_TEXT})
    except _KeptStore:
        pass
    except (Refused, psycopg2.Error, OSError) as error:
        record["load"]["error"] = str(error)
        write_json(os.path.join(out, "umbra.json"), record)
        shutil.rmtree(store, ignore_errors=True)
        print(f"umbra_baselines: the load failed: {error}", file=sys.stderr)
        return 3
    waits["activity_lease_seconds"] = round(lease.waited, 3)
    timed = [(query, binding["binding_id"], bind(query["sql"], query.get("parameters", []), binding["arguments"]))
             for query in request["queries"] for binding in bindings_of(query, listed) if args.timed in ("all", binding["binding_id"])]
    # The blocks of an earlier run kept for the same statement and thread count (`--keep-store`): reused, not timed.
    to_time = []
    for query, b, sql in timed:
        for workers in threads:
            rows = duckdb_rows(out, query["name"], b)
            kept = kept_block(out, query["name"], b, workers, sql) if args.keep_store else None
            if kept is None:
                to_time.append((query, b, sql, workers))
                continue
            why = block_status(kept, rows)
            cells[(query["name"], b, workers)] = {"status": why, "median_ms": kept.get("median_ms")}
            status = 1 if why != "timed" else status
            record["blocks"].append({"query": query["name"], "binding": b, "threads": workers, "status": why, "median_ms": kept.get("median_ms"),
                                     "client_median_ms": kept.get("client_median_ms"), "reused": True})
    server = Server(store, name + "-time", readonly=True, cpus=cpus, memory=args.memory) if to_time else None
    window = TimingWindow(barriers, len(to_time))
    try:
        if server is not None:
            server.start(psycopg2)
        with window if to_time else _NoWindow():
            waits["timing_windows"] = 1 if to_time else 0
            for k, (query, b, sql, workers) in enumerate(to_time, 1):
                base = {"engine": "umbra", "query": query["name"], "binding_id": b, "threads": workers, "sql": sql, "interval": TIMED_INTERVAL}
                rows = duckdb_rows(out, query["name"], b)
                if server is None:
                    # The server could not be started again after a crash or a kill (module documentation).
                    outcome, why = {"ok": False, "error": "not run: the Umbra server could not be started again after a crash or a kill"}, "not_run"
                else:
                    cell = window.cell(k)
                    try:
                        with cell:
                            session, outcome = block(psycopg2, server, sql, workers, args.call_limit_seconds)
                        base["session"] = session
                    except (Refused, psycopg2.Error) as error:
                        outcome = {"ok": False, "error": str(error).strip()[:1000]}
                    waits["cells_seconds"] += cell.waited
                    waits["cells_held_seconds"] = waits.get("cells_held_seconds", 0.0) + cell.held
                    if outcome.get("unfinished", {}).get("stopped") == "killed":
                        # A call that did not stop at its cancel: its server was killed (module documentation); recorded,
                        # and a new server on the same store for the next cells.
                        stop = {"query": query["name"], "binding": b, "threads": workers, "call": outcome["unfinished"]["call"], **server.ended(), "restarted_as": None}
                        record["killed_servers"].append(stop)
                        server = start_again(Server(store, f"{name}-time-k{len(record['killed_servers'])}", readonly=True, cpus=cpus, memory=args.memory), stop, psycopg2)
                    elif not outcome["ok"] and "unfinished" not in outcome and not server.alive(psycopg2):
                        # A crash: recorded, and a new server on the same store for the next cells.
                        crash = {"query": query["name"], "binding": b, "threads": workers, "error": outcome["error"], **server.ended(), "restarted_as": None}
                        record["crashes"].append(crash)
                        outcome["crashed"] = {field: crash[field] for field in ("exit_code", "signal", "oom_killed")}
                        server = start_again(Server(store, f"{name}-time-{len(record['crashes'])}", readonly=True, cpus=cpus, memory=args.memory), crash, psycopg2)
                    why = block_status(outcome, rows)
                cells[(query["name"], b, workers)] = {"status": why, "median_ms": outcome.get("median_ms")}
                if why != "timed":
                    status = 1
                block_record = {**base, **outcome, "duckdb_rows": rows}
                write_json(os.path.join(out, "blocks", "umbra", query["name"], f"{b}-t{workers}.json"), block_record)
                record["blocks"].append({"query": query["name"], "binding": b, "threads": workers, "status": why, "median_ms": outcome.get("median_ms"),
                                         "client_median_ms": outcome.get("client_median_ms")})
    except (Refused, psycopg2.Error) as error:
        record["timing_error"] = str(error)
        status = 1
    finally:
        if server is not None:
            record["timing_server_log_tail"] = server.stop()
        if not args.keep_store:
            shutil.rmtree(store, ignore_errors=True)
        record["store_removed"] = not os.path.exists(store)
        record["store_kept"] = args.keep_store and os.path.exists(os.path.join(store, LOADED_MARKER))
    waits["timing_window_seconds"] = round(window.waited, 3)
    waits["cells_seconds"] = round(waits["cells_seconds"], 3)
    waits["window_held_seconds"] = round(window.held, 3)
    waits["cells_held_seconds"] = round(waits.get("cells_held_seconds", 0.0), 3)
    complete_targets(out, cells)
    write_json(os.path.join(out, "umbra.json"), record)
    print(json.dumps({"out": out, "blocks": len(record["blocks"]), "not_timed": sum(c["status"] != "timed" for c in cells.values()),
                      "crashes": len(record["crashes"]), "killed_servers": len(record["killed_servers"]), "lock_protocol": LOCK_PROTOCOL, "waits": waits}))
    return status


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Refused as error:
        print(f"umbra_baselines: {error}", file=sys.stderr)
        sys.exit(2)
