#!/usr/bin/env python3
"""Time a benchmark's queries on DuckDB and Umbra: one command over the two baseline helpers (README.md).

Usage: run_baselines.py --schema SCHEMA.sql --queries DIR --data DIR --bindings FILE --threads 1,32,64 --out OUT
                        [--call-limit-seconds S] [--no-umbra] [--umbra-memory 144g] [--umbra-load-memory 180g]
                        [--umbra-load-buffer-size 64G]

Inputs:
- SCHEMA.sql: CREATE TABLE statements, each column `name type [NOT NULL]` (types bigint, integer, date, text,
  numeric(p,s), boolean), and the keys, as `ALTER TABLE t ADD PRIMARY KEY (...)` or `ADD FOREIGN KEY (...) REFERENCES
  ...` statements or as clauses of CREATE TABLE.
- --queries: one `<name>.sql` per query, its typed parameters in the leading lines `-- $n name type`.
- --data: per table `<table>.parquet`, or a folder `<table>/` of Parquet files; or per table dbgen's text file
  `<table>.tbl`, first converted to OUT/parquet/<table>.parquet (`tbl_to_parquet.py`).
- --bindings: `{"queries": {name: [{"binding_id", "arguments"}]}}` (other fields are ignored), or a file of TPC-H binding
  lines `.jsonl` (`qgen_bindings.py`). The queries it names are run.
- --threads: the thread counts; every binding is timed at each.

Steps: OUT/request.json and OUT/bindings.json (the helpers' inputs; the request names no lock files, so the helpers
take no host lock); `duckdb_baselines.py --keep-going` (the load into OUT/duckdb.db, one untimed answer per binding,
then the timed blocks); `umbra_baselines.py` (a new store in OUT/umbra-store, loaded from the same Parquet files, timed,
then removed); OUT/times.json. Each block is 1 warm and 3 hot calls in a fresh connection; its time is the median of
the hot calls. A rerun keeps DuckDB's store and its finished blocks; Umbra loads and times again.

Output, in OUT:
- times.json: `{query: {binding: {threads: {duckdb_ms, umbra_ms, duckdb_rows, umbra_rows}}}}`: each engine's median
  (ms) and the row count of its warm call; null where the engine has no time (its block failed, ran over the call
  limit or was not run; its block file says why);
- answers/duckdb/<query>/<binding>.json: DuckDB's answer at each binding (rows at `/run/result`);
- blocks/duckdb/..., blocks/umbra/...: every block's record (calls, median, statement text, outcome);
- targets.json, baselines.json, umbra.json, load.json: the helpers' records.

Exit 0 when every cell has both times with equal row counts (DuckDB's time with --no-umbra), 1 when some cell has not,
2 for a usage error or a helper that could not run.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True

import qgen_bindings  # noqa: E402

TYPES = {"bigint": "I64", "int8": "I64", "integer": "I32", "int": "I32", "int4": "I32", "date": "Date32", "text": "Utf8",
         "boolean": "Bool", "bool": "Bool"}
CONSTRAINT_WORDS = ("PRIMARY", "FOREIGN", "UNIQUE", "CHECK", "CONSTRAINT")


class Usage(Exception):
    """An input this command cannot use, with the reason."""


def column_type(text):
    """GenDB's column type of an SQL type name."""
    name = re.sub(r"\s+", "", text.lower())
    if name in TYPES:
        return TYPES[name]
    decimal = re.fullmatch(r"(?:numeric|decimal)\((\d+),(\d+)\)", name)
    if decimal:
        return {"Decimal": {"p": int(decimal.group(1)), "s": int(decimal.group(2))}}
    raise Usage(f"column type {text!r} is not supported (bigint, integer, date, text, numeric(p,s), boolean)")


def top_level_items(body):
    """The comma-separated items of a parenthesized list, commas inside parentheses kept."""
    items, depth, current = [], 0, []
    for c in body:
        if c == "," and depth == 0:
            items.append("".join(current).strip())
            current = []
            continue
        depth += {"(": 1, ")": -1}.get(c, 0)
        current.append(c)
    items.append("".join(current).strip())
    return [item for item in items if item]


def read_schema(path):
    """(tables, declarations): per table its name and fields `{name, ty, nullable}`; per key `{table, sql}`."""
    with open(path) as f:
        text = re.sub(r"--[^\n]*", "", f.read())
    tables, declarations = [], []
    for statement in (s.strip() for s in text.split(";")):
        if not statement:
            continue
        create = re.fullmatch(r"CREATE\s+TABLE\s+(\w+)\s*\((.*)\)", statement, re.S | re.I)
        alter = re.fullmatch(r"ALTER\s+TABLE\s+(\w+)\s+ADD\s+(.*)", statement, re.S | re.I)
        if create:
            name, fields = create.group(1), []
            for item in top_level_items(create.group(2)):
                clause = " ".join(item.split())
                if clause.split()[0].upper() in CONSTRAINT_WORDS:
                    declarations.append({"table": name, "sql": clause})
                    continue
                column = re.fullmatch(r"(\w+)\s+(.+?)(\s+NOT\s+NULL)?", clause, re.I)
                if column is None:
                    raise Usage(f"{path}: table {name}: not a column `name type [NOT NULL]`: {clause!r}")
                fields.append({"name": column.group(1), "ty": column_type(column.group(2)), "nullable": column.group(3) is None})
            tables.append({"name": name, "fields": fields})
        elif alter:
            declarations.append({"table": alter.group(1), "sql": " ".join(alter.group(2).split())})
        else:
            raise Usage(f"{path}: not a CREATE TABLE or ALTER TABLE ... ADD statement: {statement[:80]!r}")
    return tables, declarations


def read_query(path):
    """A query file: `{name, sql, parameters}`, its parameters from the leading lines `-- $n name type`."""
    with open(path) as f:
        lines = f.read().splitlines(keepends=True)
    parameters = []
    while lines:
        header = re.fullmatch(r"--\s*\$(\d+)\s+(\S+)\s+(.+?)\s*", lines[0].rstrip("\n"))
        if not header:
            break
        parameters.append({"index": int(header.group(1)), "name": header.group(2), "type": header.group(3),
                           "binding": {"free": {"min": None, "max": None}}})
        lines.pop(0)
    return {"name": os.path.basename(path)[:-len(".sql")], "sql": "".join(lines), "parameters": parameters}


def read_bindings(path):
    """The bindings `{name: [{"binding_id", "arguments"}]}` of a bindings file (module documentation)."""
    if path.endswith(".jsonl"):
        listed = qgen_bindings.read(path)["queries"]
    else:
        with open(path) as f:
            listed = json.load(f).get("queries")
        if not isinstance(listed, dict):
            raise Usage(f"{path}: no `queries` object")
    return {name: [{"binding_id": b["binding_id"], "arguments": [str(a) for a in b["arguments"]]} for b in bindings]
            for name, bindings in listed.items()}


def parquet_locations(data, table):
    """The Parquet files of `table` in `data` (`<table>.parquet` or the files of `<table>/`), or None."""
    single = os.path.join(data, f"{table}.parquet")
    if os.path.isfile(single):
        return [single]
    folder = os.path.join(data, table)
    if os.path.isdir(folder):
        files = sorted(os.path.join(folder, f) for f in os.listdir(folder) if f.endswith(".parquet"))
        return files or None
    return None


def convert_text(request_path, data, tables, out):
    """Every table's `<table>.tbl` in `data` as OUT/parquet/<table>.parquet (`tbl_to_parquet.py`, one table at a time,
    each with pyarrow's threads; a file converted by an earlier run is kept); returns {table: [path]}."""
    target = os.path.join(out, "parquet")
    os.makedirs(target, exist_ok=True)
    for table in tables:
        parquet = os.path.join(target, f"{table}.parquet")
        if os.path.isfile(parquet):
            continue
        command = [sys.executable, "-B", os.path.join(HERE, "tbl_to_parquet.py"), request_path, table, os.path.join(data, f"{table}.tbl"), parquet]
        done = subprocess.run(command, stdout=subprocess.PIPE, text=True)
        if done.returncode != 0:
            raise Usage(f"the conversion of {table}.tbl failed (exit {done.returncode})")
        print(f"run_baselines: converted {done.stdout.strip().splitlines()[-1]}", flush=True)
    return {table: [os.path.join(target, f"{table}.parquet")] for table in tables}


def write_inputs(args, out):
    """OUT/request.json and OUT/bindings.json (module documentation); returns their paths and the bindings."""
    tables, declarations = read_schema(args.schema)
    bindings = read_bindings(args.bindings)
    files = {name[:-len(".sql")]: os.path.join(args.queries, name) for name in os.listdir(args.queries) if name.endswith(".sql")}
    missing = sorted(set(bindings) - set(files))
    if missing:
        raise Usage(f"the bindings name queries without a file in {args.queries}: {missing}")
    queries = [read_query(files[name]) for name in sorted(bindings)]
    request = {"format_version": 2, "dataset": {"tables": [{**t, "locations": [], "format": "Parquet"} for t in tables]},
               "integrity_constraints": {"trust": "user_declared", "declarations": declarations},
               "queries": queries, "hardware": {"threads": args.threads}}
    request_path, bindings_path = os.path.join(out, "request.json"), os.path.join(out, "bindings.json")
    names = [t["name"] for t in tables]
    found = {name: parquet_locations(args.data, name) for name in names}
    if any(found[name] is None for name in names):
        text = [name for name in names if not os.path.isfile(os.path.join(args.data, f"{name}.tbl"))]
        if text:
            raise Usage(f"{args.data}: no Parquet files and no text file for {text}")
        write_json(request_path, request)
        found = convert_text(request_path, args.data, names, out)
    for table in request["dataset"]["tables"]:
        table["locations"] = [os.path.abspath(p) for p in found[table["name"]]]
    write_json(request_path, request)
    write_json(bindings_path, {"queries": bindings})
    return request_path, bindings_path, bindings


def write_json(path, doc):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path + ".partial", "w") as f:
        json.dump(doc, f, indent=1, ensure_ascii=False)
        f.write("\n")
    os.replace(path + ".partial", path)


def run_helper(script, arguments):
    """The exit status of the helper `script` run with `arguments` by this interpreter; 0 (all done) and 1 (some cells
    failed, recorded) let the run go on."""
    print(f"run_baselines: {script} {' '.join(arguments)}", flush=True)
    return subprocess.run([sys.executable, "-B", os.path.join(HERE, script), *arguments]).returncode


def block(out, engine, query, binding, threads):
    try:
        with open(os.path.join(out, "blocks", engine, query, f"{binding}-t{threads}.json")) as f:
            return json.load(f)
    except FileNotFoundError:
        return None


def write_times(out, bindings, threads, umbra):
    """OUT/times.json from the helpers' block records (module documentation); returns the cells without a time of each
    engine that ran (`umbra`: whether Umbra ran) or with different row counts."""
    times, incomplete = {}, 0
    for query in sorted(bindings):
        for b in bindings[query]:
            for t in threads:
                duckdb, umbra = block(out, "duckdb", query, b["binding_id"], t), block(out, "umbra", query, b["binding_id"], t)
                duckdb_ok, umbra_ok = bool(duckdb and duckdb.get("ok")), bool(umbra and umbra.get("ok"))
                cell = {"duckdb_ms": duckdb["median_ms"] if duckdb_ok else None, "umbra_ms": umbra["median_ms"] if umbra_ok else None,
                        "duckdb_rows": duckdb["run"]["digest"]["rows"] if duckdb_ok else None, "umbra_rows": umbra["rows"] if umbra_ok else None}
                times.setdefault(query, {}).setdefault(b["binding_id"], {})[str(t)] = cell
                incomplete += not (duckdb_ok and (not umbra or (umbra_ok and cell["duckdb_rows"] == cell["umbra_rows"])))
    write_json(os.path.join(out, "times.json"), times)
    return incomplete


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--schema", required=True, help="the schema file (CREATE TABLE and keys)")
    parser.add_argument("--queries", required=True, help="the folder of query files <name>.sql")
    parser.add_argument("--data", required=True, help="the folder of the database: <table>.parquet, <table>/, or <table>.tbl")
    parser.add_argument("--bindings", required=True, help="the bindings file (.json with queries, or .jsonl of TPC-H qgen values)")
    parser.add_argument("--threads", required=True, help="thread counts, comma separated")
    parser.add_argument("--out", required=True, help="the output folder")
    parser.add_argument("--call-limit-seconds", type=float, help="stop every call after S seconds (no limit by default)")
    parser.add_argument("--no-umbra", action="store_true", help="DuckDB only (no Docker needed)")
    parser.add_argument("--umbra-memory", default="144g", help="the Umbra timing server's memory limit (docker --memory)")
    parser.add_argument("--umbra-load-memory", default="180g", help="the Umbra load's memory limit (docker --memory)")
    parser.add_argument("--umbra-load-buffer-size", default="64G", help="the Umbra load server's buffer (Umbra's BUFFERSIZE)")
    args = parser.parse_args(argv)
    try:
        args.threads = [int(t) for t in args.threads.split(",")]
    except ValueError:
        parser.error("--threads: thread counts, comma separated")
    out = os.path.abspath(args.out)
    os.makedirs(out, exist_ok=True)
    try:
        request, bindings_path, bindings = write_inputs(args, out)
    except (Usage, OSError, ValueError, KeyError) as error:
        print(f"run_baselines: {error}", file=sys.stderr)
        return 2
    threads = ",".join(map(str, args.threads))
    limit = ["--call-limit-seconds", str(args.call_limit_seconds)] if args.call_limit_seconds else []
    status = run_helper("duckdb_baselines.py", [request, bindings_path, out, "--threads", threads, "--keep-going", *limit])
    if status not in (0, 1):
        print(f"run_baselines: duckdb_baselines.py exited with {status}", file=sys.stderr)
        return 2
    if not args.no_umbra:
        store = os.path.join(out, "umbra-store")
        if os.path.exists(store):
            shutil.rmtree(store)  # a store left by a run that was stopped: this command's own folder
        status = run_helper("umbra_baselines.py", [request, bindings_path, out, "--store", store, "--threads", threads, "--memory", args.umbra_memory,
                                                   "--load-memory", args.umbra_load_memory, "--load-buffer-size", args.umbra_load_buffer_size, *limit])
        if status not in (0, 1):
            print(f"run_baselines: umbra_baselines.py exited with {status}", file=sys.stderr)
            return 2
    incomplete = write_times(out, bindings, args.threads, not args.no_umbra)
    cells = sum(len(b) for b in bindings.values()) * len(args.threads)
    print(json.dumps({"out": out, "times": os.path.join(out, "times.json"), "cells": cells, "incomplete": incomplete}))
    return 1 if incomplete else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
