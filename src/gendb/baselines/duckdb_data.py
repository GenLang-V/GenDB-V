#!/usr/bin/env python3
"""DuckDB over a workload's Parquet files for GenDB's data tools: the constraint validation and the data variants
(`synthesis/src/workload_folder/data/duckdb.rs` writes every job and reads every result).

Usage: duckdb_data.py JOB.json RESULT.json

One job runs in one in-memory DuckDB session at DuckDB's default settings. The only setting changed is
`temp_directory` (where DuckDB spills when memory is short), which changes no result. JOB.json:

- `spill`: the spill directory (created; DuckDB removes its files when the session ends);
- `barriers`: the host's three lock files, or null; with them the job holds the long-work lease (GenDB's
  protocol, `duckdb_baselines.Lease`), so no timing runs beside it, and `lock_protocol` must be this helper's
  (`duckdb_baselines.LOCK_PROTOCOL`: an outdated helper refuses the job instead of taking the lease out of turn);
- `statements`: SQL run in order (views and tables over the Parquet files);
- `queries`: SQL whose rows come back, every value as its text (`str`) and NULL as null;
- `outputs`: `{"relation", "order_by", "fields": [{"name", "ty", "nullable"}], "path"}`: the fields of `relation`,
  each cast to its declared type (`duckdb_baselines.column_type`), in `order_by` order, written by pyarrow as one Parquet
  file with the declared nullability (a NOT NULL field is written REQUIRED; a NULL in it refuses the job), SNAPPY, in
  row groups of exactly ROW_GROUP_ROWS rows (the last one smaller). With the order fixed by a unique ordinal, the same
  job on the same files gives the same bytes (same duckdb and pyarrow versions).

RESULT.json: `{"duckdb", "pyarrow", "python", "queries": [{"columns", "rows", "seconds"}], "outputs": [{"path", "rows",
"seconds"}], "seconds", "lease_waited_seconds"}` (`lease_waited_seconds`: the wait for the long-work lease before the
job, 0 without barriers; `seconds` is the job's own time). Exit 0 when written, 1 when DuckDB or the data refused the job (the reason on stderr),
2 for a usage error or a missing package. Requires duckdb 1.5.6 exactly (as the baselines) and pyarrow.
"""
import sys

sys.dont_write_bytecode = True  # importing duckdb_baselines must not write a cache into the source tree

import json
import os
import platform
import time

from duckdb_baselines import DUCKDB_VERSION, LOCK_PROTOCOL, Lease, Refused, column_type, write_json

ROW_GROUP_ROWS = 1_000_000


def quote(name):
    """A DuckDB identifier, always quoted."""
    return '"' + name.replace('"', '""') + '"'


def text(value):
    return None if value is None else str(value)


def run_query(connection, sql):
    started = time.perf_counter()
    cursor = connection.execute(sql)
    columns = [d[0] for d in cursor.description]
    rows = [[text(v) for v in row] for row in cursor.fetchall()]
    return {"columns": columns, "rows": rows, "seconds": round(time.perf_counter() - started, 3)}


def write_output(connection, pa, pq, output):
    """One output relation as a Parquet file (module documentation)."""
    return write_parquet(connection, pa, pq, quote(output["relation"]), quote(output["order_by"]), output["fields"], output["path"])


def write_parquet(connection, pa, pq, source, order_by, fields, path):
    """The rows of `source` (a relation or a parenthesized query with an alias), ordered by the column `order_by` (None:
    in the source's own order), as the Parquet file `path`: each of `fields` (`{"name", "ty", "nullable"}`, by name)
    cast to its declared type, a NOT NULL field written REQUIRED (a NULL in it refuses the write), SNAPPY, in row groups
    of exactly ROW_GROUP_ROWS rows (the last one smaller). Also the writer of case generators (`gendb_case`)."""
    started = time.perf_counter()
    columns = ", ".join(f"CAST({quote(f['name'])} AS {column_type(f['ty'])}) AS {quote(f['name'])}" for f in fields)
    order = f" ORDER BY {order_by}" if order_by else ""
    reader = connection.execute(f"SELECT {columns} FROM {source}{order}").to_arrow_reader(ROW_GROUP_ROWS)
    schema = pa.schema([field.with_nullable(f["nullable"]) for field, f in zip(reader.schema, fields)])
    required = [i for i, f in enumerate(fields) if not f["nullable"]]
    rows = 0
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with pq.ParquetWriter(path, schema, compression="snappy") as writer:
        pending = pa.Table.from_batches([], schema=reader.schema)

        def flush(count):
            nonlocal pending
            group = pa.Table.from_arrays(pending.slice(0, count).combine_chunks().columns, schema=schema)
            writer.write_table(group, row_group_size=count)
            pending = pending.slice(count)

        for batch in reader:
            for i in required:
                if batch.column(i).null_count:
                    raise Refused(f"{path}: column {fields[i]['name']} is NOT NULL but the relation has NULL values")
            pending = pa.concat_tables([pending, pa.Table.from_batches([batch])])
            rows += batch.num_rows
            while pending.num_rows >= ROW_GROUP_ROWS:
                flush(ROW_GROUP_ROWS)
        if pending.num_rows:
            flush(pending.num_rows)
    return {"path": path, "rows": rows, "seconds": round(time.perf_counter() - started, 3)}


def run(job, duckdb, pa, pq):
    started = time.perf_counter()
    os.makedirs(job["spill"], exist_ok=True)
    connection = duckdb.connect()
    try:
        connection.execute(f"SET temp_directory = '{job['spill'].replace(chr(39), chr(39) * 2)}'")
        for statement in job["statements"]:
            connection.execute(statement)
        queries = [run_query(connection, sql) for sql in job["queries"]]
        outputs = [write_output(connection, pa, pq, output) for output in job["outputs"]]
    finally:
        connection.close()
    return {"duckdb": duckdb.__version__, "pyarrow": pa.__version__, "python": platform.python_version(), "queries": queries, "outputs": outputs,
            "seconds": round(time.perf_counter() - started, 3)}


def main(argv):
    if len(argv) != 2:
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    try:
        import duckdb
        import pyarrow as pa
        import pyarrow.parquet as pq
    except ImportError as error:
        print(f"duckdb_data: {error} (pip install duckdb=={DUCKDB_VERSION} pyarrow)", file=sys.stderr)
        return 2
    if duckdb.__version__ != DUCKDB_VERSION:
        print(f"duckdb_data: duckdb {duckdb.__version__} found, {DUCKDB_VERSION} required (pip install duckdb=={DUCKDB_VERSION})", file=sys.stderr)
        return 2
    with open(argv[0]) as f:
        job = json.load(f)
    if job.get("barriers") and job.get("lock_protocol") != LOCK_PROTOCOL:
        print(f"duckdb_data: the job's lock protocol {job.get('lock_protocol')} is not this helper's {LOCK_PROTOCOL}", file=sys.stderr)
        return 2
    try:
        if job.get("barriers"):
            with Lease(job["barriers"]) as lease:
                result = run(job, duckdb, pa, pq)
            result["lease_waited_seconds"] = round(lease.waited, 3)
        else:
            result = run(job, duckdb, pa, pq)
            result["lease_waited_seconds"] = 0.0
    except (duckdb.Error, Refused) as error:
        print(f"duckdb_data: {error}", file=sys.stderr)
        return 1
    write_json(argv[1], result)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
