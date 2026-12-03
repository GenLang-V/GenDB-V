"""GenDB's helper for case generators (`gendb case build`; `synthesis/src/workload_folder/case.rs`
documents the interface). GenDB runs a generator `generator/main.py` with this directory on PYTHONPATH and
these environment variables:

- GENDB_CASE_SEED: the case's seed (an integer);
- GENDB_CASE_DATA_BYTES: the size to make, in the data-size measure (the rows as '|'-delimited text);
- GENDB_CASE_OUT: the directory for the tables: OUT/<table>.parquet, or OUT/<table>/*.parquet in name order;
- GENDB_CASE_SCHEMA: the workload's schema.sql;
- GENDB_CASE_TABLES: a JSON file of the tables in schema order, each {"name", "fields": [{"name", "ty", "nullable"}]};
- GENDB_CASE_THREADS: the host's processor count.

`Run()` reads them. `write_table(run, table, source, connection=None)` writes one table's file with the declared
column names, types and nullability (a NOT NULL column as a REQUIRED Parquet field, which GenDB's schema check needs and
DuckDB's own COPY cannot write): `source` is DuckDB SQL (with `connection`) or a pyarrow Table or RecordBatchReader,
in its own row order. Only the generator's directory is writable (GenDB's sandbox); the working directory is it.
"""
import json
import os

import duckdb_data


class Run:
    """The facts of one generator run, from the environment GenDB sets."""

    def __init__(self):
        self.seed = int(os.environ["GENDB_CASE_SEED"])
        self.data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
        self.out = os.environ["GENDB_CASE_OUT"]
        self.schema = os.environ["GENDB_CASE_SCHEMA"]
        self.threads = int(os.environ["GENDB_CASE_THREADS"])
        with open(os.environ["GENDB_CASE_TABLES"]) as f:
            self.tables = {t["name"]: t["fields"] for t in json.load(f)}

    def path(self, table):
        """The file GenDB reads for `table`."""
        return os.path.join(self.out, f"{table}.parquet")


def write_table(run, table, source, connection=None):
    """Write `table` from `source` (module documentation); returns {"path", "rows", "seconds"}."""
    import pyarrow as pa
    import pyarrow.parquet as pq

    fields = run.tables[table]
    if isinstance(source, str):
        if connection is None:
            raise ValueError("write_table: SQL needs the DuckDB connection that runs it")
        return duckdb_data.write_parquet(connection, pa, pq, f"({source}) AS gendb__q", None, fields, run.path(table))
    import duckdb

    local = duckdb.connect()
    try:
        local.register("gendb__arrow", source)
        return duckdb_data.write_parquet(local, pa, pq, "gendb__arrow", None, fields, run.path(table))
    finally:
        local.close()
