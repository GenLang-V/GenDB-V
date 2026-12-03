#!/usr/bin/env python3
"""Convert one dbgen text table ('|'-delimited, one trailing '|') to one Parquet file, as a stream.

Usage: tbl_to_parquet.py REQUEST.json TABLE SOURCE OUT.parquet

The columns, their types and NOT NULL come from the table's fields in REQUEST.json (`dataset.tables`, as
`run_baselines.py` writes it: I64 int64, I32 int32, Date32 date32, Utf8 string, Bool bool, Decimal decimal128(p,s)); a
NOT NULL column is written as a REQUIRED Parquet field. SOURCE is a file or a named pipe, read once, front to back. The
parser is strict: no quoting, no NULL spellings, every value must parse as its declared type, every line must have
exactly the declared columns plus the empty field after the trailing '|'. Output: rows in input order, SNAPPY, row
groups of exactly 1,000,000 rows (the last one smaller). The last line on stdout is a JSON record: table, rows,
text_bytes, parquet_bytes, row_groups, seconds. Requires pyarrow.
"""
import json
import os
import sys
import time

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.csv as csv
import pyarrow.parquet as pq

ROW_GROUP_ROWS = 1_000_000
BLOCK_BYTES = 64 << 20
ARROW_TYPES = {"I64": pa.int64(), "I32": pa.int32(), "Date32": pa.date32(), "Utf8": pa.string(), "Bool": pa.bool_()}


def arrow_type(ty):
    """The Arrow type of a GenDB column type."""
    if isinstance(ty, dict) and "Decimal" in ty:
        return pa.decimal128(ty["Decimal"]["p"], ty["Decimal"]["s"])
    if ty in ARROW_TYPES:
        return ARROW_TYPES[ty]
    raise SystemExit(f"tbl_to_parquet: column type {ty!r} is not handled")


def declared_columns(request_path, table):
    """[(name, arrow type, nullable)] of `table` in declaration order."""
    with open(request_path) as f:
        tables = {t["name"]: t for t in json.load(f)["dataset"]["tables"]}
    if table not in tables:
        raise SystemExit(f"tbl_to_parquet: no table {table} in {request_path}")
    return [(f["name"], arrow_type(f["ty"]), f["nullable"]) for f in tables[table]["fields"]]


class Counting:
    """A binary reader that counts the bytes it passes on. It wraps a buffered file, whose read(n) returns n bytes
    unless the input ends (a pipe's raw read returns at most its buffer, 64 KiB, and the CSV reader would then join tiny
    pieces into each 64 MiB block over and over)."""

    def __init__(self, f):
        self.f, self.bytes = f, 0

    def read(self, n=-1):
        data = self.f.read(n)
        self.bytes += len(data)
        return data

    def readable(self):
        return True

    def close(self):
        self.f.close()

    @property
    def closed(self):
        return self.f.closed


def main(argv):
    if len(argv) != 4:
        print(__doc__, file=sys.stderr)
        return 2
    request_path, table, source, out = argv
    started = time.perf_counter()
    columns = declared_columns(request_path, table)
    names = [c[0] for c in columns]
    schema = pa.schema([pa.field(n, t, nullable=nb) for n, t, nb in columns])
    counting = Counting(open(source, "rb", buffering=1 << 20))
    reader = csv.open_csv(
        pa.PythonFile(counting, mode="r"),
        read_options=csv.ReadOptions(column_names=names + ["__end"], block_size=BLOCK_BYTES, use_threads=True),
        parse_options=csv.ParseOptions(delimiter="|", quote_char=False, escape_char=False, newlines_in_values=False),
        convert_options=csv.ConvertOptions(column_types={n: t for n, t, _ in columns} | {"__end": pa.string()},
                                           null_values=[], strings_can_be_null=False, quoted_strings_can_be_null=False,
                                           check_utf8=True))
    rows, groups = 0, 0
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    partial = out + ".partial"
    with pq.ParquetWriter(partial, schema, compression="snappy") as writer:
        pending = pa.Table.from_batches([], schema=schema)

        def flush(count):
            nonlocal pending, groups
            group = pa.Table.from_arrays(pending.slice(0, count).combine_chunks().columns, schema=schema)
            writer.write_table(group, row_group_size=count)
            pending = pending.slice(count)
            groups += 1

        for batch in reader:
            end = batch.column(len(names))
            if end.null_count or pc.any(pc.not_equal(end, "")).as_py():
                raise SystemExit(f"tbl_to_parquet: {table}: a line has more fields than the {len(names)} declared")
            batch = pa.RecordBatch.from_arrays(batch.columns[:len(names)], schema=schema)
            pending = pa.concat_tables([pending, pa.Table.from_batches([batch])])
            rows += batch.num_rows
            while pending.num_rows >= ROW_GROUP_ROWS:
                flush(ROW_GROUP_ROWS)
        if pending.num_rows:
            flush(pending.num_rows)
    os.replace(partial, out)
    counting.close()
    print(json.dumps({"table": table, "rows": rows, "text_bytes": counting.bytes, "parquet_bytes": os.path.getsize(out),
                      "row_groups": groups, "seconds": round(time.perf_counter() - started, 3)}))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
