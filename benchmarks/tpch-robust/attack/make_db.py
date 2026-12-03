#!/usr/bin/env python3
"""Rebuild one attack database from its generator.

Usage: python3 make_db.py qNN/<database> OUT_DIR [--threads N] [--data-bytes N]

Run it with a Python that has duckdb 1.5.6 and pyarrow: the generator runs with the same interpreter. The script
itself uses only the standard library.

It reads the database's `case.json` (`seed`, `data_bytes`) and runs its `generator/main.py` the way GenDB ran it:

- GENDB_CASE_SEED and GENDB_CASE_DATA_BYTES: the seed and `data_bytes` (or `--data-bytes N`, another size);
- GENDB_CASE_OUT: OUT_DIR/work/out;
- GENDB_CASE_SCHEMA: `../../tpc-h/schema.sql`, from this script's folder;
- GENDB_CASE_TABLES: `tables.json` in this script's folder;
- GENDB_CASE_THREADS: `--threads N`, by default the number of processors this process may use;
- `src/gendb/baselines/` first on PYTHONPATH, for `gendb_case.py`, the helper module GenDB gives its case generators
  (with the modules it imports); PYTHONDONTWRITEBYTECODE=1, TMPDIR=OUT_DIR/work/tmp;
- the working directory OUT_DIR/work, a new scratch directory. As in GenDB, the output directory lies inside the
  working directory, because some generators write DuckDB's temporary files into the working directory or into the
  parent of GENDB_CASE_OUT.

OUT_DIR must be new or empty. When the generator succeeds, its tables move from OUT_DIR/work/out to OUT_DIR
(`<table>.parquet`, or `<table>/` with several parts) and OUT_DIR/work is removed. The script then prints the rows of
each table, read from the Parquet footers. At the recorded size, it compares them with `rows` in `databases.json`.

Exit code: 0 done (and the rows equal the recorded ones at the recorded size); 1 a table is missing or its rows differ;
2 a usage error; 3 the generator failed (OUT_DIR/work is kept for inspection).
"""
import argparse
import json
import os
import resource
import shutil
import struct
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCHEMA = os.path.normpath(os.path.join(HERE, "..", "..", "tpc-h", "schema.sql"))
TABLES = os.path.join(HERE, "tables.json")
DATABASES = os.path.join(HERE, "databases.json")
HELPERS = os.path.normpath(os.path.join(HERE, "..", "..", "..", "src", "gendb", "baselines"))


class Compact:
    """Just enough of Thrift's compact protocol (the encoding of a Parquet footer) to read one field of its top-level
    struct and skip every other value."""

    def __init__(self, data):
        self.data, self.pos = data, 0

    def byte(self):
        self.pos += 1
        return self.data[self.pos - 1]

    def varint(self):
        shift = value = 0
        while True:
            b = self.byte()
            value |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                return value

    def zigzag(self):
        n = self.varint()
        return (n >> 1) ^ -(n & 1)

    def fields(self):
        """(field id, type) of each field of the struct that starts here, up to its stop byte."""
        last = 0
        while True:
            head = self.byte()
            if head == 0:
                return
            kind, delta = head & 0x0F, head >> 4
            last = last + delta if delta else self.zigzag()
            yield last, kind

    def skip(self, kind, in_container=False):
        if kind in (1, 2):  # a boolean: its value is the type in a field header, one byte in a list, set or map
            self.pos += 1 if in_container else 0
        elif kind == 3:
            self.pos += 1
        elif kind in (4, 5, 6):
            self.varint()
        elif kind == 7:
            self.pos += 8
        elif kind == 8:
            length = self.varint()  # read before `pos` is used: `self.pos += self.varint()` would lose the varint's bytes
            self.pos += length
        elif kind in (9, 10):
            head = self.byte()
            size = head >> 4 if head >> 4 != 15 else self.varint()
            for _ in range(size):
                self.skip(head & 0x0F, True)
        elif kind == 11:
            size = self.varint()
            if size:
                types = self.byte()
                for _ in range(size):
                    self.skip(types >> 4, True)
                    self.skip(types & 0x0F, True)
        elif kind == 12:
            for _, inner in self.fields():
                self.skip(inner)
        else:
            raise ValueError(f"unknown Thrift compact type {kind}")


def parquet_rows(path):
    """The row count of a Parquet file: field 3 (`num_rows`, i64) of the FileMetaData struct in its footer."""
    with open(path, "rb") as f:
        f.seek(-8, os.SEEK_END)
        length, magic = struct.unpack("<I4s", f.read(8))
        if magic != b"PAR1":
            raise ValueError(f"{path}: not a Parquet file")
        f.seek(-8 - length, os.SEEK_END)
        footer = Compact(f.read(length))
    for field, kind in footer.fields():
        if field == 3 and kind == 6:
            return footer.zigzag()
        footer.skip(kind)
    raise ValueError(f"{path}: no row count in the footer")


def table_rows(out, table):
    """The rows of `table` in `out` (`<table>.parquet`, or the parts in `<table>/`), or None when it has no file."""
    single = os.path.join(out, f"{table}.parquet")
    if os.path.isfile(single):
        return parquet_rows(single)
    parts = os.path.join(out, table)
    if os.path.isdir(parts):
        files = sorted(f for f in os.listdir(parts) if f.endswith(".parquet"))
        if files:
            return sum(parquet_rows(os.path.join(parts, f)) for f in files)
    return None


def processors():
    """The number of processors this process may use."""
    return len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()


def main(argv):
    parser = argparse.ArgumentParser(description="Rebuild one attack database from its generator.")
    parser.add_argument("database", help="the database's folder below this script's folder, e.g. q06/small")
    parser.add_argument("out_dir", help="the directory for the tables (new or empty)")
    parser.add_argument("--threads", type=int, default=processors(), help="GENDB_CASE_THREADS (default: the processors this process may use)")
    parser.add_argument("--data-bytes", type=int, default=None, help="build another size than the recorded one (no comparison)")
    args = parser.parse_args(argv)

    folder = os.path.normpath(args.database)
    db = os.path.join(HERE, folder)
    generator = os.path.join(db, "generator", "main.py")
    if not os.path.isfile(generator):
        print(f"make_db: {generator} does not exist", file=sys.stderr)
        return 2
    with open(os.path.join(db, "case.json")) as f:
        case = json.load(f)
    data_bytes = case["data_bytes"] if args.data_bytes is None else args.data_bytes
    out = os.path.abspath(args.out_dir)
    if os.path.exists(out) and os.listdir(out):
        print(f"make_db: {out} is not empty", file=sys.stderr)
        return 2
    work = os.path.join(out, "work")
    os.makedirs(os.path.join(work, "tmp"))

    env = dict(os.environ)
    env.update({
        "GENDB_CASE_SEED": str(case["seed"]),
        "GENDB_CASE_DATA_BYTES": str(data_bytes),
        "GENDB_CASE_OUT": os.path.join(work, "out"),
        "GENDB_CASE_SCHEMA": SCHEMA,
        "GENDB_CASE_TABLES": TABLES,
        "GENDB_CASE_THREADS": str(args.threads),
        "PYTHONPATH": HELPERS + (os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else ""),
        "PYTHONDONTWRITEBYTECODE": "1",
        "TMPDIR": os.path.join(work, "tmp"),
    })
    print(f"make_db: {folder}: seed {case['seed']}, data_bytes {data_bytes}, threads {args.threads}")
    started = time.monotonic()
    code = subprocess.run([sys.executable, generator], env=env, cwd=work).returncode
    seconds = time.monotonic() - started
    peak_mb = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024
    print(f"make_db: generator exit {code}, {seconds:.1f} s, peak RSS {peak_mb:.0f} MB")
    if code != 0:
        print(f"make_db: the generator failed; its directory is kept: {work}", file=sys.stderr)
        return 3
    written = os.path.join(work, "out")
    for name in sorted(os.listdir(written)) if os.path.isdir(written) else []:
        os.rename(os.path.join(written, name), os.path.join(out, name))
    shutil.rmtree(work)

    with open(TABLES) as f:
        tables = [t["name"] for t in json.load(f)]
    recorded = None
    if data_bytes == case["data_bytes"]:
        with open(DATABASES) as f:
            recorded = next(d["rows"] for d in json.load(f) if d["folder"] == folder)
    failed = False
    for table in tables:
        rows = table_rows(out, table)
        if rows is None:
            print(f"{table}: no file")
            failed = True
        elif recorded is None:
            print(f"{table}: {rows} rows")
        else:
            same = rows == recorded[table]
            failed |= not same
            print(f"{table}: {rows} rows, recorded {recorded[table]}{'' if same else '  DIFFERENT'}")
    if recorded is None:
        print("make_db: another size than the recorded one: rows not compared")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
