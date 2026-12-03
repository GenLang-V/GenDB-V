# TPC-H robustness benchmark

The databases and parameter bindings on which the robust TPC-H code is measured, beside the given TPC-H SF100 database. The schema and the 22 query templates are those of [`benchmarks/tpc-h/`](../tpc-h/README.md); only the data and the bindings change. This folder is not a GenDB workload folder: the code is synthesized on `benchmarks/tpc-h` and then run on these databases. The measured times are in [`results/tpch-robust/`](../../results/tpch-robust/README.md).

| Group | Databases | Runs | Folder |
|---|---|---:|---|
| Given | TPC-H SF100, 3 bindings per template | 198 | [`benchmarks/tpc-h/`](../tpc-h/README.md) |
| Attack | 86 databases that the query agents built against their own verified code during robust code synthesis, each with its own bindings | 750 | [`attack/`](attack/) |
| Held-out | 29 databases built independently of the synthesis and never shown to the agents | 5,060 | [`held-out/`](held-out/databases.md) |

## Attack databases

A query agent attacks its own verified code: it writes a generator for a database, and bindings, on which the code is slow, and states which weakness of the code the database shows. Every database satisfies the TPC-H schema with its primary and foreign keys. A database is at most one tenth of the size of TPC-H SF100.

| Path | Content |
|---|---|
| [`attack/databases.json`](attack/databases.json) | One entry per database: `template`, `name`, `folder`, `seed`, the requested and the built size in bytes of text, the rows per table, the binding ids, the number of runs, and the agent's note (`weakness`, `where`, `why`) |
| `attack/<query>/<database>/generator/` | The agent's generator, as the agent wrote it |
| `attack/<query>/<database>/bindings.json` | The bindings: per binding its `binding_id` and its `arguments` in parameter order |
| `attack/<query>/<database>/case.json` | The agent's declaration: `seed`, `trial_bytes`, `data_bytes` (the requested size) and `note` |
| [`attack/tables.json`](attack/tables.json) | The columns of the eight tables, as the generators receive them |
| [`attack/make_db.py`](attack/make_db.py) | Runs one generator |
| [`src/gendb/baselines/gendb_case.py`](../../src/gendb/baselines/gendb_case.py) | GenDB's helper module for case generators: the generators import it to write a table as a Parquet file with the declared column types (`make_db.py` puts its folder on the Python path) |

Make one database (python3 with duckdb 1.5.6 and pyarrow):

```sh
python3 benchmarks/tpch-robust/attack/make_db.py q13/text_shapes OUT_DIR
```

It writes `OUT_DIR/<table>.parquet` and compares the rows per table with `databases.json`. The 86 databases take 67 GB of Parquet files in all (at most 3.6 GB each); the largest build needed 39 GB of memory, and 11 builds needed more than 8 GB.

## Held-out databases

[`held-out/databases.md`](held-out/databases.md) lists the 29 databases with the commands that make each one, the checksums of their tables, and the format of the bindings.

| Path | Content |
|---|---|
| [`held-out/databases.md`](held-out/databases.md) | The databases, what each property changes, how to make a database, the bindings and the checksums |
| `held-out/make_db.sh`, `held-out/drop_db.sh` | Make one database by name; delete its text files |
| `held-out/generator/driftgen/` | The generator of the databases with systematic drift: it reads the TPC-H SF10 text files and changes one or more properties |
| `held-out/generator/rf8apply/` | Applies the official TPC-H refresh functions to the SF10 text files |
| `held-out/generator/tools/` | The list of the databases with their settings and seeds, and the generator of the bindings |
| `held-out/bindings/<database>.jsonl` | The measured bindings of each database |

The databases are made from the official TPC-H tools (version 3.0.1, from tpc.org under the TPC's licence) and, for JCC-H, from [hyrise/jcch-dbgen](https://github.com/hyrise/jcch-dbgen). Neither is copied into this repository; `databases.md` says where to place them.

## Time DuckDB and Umbra

The baseline runner [`src/gendb/baselines/`](../../src/gendb/baselines/README.md) loads one database into DuckDB and Umbra and times its bindings. From the repository root, for an attack database:

```sh
python3 benchmarks/tpch-robust/attack/make_db.py q13/text_shapes DB_DIR
python3 src/gendb/baselines/run_baselines.py --schema benchmarks/tpc-h/schema.sql --queries benchmarks/tpc-h/queries \
  --data DB_DIR --bindings benchmarks/tpch-robust/attack/q13/text_shapes/bindings.json \
  --threads 1,32,64 --call-limit-seconds 60 --out OUT
```

For a held-out database, made with `make_db.sh` (the runner converts its text files to Parquet in `OUT/parquet/` first, and reads the binding lines with the binding ids of [`results/tpch-robust/held-out/times.json`](../../results/tpch-robust/held-out/times.json)):

```sh
python3 src/gendb/baselines/run_baselines.py --schema benchmarks/tpc-h/schema.sql --queries benchmarks/tpc-h/queries \
  --data benchmarks/tpch-robust/held-out/data/P2-M --bindings benchmarks/tpch-robust/held-out/bindings/P2-M.jsonl \
  --threads 32 --call-limit-seconds 600 --out OUT
```

It writes the times to `OUT/times.json` and DuckDB's answers to `OUT/answers/duckdb/`.
