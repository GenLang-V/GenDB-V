# DuckDB and Umbra baselines

This folder holds the one runner of the baselines: it loads a database into DuckDB and into Umbra, runs a benchmark's queries at their bindings, and measures the times. Every benchmark of this repository uses it, and `gendb run` calls its DuckDB part for a workload's targets and saved answers.

GenDB's robust code synthesis uses the same helpers for its cases: `duckdb_baselines.py` and `umbra_baselines.py` give a case's answers and times (`gendb case check`), [`duckdb_data.py`](duckdb_data.py) runs the constraint test and the other data tools over DuckDB, and every Python case generator writes its tables with [`gendb_case.py`](gendb_case.py).

| File | Content |
|---|---|
| [`run_baselines.py`](run_baselines.py) | The command: a benchmark's schema, queries, database, bindings and thread counts in; times and answers out |
| [`duckdb_baselines.py`](duckdb_baselines.py) | DuckDB: the load, one untimed answer per binding, the timed blocks |
| [`umbra_baselines.py`](umbra_baselines.py) | Umbra: a new store loaded from the same Parquet files, the timed blocks, the store removed |
| [`tbl_to_parquet.py`](tbl_to_parquet.py) | dbgen's text files to Parquet, for a database given as text |
| [`qgen_bindings.py`](qgen_bindings.py) | TPC-H binding lines of qgen's values to the templates' arguments |

## Run it

```sh
python3 src/gendb/baselines/run_baselines.py \
  --schema SCHEMA.sql --queries QUERIES_DIR --data DATA_DIR --bindings BINDINGS --threads 1,32,64 --out OUT
```

- `--schema`: CREATE TABLE statements (column types bigint, integer, date, text, numeric(p,s), boolean; NOT NULL) and the keys, as `ALTER TABLE ... ADD PRIMARY KEY` / `FOREIGN KEY` statements or inside CREATE TABLE.
- `--queries`: one `<name>.sql` per query, its typed parameters in the leading lines `-- $n name type`.
- `--data`: per table `<table>.parquet` or a folder `<table>/` of Parquet files; or per table dbgen's text file `<table>.tbl`, which is first converted to `OUT/parquet/<table>.parquet`.
- `--bindings`: a JSON file `{"queries": {"Q01": [{"binding_id": "v0", "arguments": ["..."]}]}}` (other fields are ignored), or a `.jsonl` file of TPC-H binding lines (`benchmarks/tpch-robust/held-out/bindings/`). The queries it names are run.
- `--threads`: every binding is timed at each thread count.
- `--call-limit-seconds S`: every call stops after S seconds (default: no limit).
- `--no-umbra`: DuckDB only.
- `--umbra-memory 144g`, `--umbra-load-memory 180g`, `--umbra-load-buffer-size 64G`: the memory limit of Umbra's timing server, the memory limit of its load, and the load server's buffer (defaults shown).

The commands for the benchmarks of this repository are in their READMEs: [TPC-H SF100](../../../results/tpch-sf100/duckdb-umbra-baselines/README.md#run-it), [SEC-EDGAR SF3](../../../results/sec-edgar-sf3/duckdb-umbra-baselines/README.md#run-it), and the [attack and held-out databases](../../../benchmarks/tpch-robust/README.md#time-duckdb-and-umbra).

## What it does

1. Writes `OUT/request.json` (tables, column types, keys, queries, data files, thread counts) and `OUT/bindings.json`.
2. DuckDB 1.5.6 (`duckdb_baselines.py`): loads the tables into `OUT/duckdb.db` with every key declared, runs each binding once untimed for its answer, then times every binding at every thread count.
3. Umbra 26.08 (`umbra_baselines.py`): creates a store in `OUT/umbra-store` with the keys declared, loads it from the same Parquet files, times every binding at every thread count on a read-only server, and removes the store.
4. Writes `OUT/times.json`.

Each time is one block: a fresh connection, the thread count set, the statement prepared with the binding's values, 1 warm and 3 hot calls; the time is the median of the 3 hot calls. A DuckDB call runs until DuckDB holds the complete result (`connection.sql("EXECUTE q")`). An Umbra call's time is the server's own time for the statement, from its log. DuckDB runs with PostgreSQL's meaning of division, NULL order, text order and LIKE; the module documentation of each helper gives the details.

## Output

| File | Content |
|---|---|
| `OUT/times.json` | `{query: {binding: {threads: {duckdb_ms, umbra_ms, duckdb_rows, umbra_rows}}}}`: each engine's median in ms and its row count; `null` where the engine has no time |
| `OUT/answers/duckdb/<query>/<binding>.json` | DuckDB's answer at each binding, the rows at `/run/result` |
| `OUT/blocks/duckdb/`, `OUT/blocks/umbra/` | One record per block: the calls, the median, the statement text, the outcome |
| `OUT/targets.json`, `OUT/baselines.json`, `OUT/umbra.json`, `OUT/load.json` | The helpers' own records |

The command exits 0 when every cell has both times and equal row counts. A rerun keeps DuckDB's store and its finished blocks; Umbra is loaded and timed again. `OUT/duckdb.db` stays after the run: delete it when done.

## What it needs

- Linux and Python 3 with `duckdb` 1.5.6 exactly, `pyarrow`, `sqlglot` (for statements with LIKE) and `psycopg2` (for Umbra): `pip install duckdb==1.5.6 pyarrow sqlglot psycopg2-binary`.
- Docker, run as the calling user, with the Umbra image `umbradb/umbra` 26.08 (v0.2-2931-gdd2374de2): `docker pull umbradb/umbra@sha256:3ce071bced83b4a58cc4aa1c2f1cc628353277dc5d4538018fb5e910e879346c`. The helper starts it by its image id, `sha256:4ef513ffa6018bd9e48adf48d681ac37af9bc266af9879b707d8018f5d760425`, and refuses another image.
- Memory: Umbra's containers take the limits above (defaults: 180g for the load, 144g for the timing server); DuckDB uses its default memory limit. Every processor: Umbra's containers run on all of them.
- Disk: `OUT` holds DuckDB's store and, during the Umbra run, Umbra's store. For TPC-H SF100 they take 108 GB and 113 GB.
- No lock files: the request names none, so the helpers take no host lock. Inside `gendb run`, the request names the host's lock files and the timing waits for the host's other work.

## Inside `gendb run`

`gendb run` calls `duckdb_baselines.py REQUEST.json BINDINGS.json OUT_DIR --timed all|none|BINDING` when the folder's `compare_with` is `"duckdb"` (the default), with the interpreter of GenDB's SQL parser (`GENDB_SQL_FRONTEND_PYTHON`, default the one in `frontend/parser/toolchain.json`), which then needs `duckdb` 1.5.6. It reads back `OUT_DIR/baselines.json`, the file a `baselines` setting can name for a saved baselines folder:

```json
{"targets": "targets.json",
 "engines": [{"name": "duckdb", "description": "...", "answers": "answers/duckdb/{query}/{binding}.json"}]}
```

Paths in `baselines.json` are relative to its folder (or absolute); `{query}` is the query's file stem and `{binding}` its binding id; the rows of an answer file are at `/run/result`. `targets` is optional (answers only). A saved answer also tests GenDB: a result that agrees with no saved answer is not admitted, and the run shows the difference. A query DuckDB cannot run is listed and the helper exits 1; set `compare_with = "none"` to run without DuckDB (the proof is then the only correctness check).
