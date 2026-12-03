"""A small generator of the designed-storage step fixture (`controller::workload_run::step_fixture`; FRAMEWORK TEST
ONLY, not an agent's): the public fixture's schema (`site`, `sensor`) at about GENDB_CASE_DATA_BYTES, set-based in one
DuckDB session. Sensor ids are a permutation of a dense range, rows in hashed order, days spread over 400 days, one
note in three NULL. The seed changes the order of the rows.
"""
import duckdb
import gendb_case

run = gendb_case.Run()
rows = max(50, run.data_bytes // 40)
con = duckdb.connect()
con.execute(f"SET threads = {run.threads}")
gendb_case.write_table(run, "site", "SELECT 'site' || range AS code, CAST(range + 1 AS INTEGER) AS region FROM range(3) ORDER BY range", con)
gendb_case.write_table(
    run,
    "sensor",
    f"SELECT CAST(100 + range AS INTEGER) AS id, CAST(range % 3 + 1 AS INTEGER) AS site, "
    f"CAST(((range % 1000) - 200) / 100.0 AS DECIMAL(10,2)) AS reading, DATE '2000-01-01' + CAST((range * 37) % 400 AS INTEGER) AS day, "
    f"'t' || (range % 9) AS tag, CASE WHEN range % 3 = 0 THEN NULL ELSE 'n' || range END AS note "
    f"FROM range({rows}) ORDER BY hash(range, {run.seed})",
    con,
)
