"""Case `shuffled`: keys that are not dense and rows in no useful order.

- nation: many rows (up to 20000) with sparse keys; the names repeat (GERMANY on 40% of the rows, PERU on 10%,
  VIETNAM on exactly one row, the other 22 TPC-H names on the rest).
- supplier: up to 1M rows; s_suppkey is a bijection i -> (i+1)*A mod 2^62 (sparse, unordered); the nation of a
  supplier is a uniformly chosen nation row.
- part: p_partkey sparse (same kind of bijection); partsupp: a few parts with very many suppliers (8 parts with
  ns/5 suppliers, 1992 parts with ns/500), the rest 1..6; rows in a random order; 5% negative availqty, 0.1%
  supply costs up to 10^8.
- lineitem, orders, customer: empty (valid: no foreign key points into them from a table that the query reads).
"""
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
schema = open(os.environ["GENDB_CASE_SCHEMA"]).read()
for stmt in schema.split(";"):
    if stmt.strip().upper().startswith("CREATE TABLE"):
        con.execute(stmt)

# about 62 text bytes per partsupp row (with its share of part), plus the supplier table
n_ps = max(20000, int(data_bytes * 0.97) // 62)
ns = min(1_000_000, max(1000, n_ps // 55))
nn = min(20000, max(100, ns // 50))
heavy1 = ns // 5     # suppliers of each of the 8 heaviest parts
heavy2 = ns // 500   # suppliers of each of the next 1992 parts
light_rows = max(0, n_ps - 8 * heavy1 - 1992 * heavy2)
np_light = max(1, int(light_rows / 3.5))
n_parts = 2000 + np_light

M62 = 4611686018427387904
def key(expr, mult):
    return f"((({expr})::HUGEINT + 1) * {mult} % {M62})::BIGINT"

def h(expr, salt):
    return f"hash({expr}, {seed}, {salt})"

names = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "INDIA", "INDONESIA",
         "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "ROMANIA", "SAUDI ARABIA",
         "RUSSIA", "UNITED KINGDOM", "UNITED STATES", "CHINA"]
names_sql = "[" + ",".join(f"'{n}'" for n in names) + "]"

con.execute(f"""CREATE TEMP TABLE nat AS SELECT d,
    {key('d', 2862933555777941757)} AS nk,
    CASE WHEN d = {nn - 1} THEN 'VIETNAM' WHEN {h('d', 7)} % 1000 < 400 THEN 'GERMANY' WHEN {h('d', 7)} % 1000 < 500 THEN 'PERU'
         ELSE {names_sql}[1 + ({h('d', 1)} % 22)::BIGINT] END AS name
    FROM range({nn}) t(d)""")
con.execute(f"""CREATE TEMP TABLE sup AS SELECT b,
    {key('b', 6364136223846793005)} AS sk,
    ({h('b', 2)} % {nn})::BIGINT AS nd
    FROM range({ns}) t(b)""")
con.execute(f"""CREATE TEMP TABLE prt AS SELECT j,
    {key('j', 3935559000370003845)} AS pk,
    CASE WHEN j < 8 THEN {heavy1} WHEN j < 2000 THEN {heavy2} ELSE 1 + ({h('j', 3)} % 6)::BIGINT END AS cnt,
    ({h('j', 4)} % {ns})::BIGINT AS s0
    FROM range({n_parts}) t(j)""")

gendb_case.write_table(run, "region", "SELECT r AS r_regionkey, 'R' || r AS r_name, '' AS r_comment FROM range(5) t(r)", con)
gendb_case.write_table(run, "nation", "SELECT nk AS n_nationkey, name AS n_name, d % 5 AS n_regionkey, '' AS n_comment FROM nat ORDER BY d", con)
gendb_case.write_table(run, "supplier", """SELECT s.sk AS s_suppkey, 'S' AS s_name, '' AS s_address, n.nk AS s_nationkey,
    '' AS s_phone, 0::DECIMAL(15,2) AS s_acctbal, '' AS s_comment FROM sup s JOIN nat n ON n.d = s.nd ORDER BY s.b""", con)
gendb_case.write_table(run, "part", """SELECT pk AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type,
    1::BIGINT AS p_size, 'C' AS p_container, 1::DECIMAL(15,2) AS p_retailprice, '' AS p_comment FROM prt ORDER BY j""", con)
gendb_case.write_table(run, "partsupp", f"""
    WITH r AS (
        SELECT p.j, p.pk, k, (p.s0 + k) % {ns} AS sb, {h('p.j * 1048576 + k', 5)} AS hr
        FROM prt p, LATERAL (SELECT unnest(range(p.cnt)) AS k))
    SELECT r.pk AS ps_partkey, s.sk AS ps_suppkey,
        CASE WHEN hr % 20 = 0 THEN -(1 + ((hr >> 8) % 9999)::BIGINT) ELSE 1 + ((hr >> 8) % 9999)::BIGINT END AS ps_availqty,
        ((CASE WHEN (hr >> 24) % 1000 = 0 THEN 1 + (hr >> 32) % 10000000000 ELSE 100 + (hr >> 32) % 99901 END)::DECIMAL(15,2)
            * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS ps_supplycost,
        '' AS ps_comment
    FROM r JOIN sup s ON s.b = r.sb
    ORDER BY hr, r.j, r.k""", con)
for t in ["lineitem", "orders", "customer"]:
    gendb_case.write_table(run, t, f"SELECT * FROM {t}", con)
