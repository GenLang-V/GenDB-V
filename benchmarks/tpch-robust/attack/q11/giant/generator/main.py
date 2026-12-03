"""Case `giant`: dbgen-like order (dense supplier keys in key order, partsupp ordered by ps_partkey) with groups
of every size up to the whole supplier table.

- nation: the 25 TPC-H nations. supplier: keys 1..ns in order, nation uniform.
- part: keys 1..np in order. partsupp ordered by ps_partkey: parts 1..3 are offered by every supplier (ns rows
  each), parts 4..103 by ns/100 suppliers, parts 104..10103 by 100, the rest by 1..7.
- lineitem, orders, customer: empty.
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
for stmt in open(os.environ["GENDB_CASE_SCHEMA"]).read().split(";"):
    if stmt.strip().upper().startswith("CREATE TABLE"):
        con.execute(stmt)

n_ps = max(40000, int(data_bytes * 0.97) // 31)
ns = max(1000, n_ps // 9)
light = max(0, n_ps - 3 * ns - 100 * (ns // 100) - 10000 * 100)
np_ = 10103 + max(1, light // 4)
def h(expr, salt):
    return f"hash({expr}, {seed}, {salt})"
names = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA", "INDONESIA",
         "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA", "ROMANIA",
         "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
names_sql = "[" + ",".join(f"'{n}'" for n in names) + "]"
gendb_case.write_table(run, "region", "SELECT r AS r_regionkey, 'R' || r AS r_name, '' AS r_comment FROM range(5) t(r)", con)
gendb_case.write_table(run, "nation", f"SELECT d AS n_nationkey, {names_sql}[d + 1] AS n_name, d % 5 AS n_regionkey, '' AS n_comment FROM range(25) t(d)", con)
gendb_case.write_table(run, "supplier", f"""SELECT k AS s_suppkey, 'S' AS s_name, '' AS s_address, ({h('k', 1)} % 25)::BIGINT AS s_nationkey,
    '' AS s_phone, 0::DECIMAL(15,2) AS s_acctbal, '' AS s_comment FROM range(1, {ns + 1}) t(k) ORDER BY k""", con)
gendb_case.write_table(run, "part", f"""SELECT k AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type,
    1::BIGINT AS p_size, 'C' AS p_container, 1::DECIMAL(15,2) AS p_retailprice, '' AS p_comment FROM range(1, {np_ + 1}) t(k) ORDER BY k""", con)
gendb_case.write_table(run, "partsupp", f"""
    WITH prt AS (SELECT k AS pk,
            CASE WHEN k <= 3 THEN {ns} WHEN k <= 103 THEN {ns // 100} WHEN k <= 10103 THEN 100
                 ELSE 1 + ({h('k', 2)} % 7)::BIGINT END AS cnt,
            ({h('k', 3)} % {ns})::BIGINT AS s0
        FROM range(1, {np_ + 1}) t(k)),
    r AS (SELECT p.pk, 1 + (p.s0 + i * (CASE WHEN p.cnt >= {ns} THEN 1 ELSE {ns} // p.cnt END)) % {ns} AS sk
        FROM prt p, LATERAL (SELECT unnest(range(p.cnt)) AS i))
    SELECT pk AS ps_partkey, sk AS ps_suppkey, (1 + {h('pk * 16777216 + sk', 5)} % 9999)::BIGINT AS ps_availqty,
        ((100 + {h('pk * 16777216 + sk', 6)} % 99901)::DECIMAL(15,2) * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS ps_supplycost,
        '' AS ps_comment
    FROM r ORDER BY pk, sk""", con)
for t in ["lineitem", "orders", "customer"]:
    gendb_case.write_table(run, t, f"SELECT * FROM {t}", con)
