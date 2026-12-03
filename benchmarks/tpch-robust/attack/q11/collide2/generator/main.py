"""Case `collide`: supplier and part keys that all fall into one hash slot of the code's multiplicative hash.

- Keys: key(j) = j * M mod 2^64 (as a signed bigint), M the inverse of the hash multiplier 0x9E3779B97F4A7C15 modulo
  2^64, so key(j) * 0x9E3779B97F4A7C15 = j mod 2^64: the top bits of the hash are 0 for every j < 2^34. Every
  supplier key lands in filter slot 0 and hash bucket 0 of the supplier probe, every part key in partition 0.
- nation: the 25 TPC-H nations (keys 0..24); supplier: up to 1M rows, 40% in GERMANY, the rest uniform.
- part / partsupp: dbgen's layout (4 suppliers per part, ps_suppkey from dbgen's formula on the row numbers),
  rows in part order (so the part keys are in no key order), TPC-H value ranges.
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
schema = open(os.environ["GENDB_CASE_SCHEMA"]).read()
for stmt in schema.split(";"):
    if stmt.strip().upper().startswith("CREATE TABLE"):
        con.execute(stmt)

n_ps = max(40000, int(data_bytes * 0.95) // 40)
n_parts = n_ps // 4
ns = min(1_000_000, max(1000, n_parts // 20))
M = 17428512612931826493
P64 = 18446744073709551616

def key(expr):
    return f"(CASE WHEN ({expr})::HUGEINT * {M} % {P64} >= 9223372036854775808 " \
           f"THEN ({expr})::HUGEINT * {M} % {P64} - {P64} ELSE ({expr})::HUGEINT * {M} % {P64} END)::BIGINT"

def h(expr, salt):
    return f"hash({expr}, {seed}, {salt})"

names = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA", "INDONESIA",
         "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA", "ROMANIA",
         "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
nat_sql = " UNION ALL ".join(f"SELECT {i} AS n_nationkey, '{n}' AS n_name, {i % 5} AS n_regionkey, '' AS n_comment"
                             for i, n in enumerate(names))

gendb_case.write_table(run, "region", "SELECT r AS r_regionkey, 'R' || r AS r_name, '' AS r_comment FROM range(5) t(r)", con)
gendb_case.write_table(run, "nation", nat_sql, con)
# GERMANY (key 7) on 40% of the suppliers, the other 24 nations uniform
gendb_case.write_table(run, "supplier", f"""SELECT {key('b')} AS s_suppkey, 'S' AS s_name, '' AS s_address,
    CASE WHEN {h('b', 1)} % 100 < 40 THEN 7 ELSE (CASE WHEN {h('b', 2)} % 24 >= 7 THEN {h('b', 2)} % 24 + 1 ELSE {h('b', 2)} % 24 END) END::BIGINT AS s_nationkey,
    '' AS s_phone, 0::DECIMAL(15,2) AS s_acctbal, '' AS s_comment FROM range(1, {ns} + 1) t(b)""", con)
gendb_case.write_table(run, "part", f"""SELECT {key('j')} AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
    'T' AS p_type, 1::BIGINT AS p_size, 'C' AS p_container, 1::DECIMAL(15,2) AS p_retailprice, '' AS p_comment
    FROM range(1, {n_parts} + 1) t(j)""", con)
gendb_case.write_table(run, "partsupp", f"""
    SELECT {key('j')} AS ps_partkey,
        {key(f'((j + i * ({ns} // 4 + (j - 1) // {ns})) % {ns}) + 1')} AS ps_suppkey,
        (1 + {h('j * 4 + i', 3)} % 9999)::BIGINT AS ps_availqty,
        ((100 + {h('j * 4 + i', 4)} % 99901)::DECIMAL(15,2) * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS ps_supplycost,
        '' AS ps_comment
    FROM range(1, {n_parts} + 1) t(j), range(4) u(i)
    ORDER BY j, i""", con)
for t in ["lineitem", "orders", "customer"]:
    gendb_case.write_table(run, t, f"SELECT * FROM {t}", con)
