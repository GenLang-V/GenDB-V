"""Case `evolved`: a TPC-H-like database after years of use.

- nation: the 25 TPC-H nations (keys 0..24).
- supplier: the first ns0 keys with 3% of the suppliers deleted (gaps), then 5% new suppliers appended with the
  keys after the old maximum; rows in insertion order (old ones by key, new ones after them).
- part: keys 1..np0 with 2% deleted.
- partsupp: the original load (4 suppliers per surviving part, deleted suppliers' rows removed), ordered by
  ps_partkey, then an appended batch (offers of the new suppliers for random parts, 1 to 3 per new supplier and
  part, ordered by ps_partkey within the batch). The part keys of the qualifying rows rise twice.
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

# about 37 text bytes per partsupp row with its share of part
n_ps = max(20000, int(data_bytes * 0.97) // 37)
np0 = n_ps // 4 * 100 // 115
ns0 = min(1_000_000, max(1000, np0 // 20))
ns_new = ns0 // 20
def h(expr, salt):
    return f"hash({expr}, {seed}, {salt})"
names = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA", "INDONESIA",
         "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA", "ROMANIA",
         "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
names_sql = "[" + ",".join(f"'{n}'" for n in names) + "]"

con.execute(f"""CREATE TEMP TABLE sup AS
    SELECT k AS sk, ({h('k', 1)} % 25)::BIGINT AS nk, false AS fresh FROM range(1, {ns0 + 1}) t(k) WHERE {h('k', 2)} % 100 >= 3
    UNION ALL
    SELECT k AS sk, ({h('k', 1)} % 25)::BIGINT AS nk, true AS fresh FROM range({ns0 + 1}, {ns0 + ns_new + 1}) t(k)""")
con.execute(f"""CREATE TEMP TABLE prt AS SELECT k AS pk FROM range(1, {np0 + 1}) t(k) WHERE {h('k', 3)} % 100 >= 2""")
gendb_case.write_table(run, "region", "SELECT r AS r_regionkey, 'R' || r AS r_name, '' AS r_comment FROM range(5) t(r)", con)
gendb_case.write_table(run, "nation", f"SELECT d AS n_nationkey, {names_sql}[d + 1] AS n_name, d % 5 AS n_regionkey, '' AS n_comment FROM range(25) t(d)", con)
gendb_case.write_table(run, "supplier", """SELECT sk AS s_suppkey, 'S' AS s_name, '' AS s_address, nk AS s_nationkey,
    '' AS s_phone, 0::DECIMAL(15,2) AS s_acctbal, '' AS s_comment FROM sup ORDER BY fresh, sk""", con)
gendb_case.write_table(run, "part", """SELECT pk AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type,
    1::BIGINT AS p_size, 'C' AS p_container, 1::DECIMAL(15,2) AS p_retailprice, '' AS p_comment FROM prt ORDER BY pk""", con)
# original offers: the TPC-H supplier formula over ns0 keys, rows of deleted suppliers dropped;
# appended offers: each new supplier offers ~ n_ps*0.15/ns_new random parts
per_new = max(1, int(n_ps * 0.15) // max(1, ns_new))
gendb_case.write_table(run, "partsupp", f"""
    WITH orig AS (
        SELECT p.pk, ((p.pk + i * ({ns0} // 4 + (p.pk - 1) // {ns0})) % {ns0}) + 1 AS sk, 0 AS batch
        FROM prt p, range(4) t(i)),
    fresh AS (
        SELECT DISTINCT p.pk, s.sk, 1 AS batch
        FROM (SELECT sk FROM sup WHERE fresh) s, range({per_new}) t(i),
             LATERAL (SELECT pk FROM prt WHERE pk = 1 + ({h('s.sk * 65536 + i', 4)} % {np0})::BIGINT) p),
    rows AS (SELECT o.* FROM orig o SEMI JOIN sup s ON s.sk = o.sk UNION ALL SELECT * FROM fresh)
    SELECT pk AS ps_partkey, sk AS ps_suppkey, (1 + {h('pk * 4194304 + sk', 5)} % 9999)::BIGINT AS ps_availqty,
        ((100 + {h('pk * 4194304 + sk', 6)} % 99901)::DECIMAL(15,2) * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS ps_supplycost,
        '' AS ps_comment
    FROM rows ORDER BY batch, pk, sk""", con)
for t in ["lineitem", "orders", "customer"]:
    gendb_case.write_table(run, t, f"SELECT * FROM {t}", con)
