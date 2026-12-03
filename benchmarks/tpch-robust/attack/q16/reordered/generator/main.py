# Case `reordered`: TPC-H-like values for Q16, but no table in key order, a variable partsupp fan-out (0..16 per
# part), rare brands and non-ASCII types spread over the whole part table, and 5% excluded suppliers.
# Only the tables that Q16 reads carry data (lineitem, orders, customer are empty; nation and region are small).
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"]) % 1000003
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
scale = size / 3.0e9
NP = max(2000, int(16_000_000 * scale))
NS = max(200, int(1_000_000 * scale))
STEP = NS // 16 + 1

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
con.execute("CREATE MACRO hh(a, b) AS (hash(a, b) >> 1)::BIGINT")
con.execute("CREATE MACRO hh3(a, b, c) AS (hash(a, b, c) >> 1)::BIGINT")

S1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
S2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
S3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join("'" + x + "'" for x in xs) + "]"

part_sql = f"""
WITH r AS (SELECT i, hh(i, {seed}) AS h1, hh(i, {seed} + 1) AS h2, hh(i, {seed} + 2) AS h3
           FROM range({NP}) t(i))
SELECT (i + 1)::BIGINT AS p_partkey,
       'part ' || i AS p_name,
       'Manufacturer#' || (1 + h1 % 5) AS p_mfgr,
       CASE WHEN h1 % 10000 < 2 THEN 'Brand#6' || (1 + (h1 // 10000) % 7)
            ELSE 'Brand#' || (1 + (h1 // 7) % 5) || (1 + (h1 // 35) % 5) END AS p_brand,
       CASE WHEN h2 % 1000 < 3 THEN 'ÉCONOMIQUE ' || {arr(S2)}[1 + (h2 // 1000) % 5] || ' ' || {arr(S3)}[1 + (h2 // 5000) % 5]
            ELSE {arr(S1)}[1 + (h2 // 7) % 6] || ' ' || {arr(S2)}[1 + (h2 // 42) % 5] || ' ' || {arr(S3)}[1 + (h2 // 210) % 5]
       END AS p_type,
       (1 + h3 % 50)::BIGINT AS p_size,
       'SM BOX' AS p_container,
       ((h3 // 50) % 100000 / 100.0)::DECIMAL(15,2) AS p_retailprice,
       'c' AS p_comment
FROM r ORDER BY hh(i, {seed} + 9)
"""

ps_sql = f"""
WITH p AS (SELECT i, hh(i, {seed} + 3) AS h FROM range({NP}) t(i)),
f AS (SELECT i, CASE WHEN h % 100 < 10 THEN 0 WHEN h % 100 < 90 THEN 1 + (h // 100) % 6 ELSE 7 + (h // 100) % 10 END AS n
      FROM p),
x AS (SELECT i, unnest(range(n)) AS j FROM f WHERE n > 0)
SELECT (i + 1)::BIGINT AS ps_partkey,
       ((i * 7919 + j * {STEP}) % {NS} + 1)::BIGINT AS ps_suppkey,
       (1 + hh3(i, j, {seed}) % 9999)::BIGINT AS ps_availqty,
       ((hh3(i, j, {seed} + 1) % 100000) / 100.0)::DECIMAL(15,2) AS ps_supplycost,
       '' AS ps_comment
FROM x ORDER BY hh3(i, j, {seed} + 4)
"""

supp_sql = f"""
WITH r AS (SELECT i, hh(i, {seed} + 5) AS h FROM range({NS}) t(i))
SELECT (i + 1)::BIGINT AS s_suppkey, 'Supplier#' || i AS s_name, 'addr' AS s_address,
       (i % 25)::BIGINT AS s_nationkey, '10-000-000-0000' AS s_phone,
       ((h % 1000000) / 100.0 - 1000)::DECIMAL(15,2) AS s_acctbal,
       CASE WHEN h % 100 < 5 THEN 'slyly Customer ' || (h // 100) % 97 || ' Complaints quickly'
            WHEN h % 100 < 8 THEN 'Complaints Customer only ' || (h // 100) % 97
            ELSE 'final deposits ' || (h // 100) % 997 END AS s_comment
FROM r
"""

nation_sql = "SELECT i::BIGINT AS n_nationkey, 'NATION' || i AS n_name, (i % 5)::BIGINT AS n_regionkey, 'n' AS n_comment FROM range(25) t(i)"
region_sql = "SELECT i::BIGINT AS r_regionkey, 'REGION' || i AS r_name, 'r' AS r_comment FROM range(5) t(i)"
lineitem_sql = """SELECT 0::BIGINT AS l_orderkey, 0::BIGINT AS l_partkey, 0::BIGINT AS l_suppkey, 0::BIGINT AS l_linenumber,
  0::DECIMAL(15,2) AS l_quantity, 0::DECIMAL(15,2) AS l_extendedprice, 0::DECIMAL(15,2) AS l_discount, 0::DECIMAL(15,2) AS l_tax,
  '' AS l_returnflag, '' AS l_linestatus, DATE '1995-01-01' AS l_shipdate, DATE '1995-01-01' AS l_commitdate,
  DATE '1995-01-01' AS l_receiptdate, '' AS l_shipinstruct, '' AS l_shipmode, '' AS l_comment WHERE false"""
orders_sql = """SELECT 0::BIGINT AS o_orderkey, 0::BIGINT AS o_custkey, '' AS o_orderstatus, 0::DECIMAL(15,2) AS o_totalprice,
  DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment WHERE false"""
customer_sql = """SELECT 0::BIGINT AS c_custkey, '' AS c_name, '' AS c_address, 0::BIGINT AS c_nationkey, '' AS c_phone,
  0::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment WHERE false"""

for name, sql in [("region", region_sql), ("nation", nation_sql), ("supplier", supp_sql), ("part", part_sql),
                  ("partsupp", ps_sql), ("customer", customer_sql), ("orders", orders_sql), ("lineitem", lineitem_sql)]:
    gendb_case.write_table(run, name, sql, con)
