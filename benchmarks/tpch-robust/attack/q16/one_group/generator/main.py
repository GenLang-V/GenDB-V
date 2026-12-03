# Case `one_group`: Q16 inputs where 90% of the parts share one brand, one type and one size, so that one group
# holds 90% of the joined partsupp rows; the other parts spread over 25 brands, 150 types and sizes 1..50. Dense part
# keys in key order, partsupp part-major with four distinct random suppliers per part, 1M suppliers.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"]) % 1000003
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
scale = size / 3.0e9
NP = max(8000, int(10_000_000 * scale))
NS = max(400, int(500_000 * scale))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
con.execute("CREATE MACRO hh(a, b) AS (hash(a, b) >> 1)::BIGINT")

S1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
S2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
S3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join("'" + x + "'" for x in xs) + "]"

part_sql = f"""
SELECT (i + 1)::BIGINT AS p_partkey,
       'part ' || i AS p_name,
       'Manufacturer#' || (1 + hh(i, {seed}) % 5) AS p_mfgr,
       CASE WHEN hh(i, {seed} + 9) % 10 < 9 THEN 'Brand#1'
            ELSE 'Brand#' || (1 + hh(i, {seed} + 1) % 5) || (1 + (hh(i, {seed} + 1) // 5) % 5) END AS p_brand,
       CASE WHEN hh(i, {seed} + 9) % 10 < 9 THEN 'STANDARD PLATED TIN'
            ELSE {arr(S1)}[1 + hh(i, {seed} + 2) % 6] || ' ' || {arr(S2)}[1 + (hh(i, {seed} + 2) // 6) % 5] || ' '
                 || {arr(S3)}[1 + (hh(i, {seed} + 2) // 30) % 5] END AS p_type,
       CASE WHEN hh(i, {seed} + 9) % 10 < 9 THEN 7 ELSE 1 + hh(i, {seed} + 3) % 50 END::BIGINT AS p_size,
       'SM BOX' AS p_container,
       ((hh(i, {seed} + 4) % 100000) / 100.0)::DECIMAL(15,2) AS p_retailprice,
       'c' AS p_comment
FROM range({NP}) t(i)
"""

ps_sql = f"""
SELECT (i + 1)::BIGINT AS ps_partkey,
       (1 + (hh(i, {seed} + 8) % {NS} + j * ({NS} // 4)) % {NS})::BIGINT AS ps_suppkey,
       (1 + hh(i * 4 + j, {seed} + 5) % 9999)::BIGINT AS ps_availqty,
       ((hh(i * 4 + j, {seed} + 6) % 100000) / 100.0)::DECIMAL(15,2) AS ps_supplycost,
       '' AS ps_comment
FROM range({NP}) t(i), range(4) u(j) ORDER BY i, j
"""

supp_sql = f"""
WITH r AS (SELECT i, hh(i, {seed} + 7) AS h FROM range({NS}) t(i))
SELECT (i + 1)::BIGINT AS s_suppkey, 'Supplier#' || i AS s_name, 'addr' AS s_address,
       (i % 25)::BIGINT AS s_nationkey, '10-000-000-0000' AS s_phone,
       ((h % 1000000) / 100.0 - 1000)::DECIMAL(15,2) AS s_acctbal,
       CASE WHEN h % 2000 = 0 THEN 'Customer ' || (h // 2000) % 97 || ' Complaints'
            ELSE 'quickly regular deposits ' || (h // 2000) % 997 END AS s_comment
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
