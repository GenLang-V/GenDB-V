# Case `sparse_skew`: Q16 inputs with sparse 63-bit part and supplier keys (no key range is dense), 2000 brands and
# 3000 types, sizes over the whole int range, 30% excluded suppliers, a few parts with 20000 suppliers each, one
# hot group of 20% of the parts, and partsupp stored supplier-major (sorted by ps_suppkey).
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"]) % 1000003
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
scale = size / 3.0e9
NP = max(4000, int(8_000_000 * scale))
NS = max(400, int(2_000_000 * scale))
HOT_FAN = max(50, int(20_000 * scale))   # suppliers of a hot part (below NS)
M63 = 9223372036854775808

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
con.execute("CREATE MACRO hh(a, b) AS (hash(a, b) >> 1)::BIGINT")
con.execute("CREATE MACRO hh3(a, b, c) AS (hash(a, b, c) >> 1)::BIGINT")
# Bijections of 0..2^63 (odd multipliers): distinct sparse keys.
con.execute(f"CREATE MACRO pkey(i) AS ((i::HUGEINT * 6364136223846793005) % {M63})::BIGINT")
con.execute(f"CREATE MACRO skey(i) AS ((i::HUGEINT * 2862933555777941757 + 3037000493) % {M63})::BIGINT")

S1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
S2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
S3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join("'" + x + "'" for x in xs) + "]"

# hot part: h % 10000 == 0 (0.01%); hot group: h2 % 5 == 0 (20%).
con.execute(f"""CREATE TABLE pk AS
SELECT i, hh(i, {seed}) AS h1, hh(i, {seed} + 1) AS h2, hh(i, {seed} + 2) AS h3, hh(i, {seed} + 3) AS h4
FROM range({NP}) t(i)""")

part_sql = f"""
SELECT pkey(i) AS p_partkey,
       'part ' || i AS p_name,
       'Manufacturer#' || (1 + h1 % 5) AS p_mfgr,
       CASE WHEN h2 % 5 = 0 THEN 'Brand#HOT' ELSE 'Brand#' || lpad(((h1 // 5) % 2000)::VARCHAR, 4, '0') END AS p_brand,
       CASE WHEN h2 % 5 = 0 THEN 'STANDARD POLISHED TIN 7'
            ELSE {arr(S1)}[1 + (h2 // 5) % 6] || ' ' || {arr(S2)}[1 + (h2 // 30) % 5] || ' ' || {arr(S3)}[1 + (h2 // 150) % 5]
                 || ' ' || ((h2 // 750) % 20) END AS p_type,
       CASE WHEN h2 % 5 = 0 THEN 1000000007
            WHEN h3 % 10 < 7 THEN 1 + (h3 // 10) % 50
            WHEN h3 % 10 < 9 THEN -1 - (h3 // 10) % 60
            ELSE ((h3 // 10) % 4294967296) - 2147483648 END::BIGINT AS p_size,
       'SM BOX' AS p_container,
       ((h3 // 50) % 100000 / 100.0)::DECIMAL(15,2) AS p_retailprice,
       'c' AS p_comment
FROM pk ORDER BY hh(i, {seed} + 9)
"""

ps_sql = f"""
WITH f AS (SELECT i, CASE WHEN h4 % 10000 = 0 THEN {HOT_FAN} ELSE 1 + (h4 // 10000) % 6 END AS n FROM pk),
x AS (SELECT i, n, unnest(range(n)) AS j FROM f)
SELECT pkey(i) AS ps_partkey,
       skey((i * 7919 + j * (CASE WHEN n > 6 THEN 1 ELSE {NS} // 7 END)) % {NS}) AS ps_suppkey,
       (1 + hh3(i, j, {seed}) % 9999)::BIGINT AS ps_availqty,
       ((hh3(i, j, {seed} + 1) % 100000) / 100.0)::DECIMAL(15,2) AS ps_supplycost,
       '' AS ps_comment
FROM x ORDER BY ps_suppkey, ps_partkey
"""

supp_sql = f"""
WITH r AS (SELECT i, hh(i, {seed} + 5) AS h FROM range({NS}) t(i))
SELECT skey(i) AS s_suppkey, 'Supplier#' || i AS s_name, 'addr' AS s_address,
       (i % 25)::BIGINT AS s_nationkey, '10-000-000-0000' AS s_phone,
       ((h % 1000000) / 100.0 - 1000)::DECIMAL(15,2) AS s_acctbal,
       CASE WHEN h % 100 < 30 THEN 'Customer ' || (h // 100) % 97 || ' Complaints'
            ELSE 'Complaints about Customer ' || (h // 100) % 997 END AS s_comment
FROM r ORDER BY hh(i, {seed} + 11)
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
