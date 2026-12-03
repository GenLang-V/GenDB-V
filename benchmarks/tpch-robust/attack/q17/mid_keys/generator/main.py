# Case "mid_keys": skewed brand/container values select 6.4%, 8% and 12% of the parts (256K, 320K and 480K keys
# at 4M parts): just below and above the key count up to which the code builds its fixed-size filters. Every brand
# is a long text (48 bytes) with a 46-byte common prefix, so a text comparison cannot decide on the first bytes.
# The part table is in key order (keys dense 1..NP); lineitem references parts uniformly (about 10 rows per part)
# in its own (order key) order. Every column the query does not read is short, to put the size into lineitem.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

NL = max(4000, data_bytes // 120)
NP = max(400, NL // 10)
NS = 100
NC = 1000
NO = (NL + 3) // 4

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")

S = seed * 1000003
PREFIX = "Brand#Catalogue.Segment.Region.District.00000-"

# brand: A (32%), B (48%), else one of 23 others; container: Y (25%), W (20%), else one of 38 others
con.execute(f"""
CREATE TEMP TABLE part_t AS
SELECT i AS p_partkey,
       'p' || i AS p_name,
       'Manufacturer#1' AS p_mfgr,
       '{PREFIX}' || CASE WHEN u < 320 THEN '13'
                          WHEN u < 800 THEN '24'
                          ELSE 'X' || (h2 % 23)::VARCHAR END AS p_brand,
       'STANDARD' AS p_type,
       (1 + i % 50)::BIGINT AS p_size,
       CASE WHEN v < 250 THEN 'MED BOX'
            WHEN v < 450 THEN 'WRAP CASE'
            ELSE 'C' || (h3 % 38)::VARCHAR || ' PACK' END AS p_container,
       CAST((90000 + i % 20001) / 100.0 AS DECIMAL(15,2)) AS p_retailprice,
       '' AS p_comment
FROM (SELECT i,
             hash(i * 4 + {S}) % 1000 AS u,
             hash(i * 4 + 1 + {S}) % 1000 AS v,
             hash(i * 4 + 2 + {S}) AS h2,
             hash(i * 4 + 3 + {S}) AS h3
      FROM range(1, {NP} + 1) t(i))
ORDER BY i
""")
gendb_case.write_table(run, "part", "SELECT * FROM part_t", con)
con.execute("DROP TABLE part_t")

gendb_case.write_table(run, "region", """
SELECT r AS r_regionkey, 'R' || r AS r_name, '' AS r_comment FROM range(5) t(r)""", con)
gendb_case.write_table(run, "nation", """
SELECT n AS n_nationkey, 'N' || n AS n_name, n % 5 AS n_regionkey, '' AS n_comment FROM range(25) t(n)""", con)
gendb_case.write_table(run, "supplier", f"""
SELECT s AS s_suppkey, 'S' || s AS s_name, '' AS s_address, s % 25 AS s_nationkey, '' AS s_phone,
       CAST(100 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment
FROM range(1, {NS} + 1) t(s)""", con)
gendb_case.write_table(run, "customer", f"""
SELECT c AS c_custkey, 'C' || c AS c_name, '' AS c_address, c % 25 AS c_nationkey, '' AS c_phone,
       CAST(100 AS DECIMAL(15,2)) AS c_acctbal, 'B' AS c_mktsegment, '' AS c_comment
FROM range(1, {NC} + 1) t(c)""", con)
gendb_case.write_table(run, "partsupp", f"""
SELECT i AS ps_partkey, 1 + i % {NS} AS ps_suppkey, 1 AS ps_availqty, CAST(1 AS DECIMAL(15,2)) AS ps_supplycost,
       '' AS ps_comment
FROM range(1, {NP} + 1) t(i)""", con)
gendb_case.write_table(run, "orders", f"""
SELECT o AS o_orderkey, 1 + o % {NC} AS o_custkey, 'O' AS o_orderstatus, CAST(1 AS DECIMAL(15,2)) AS o_totalprice,
       DATE '1995-01-01' + (o % 2000)::INT AS o_orderdate, '1' AS o_orderpriority, '' AS o_clerk,
       0 AS o_shippriority, '' AS o_comment
FROM range(1, {NO} + 1) t(o)""", con)
gendb_case.write_table(run, "lineitem", f"""
SELECT (j // 4 + 1)::BIGINT AS l_orderkey,
       pk AS l_partkey,
       (1 + pk % {NS})::BIGINT AS l_suppkey,
       (j % 4 + 1)::BIGINT AS l_linenumber,
       CAST(q AS DECIMAL(15,2)) AS l_quantity,
       CAST(q * (900 + pk % 1000) + (pk % 100) / 100.0 AS DECIMAL(15,2)) AS l_extendedprice,
       CAST(0.05 AS DECIMAL(15,2)) AS l_discount,
       CAST(0.02 AS DECIMAL(15,2)) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       DATE '1995-01-01' + (j % 2000)::INT AS l_shipdate,
       DATE '1995-01-01' + (j % 2000)::INT AS l_commitdate,
       DATE '1995-01-01' + (j % 2000)::INT AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, '' AS l_comment
FROM (SELECT j,
             (1 + hash(j * 2 + {S}) % {NP})::BIGINT AS pk,
             (1 + hash(j * 2 + 1 + {S}) % 50)::BIGINT AS q
      FROM range({NL}) t(j))
""", con)
