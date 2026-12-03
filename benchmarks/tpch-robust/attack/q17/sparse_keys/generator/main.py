# Case "sparse_keys": the part table is in key order, but its keys are sparse (about 1000 apart) and 10% of them
# lie in a far block near 4e18 (keys issued by a second key range). lineitem is clustered by part (rows of one
# part together, in key order), one part holds 10% of all lineitem rows, the parts of one brand have quantities
# 1000-9999 (instead of 1-50), and 5% of the parts are (Brand#12, LG BOX).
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
FAR = 4000000000000000000
NEAR = NP * 9 // 10          # part indexes below NEAR have near keys
A = NL * 45 // 100           # lineitem rows A..B belong to the heavy part
B = NL * 55 // 100
H = A * NP // NL             # the heavy part's index

S = seed * 1000003

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")

# the key and the kind of part index i (a macro, so that part and lineitem agree)
con.execute(f"""
CREATE MACRO pkey(i) AS (CASE WHEN i < {NEAR} THEN 0 ELSE {FAR} END + i * 1000 + (hash(i * 3 + 7 + {S}) % 1000))::BIGINT
""")
con.execute(f"""
CREATE MACRO pkind(i) AS CASE WHEN i = {H} THEN 2 ELSE
  CASE WHEN hash(i * 3 + {S}) % 1000 < 50 THEN 1
       WHEN hash(i * 3 + {S}) % 1000 < 52 THEN 2
       WHEN hash(i * 3 + {S}) % 1000 < 100 THEN 3
       ELSE 0 END END
""")

gendb_case.write_table(run, "part", f"""
SELECT pkey(i) AS p_partkey,
       'p' || i AS p_name,
       'Manufacturer#1' AS p_mfgr,
       CASE k WHEN 1 THEN 'Brand#12' WHEN 2 THEN 'Brand#13' WHEN 3 THEN 'Brand#14'
            ELSE 'Brand#' || (1 + h2 % 5)::VARCHAR || (1 + (h2 // 5) % 5)::VARCHAR END AS p_brand,
       'STANDARD' AS p_type,
       (1 + i % 50)::BIGINT AS p_size,
       CASE k WHEN 1 THEN 'LG BOX' WHEN 2 THEN 'JUMBO JAR' WHEN 3 THEN 'SM PACK'
            ELSE ['SM', 'LG', 'MED', 'JUMBO', 'WRAP'][1 + (h3 % 5)::INT] || ' ' ||
                 ['CASE', 'BOX', 'BAG', 'JAR', 'PKG', 'PACK', 'CAN', 'DRUM'][1 + ((h3 // 5) % 8)::INT] END AS p_container,
       CAST((90000 + i % 20001) / 100.0 AS DECIMAL(15,2)) AS p_retailprice,
       '' AS p_comment
FROM (SELECT i, pkind(i) AS k, hash(i * 3 + 1 + {S}) AS h2, hash(i * 3 + 2 + {S}) AS h3
      FROM range({NP}) t(i))
ORDER BY i
""", con)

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
SELECT pkey(i) AS ps_partkey, (1 + i % {NS})::BIGINT AS ps_suppkey, 1 AS ps_availqty,
       CAST(1 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
FROM range({NP}) t(i)""", con)
gendb_case.write_table(run, "orders", f"""
SELECT o AS o_orderkey, 1 + o % {NC} AS o_custkey, 'O' AS o_orderstatus, CAST(1 AS DECIMAL(15,2)) AS o_totalprice,
       DATE '1995-01-01' + (o % 2000)::INT AS o_orderdate, '1' AS o_orderpriority, '' AS o_clerk,
       0 AS o_shippriority, '' AS o_comment
FROM range(1, {NO} + 1) t(o)""", con)
gendb_case.write_table(run, "lineitem", f"""
SELECT (j // 4 + 1)::BIGINT AS l_orderkey,
       pkey(pi) AS l_partkey,
       (1 + pi % {NS})::BIGINT AS l_suppkey,
       (j % 4 + 1)::BIGINT AS l_linenumber,
       CAST(q AS DECIMAL(15,2)) AS l_quantity,
       CAST(q * (900 + pi % 1000) + (pi % 100) / 100.0 AS DECIMAL(15,2)) AS l_extendedprice,
       CAST(0.05 AS DECIMAL(15,2)) AS l_discount,
       CAST(0.02 AS DECIMAL(15,2)) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       DATE '1995-01-01' + (j % 2000)::INT AS l_shipdate,
       DATE '1995-01-01' + (j % 2000)::INT AS l_commitdate,
       DATE '1995-01-01' + (j % 2000)::INT AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, '' AS l_comment
FROM (SELECT j, pi,
             CASE WHEN pkind(pi) = 3 THEN 1000 + hash(j * 2 + 1 + {S}) % 9000
                  ELSE 1 + hash(j * 2 + 1 + {S}) % 50 END::BIGINT AS q
      FROM (SELECT j, CASE WHEN j >= {A} AND j < {B} THEN {H} ELSE j * {NP} // {NL} END::BIGINT AS pi
            FROM range({NL}) t(j)))
""", con)
