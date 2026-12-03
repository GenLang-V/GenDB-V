# sparse_hot: part keys are sparse bigints, key = (hash(j) mod 2^39) * 2^24 + j (unique by the low 24 bits,
#   spread over [1, 2^63)), parts stored in random order. One brand ('Brand#11') owns 25% of the parts,
#   'Brand#22' 5%, the other parts take 'Brand#MN' (M, N in 1..5) evenly. Every part: size 1..15, 75% in the
#   statement's twelve containers. Lineitems reference parts uniformly at random (random order); 60% are
#   delivered in person, 60% go by AIR or AIR REG; quantities 1..50. The tiny tables hold one row each.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

NL = max(4000, int(data_bytes / (100 + 65 / 4)))
NP = max(1000, NL // 4)
assert NP < (1 << 24)

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    return f"hash(({expr}) * 1000003 + {seed * 7919 + salt})"

CONT = "['SM CASE','SM BOX','SM BAG','SM JAR','SM PKG','SM PACK','SM CAN','SM DRUM'," \
       "'LG CASE','LG BOX','LG BAG','LG JAR','LG PKG','LG PACK','LG CAN','LG DRUM'," \
       "'MED CASE','MED BOX','MED BAG','MED JAR','MED PKG','MED PACK','MED CAN','MED DRUM'," \
       "'JUMBO CASE','JUMBO BOX','JUMBO BAG','JUMBO JAR','JUMBO PKG','JUMBO PACK','JUMBO CAN','JUMBO DRUM'," \
       "'WRAP CASE','WRAP BOX','WRAP BAG','WRAP JAR','WRAP PKG','WRAP PACK','WRAP CAN','WRAP DRUM']"
INSTR = "['DELIVER IN PERSON','COLLECT COD','NONE','TAKE BACK RETURN']"
QC = "['SM CASE','SM BOX','SM PACK','SM PKG','MED BAG','MED BOX','MED PKG','MED PACK','LG CASE','LG BOX','LG PACK','LG PKG']"

KEY = lambda j: f"(CAST({h(j, 2)} % {1 << 39} AS BIGINT) * {1 << 24} + {j})"

con.execute(f"""
CREATE TEMP TABLE pidx AS
SELECT i AS j, {KEY('i')} AS k
FROM range(1, {NP} + 1) t(i)
ORDER BY {h('i', 1)}
""")
part_sql = f"""
SELECT
  CAST(k AS BIGINT) AS p_partkey,
  '' AS p_name,
  'Manufacturer#1' AS p_mfgr,
  CASE WHEN {h('j', 3)} % 100 < 25 THEN 'Brand#11'
       WHEN {h('j', 3)} % 100 < 30 THEN 'Brand#22'
       ELSE 'Brand#' || CAST(1 + {h('j', 4)} % 5 AS VARCHAR) || CAST(1 + {h('j', 9)} % 5 AS VARCHAR) END AS p_brand,
  '' AS p_type,
  CAST(1 + {h('j', 5)} % 15 AS BIGINT) AS p_size,
  CASE WHEN {h('j', 8)} % 4 != 0 THEN {QC}[1 + CAST({h('j', 6)} % 12 AS INTEGER)]
       ELSE {CONT}[1 + CAST({h('j', 6)} % 40 AS INTEGER)] END AS p_container,
  CAST(900 + ({h('j', 7)} % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice,
  '' AS p_comment
FROM pidx
"""
gendb_case.write_table(run, "part", part_sql, con)
gendb_case.write_table(run, "partsupp", f"""
SELECT CAST(k AS BIGINT) AS ps_partkey, CAST(1 AS BIGINT) AS ps_suppkey, CAST(1 AS BIGINT) AS ps_availqty,
       CAST(1.00 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
FROM pidx
""", con)

line_sql = f"""
SELECT
  CAST(1 AS BIGINT) AS l_orderkey,
  CAST({KEY(f"(1 + {h('i', 11)} % {NP})")} AS BIGINT) AS l_partkey,
  CAST(1 AS BIGINT) AS l_suppkey,
  CAST(i AS BIGINT) AS l_linenumber,
  CAST(1 + {h('i', 12)} % 50 AS DECIMAL(15,2)) AS l_quantity,
  CAST(900 + ({h('i', 13)} % 10000000) / 100.0 AS DECIMAL(15,2)) AS l_extendedprice,
  CAST(({h('i', 14)} % 11) / 100.0 AS DECIMAL(15,2)) AS l_discount,
  CAST(({h('i', 15)} % 9) / 100.0 AS DECIMAL(15,2)) AS l_tax,
  'N' AS l_returnflag,
  'O' AS l_linestatus,
  DATE '1995-01-01' AS l_shipdate,
  DATE '1995-01-02' AS l_commitdate,
  DATE '1995-01-03' AS l_receiptdate,
  CASE WHEN {h('i', 16)} % 10 < 6 THEN 'DELIVER IN PERSON' ELSE {INSTR}[2 + CAST({h('i', 18)} % 3 AS INTEGER)] END AS l_shipinstruct,
  CASE WHEN {h('i', 17)} % 10 < 6 THEN ['AIR', 'AIR REG'][1 + CAST({h('i', 19)} % 2 AS INTEGER)]
       ELSE ['REG AIR','RAIL','SHIP','TRUCK','MAIL','FOB'][1 + CAST({h('i', 19)} % 6 AS INTEGER)] END AS l_shipmode,
  '' AS l_comment
FROM range(1, {NL} + 1) t(i)
"""
gendb_case.write_table(run, "lineitem", line_sql, con)

gendb_case.write_table(run, "orders", """
SELECT CAST(1 AS BIGINT) AS o_orderkey, CAST(1 AS BIGINT) AS o_custkey, 'O' AS o_orderstatus,
       CAST(1.00 AS DECIMAL(15,2)) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '1-URGENT' AS o_orderpriority,
       'Clerk#1' AS o_clerk, CAST(0 AS BIGINT) AS o_shippriority, '' AS o_comment
""", con)
gendb_case.write_table(run, "customer", """
SELECT CAST(1 AS BIGINT) AS c_custkey, 'C1' AS c_name, '' AS c_address, CAST(0 AS BIGINT) AS c_nationkey,
       '' AS c_phone, CAST(0.00 AS DECIMAL(15,2)) AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
""", con)
gendb_case.write_table(run, "supplier", """
SELECT CAST(1 AS BIGINT) AS s_suppkey, 'S1' AS s_name, '' AS s_address, CAST(0 AS BIGINT) AS s_nationkey,
       '' AS s_phone, CAST(0.00 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment
""", con)
gendb_case.write_table(run, "nation", """
SELECT CAST(0 AS BIGINT) AS n_nationkey, 'ALGERIA' AS n_name, CAST(0 AS BIGINT) AS n_regionkey, '' AS n_comment
""", con)
gendb_case.write_table(run, "region", """
SELECT CAST(0 AS BIGINT) AS r_regionkey, 'AFRICA' AS r_name, '' AS r_comment
""", con)
