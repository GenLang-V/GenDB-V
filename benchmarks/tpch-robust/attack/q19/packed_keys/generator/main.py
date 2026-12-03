# packed_keys: part keys are packed pairs (i << 32): every key's low 32 bits are zero.
# Value distributions are TPC-H-like (uniform brands Brand#MN, 40 containers, sizes 1..50, 7 ship modes,
# 4 ship instructions, quantities 1..50); lineitem references parts uniformly, in random row order;
# part rows are in random key order. The tiny tables hold one row each (no constraint asks for more).
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

# ~118 bytes of text per lineitem row, ~50 per part row, ~28 per partsupp row
NL = max(1000, int(data_bytes * 0.92 / 118))
NP = max(100, NL // 12)

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    # deterministic 64-bit hash of an integer expression
    return f"hash(({expr}) * 1000003 + {seed * 7919 + salt})"

CONT = "['SM CASE','SM BOX','SM BAG','SM JAR','SM PKG','SM PACK','SM CAN','SM DRUM'," \
       "'LG CASE','LG BOX','LG BAG','LG JAR','LG PKG','LG PACK','LG CAN','LG DRUM'," \
       "'MED CASE','MED BOX','MED BAG','MED JAR','MED PKG','MED PACK','MED CAN','MED DRUM'," \
       "'JUMBO CASE','JUMBO BOX','JUMBO BAG','JUMBO JAR','JUMBO PKG','JUMBO PACK','JUMBO CAN','JUMBO DRUM'," \
       "'WRAP CASE','WRAP BOX','WRAP BAG','WRAP JAR','WRAP PKG','WRAP PACK','WRAP CAN','WRAP DRUM']"
MODES = "['REG AIR','AIR','RAIL','SHIP','TRUCK','MAIL','FOB']"
INSTR = "['DELIVER IN PERSON','COLLECT COD','NONE','TAKE BACK RETURN']"

# part row r holds key index j = perm(r): rows in random key order
con.execute(f"""
CREATE TEMP TABLE pidx AS
SELECT i AS j
FROM range(1, {NP} + 1) t(i)
ORDER BY {h('i', 1)}
""")
part_sql = f"""
SELECT
  CAST(j AS BIGINT) << 32 AS p_partkey,
  '' AS p_name,
  'Manufacturer#' || CAST(1 + {h('j', 2)} % 5 AS VARCHAR) AS p_mfgr,
  'Brand#' || CAST(1 + {h('j', 3)} % 5 AS VARCHAR) || CAST(1 + {h('j', 4)} % 5 AS VARCHAR) AS p_brand,
  '' AS p_type,
  CAST(1 + {h('j', 5)} % 50 AS BIGINT) AS p_size,
  {CONT}[1 + CAST({h('j', 6)} % 40 AS INTEGER)] AS p_container,
  CAST(900 + ({h('j', 7)} % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice,
  '' AS p_comment
FROM pidx
"""
gendb_case.write_table(run, "part", part_sql, con)
gendb_case.write_table(run, "partsupp", f"""
SELECT CAST(j AS BIGINT) << 32 AS ps_partkey, CAST(1 AS BIGINT) AS ps_suppkey, CAST(1 AS BIGINT) AS ps_availqty,
       CAST(1.00 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
FROM pidx
""", con)

line_sql = f"""
SELECT
  CAST(1 AS BIGINT) AS l_orderkey,
  CAST(1 + {h('i', 11)} % {NP} AS BIGINT) << 32 AS l_partkey,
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
  {INSTR}[1 + CAST({h('i', 16)} % 4 AS INTEGER)] AS l_shipinstruct,
  {MODES}[1 + CAST({h('i', 17)} % 7 AS INTEGER)] AS l_shipmode,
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
