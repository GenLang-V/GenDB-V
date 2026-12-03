# skew_cluster: dense part keys 1..NP in random row order; the brand depends on the key range:
#   u = (key-1)/NP < 0.40: 'Brand#11' (hot), 0.40..0.42: 'Brand#12' (mid), 0.42..0.60: brands of 3, 7 and 9
#   bytes ('B#5', 'Brand#7', 'Brand#100'), else TPC-H-like 'Brand#MN'. Hot and mid parts: 75% in the 12
#   containers of the statement, sizes 1..10. Lineitem rows lie in part-key order up to a jitter of +-16384 keys
#   (clustered: the lineitems of the hot and mid key ranges are contiguous stretches), and 70% are delivered in
#   person, 70% go by AIR or AIR REG. The tiny tables hold one row each.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

# ~100 bytes of text per lineitem row, ~45 per part row, ~20 per partsupp row (NP = NL / 4)
NL = max(4000, int(data_bytes / (100 + 65 / 4)))
NP = max(1000, NL // 4)
J = max(1, min(16384, NP // 64))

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

QC = "['SM CASE','SM BOX','SM PACK','SM PKG','MED BAG','MED BOX','MED PKG','MED PACK','LG CASE','LG BOX','LG PACK','LG PKG']"

con.execute(f"""
CREATE TEMP TABLE pidx AS
SELECT i AS j, (i - 1) * 1.0 / {NP} AS u
FROM range(1, {NP} + 1) t(i)
ORDER BY {h('i', 1)}
""")
part_sql = f"""
SELECT
  CAST(j AS BIGINT) AS p_partkey,
  '' AS p_name,
  'Manufacturer#1' AS p_mfgr,
  CASE WHEN u < 0.40 THEN 'Brand#11'
       WHEN u < 0.42 THEN 'Brand#12'
       WHEN u < 0.60 THEN ['B#5', 'Brand#7', 'Brand#100'][1 + CAST({h('j', 3)} % 3 AS INTEGER)]
       ELSE 'Brand#' || CAST(1 + {h('j', 3)} % 5 AS VARCHAR) || CAST(1 + {h('j', 4)} % 5 AS VARCHAR) END AS p_brand,
  '' AS p_type,
  CAST(CASE WHEN u < 0.42 THEN 1 + {h('j', 5)} % 10 ELSE 1 + {h('j', 5)} % 50 END AS BIGINT) AS p_size,
  CASE WHEN u < 0.42 AND {h('j', 8)} % 4 != 0 THEN {QC}[1 + CAST({h('j', 6)} % 12 AS INTEGER)]
       ELSE {CONT}[1 + CAST({h('j', 6)} % 40 AS INTEGER)] END AS p_container,
  CAST(900 + ({h('j', 7)} % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice,
  '' AS p_comment
FROM pidx
"""
gendb_case.write_table(run, "part", part_sql, con)
gendb_case.write_table(run, "partsupp", f"""
SELECT CAST(j AS BIGINT) AS ps_partkey, CAST(1 AS BIGINT) AS ps_suppkey, CAST(1 AS BIGINT) AS ps_availqty,
       CAST(1.00 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
FROM pidx
""", con)

line_sql = f"""
SELECT
  CAST(1 AS BIGINT) AS l_orderkey,
  CAST(LEAST({NP}, GREATEST(1, 1 + (i - 1) * {NP} // {NL} + CAST({h('i', 11)} % {2 * J + 1} AS BIGINT) - {J})) AS BIGINT) AS l_partkey,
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
  CASE WHEN {h('i', 16)} % 10 < 7 THEN 'DELIVER IN PERSON' ELSE {INSTR}[2 + CAST({h('i', 18)} % 3 AS INTEGER)] END AS l_shipinstruct,
  CASE WHEN {h('i', 17)} % 10 < 7 THEN ['AIR', 'AIR REG'][1 + CAST({h('i', 19)} % 2 AS INTEGER)]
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
