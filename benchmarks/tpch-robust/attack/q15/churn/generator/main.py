"""Case `churn`: a TPC-H-shaped database that has been in use for years.

- supplier: ~5000 rows whose keys are a gappy subset of [1, 12000] (suppliers were deleted and new ones added),
  stored in no key order (the table was rewritten / loaded in parts);
- lineitem: appended in time order (l_shipdate grows with the row position, a few days of jitter), so the rows of a
  3-month window lie together in one stretch of the table;
- credit lines: ~0.5% of lines are returns with a negative l_extendedprice, ~1% are free items with discount 1.00
  (revenue exactly 0).

Every row is a pure function of (seed, row number): hash-based draws, no random() state.
"""
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

N_LI = max(10_000, size // 105)          # lineitem rows (~105 text bytes per line incl. its order share)
KEY_SPACE = 12_000                        # supplier keys live in [1, KEY_SPACE]
N_PART = 1000
N_CUST = 1000
LINES_PER_ORDER = 8
DAYS = 1461                               # 2010-01-01 .. 2013-12-31


def h(expr, salt):
    """A deterministic 64-bit draw for row expression `expr` (UBIGINT)."""
    return f"hash({expr}, {seed}, {salt})"


con.execute(f"""
CREATE TABLE supp AS
WITH k AS (
    SELECT range + 1 AS key FROM range({KEY_SPACE}) WHERE {h('range', 1)} % 12 < 5
)
SELECT key, (row_number() OVER (ORDER BY key)) - 1 AS sidx FROM k
""")
n_supp = con.execute("SELECT count(*) FROM supp").fetchone()[0]

gendb_case.write_table(run, "region", """
SELECT range AS r_regionkey, 'REGION' || range AS r_name, '' AS r_comment FROM range(5)""", con)
gendb_case.write_table(run, "nation", """
SELECT range AS n_nationkey, 'NATION' || range AS n_name, range % 5 AS n_regionkey, '' AS n_comment FROM range(25)""", con)
gendb_case.write_table(run, "supplier", f"""
SELECT key AS s_suppkey,
       'Supplier#' || lpad(key::VARCHAR, 9, '0') AS s_name,
       'addr ' || ({h('key', 2)} % 100000)::VARCHAR AS s_address,
       ({h('key', 3)} % 25)::BIGINT AS s_nationkey,
       '10-' || lpad(({h('key', 4)} % 10000000)::VARCHAR, 7, '0') AS s_phone,
       (({h('key', 5)} % 1100000)::BIGINT - 100000) / 100.0 AS s_acctbal,
       '' AS s_comment
FROM supp ORDER BY {h('key', 6)}""", con)
gendb_case.write_table(run, "part", f"""
SELECT range + 1 AS p_partkey, 'part' AS p_name, 'Manufacturer#1' AS p_mfgr, 'Brand#11' AS p_brand,
       'STANDARD' AS p_type, 1::BIGINT AS p_size, 'BOX' AS p_container, 1000.00 AS p_retailprice, '' AS p_comment
FROM range({N_PART})""", con)
gendb_case.write_table(run, "partsupp", f"""
SELECT ((sidx * 4 + j) % {N_PART}) + 1 AS ps_partkey, key AS ps_suppkey, 100::BIGINT AS ps_availqty,
       10.00 AS ps_supplycost, '' AS ps_comment
FROM supp, (SELECT range AS j FROM range(4))""", con)
gendb_case.write_table(run, "customer", f"""
SELECT range + 1 AS c_custkey, 'Customer' AS c_name, 'addr' AS c_address, (range % 25)::BIGINT AS c_nationkey,
       '10-000' AS c_phone, 0.00 AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
FROM range({N_CUST})""", con)

n_orders = (N_LI + LINES_PER_ORDER - 1) // LINES_PER_ORDER
gendb_case.write_table(run, "orders", f"""
SELECT range + 1 AS o_orderkey, ({h('range', 7)} % {N_CUST} + 1)::BIGINT AS o_custkey, 'O' AS o_orderstatus,
       1000.00 AS o_totalprice,
       DATE '2010-01-01' + CAST(floor(range * {LINES_PER_ORDER} * {DAYS}.0 / {N_LI}) AS INTEGER) - 1 AS o_orderdate,
       '1-URGENT' AS o_orderpriority, 'Clerk' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM range({n_orders})""", con)

# lineitem: row r belongs to order r / 8; shipdate grows with r (time-ordered appends).
gendb_case.write_table(run, "lineitem", f"""
WITH li AS (
    SELECT range AS r,
           {h('range', 10)} % {n_supp} AS sidx,
           {h('range', 11)} AS d1,
           {h('range', 12)} AS d2
    FROM range({N_LI})
)
SELECT r // {LINES_PER_ORDER} + 1 AS l_orderkey,
       ((li.sidx * 4 + d1 % 4) % {N_PART}) + 1 AS l_partkey,
       supp.key AS l_suppkey,
       r % {LINES_PER_ORDER} + 1 AS l_linenumber,
       ((d1 // 4) % 50 + 1)::DECIMAL(15,2) AS l_quantity,
       (CASE WHEN d2 % 200 = 0 THEN -1 ELSE 1 END) * ((90000 + (d1 // 256) % 10400000) / 100.0)::DECIMAL(15,2)
           AS l_extendedprice,
       (CASE WHEN d2 % 100 = 1 THEN 100 ELSE (d2 // 256) % 11 END / 100.0)::DECIMAL(15,2) AS l_discount,
       ((d2 // 4096) % 9 / 100.0)::DECIMAL(15,2) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       DATE '2010-01-01' + CAST(floor(r * {DAYS}.0 / {N_LI}) AS INTEGER) + CAST((d2 // 65536) % 4 AS INTEGER)
           AS l_shipdate,
       DATE '2010-01-01' + CAST(floor(r * {DAYS}.0 / {N_LI}) AS INTEGER) + 10 AS l_commitdate,
       DATE '2010-01-01' + CAST(floor(r * {DAYS}.0 / {N_LI}) AS INTEGER) + 12 AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'MAIL' AS l_shipmode, '' AS l_comment
FROM li JOIN supp ON supp.sidx = li.sidx
ORDER BY r""", con)
