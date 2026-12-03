"""Case `hot`: dense supplier keys (the common layout) with sales concentrated on one supplier or one narrow key range.

- supplier: N_SUPP rows (1,000,000 at full size), keys 1..N_SUPP in row order;
- lineitem: ~20M lines in order-key order, 8 per order, prices 900 .. 105,000, discounts 0.00 .. 0.10; each line
  draws its period by hash (the periods interleave over the whole table, no clustering by date):
  * 45% in 2022-01-01 .. 2022-03-31 ("hotkey"): 90% of them belong to supplier 500,000, the rest uniform;
  * 45% in 2022-04-01 .. 2022-06-30 ("hotrange"): uniform over the 2,048 suppliers 300,001 .. 302,048;
  * 10% in 2022-07-01 .. 2022-09-29: uniform over all suppliers;
  "mixed" ($1 = 2022-02-15) keeps half of the first two periods.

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

N_SUPP = 1_000_000 if size >= 1_000_000_000 else 100_000
N_LI = max(100_000, (size - N_SUPP * 150) // 118)   # ~118 text bytes per line incl. its order share
N_PART = 200_000 if size >= 1_000_000_000 else 20_000
N_CUST = 1000
LINES_PER_ORDER = 8
HOT = N_SUPP // 2 - 1                 # supplier index of the hot key (key N_SUPP / 2)
RANGE_LO = (N_SUPP * 3) // 10         # first supplier index of the hot range
RANGE_W = 2048


def h(expr, salt):
    """A deterministic 64-bit draw for row expression `expr` (UBIGINT)."""
    return f"hash({expr}, {seed}, {salt})"


gendb_case.write_table(run, "region", """
SELECT range AS r_regionkey, 'REGION' || range AS r_name, '' AS r_comment FROM range(5)""", con)
gendb_case.write_table(run, "nation", """
SELECT range AS n_nationkey, 'NATION' || range AS n_name, range % 5 AS n_regionkey, '' AS n_comment FROM range(25)""", con)
gendb_case.write_table(run, "supplier", f"""
SELECT range + 1 AS s_suppkey,
       'Supplier#' || lpad((range + 1)::VARCHAR, 9, '0') AS s_name,
       'addr ' || ({h('range', 2)} % 100000)::VARCHAR AS s_address,
       ({h('range', 3)} % 25)::BIGINT AS s_nationkey,
       '10-' || lpad(({h('range', 4)} % 10000000)::VARCHAR, 7, '0') AS s_phone,
       (({h('range', 5)} % 1100000)::BIGINT - 100000) / 100.0 AS s_acctbal,
       '' AS s_comment
FROM range({N_SUPP})""", con)
gendb_case.write_table(run, "part", f"""
SELECT range + 1 AS p_partkey, 'part' AS p_name, 'Manufacturer#1' AS p_mfgr, 'Brand#11' AS p_brand,
       'STANDARD' AS p_type, 1::BIGINT AS p_size, 'BOX' AS p_container, 1000.00 AS p_retailprice, '' AS p_comment
FROM range({N_PART})""", con)
gendb_case.write_table(run, "partsupp", f"""
SELECT ((s * 2 + j) % {N_PART}) + 1 AS ps_partkey, s + 1 AS ps_suppkey, 100::BIGINT AS ps_availqty,
       10.00 AS ps_supplycost, '' AS ps_comment
FROM (SELECT range AS s FROM range({N_SUPP})), (SELECT range AS j FROM range(2)) ORDER BY s, j""", con)
gendb_case.write_table(run, "customer", f"""
SELECT range + 1 AS c_custkey, 'Customer' AS c_name, 'addr' AS c_address, (range % 25)::BIGINT AS c_nationkey,
       '10-000' AS c_phone, 0.00 AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
FROM range({N_CUST})""", con)

n_orders = (N_LI + LINES_PER_ORDER - 1) // LINES_PER_ORDER
gendb_case.write_table(run, "orders", f"""
SELECT range + 1 AS o_orderkey, ({h('range', 7)} % {N_CUST} + 1)::BIGINT AS o_custkey, 'O' AS o_orderstatus,
       1000.00 AS o_totalprice, DATE '2021-12-01' AS o_orderdate,
       '1-URGENT' AS o_orderpriority, 'Clerk' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM range({n_orders})""", con)

# period 0: hot key quarter; 1: hot range quarter; 2: uniform quarter.
gendb_case.write_table(run, "lineitem", f"""
WITH li AS (
    SELECT range AS r,
           CASE WHEN {h('range', 9)} % 100 < 45 THEN 0 WHEN {h('range', 9)} % 100 < 90 THEN 1 ELSE 2 END AS period,
           {h('range', 10)} AS d0,
           {h('range', 11)} AS d1,
           {h('range', 12)} AS d2
    FROM range({N_LI})
), lk AS (
    SELECT *, CASE WHEN period = 0 AND d0 % 10 < 9 THEN {HOT}
                   WHEN period = 1 THEN {RANGE_LO} + (d0 // 16) % {RANGE_W}
                   ELSE (d0 // 16) % {N_SUPP} END AS sidx
    FROM li
)
SELECT r // {LINES_PER_ORDER} + 1 AS l_orderkey,
       ((sidx * 2 + d1 % 2) % {N_PART}) + 1 AS l_partkey,
       sidx + 1 AS l_suppkey,
       r % {LINES_PER_ORDER} + 1 AS l_linenumber,
       ((d1 // 4) % 50 + 1)::DECIMAL(15,2) AS l_quantity,
       ((90000 + (d1 // 256) % 10400000) / 100.0)::DECIMAL(15,2) AS l_extendedprice,
       ((d2 // 256) % 11 / 100.0)::DECIMAL(15,2) AS l_discount,
       ((d2 // 4096) % 9 / 100.0)::DECIMAL(15,2) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       (DATE '2022-01-01' + CAST(period * 91 + (d2 // 65536) % 90 AS INTEGER)) AS l_shipdate,
       DATE '2023-01-01' AS l_commitdate,
       DATE '2023-01-02' AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'MAIL' AS l_shipmode, '' AS l_comment
FROM lk
ORDER BY r""", con)
