"""Case `sparse`: 1M suppliers with sparse 62-bit keys, skewed and selective sales, very large lines, and a quarter
in which every supplier ties.

- supplier: 1,000,000 rows; s_suppkey = ((i + 1) * 0x9E3779B97F4A7C15 mod 2^62) + 1 (a bijection, so keys are
  unique and spread over 2^62); rows stored in i order, which is no key order;
- lineitem period A (2020-01-01 .. 2020-06-29, ~30M lines, in order-key order with random dates): supplier index
  floor(1M * u^3) (Zipf-like: the first supplier gets ~1% of all lines), 2% of lines priced 1,000,000 .. 5,000,000;
  a 3-month window keeps ~half of the lines;
- lineitem period B (2021-01-01 .. 2021-03-31): exactly one line per supplier, all with the same price and discount,
  so every supplier has the same revenue in that quarter (the answer has 1M rows).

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

N_SUPP = 1_000_000 if size >= 1_000_000_000 else 20_000
N_A = max(10_000, (size - N_SUPP * 220) // 105)   # period-A lines (~105 text bytes per line incl. its order share)
N_LI = N_A + N_SUPP
N_PART = 100_000
N_CUST = 1000
LINES_PER_ORDER = 8
DAYS_A = 181


def h(expr, salt):
    """A deterministic 64-bit draw for row expression `expr` (UBIGINT)."""
    return f"hash({expr}, {seed}, {salt})"


con.execute(f"""
CREATE TABLE supp AS
SELECT range AS sidx,
       (((range + 1)::HUGEINT * 11400714819323198485::HUGEINT) % 4611686018427387904::HUGEINT + 1)::BIGINT AS key
FROM range({N_SUPP})
""")

gendb_case.write_table(run, "region", """
SELECT range AS r_regionkey, 'REGION' || range AS r_name, '' AS r_comment FROM range(5)""", con)
gendb_case.write_table(run, "nation", """
SELECT range AS n_nationkey, 'NATION' || range AS n_name, range % 5 AS n_regionkey, '' AS n_comment FROM range(25)""", con)
gendb_case.write_table(run, "supplier", f"""
SELECT key AS s_suppkey,
       'Supplier#' || key::VARCHAR AS s_name,
       'addr ' || ({h('sidx', 2)} % 100000)::VARCHAR AS s_address,
       ({h('sidx', 3)} % 25)::BIGINT AS s_nationkey,
       '10-' || lpad(({h('sidx', 4)} % 10000000)::VARCHAR, 7, '0') AS s_phone,
       (({h('sidx', 5)} % 1100000)::BIGINT - 100000) / 100.0 AS s_acctbal,
       '' AS s_comment
FROM supp ORDER BY sidx""", con)
gendb_case.write_table(run, "part", f"""
SELECT range + 1 AS p_partkey, 'part' AS p_name, 'Manufacturer#1' AS p_mfgr, 'Brand#11' AS p_brand,
       'STANDARD' AS p_type, 1::BIGINT AS p_size, 'BOX' AS p_container, 1000.00 AS p_retailprice, '' AS p_comment
FROM range({N_PART})""", con)
gendb_case.write_table(run, "partsupp", f"""
SELECT ((sidx * 2 + j) % {N_PART}) + 1 AS ps_partkey, key AS ps_suppkey, 100::BIGINT AS ps_availqty,
       10.00 AS ps_supplycost, '' AS ps_comment
FROM supp, (SELECT range AS j FROM range(2)) ORDER BY sidx, j""", con)
gendb_case.write_table(run, "customer", f"""
SELECT range + 1 AS c_custkey, 'Customer' AS c_name, 'addr' AS c_address, (range % 25)::BIGINT AS c_nationkey,
       '10-000' AS c_phone, 0.00 AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
FROM range({N_CUST})""", con)

n_orders = (N_LI + LINES_PER_ORDER - 1) // LINES_PER_ORDER
gendb_case.write_table(run, "orders", f"""
SELECT range + 1 AS o_orderkey, ({h('range', 7)} % {N_CUST} + 1)::BIGINT AS o_custkey, 'O' AS o_orderstatus,
       1000.00 AS o_totalprice, DATE '2019-12-01' AS o_orderdate,
       '1-URGENT' AS o_orderpriority, 'Clerk' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM range({n_orders})""", con)

# Period A rows r < N_A (skewed suppliers, random dates in 181 days); period B rows: one per supplier, equal terms.
gendb_case.write_table(run, "lineitem", f"""
WITH li AS (
    SELECT range AS r,
           CASE WHEN range < {N_A}
                THEN LEAST({N_SUPP - 1}, floor({N_SUPP} * pow(({h('range', 10)} % 1000000007) / 1000000007.0, 3)))::BIGINT
                ELSE range - {N_A} END AS sidx,
           {h('range', 11)} AS d1,
           {h('range', 12)} AS d2
    FROM range({N_LI})
)
SELECT r // {LINES_PER_ORDER} + 1 AS l_orderkey,
       ((li.sidx * 2 + d1 % 2) % {N_PART}) + 1 AS l_partkey,
       supp.key AS l_suppkey,
       r % {LINES_PER_ORDER} + 1 AS l_linenumber,
       ((d1 // 4) % 50 + 1)::DECIMAL(15,2) AS l_quantity,
       CASE WHEN r >= {N_A} THEN 1000.00
            WHEN d2 % 50 = 0 THEN ((100000000 + (d1 // 256) % 400000000) / 100.0)
            ELSE ((90000 + (d1 // 256) % 10400000) / 100.0) END::DECIMAL(15,2) AS l_extendedprice,
       CASE WHEN r >= {N_A} THEN 0.05 ELSE ((d2 // 256) % 11 / 100.0) END::DECIMAL(15,2) AS l_discount,
       ((d2 // 4096) % 9 / 100.0)::DECIMAL(15,2) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       CASE WHEN r < {N_A} THEN DATE '2020-01-01' + CAST((d2 // 65536) % {DAYS_A} AS INTEGER)
            ELSE DATE '2021-01-01' + CAST((d2 // 65536) % 90 AS INTEGER) END AS l_shipdate,
       DATE '2021-06-01' AS l_commitdate,
       DATE '2021-06-02' AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'MAIL' AS l_shipmode, '' AS l_comment
FROM li JOIN supp ON supp.sidx = li.sidx
ORDER BY r""", con)
