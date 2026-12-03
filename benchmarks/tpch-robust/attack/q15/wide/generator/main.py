"""Case `wide`: revenues beyond 64 bits on a dbgen-shaped database with many suppliers.

- supplier: N_SUPP rows (300,000 at full size), keys 1..N_SUPP in row order (the common dense layout);
- lineitem: ~25M lines in order-key order, 8 per order, uniform suppliers, ship dates uniform over 1992-01-02 ..
  1998-12-01, prices 900 .. 105,000, discounts 0.00 .. 0.10 (a quarter keeps ~3.6% of the lines, ~300K groups);
- three quarters hold a few extreme but declared-valid lines (numeric(15,2) allows +-9,999,999,999,999.99, and no
  CHECK bounds price or discount), placed at evenly spread rows of the table:
  * 1995-01 .. 1995-03 ("sum"): 160 lines of supplier 778 at price 9,000,000,000,000.00, discount 0: its quarter
    revenue (1.44e15) is above the largest 64-bit SUM in units of 1e-4 (9.2e14), and it is the answer;
  * 1996-04 .. 1996-06 ("neg"): 160 credit lines of supplier 1235 at price -9,000,000,000,000.00: a SUM below the
    smallest 64-bit value in a group that is not the answer;
  * 1997-07 .. 1997-09 ("tie"): 160 lines each of suppliers 4243 and N_SUPP - 7 at price 9,000,000,000,000.00:
    two equal SUMs above 64 bits tie for the answer (no ordinary line belongs to these two suppliers).
A single line's term cannot leave 64 bits here: the reference (DuckDB) multiplies as DECIMAL(18,4).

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

N_SUPP = 300_000 if size >= 1_000_000_000 else 5_000
N_LI = max(100_000, (size - N_SUPP * 150) // 122)   # ~122 text bytes per line incl. its order share
N_PART = 200_000 if size >= 1_000_000_000 else 10_000
N_CUST = 1000
LINES_PER_ORDER = 8
DAYS = 2525          # 1992-01-02 .. 1998-12-01
N_X = 160            # extreme lines per extreme quarter
STEP = N_LI // (N_X + 1)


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
       1000.00 AS o_totalprice, DATE '1992-01-01' AS o_orderdate,
       '1-URGENT' AS o_orderpriority, 'Clerk' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM range({n_orders})""", con)

# kind: 0 normal; 1 "sum" whale; 2 "neg" credit whale; 3, 4 the two tied whales. Extreme rows sit at r = q * STEP + o.
gendb_case.write_table(run, "lineitem", f"""
WITH li AS (
    SELECT range AS r,
           CASE WHEN range % {STEP} = 11 AND range // {STEP} BETWEEN 1 AND {N_X} THEN 1
                WHEN range % {STEP} = 23 AND range // {STEP} BETWEEN 1 AND {N_X} THEN 2
                WHEN range % {STEP} = 37 AND range // {STEP} BETWEEN 1 AND {N_X} THEN 3
                WHEN range % {STEP} = 49 AND range // {STEP} BETWEEN 1 AND {N_X} THEN 4
                ELSE 0 END AS kind,
           {h('range', 10)} AS d0,
           {h('range', 11)} AS d1,
           {h('range', 12)} AS d2
    FROM range({N_LI})
), lk AS (
    SELECT *, CASE WHEN kind = 1 THEN 777 WHEN kind = 2 THEN 1234 WHEN kind = 3 THEN 4242 WHEN kind = 4 THEN {N_SUPP - 8} WHEN d0 % {N_SUPP} IN (4242, {N_SUPP - 8}) THEN d0 % {N_SUPP} + 1 ELSE d0 % {N_SUPP} END AS sidx FROM li
)
SELECT r // {LINES_PER_ORDER} + 1 AS l_orderkey,
       ((sidx * 2 + d1 % 2) % {N_PART}) + 1 AS l_partkey,
       sidx + 1 AS l_suppkey,
       r % {LINES_PER_ORDER} + 1 AS l_linenumber,
       ((d1 // 4) % 50 + 1)::DECIMAL(15,2) AS l_quantity,
       CASE kind WHEN 1 THEN 9000000000000.00 WHEN 2 THEN -9000000000000.00 WHEN 3 THEN 9000000000000.00 WHEN 4 THEN 9000000000000.00
            ELSE ((90000 + (d1 // 256) % 10400000) / 100.0) END::DECIMAL(15,2) AS l_extendedprice,
       CASE kind WHEN 1 THEN 0.00 WHEN 2 THEN 0.00 WHEN 3 THEN 0.00 WHEN 4 THEN 0.00
            ELSE ((d2 // 256) % 11 / 100.0) END::DECIMAL(15,2) AS l_discount,
       ((d2 // 4096) % 9 / 100.0)::DECIMAL(15,2) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus,
       CASE kind WHEN 1 THEN DATE '1995-01-01' + CAST(d2 % 90 AS INTEGER)
                 WHEN 2 THEN DATE '1996-04-01' + CAST(d2 % 91 AS INTEGER)
                 WHEN 3 THEN DATE '1997-07-01' + CAST(d2 % 92 AS INTEGER)
                 WHEN 4 THEN DATE '1997-07-01' + CAST(d2 % 92 AS INTEGER)
                 ELSE DATE '1992-01-02' + CAST((d2 // 65536) % {DAYS} AS INTEGER) END AS l_shipdate,
       DATE '1999-01-01' AS l_commitdate,
       DATE '1999-01-02' AS l_receiptdate,
       'NONE' AS l_shipinstruct, 'MAIL' AS l_shipmode, '' AS l_comment
FROM lk
ORDER BY r""", con)
