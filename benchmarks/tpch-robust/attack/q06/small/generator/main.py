# Case "small": a small lineitem table (about 1.5M rows: a recent extract, a test database or a table after a purge)
# holding the shipments of one year, 1995, in no date order, with the discount uniform 0.00..0.10 and the quantity
# uniform 1..50. The work of a call is small, so the fixed costs of a call and the split of the rows into tasks
# decide the time. Every other table is small and only satisfies the keys and foreign keys. Rows are computed
# column-wise in DuckDB from the row number and hashes of the seed.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

ROW_BYTES = 92                        # measured text bytes of one lineitem row (incl. the share of orders)
n = max(data_bytes // ROW_BYTES, 1000)
LINES_PER_ORDER = 64
norders = (n + LINES_PER_ORDER - 1) // LINES_PER_ORDER
SPAN_DAYS = 365                       # 1995-01-01 .. 1995-12-31
NPART, NSUPP, NCUST = 2000, 5, 1000

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")

def h(k):
    # a pseudo-random UBIGINT of row i and stream k
    return f"hash(i, {seed}, {k})"

# Shipdate day uniform in the year, independent of the row position.
lineitem = f"""
SELECT
    (i // {LINES_PER_ORDER} + 1)::BIGINT AS l_orderkey,
    ({h(1)} % {NPART} + 1)::BIGINT AS l_partkey,
    ({h(2)} % {NSUPP} + 1)::BIGINT AS l_suppkey,
    (i % {LINES_PER_ORDER} + 1)::BIGINT AS l_linenumber,
    q::DECIMAL(15,2) AS l_quantity,
    (q * (900 + ({h(3)} % 100000) / 100.0))::DECIMAL(15,2) AS l_extendedprice,
    (({h(5)} % 11) / 100.0)::DECIMAL(15,2) AS l_discount,
    (({h(6)} % 9) / 100.0)::DECIMAL(15,2) AS l_tax,
    'N' AS l_returnflag,
    'O' AS l_linestatus,
    (DATE '1995-01-01' + sd)::DATE AS l_shipdate,
    (DATE '1995-01-01' + sd + 30)::DATE AS l_commitdate,
    (DATE '1995-01-01' + sd + ({h(7)} % 30 + 1)::INTEGER)::DATE AS l_receiptdate,
    'NONE' AS l_shipinstruct,
    'AIR' AS l_shipmode,
    '' AS l_comment
FROM (
    SELECT i, ({h(8)} % 50 + 1)::INTEGER AS q,
           ({h(9)} % {SPAN_DAYS})::INTEGER AS sd
    FROM range({n}) t(i)
) ORDER BY i
"""
gendb_case.write_table(run, "lineitem", lineitem, con)

orders = f"""
SELECT (i + 1)::BIGINT AS o_orderkey, ({h(11)} % {NCUST} + 1)::BIGINT AS o_custkey, 'O' AS o_orderstatus,
       0::DECIMAL(15,2) AS o_totalprice, DATE '1992-01-01' AS o_orderdate, '1-URGENT' AS o_orderpriority,
       'C' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM range({norders}) t(i) ORDER BY i
"""
gendb_case.write_table(run, "orders", orders, con)

gendb_case.write_table(run, "customer", f"""
SELECT (i + 1)::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, (i % 25)::BIGINT AS c_nationkey,
       '' AS c_phone, 0::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
FROM range({NCUST}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "part", f"""
SELECT (i + 1)::BIGINT AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type,
       1::BIGINT AS p_size, 'C' AS p_container, 1::DECIMAL(15,2) AS p_retailprice, '' AS p_comment
FROM range({NPART}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "supplier", f"""
SELECT (i + 1)::BIGINT AS s_suppkey, 'S' AS s_name, '' AS s_address, (i % 25)::BIGINT AS s_nationkey,
       '' AS s_phone, 0::DECIMAL(15,2) AS s_acctbal, '' AS s_comment
FROM range({NSUPP}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "partsupp", f"""
SELECT (i // {NSUPP} + 1)::BIGINT AS ps_partkey, (i % {NSUPP} + 1)::BIGINT AS ps_suppkey, 1::BIGINT AS ps_availqty,
       1::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
FROM range({NPART * NSUPP}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "nation", """
SELECT i::BIGINT AS n_nationkey, 'N' || i AS n_name, (i % 5)::BIGINT AS n_regionkey, '' AS n_comment
FROM range(25) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "region", """
SELECT i::BIGINT AS r_regionkey, 'R' || i AS r_name, '' AS r_comment FROM range(5) t(i) ORDER BY i""", con)
