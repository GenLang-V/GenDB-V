# Case "batches": lineitem appended in load batches of varying length (geometric, mean ~3000 lines), each batch
# shipped on one day (60% of batches in 1995, the rest uniform 1992-1998) and half of the batches under one promotion
# discount (0.05 on every line of the batch; other batches uniform 0.00..0.10 per line). So along the table the rows
# that pass the shipdate test, and among them those that pass the discount test, come in runs of all or none whose
# lengths are near the block length of the code. Every other table is small and only satisfies the keys and foreign
# keys. Rows are computed column-wise in DuckDB from the row number, the batch number and hashes of the seed.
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
BATCH_START = 3000                     # a line starts a new batch with probability 1/BATCH_START
NPART, NSUPP, NCUST = 2000, 5, 1000

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")

def h(k):
    # a pseudo-random UBIGINT of row i and stream k
    return f"hash(i, {seed}, {k})"

def hb(k):
    # a pseudo-random UBIGINT of batch b and stream k
    return f"hash(b, {seed}, {k})"

# Batch number of row i: the count of batch starts up to i.
con.execute(f"""
CREATE TABLE rows AS
SELECT i, SUM(CASE WHEN {h(20)} % {BATCH_START} = 0 THEN 1 ELSE 0 END) OVER (ORDER BY i ROWS UNBOUNDED PRECEDING)::BIGINT AS b
FROM range({n}) t(i)
""")
lineitem = f"""
SELECT
    (i // {LINES_PER_ORDER} + 1)::BIGINT AS l_orderkey,
    ({h(1)} % {NPART} + 1)::BIGINT AS l_partkey,
    ({h(2)} % {NSUPP} + 1)::BIGINT AS l_suppkey,
    (i % {LINES_PER_ORDER} + 1)::BIGINT AS l_linenumber,
    q::DECIMAL(15,2) AS l_quantity,
    (q * (900 + ({h(3)} % 100000) / 100.0))::DECIMAL(15,2) AS l_extendedprice,
    (CASE WHEN {hb(4)} % 2 = 0 THEN 0.05 ELSE ({h(5)} % 11) / 100.0 END)::DECIMAL(15,2) AS l_discount,
    (({h(6)} % 9) / 100.0)::DECIMAL(15,2) AS l_tax,
    'N' AS l_returnflag,
    'O' AS l_linestatus,
    (DATE '1992-01-01' + sd)::DATE AS l_shipdate,
    (DATE '1992-01-01' + sd + 30)::DATE AS l_commitdate,
    (DATE '1992-01-01' + sd + ({h(7)} % 30 + 1)::INTEGER)::DATE AS l_receiptdate,
    'NONE' AS l_shipinstruct,
    'AIR' AS l_shipmode,
    '' AS l_comment
FROM (
    SELECT i, b, ({h(8)} % 50 + 1)::INTEGER AS q,
           (CASE WHEN {hb(9)} % 10 < 6 THEN 1096 + {hb(10)} % 365 ELSE {hb(10)} % 2557 END)::INTEGER AS sd
    FROM rows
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
