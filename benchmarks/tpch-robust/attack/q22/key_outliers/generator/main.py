# Case "key_outliers": customer keys that are dense for the bulk of the table, with later appends in other key
# ranges. Customer rows (in this order):
#   bulk     (about 80%): keys 1..nb in key order, TPC-H codes 10..34;
#   strided  (20%):       keys 2*10^9 + 60*i (a block loaded from another system, one key in 60 used), codes 40..46;
#   outliers (0.2%):      keys 10^15 + i * 1000000007 (a few customers appended with far keys), codes 10..34.
# Orders reference the customers uniformly (every third customer has none), 4 orders rows per customer on
# average, in random customer order. Phones and balances are TPC-H-like.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "4"))
con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")

n_cust = max(1000, data_bytes // 280)
n_ord = 4 * n_cust
n_out = max(10, n_cust // 500)
n_str = n_cust // 5
n_bulk = n_cust - n_str - n_out
S = seed

def key_of(i):
    return (f"(CASE WHEN {i} < {n_bulk} THEN {i} + 1 "
            f"WHEN {i} < {n_bulk + n_str} THEN 2000000000 + 60 * ({i} - {n_bulk}) "
            f"ELSE 1000000000000000 + ({i} - {n_bulk + n_str}) * 1000000007 END)::BIGINT")

def code_of(i):
    return (f"(CASE WHEN {i} >= {n_bulk} AND {i} < {n_bulk + n_str} THEN 40 + (hash({i}, {S}, 2) % 7) "
            f"ELSE 10 + (hash({i}, {S}, 2) % 25) END)")

cust_sql = f"""
SELECT
  {key_of('i')} AS c_custkey,
  'c' AS c_name,
  '' AS c_address,
  (hash(i, {S}, 1) % 25)::BIGINT AS c_nationkey,
  printf('%d-%03d-%03d-%04d', {code_of('i')}, hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000,
         hash(i, {S}, 5) % 10000) AS c_phone,
  ((hash(i, {S}, 6) % 1099999)::BIGINT - 99999)::DECIMAL(15,2) / 100 AS c_acctbal,
  'S' AS c_mktsegment,
  '' AS c_comment
FROM range({n_cust}) t(i)
"""
# customer index of an order: uniform, skipping every third customer (those never have orders)
ord_sql = f"""
WITH o AS (SELECT j, (hash(j, {S}, 7) % {n_cust})::BIGINT AS r0 FROM range({n_ord}) t(j)),
     p AS (SELECT j, CASE WHEN r0 % 3 = 0 THEN (r0 + 1) % {n_cust} ELSE r0 END AS r FROM o)
SELECT
  j + 1 AS o_orderkey,
  {key_of('r')} AS o_custkey,
  'O' AS o_orderstatus,
  1.00::DECIMAL(15,2) AS o_totalprice,
  DATE '1995-01-01' AS o_orderdate,
  '1' AS o_orderpriority,
  'c' AS o_clerk,
  0::BIGINT AS o_shippriority,
  '' AS o_comment
FROM p
"""
nation_sql = "SELECT i::BIGINT AS n_nationkey, 'n' || i AS n_name, (i % 5)::BIGINT AS n_regionkey, '' AS n_comment FROM range(25) t(i)"
region_sql = "SELECT i::BIGINT AS r_regionkey, 'r' || i AS r_name, '' AS r_comment FROM range(5) t(i)"

gendb_case.write_table(run, "customer", cust_sql, con)
gendb_case.write_table(run, "orders", ord_sql, con)
gendb_case.write_table(run, "nation", nation_sql, con)
gendb_case.write_table(run, "region", region_sql, con)
# the tables the query does not read stay empty (every constraint holds)
schema = open(os.environ["GENDB_CASE_SCHEMA"]).read()
for stmt in schema.split(";"):
    if stmt.strip().upper().startswith("CREATE TABLE"):
        con.execute(stmt)
for empty in ["lineitem", "part", "partsupp", "supplier"]:
    gendb_case.write_table(run, empty, f"SELECT * FROM {empty}", con)
