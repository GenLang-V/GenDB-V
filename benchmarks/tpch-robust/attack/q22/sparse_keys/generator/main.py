# Case "sparse_keys": customer keys are distinct pseudo-random 64-bit values (negative and positive, spread over
# the whole BIGINT range), so the customer rows are in no key order and the keys are far from 0..row count.
# Orders reference the keys (about 2/3 of the customers have orders, as many orders per customer as TPC-H on average,
# orders in random customer order). Phones and balances are TPC-H-like.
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

# about 54 text bytes per customer row and 56 per orders row, 4 orders rows per customer row
n_cust = max(1000, data_bytes // 280)
n_ord = 4 * n_cust
S = seed

# bijection on 64 bits: odd multiplier mod 2^64, shifted into the signed range
KEY = "(((({i})::HUGEINT * 11400714819323198485::HUGEINT + {s}::HUGEINT) % 18446744073709551616::HUGEINT) - 9223372036854775808::HUGEINT)::BIGINT"

def key_of(expr):
    return KEY.format(i=expr, s=S)

cust_sql = f"""
SELECT
  {key_of('i')} AS c_custkey,
  'c' AS c_name,
  '' AS c_address,
  (hash(i, {S}, 1) % 25)::BIGINT AS c_nationkey,
  printf('%d-%03d-%03d-%04d', 10 + (hash(i, {S}, 2) % 25), hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000,
         hash(i, {S}, 5) % 10000) AS c_phone,
  ((hash(i, {S}, 6) % 1099999)::BIGINT - 99999)::DECIMAL(15,2) / 100 AS c_acctbal,
  'S' AS c_mktsegment,
  '' AS c_comment
FROM range({n_cust}) t(i)
"""
# customer index of an order: uniform, skipping every third customer (those never have orders)
ord_sql = f"""
WITH o AS (SELECT j, (hash(j, {S}, 7) % {n_cust})::BIGINT AS r FROM range({n_ord}) t(j))
SELECT
  j + 1 AS o_orderkey,
  {key_of('(CASE WHEN r % 3 = 0 THEN (r + 1) % ' + str(n_cust) + ' ELSE r END)')} AS o_custkey,
  'O' AS o_orderstatus,
  1.00::DECIMAL(15,2) AS o_totalprice,
  DATE '1995-01-01' AS o_orderdate,
  '1' AS o_orderpriority,
  'c' AS o_clerk,
  0::BIGINT AS o_shippriority,
  '' AS o_comment
FROM o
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
