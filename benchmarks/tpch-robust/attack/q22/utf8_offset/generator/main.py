# Case "utf8_offset": customer keys are dense but start at 10^15 and the customer rows hold them in a permuted
# order (a fixed affine permutation of 0..n). Most phones start with two multibyte UTF-8 characters (full-width
# or Devanagari digits); some are TPC-H-like ASCII, some have one character, some are empty. Orders reference
# the keys (about 2/3 of the customers have orders, orders in random customer order).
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

# about 60 text bytes per customer row and 56 per orders row, 4 orders rows per customer row
n_cust = max(1000, data_bytes // 285)
if n_cust % 1000003 == 0:
    n_cust += 1
n_ord = 4 * n_cust
S = seed

def key_of(expr):
    return f"(1000000000000000 + ((({expr})::HUGEINT * 1000003 + {S}) % {n_cust}))::BIGINT"

# the country code: two full-width digits (60%), two Devanagari digits (20%), two ASCII digits (10%),
# one character (5%: '7' or 'é'), nothing (5%)
cust_sql = f"""
WITH c AS (
  SELECT i, hash(i, {S}, 2) % 100 AS kind, 1 + hash(i, {S}, 8) % 3 AS d0, hash(i, {S}, 9) % 10 AS d1 FROM range({n_cust}) t(i))
SELECT
  {key_of('i')} AS c_custkey,
  'c' AS c_name,
  '' AS c_address,
  (hash(i, {S}, 1) % 25)::BIGINT AS c_nationkey,
  CASE
    WHEN kind < 60 THEN chr((65296 + d0)::INTEGER) || chr((65296 + d1)::INTEGER) || printf('-%03d-%03d-%04d',
         hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000, hash(i, {S}, 5) % 10000)
    WHEN kind < 80 THEN chr((2406 + d0)::INTEGER) || chr((2406 + d1)::INTEGER) || printf('-%03d-%03d-%04d',
         hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000, hash(i, {S}, 5) % 10000)
    WHEN kind < 90 THEN printf('%d%d-%03d-%03d-%04d', d0, d1, hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000,
         hash(i, {S}, 5) % 10000)
    WHEN kind < 95 THEN CASE WHEN d1 < 5 THEN '7' ELSE 'é' END
    ELSE ''
  END AS c_phone,
  ((hash(i, {S}, 6) % 1099999)::BIGINT - 99999)::DECIMAL(15,2) / 100 AS c_acctbal,
  'S' AS c_mktsegment,
  '' AS c_comment
FROM c
"""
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
