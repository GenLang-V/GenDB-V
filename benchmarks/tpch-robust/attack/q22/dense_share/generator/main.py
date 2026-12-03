# Case "dense_share": dense customer keys 1..n in key order whose candidates (code hits with a balance above the
# AVG) are a large share of the key range. Phone codes are concentrated: 90% of the customers have one of the codes
# 10..16 (about 12.9% each), the others one of 17..34 (about 0.56% each). Balances are skewed: 80% lie in
# 9000.00..9999.99, 20% in 0.00..99.99, so about 80% of the positive balances exceed their AVG. Orders reference the
# customers uniformly (every third customer has none), 3 per customer on average, in random customer order.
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

n_cust = max(1000, data_bytes // 220)
n_ord = 3 * n_cust
S = seed

def key_of(i):
    return f"({i} + 1)::BIGINT"

def code_of(i):
    return (f"(CASE WHEN hash({i}, {S}, 2) % 1000 < 900 THEN 10 + (hash({i}, {S}, 2) % 1000) % 7 "
            f"ELSE 17 + (hash({i}, {S}, 2) % 1000) % 18 END)")

def bal_of(i):
    return (f"(CASE WHEN hash({i}, {S}, 8) % 100 < 80 THEN 900000 + (hash({i}, {S}, 6) % 100000)::BIGINT "
            f"ELSE (hash({i}, {S}, 6) % 10000)::BIGINT END)::DECIMAL(15,2) / 100")

cust_sql = f"""
SELECT
  {key_of('i')} AS c_custkey,
  'c' AS c_name,
  '' AS c_address,
  (hash(i, {S}, 1) % 25)::BIGINT AS c_nationkey,
  printf('%d-%03d-%03d-%04d', {code_of('i')}, hash(i, {S}, 3) % 1000, hash(i, {S}, 4) % 1000,
         hash(i, {S}, 5) % 10000) AS c_phone,
  {bal_of('i')} AS c_acctbal,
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
