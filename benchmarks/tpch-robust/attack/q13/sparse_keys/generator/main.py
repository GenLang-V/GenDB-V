"""Q13 case sparse_keys: customer keys spread over the whole signed 63-bit range (k * odd mod 2^62, shifted by
-2^61: distinct, negative and positive), customers in key-hash order, ~10 orders per customer with o_custkey drawn
uniformly, orders in orderkey order. Comments are TPC-H-like ASCII word lists."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import duckdb
import gendb_case as gc
from common import words_sql, comment_sql, small_tables, env, ORDERS_FIXED, CUSTOMER_ROW

seed, size, threads = env()
run = gc.Run()
con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
words, nw = words_sql()
no = int(size * 0.97 / (ORDERS_FIXED + 49 + (CUSTOMER_ROW + 10) / 10.0))
nc = no // 10
con.execute(f"""CREATE TABLE ck AS
  SELECT k AS r, ((k::HUGEINT * 6364136223846793005) % 4611686018427387904 - 2305843009213693952)::BIGINT AS key
  FROM range({nc}) t(k)""")
gc.write_table(run, "customer", f"""
  SELECT key AS c_custkey, 'Customer#' || r AS c_name, 'addr' || (r % 997) AS c_address,
         (hash(r, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((r % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(r, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM ck ORDER BY hash(r, {seed}, 5)""", con)
cm = comment_sql("i", seed, 4, 10, words, nw)
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, ck.key AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         {cm} AS o_comment
  FROM (SELECT i, (hash(i, {seed}, 6) % {nc})::BIGINT AS r FROM range({no}) t(i)) o JOIN ck USING (r)
  ORDER BY i""", con)
small_tables(run, con, gc)
