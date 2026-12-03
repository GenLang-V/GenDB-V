"""Q13 case text_shapes: TPC-H-like keys (dense customer keys in order, ~10 orders per customer, o_custkey random)
but o_comment holds UTF-8 text: 2% of the comments end with a non-ASCII word. The bindings use pattern shapes
other than %w1%w2% (an underscore, an anchored prefix)."""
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
uni = "['café', 'über', 'naïve', 'señor', 'façade', 'déjà', 'smörgåsbord', '日本', 'Ελλάδα', 'Zürich']"
no = int(size * 0.97 / (ORDERS_FIXED + 50 + CUSTOMER_ROW / 10.0))
nc = no // 10
gc.write_table(run, "customer", f"""
  SELECT k AS c_custkey, 'Customer#' || k AS c_name, 'addr' || (k % 997) AS c_address,
         (hash(k, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((k % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(k, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM range(1, {nc + 1}) t(k) ORDER BY k""", con)
cm = comment_sql("i", seed, 4, 10, words, nw)
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, 1 + (hash(i, {seed}, 6) % {nc})::BIGINT AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         CASE WHEN hash(i, {seed}, 10) % 50 = 0 THEN {cm} || ' ' || {uni}[1 + (hash(i, {seed}, 11) % 10)::BIGINT]
              ELSE {cm} END AS o_comment
  FROM range({no}) t(i) ORDER BY i""", con)
small_tables(run, con, gc)
