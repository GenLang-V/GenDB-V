"""Q13 case cost_cluster: TPC-H-like keys (dense customer keys in order, ~10 orders per customer, o_custkey random),
but the cost of the LIKE is not spread evenly over the rows: the first 15/16 of the orders rows hold short ASCII
comments (1-4 words), the last 1/16 hold long comments (120-200 words, ~1.2 KB) with about one non-ASCII word in
eight, so that the pattern's literals occur in most of them and their rows are matched by characters. The work of
the query lies in one contiguous part of the table."""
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
uni_l = ['café', 'über', 'naïve', 'señor', 'façade', 'déjà', 'smörgåsbord', '日本', 'Ελλάδα', 'Zürich',
         'crème', 'brûlée', 'piñata', 'Ångström', 'résumé', 'jalapeño', 'Straße', 'Москва', 'ünique', 'élan']
words, nw = words_sql(extra=uni_l)
# average text bytes per row: 70 fixed + light 1/16 * 1.2 KB + 15/16 * ~20 B
no = int(size * 0.97 / (ORDERS_FIXED + 1250 / 16.0 + 20 + CUSTOMER_ROW / 10.0))
nc = no // 10
heavy0 = no - no // 16
gc.write_table(run, "customer", f"""
  SELECT k AS c_custkey, 'Customer#' || k AS c_name, 'addr' || (k % 997) AS c_address,
         (hash(k, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((k % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(k, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM range(1, {nc + 1}) t(k) ORDER BY k""", con)
ascii_words, anw = words_sql()
light = comment_sql("i", seed, 1, 4, ascii_words, anw)
heavy = comment_sql("i", seed, 120, 200, words, nw, salt=1000)
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, 1 + (hash(i, {seed}, 6) % {nc})::BIGINT AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         CASE WHEN i < {heavy0} THEN {light} ELSE {heavy} END AS o_comment
  FROM range({no}) t(i) ORDER BY i""", con)
small_tables(run, con, gc)
