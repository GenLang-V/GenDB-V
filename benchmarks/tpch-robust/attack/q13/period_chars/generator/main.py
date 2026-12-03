"""Q13 case period_chars (from text_period): TPC-H-like keys (dense customer keys in order, ~10 orders per customer, o_custkey random)
and comments of about the same length everywhere (~430 bytes), but the last 1/16 of the orders rows hold a long run
of one repeated byte ('=' separator lines of 250-350 bytes) between ordinary words; half of them follow the run with 'x' and a
non-ASCII word, the others with words and a later 'x'. The character-level LIKE (patterns with '_', and non-ASCII
rows that hold the literals) restarts at each start position. Patterns whose literal is a
longer run of that byte (or such a run followed by another byte) occur nowhere, yet every start position inside a
run agrees with the literal for up to the rest of the run: a matcher that restarts the comparison one byte later
after a partial match does (run length)^2 / 2 byte comparisons per row; a linear search does run length."""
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
no = int(size * 0.97 / (ORDERS_FIXED + 435 + CUSTOMER_ROW / 10.0))
nc = no // 10
heavy0 = no - no // 16
gc.write_table(run, "customer", f"""
  SELECT k AS c_custkey, 'Customer#' || k AS c_name, 'addr' || (k % 997) AS c_address,
         (hash(k, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((k % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(k, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM range(1, {nc + 1}) t(k) ORDER BY k""", con)
light = comment_sql("i", seed, 50, 70, words, nw)
pre = comment_sql("i", seed, 8, 12, words, nw, salt=2000)
post = comment_sql("i", seed, 8, 12, words, nw, salt=3000)
run_len = f"(250 + hash(i, {seed}, 11) % 101)::BIGINT"
# half of the run rows: the run is followed directly by 'x' and a non-ASCII word (the byte scan finds the literal,
# the row is confirmed by characters); the other half: a space, then words and a later 'x'
tail = f"CASE WHEN hash(i, {seed}, 12) % 2 = 0 THEN 'x café ' ELSE ' end x ' END"
heavy = f"concat({pre}, ' ', repeat('=', {run_len}), {tail}, {post})"
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, 1 + (hash(i, {seed}, 6) % {nc})::BIGINT AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         CASE WHEN i < {heavy0} THEN {light} ELSE {heavy} END AS o_comment
  FROM range({no}) t(i) ORDER BY i""", con)
small_tables(run, con, gc)
