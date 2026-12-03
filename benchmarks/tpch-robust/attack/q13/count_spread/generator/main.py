"""Q13 case count_spread: every order count 1..P-1 is some customer's count (customer v has exactly v orders,
P about sqrt(1.7 * orders)), so the answer has about P rows; those customers have the adjacent keys 1..P-1 and hold
85% of the orders; the other customers (keys P..nc) share the rest at random. Orders rows in hashed order,
customers shuffled, short ASCII comments; rare-pattern bindings, so c_count is about the fan-out."""
import os, sys, math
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
no = int(size * 0.97 / (ORDERS_FIXED + 30 + CUSTOMER_ROW / 10.0))
nc = max(no // 10, 1000)
P = int(math.isqrt(int(1.7 * no)))
T = P * (P - 1) // 2
gc.write_table(run, "customer", f"""
  SELECT k AS c_custkey, 'Customer#' || k AS c_name, 'addr' || (k % 997) AS c_address,
         (hash(k, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((k % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(k, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM range(1, {nc + 1}) t(k) ORDER BY hash(k, {seed}, 5)""", con)
cm = comment_sql("i", seed, 2, 6, words, nw)
# customer of order i: v for T_v <= i < T_{v+1} (T_v = v(v-1)/2), then random among keys P..nc
cust = f"""CASE WHEN i < {T} THEN
              (CASE WHEN ((f + 1) * f) // 2 <= i THEN f + 1 ELSE f END)
            ELSE {P} + (hash(i, {seed}, 6) % {nc - P + 1})::BIGINT END"""
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, {cust} AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         {cm} AS o_comment
  FROM (SELECT i, floor((1 + sqrt(1 + 8 * i::DOUBLE)) / 2)::BIGINT - 1 AS f FROM range({no}) t(i))
  ORDER BY hash(i, {seed}, 12)""", con)
small_tables(run, con, gc)
