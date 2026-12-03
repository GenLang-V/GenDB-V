"""Q13 case keys_skew: customer keys with gaps, far from 1, in shuffled row order; orders clustered by o_custkey
(every customer's orders together, in key order) with a power-law number of orders per customer (a few customers
with 10^4..10^5 orders, many with none). Comments are TPC-H-like ASCII word lists."""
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
# rows: orders ~ (ORDERS_FIXED + 49) bytes, customers ~ CUSTOMER_ROW bytes, 5 orders per customer
no = int(size * 0.97 / (ORDERS_FIXED + 49 + CUSTOMER_ROW / 5.0))
nc = no // 5
krange = nc * 4 // 3          # keys drawn from a range with ~25% gaps
na = nc * 2 // 3              # customers with at least one candidate order
base = 1_000_000_000_000
con.execute(f"""CREATE TABLE ck AS
  SELECT {base} + k AS key, row_number() OVER (ORDER BY hash(k, {seed}, 1)) - 1 AS r
  FROM range({krange * 2}) t(k) WHERE hash(k, {seed}, 2) % 4 != 0 QUALIFY r < {nc}""")
gc.write_table(run, "customer", f"""
  SELECT key AS c_custkey, 'Customer#' || key AS c_name, 'addr' || (r % 997) AS c_address,
         (hash(key, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((r % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(key, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM ck ORDER BY hash(key, {seed}, 5)""", con)
# customer rank of each order: floor(na * u^3) (power law), then orders sorted by key
con.execute(f"""CREATE TABLE oc AS
  SELECT i, ck.key AS custkey FROM (
    SELECT i, least({na - 1}, floor({na} * pow(((hash(i, {seed}, 6) % 4503599627370496)::DOUBLE + 0.5) / 4503599627370496.0, 3)))::BIGINT AS r
    FROM range({no}) t(i)) o JOIN ck USING (r)""")
cm = comment_sql("i", seed, 4, 10, words, nw)
gc.write_table(run, "orders", f"""
  SELECT row_number() OVER (ORDER BY custkey, i) AS o_orderkey, custkey AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         {cm} AS o_comment
  FROM oc ORDER BY custkey, i""", con)
small_tables(run, con, gc)
