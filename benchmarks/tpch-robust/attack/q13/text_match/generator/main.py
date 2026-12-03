"""Q13 case text_match: patterns that most rows hold. Half of the comments carry one non-ASCII word (at a random
word position), comments are 3 to 30 words. Bindings: %e_s% (an underscore: only a filter of required literals,
nearly every row holds 'e' and 's'), %e%s% (segments that nearly every row holds, half the rows non-ASCII) and %é%
(a non-ASCII literal only: no byte filter at all). Customer keys are dense, customers shuffled; o_custkey random."""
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
         'crème', 'brûlée', 'piñata', 'Ångström', 'résumé', 'jalapeño', 'Straße', 'Москва', 'ünique', 'élan',
         'fiancée', 'mañana', 'Øresund', 'Kraków']
uni = "[" + ", ".join("'" + w + "'" for w in uni_l) + "]"
words, nw = words_sql()
no = int(size * 0.97 / (ORDERS_FIXED + 108 + CUSTOMER_ROW / 10.0))
nc = no // 10
gc.write_table(run, "customer", f"""
  SELECT k AS c_custkey, 'Customer#' || k AS c_name, 'addr' || (k % 997) AS c_address,
         (hash(k, {seed}, 3) % 25)::BIGINT AS c_nationkey, '11-111-111-' || lpad((k % 10000)::VARCHAR, 4, '0') AS c_phone,
         ((hash(k, {seed}, 4) % 1000000)::BIGINT / 100.0 - 999.99)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
         'c' AS c_comment
  FROM range(1, {nc + 1}) t(k) ORDER BY hash(k, {seed}, 5)""", con)
cm1 = comment_sql("i", seed, 1, 15, words, nw)
cm2 = comment_sql("i", seed, 2, 15, words, nw, salt=40)
u = f"{uni}[1 + (hash(i, {seed}, 11) % {len(uni_l)})::BIGINT]"
gc.write_table(run, "orders", f"""
  SELECT 4 * i + 1 AS o_orderkey, 1 + (hash(i, {seed}, 6) % {nc})::BIGINT AS o_custkey,
         CASE hash(i, {seed}, 7) % 3 WHEN 0 THEN 'F' WHEN 1 THEN 'O' ELSE 'P' END AS o_orderstatus,
         ((hash(i, {seed}, 8) % 50000000)::BIGINT / 100.0 + 900)::DECIMAL(15,2) AS o_totalprice,
         DATE '1992-01-01' + (hash(i, {seed}, 9) % 2400)::INTEGER AS o_orderdate,
         '1-URGENT' AS o_orderpriority, 'Clerk#000000001' AS o_clerk, 0::BIGINT AS o_shippriority,
         CASE WHEN hash(i, {seed}, 10) % 2 = 0 THEN {cm1} || ' ' || {u} || ' ' || {cm2} ELSE {cm1} || ' ' || {cm2} END AS o_comment
  FROM range({no}) t(i) ORDER BY i""", con)
small_tables(run, con, gc)
