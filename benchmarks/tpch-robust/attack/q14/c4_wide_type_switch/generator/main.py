# Q14 case generator: wide p_type texts (100..499 bytes, the type word first), part keys dense-with-gaps and
# shuffled (not positional), lineitem in random row order with ship months sized against the part table:
# a hot month of np/2 rows, a month just above np/16 rows, one just below np/16, and plain months of ~np/45.
# One order / customer / supplier / nation / region, so the size goes to lineitem and part.
# Every column is computed in bulk by DuckDB from hash(row, seed).
import os
import duckdb
import gendb_case

LINE_BYTES = 92              # text bytes of one lineitem row (estimate)
PART_BYTES = 335             # text bytes of one part row (p_type ~ 320) + its partsupp row (estimate)
LINE_PER_PART = 2.5          # lineitem rows per part row

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "4"))
np_ = max(1000, int(size / (PART_BYTES + LINE_BYTES * LINE_PER_PART)))
nl = int(np_ * LINE_PER_PART)

# rows of the special months (each also gets its share of the plain rows, ~nl_plain / 83)
n_hot = np_ // 2                                     # 1995-09: eager by far
n_plain = nl - n_hot
per_month = n_plain * 30.4 / 2526
n_above = max(0, int(np_ / 16 * 1.12 - per_month))   # 1994-11: just above np/16 window rows
n_below = max(0, int(np_ / 16 * 0.88 - per_month))   # 1996-03: just below np/16 window rows
n_plain = nl - n_hot - n_above - n_below

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

KEY = "(7000000000 + ({j}) + ({j}) // 2)::BIGINT"

TYPES = """['STANDARD','SMALL','MEDIUM','LARGE','ECONOMY','PROMO'][1 + (h % 6)::INT] || ' ' ||
   ['ANODIZED','BURNISHED','PLATED','POLISHED','BRUSHED'][1 + ((h >> 8) % 5)::INT] || ' ' ||
   ['TIN','NICKEL','BRASS','STEEL','COPPER'][1 + ((h >> 16) % 5)::INT] || ' ' ||
   repeat(chr(97 + ((h >> 24) % 26)::INT), (100 + (h >> 32) % 400)::INT)"""

part_sql = f"""
SELECT {KEY.format(j='j')} AS p_partkey, 'p' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
       {TYPES} AS p_type, 1::BIGINT AS p_size, 'C' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice,
       '' AS p_comment
FROM (SELECT range AS j, hash(range, {seed}, 7) AS h FROM range({np_}))
ORDER BY hash(j, {seed}, 9), j
"""
partsupp_sql = f"""
SELECT {KEY.format(j='range')} AS ps_partkey, 1::BIGINT AS ps_suppkey, 1::BIGINT AS ps_availqty,
       1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
FROM range({np_})
"""
a1 = n_hot
a2 = a1 + n_above
a3 = a2 + n_below
SD = f"""CASE WHEN i < {a1} THEN DATE '1995-09-01' + (h2 % 30)::INT
              WHEN i < {a2} THEN DATE '1994-11-01' + (h2 % 30)::INT
              WHEN i < {a3} THEN DATE '1996-03-01' + (h2 % 31)::INT
              ELSE DATE '1992-01-02' + (h2 % 2526)::INT END"""
lineitem_sql = f"""
SELECT 1::BIGINT AS l_orderkey, {KEY.format(j=f'(h1 % {np_})')} AS l_partkey, 1::BIGINT AS l_suppkey,
       (i + 1)::BIGINT AS l_linenumber, 1.00::DECIMAL(15,2) AS l_quantity,
       ((90005 + (h3 % 10404846))::DECIMAL(15,0) * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS l_extendedprice,
       (((h3 >> 40) % 11)::DECIMAL(15,0) * 0.01::DECIMAL(3,2))::DECIMAL(15,2) AS l_discount,
       0.00::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag, 'O' AS l_linestatus,
       sd AS l_shipdate, sd AS l_commitdate, sd + 1 AS l_receiptdate, '' AS l_shipinstruct, '' AS l_shipmode,
       '' AS l_comment
FROM (SELECT i, h1, h3, {SD} AS sd, hs
      FROM (SELECT range AS i, hash(range, {seed}, 1) AS h1, hash(range, {seed}, 2) AS h2,
                   hash(range, {seed}, 3) AS h3, hash(range, {seed}, 4) AS hs
            FROM range({nl})))
ORDER BY hs, i
"""

gendb_case.write_table(run, "region", "SELECT 0::BIGINT AS r_regionkey, 'R' AS r_name, '' AS r_comment", con)
gendb_case.write_table(run, "nation", "SELECT 0::BIGINT AS n_nationkey, 'N' AS n_name, 0::BIGINT AS n_regionkey, '' AS n_comment", con)
gendb_case.write_table(run, "supplier", "SELECT 1::BIGINT AS s_suppkey, 'S' AS s_name, '' AS s_address, 0::BIGINT AS s_nationkey, '' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment", con)
gendb_case.write_table(run, "customer", "SELECT 1::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, 0::BIGINT AS c_nationkey, '' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment", con)
gendb_case.write_table(run, "orders", "SELECT 1::BIGINT AS o_orderkey, 1::BIGINT AS o_custkey, 'O' AS o_orderstatus, 0.00::DECIMAL(15,2) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment", con)
gendb_case.write_table(run, "part", part_sql, con)
gendb_case.write_table(run, "partsupp", partsupp_sql, con)
gendb_case.write_table(run, "lineitem", lineitem_sql, con)
