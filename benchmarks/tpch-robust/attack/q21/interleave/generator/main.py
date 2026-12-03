"""Q21 case generator: TPC-H-shaped tables whose layout and key freedoms come from generator/config.json.

Every random choice is hash(<row ids>, <salt>, seed) in DuckDB, so the same seed and size give the same data.
config.json:
  shuffle_lineitem  lineitem rows in random order (else in l_orderkey, l_linenumber order)
  shuffle_orders    orders rows in random order
  order_key_mode    "spaced" (key = 8*i + 1), "sparse" (key = i * 2^20 + random below 2^20) or "collide"
                    (key = INV * (i + 1) mod 2^64 as a signed 64-bit value, INV the inverse of the odd constant
                    0x9E3779B97F4A7C15: key * 0x9E3779B97F4A7C15 = i + 1, so a multiplicative hash with that constant
                    sends every key to the bottom of its range)
  supp_key_mode     "dense" (1..ns in row order), "sparse" (s * 2^32 + random below 2^32, rows shuffled) or "collide"
                    (INV * s mod 2^64, rows in s order)
  name_mode         "dbgen" (Supplier#<9 digits of key>) or "free" (acme <n> ltd, n drawn from 0.7 * ns values: about half of the names are shared)
  nation_key_mode   "small" (0..24) or "wide" (5000 + 7919 * i)
  big_nation_pct    percent of suppliers in nation row 0 (the rest uniform over the 25 nations)
  long_order_pct    percent of orders with 40..199 lines (else 1..7 lines)
  chunk_orders      (optional) lineitem in parts: orders id i in part i // chunk_orders, each part in key order,
                    the parts in random order (a table loaded in parts by parallel loaders)
  chunk_orders_too  (optional) orders rows in the same parts and the same part order as lineitem
  append_every      (optional) E: the orders with id i % E == E - 1 form a second load appended after all other
                    rows (lineitem and orders); each load is in key order, so the two sorted segments interleave
                    finely (a batch of orders whose keys fill gaps of the existing key space, appended later)
"""
import json
import os

import duckdb

HERE = os.path.dirname(os.path.abspath(__file__))
cfg = json.load(open(os.path.join(HERE, "config.json")))
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
out = os.environ["GENDB_CASE_OUT"]

try:
    import gendb_case
    run = gendb_case.Run()
except ImportError:  # local test run
    gendb_case = None
    run = None

# about 118 bytes of text per lineitem row (with its share of orders, partsupp, ...)
lp = cfg["long_order_pct"]
avg_lines = (1.0 - lp / 100.0) * 4.0 + lp / 100.0 * 119.5
n_li = max(20000, data_bytes // 118)
n_o = max(5000, int(n_li / avg_lines))
n_s = max(200, n_o // 150)
n_p = max(1000, n_s * 10)
n_c = max(1000, n_o // 10)
S = seed

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")


def write(table, sql):
    if gendb_case is not None:
        gendb_case.write_table(run, table, sql, con)
    else:
        con.execute(f"COPY ({sql}) TO '{os.path.join(out, table + '.parquet')}' (FORMAT parquet)")


INV = 17428512612931826493


def collide(j):
    """INV * j mod 2^64 as a signed BIGINT (distinct for distinct j: INV is odd)."""
    return (f"(CASE WHEN ({INV}::HUGEINT * ({j})) % 18446744073709551616::HUGEINT >= 9223372036854775808::HUGEINT "
            f"THEN ({INV}::HUGEINT * ({j})) % 18446744073709551616::HUGEINT - 18446744073709551616::HUGEINT "
            f"ELSE ({INV}::HUGEINT * ({j})) % 18446744073709551616::HUGEINT END)::BIGINT")


def r(*a):
    """A random UBIGINT of the given ids, a salt and the seed."""
    return "hash(" + ", ".join(str(x) for x in a) + f", {S})"


names = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA",
         "INDONESIA", "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA",
         "ROMANIA", "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
regions = [0, 1, 1, 1, 4, 0, 3, 3, 2, 2, 4, 4, 2, 4, 0, 0, 0, 1, 2, 3, 4, 2, 3, 3, 1]
wide = cfg["nation_key_mode"] == "wide"
nk = [(5000 + 7919 * i) if wide else i for i in range(25)]
con.execute("CREATE TABLE nation AS SELECT * FROM (VALUES " + ", ".join(
    f"({nk[i]}::BIGINT, '{names[i]}', {regions[i]}::BIGINT, '')" for i in range(25))
    + ") t(n_nationkey, n_name, n_regionkey, n_comment)")
con.execute("CREATE TABLE region AS SELECT * FROM (VALUES (0::BIGINT,'AFRICA',''),(1,'AMERICA',''),(2,'ASIA',''),"
            "(3,'EUROPE',''),(4,'MIDDLE EAST','')) t(r_regionkey, r_name, r_comment)")
write("nation", "SELECT * FROM nation")
write("region", "SELECT * FROM region")
nk_list = "([" + ", ".join(str(x) + "::BIGINT" for x in nk) + "])"

# suppliers: id s in 1..n_s, key by mode, nation row 0 for big_nation_pct percent, else uniform
big = cfg["big_nation_pct"]
if cfg["supp_key_mode"] == "dense":
    skey = "s"
    s_order = "s"
elif cfg["supp_key_mode"] == "collide":
    skey = collide("s")
    s_order = "s"
else:
    skey = f"(s * 4294967296 + ({r('s', 11)} % 4294967296))::BIGINT"
    s_order = r("s", 12)
if cfg["name_mode"] == "dbgen":
    sname = f"'Supplier#' || lpad({skey}::VARCHAR, 20, '0')"
else:
    sname = f"'acme ' || ({r('s', 13)} % {max(1, int(n_s * 0.7))})::VARCHAR || ' ltd'"
con.execute(f"""CREATE TABLE supp AS SELECT s, {skey} AS sk,
  {nk_list}[1 + (CASE WHEN {r('s', 14)} % 100 < {big} THEN 0 ELSE {r('s', 15)} % 25 END)::INT] AS snk,
  {sname} AS sname
  FROM range(1, {n_s} + 1) t(s)""")
write("supplier", f"""SELECT sk AS s_suppkey, sname AS s_name, '' AS s_address, snk AS s_nationkey,
  '10-100' AS s_phone, ((s % 1000) / 10.0)::DECIMAL(15,2) AS s_acctbal, '' AS s_comment FROM supp ORDER BY {s_order}""")

# part and partsupp: supplier s supplies parts 1 + (4s + j) % n_p, j in 0..3
write("part", f"""SELECT p AS p_partkey, 'p' AS p_name, 'M1' AS p_mfgr, 'B1' AS p_brand, 'T' AS p_type, 1::BIGINT AS p_size,
  'C' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment FROM range(1, {n_p} + 1) t(p)""")
write("partsupp", f"""SELECT (1 + (4 * s + j) % {n_p})::BIGINT AS ps_partkey, sk AS ps_suppkey, 10::BIGINT AS ps_availqty,
  1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment FROM supp, range(4) t(j)""")
write("customer", f"""SELECT c AS c_custkey, 'c' AS c_name, '' AS c_address, {nk_list}[1 + (c % 25)::INT] AS c_nationkey,
  '1' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, 'B' AS c_mktsegment, '' AS c_comment FROM range(1, {n_c} + 1) t(c)""")

# orders: id i, key by mode, number of lines, status F for about 49%
if cfg["order_key_mode"] == "spaced":
    okey = "(8 * i + 1)::BIGINT"
elif cfg["order_key_mode"] == "collide":
    okey = collide("i + 1")
else:
    okey = f"(i * 1048576 + ({r('i', 21)} % 1048576))::BIGINT"
con.execute(f"""CREATE TABLE ord AS SELECT i, {okey} AS ok,
  (CASE WHEN {r('i', 22)} % 1000 < {int(lp * 10)} THEN 40 + {r('i', 23)} % 160 ELSE 1 + {r('i', 24)} % 7 END)::BIGINT AS nl,
  (CASE WHEN {r('i', 25)} % 100 < 49 THEN 'F' WHEN {r('i', 25)} % 100 < 97 THEN 'O' ELSE 'P' END) AS st,
  (DATE '1992-01-01' + ({r('i', 26)} % 2400)::INT) AS od
  FROM range(0, {n_o}) t(i)""")
CH = cfg.get("chunk_orders", 0)
AE = cfg.get("append_every", 0)
if AE:
    o_order = f"(i % {AE} = {AE - 1}), i"
elif CH and cfg.get("chunk_orders_too"):
    o_order = f"{r(f'i // {CH}', 37)}, i"
else:
    o_order = r("i", 27) if cfg["shuffle_orders"] else "i"
write("orders", f"""SELECT ok AS o_orderkey, (1 + {r('i', 28)} % {n_c})::BIGINT AS o_custkey, st AS o_orderstatus,
  (({r('i', 29)} % 50000000) / 100.0)::DECIMAL(15,2) AS o_totalprice, od AS o_orderdate, '1-URGENT' AS o_orderpriority,
  'Clerk#1' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment FROM ord ORDER BY {o_order}""")

# lineitem: line ln of order i; supplier id and part slot at random; late (receipt > commit) for about half
if AE:
    li_order = f"(l.i % {AE} = {AE - 1}), l.ok, l.ln"
elif CH:
    li_order = f"{r(f'l.i // {CH}', 37)}, l.ok, l.ln"
else:
    li_order = r("l.i", "l.ln", 31) if cfg["shuffle_lineitem"] else "l.ok, l.ln"
write("lineitem", f"""WITH l AS (SELECT o.i, o.ok, o.od, g.ln,
    1 + {r('o.i', 'g.ln', 32)} % {n_s} AS s, {r('o.i', 'g.ln', 33)} % 4 AS j,
    ({r('o.i', 'g.ln', 34)} % 61)::INT AS c, ({r('o.i', 'g.ln', 35)} % 30)::INT AS sh
  FROM ord o, LATERAL (SELECT unnest(range(1, o.nl + 1)) AS ln) g)
  SELECT l.ok AS l_orderkey, (1 + (4 * l.s + l.j) % {n_p})::BIGINT AS l_partkey, supp.sk AS l_suppkey,
    l.ln::BIGINT AS l_linenumber, (1 + l.ln % 50)::DECIMAL(15,2) AS l_quantity,
    (100 + (l.i % 9000))::DECIMAL(15,2) AS l_extendedprice, 0.05::DECIMAL(15,2) AS l_discount, 0.01::DECIMAL(15,2) AS l_tax,
    'N' AS l_returnflag, 'O' AS l_linestatus, l.od + l.sh AS l_shipdate, l.od + 30 + (l.c % 31) AS l_commitdate,
    l.od + l.sh + l.c AS l_receiptdate, 'NONE' AS l_shipinstruct, 'MAIL' AS l_shipmode, '' AS l_comment
  FROM l JOIN supp ON supp.s = l.s ORDER BY {li_order}""")
print(json.dumps({"lineitem_rows_planned": n_li, "orders": n_o, "suppliers": n_s}))
