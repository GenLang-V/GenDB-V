"""Q18 case generator "hashkeys": order keys chosen against fixed multiplicative hashes.

Half of the order keys are j * inv(0xD6E8FEB86659FD93) mod 2^64 and half are j * inv(0x9E3779B97F4A7C15) mod 2^64
(j = 1, 2, ..; as signed bigints). Both are ordinary distinct bigint keys, but under a hash h(k) = hi(k * C) with
one of those multipliers C, every key of a half falls in the same bucket. lineitem is stored in ascending order-key
runs, orders and customer rows in pseudo-random order. Everything is produced by DuckDB SQL in bulk.
"""
import os
import duckdb
import gendb_case

VARIANT = "hashkeys"
BYTES_PER_ORDER = 530

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
n_ord = max(1000, size // BYTES_PER_ORDER)
n_cust = max(100, n_ord // 10)
n_part = 20000
n_supp = 1000

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")
S = seed

def h(expr, salt):
    return f"hash({expr}, {S}, {salt})"

# order keys: a bijection of i onto [-2^60, 2^60) (multiplication modulo the prime 2^61-1), or sparse ascending
P61 = 2305843009213693951
BINV = 14982988110149298331
PINV = 17428512612931826493
raw = f"((((i // 2) + 1)::HUGEINT * (CASE WHEN i % 2 = 0 THEN {BINV} ELSE {PINV} END)::HUGEINT) % 18446744073709551616)"
okey = f"(CASE WHEN {raw} >= 9223372036854775808 THEN {raw} - 18446744073709551616 ELSE {raw} END)::BIGINT"
ckey = f"((c::HUGEINT * 6364136223846793005 + 11) % {P61})::BIGINT"

con.execute(f"""
CREATE TABLE cust AS
SELECT c, {ckey} AS c_custkey FROM range({n_cust}) t(c)
""")
con.execute(f"""
CREATE TABLE ord AS
SELECT i, {okey} AS o_orderkey,
       (({h('i', 2)} % {n_cust}))::BIGINT AS cidx,
       CASE WHEN {h('i', 3)} % 1000 = 0 THEN 8 + ({h('i', 4)} % 300)::INT ELSE 1 + ({h('i', 5)} % 7)::INT END AS nlines,
       (({h('i', 6)} % 50000000) + 90000)::BIGINT AS price_c,
       (DATE '1992-01-01' + (({h('i', 7)} % 2400))::INT) AS o_orderdate
FROM range({n_ord}) t(i)
""")
con.execute("CREATE TABLE ordc AS SELECT o.*, c.c_custkey AS o_custkey FROM ord o JOIN cust c ON c.c = o.cidx")

region = "SELECT r::INT AS r_regionkey, 'REGION' || r AS r_name, 'c' AS r_comment FROM range(5) t(r)"
nation = "SELECT n::INT AS n_nationkey, 'NATION' || n AS n_name, (n % 5)::INT AS n_regionkey, 'c' AS n_comment FROM range(25) t(n)"
supplier = f"""SELECT (s + 1)::INT AS s_suppkey, 'Supplier#' || s AS s_name, 'addr' AS s_address, (s % 25)::INT AS s_nationkey,
  '10-100-100-1000' AS s_phone, (s % 1000)::DECIMAL(15,2) AS s_acctbal, 'c' AS s_comment FROM range({n_supp}) t(s)"""
part = f"""SELECT (p + 1)::INT AS p_partkey, 'part' || p AS p_name, 'Manufacturer#1' AS p_mfgr, 'Brand#11' AS p_brand,
  'STANDARD TIN' AS p_type, (1 + p % 50)::INT AS p_size, 'SM BOX' AS p_container, (900 + p % 1000)::DECIMAL(15,2) AS p_retailprice,
  'c' AS p_comment FROM range({n_part}) t(p)"""
partsupp = f"""SELECT (p + 1)::INT AS ps_partkey, ((p + j * 250) % {n_supp} + 1)::INT AS ps_suppkey, (1 + p % 9999)::INT AS ps_availqty,
  (1 + p % 1000)::DECIMAL(15,2) AS ps_supplycost, 'c' AS ps_comment FROM range({n_part}) t(p), range(4) u(j)"""

if VARIANT == "shuffled":
    cust_order = f"ORDER BY {h('c', 20)}"
    ord_order = f"ORDER BY {h('i', 21)}"
elif VARIANT == "appended":
    cust_order = f"ORDER BY {h('c', 20)}"
    ord_order = "ORDER BY price_c, i"
else:
    cust_order = f"ORDER BY {h('c', 20)}"
    ord_order = f"ORDER BY {h('i', 21)}"

customer = f"""SELECT c_custkey, 'Customer#' || lpad(c::VARCHAR, 9, '0') AS c_name, 'a' AS c_address, (c % 25)::INT AS c_nationkey,
  '10-100-100-1000' AS c_phone, ((c % 10000) - 999)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment, 'c' AS c_comment
  FROM cust {cust_order}"""
orders = f"""SELECT o_orderkey, o_custkey, 'O' AS o_orderstatus, (price_c / 100.0)::DECIMAL(15,2) AS o_totalprice, o_orderdate,
  '1-URGENT' AS o_orderpriority, 'Clerk#1' AS o_clerk, 0::INT AS o_shippriority, 'c' AS o_comment FROM ordc {ord_order}"""

con.execute(f"""
CREATE TABLE li AS
SELECT i, o_orderkey, o_orderdate, j FROM (SELECT i, o_orderkey, o_orderdate, unnest(range(nlines)) AS j FROM ord)
""")
late = f"(({h('i * 512 + j', 30)}) % 50 = 0)"
if VARIANT == "shuffled":
    li_order = f"ORDER BY {h('i * 512 + j', 31)}"
elif VARIANT == "appended":
    li_order = f"ORDER BY {late}, i, j"
else:
    li_order = "ORDER BY o_orderkey, j"
lineitem = f"""SELECT o_orderkey AS l_orderkey, (p + 1)::INT AS l_partkey, ((p + (k * 250)) % {n_supp} + 1)::INT AS l_suppkey,
  (j + 1)::INT AS l_linenumber, (1 + q)::DECIMAL(15,2) AS l_quantity, ((1 + q) * (900 + p % 1000))::DECIMAL(15,2) AS l_extendedprice,
  0.05::DECIMAL(15,2) AS l_discount, 0.02::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag, 'O' AS l_linestatus,
  o_orderdate + 10 AS l_shipdate, o_orderdate + 20 AS l_commitdate, o_orderdate + 30 AS l_receiptdate,
  'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, 'c' AS l_comment
FROM (SELECT *, ({h('i * 512 + j', 32)} % {n_part})::INT AS p, ({h('i * 512 + j', 33)} % 4)::INT AS k,
             ({h('i * 512 + j', 34)} % 50)::INT AS q FROM li) {li_order}"""

for name, sql in [("region", region), ("nation", nation), ("supplier", supplier), ("part", part), ("partsupp", partsupp),
                  ("customer", customer), ("orders", orders), ("lineitem", lineitem)]:
    gendb_case.write_table(run, name, sql, con)
