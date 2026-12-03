"""Q18 case generator: a TPC-H-shaped database whose layout the variant sets (see VARIANT below).

Everything is produced by DuckDB SQL in bulk from range() and hash(seed, i) values, so the same seed and size give
the same data. Sizes: the number of orders is derived from GENDB_CASE_DATA_BYTES (about BYTES_PER_ORDER text bytes
per order with its lineitems), dimension tables are small and fixed.

Variants:
  shuffled  lineitem, orders and customer rows in pseudo-random order; order keys spread over [-2^60, 2^60)
  appended  lineitem in ascending order-key runs, except about 2% of the lines stored late at the end of the table;
            orders stored by ascending o_totalprice; customer keys sparse
  sorted    lineitem in ascending order-key runs (sparse keys); orders and customer rows in pseudo-random order
  anticorr  as shuffled, but o_totalprice falls with the order's quantity sum (heavy orders are the cheap ones), so
            the qualifying orders of every threshold are the lowest-priced ones
Every variant has 0.1% heavy orders (8..307 lines) next to 1..7 lines for the rest.
"""
import os
import duckdb
import gendb_case

VARIANT = "anticorr"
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
if VARIANT == "sorted" or VARIANT == "appended":
    okey = f"(i * 64 + ({h('i', 1)} % 64)::BIGINT + 1)"
else:
    okey = f"((i::HUGEINT * 1442695040888963407 + 7) % {P61} - 1152921504606846976)::BIGINT"
ckey = f"((c::HUGEINT * 6364136223846793005 + 11) % {P61})::BIGINT"

con.execute(f"""
CREATE TABLE cust AS
SELECT c, {ckey} AS c_custkey FROM range({n_cust}) t(c)
""")
con.execute(f"""
CREATE TABLE ord0 AS
SELECT i, {okey} AS o_orderkey,
       (({h('i', 2)} % {n_cust}))::BIGINT AS cidx,
       CASE WHEN {h('i', 3)} % 1000 = 0 THEN 8 + ({h('i', 4)} % 300)::INT ELSE 1 + ({h('i', 5)} % 7)::INT END AS nlines,
       (DATE '1992-01-01' + (({h('i', 7)} % 2400))::INT) AS o_orderdate
FROM range({n_ord}) t(i)
""")
con.execute(f"""
CREATE TABLE li AS
SELECT i, o_orderkey, o_orderdate, j, ({h('i * 512 + j', 34)} % 50)::INT AS q
FROM (SELECT i, o_orderkey, o_orderdate, unnest(range(nlines)) AS j FROM ord0)
""")
if VARIANT == "anticorr":
    price = f"((401 - least(s.qsum, 400)) * 100000 + ({h('o.i', 6)} % 100000) + 90000)::BIGINT"
else:
    price = f"(({h('o.i', 6)} % 50000000) + 90000)::BIGINT"
con.execute(f"""
CREATE TABLE ord AS
SELECT o.*, {price} AS price_c
FROM ord0 o JOIN (SELECT i, sum(1 + q) AS qsum FROM li GROUP BY i) s ON s.i = o.i
ORDER BY o.i
""")
con.execute("DROP TABLE ord0")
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

late = f"(({h('i * 512 + j', 30)}) % 50 = 0)"
if VARIANT in ("shuffled", "anticorr"):
    li_order = f"ORDER BY {h('i * 512 + j', 31)}"
elif VARIANT == "appended":
    li_order = f"ORDER BY {late}, i, j"
else:
    li_order = "ORDER BY i, j"
lineitem = f"""SELECT o_orderkey AS l_orderkey, (p + 1)::INT AS l_partkey, ((p + (k * 250)) % {n_supp} + 1)::INT AS l_suppkey,
  (j + 1)::INT AS l_linenumber, (1 + q)::DECIMAL(15,2) AS l_quantity, ((1 + q) * (900 + p % 1000))::DECIMAL(15,2) AS l_extendedprice,
  0.05::DECIMAL(15,2) AS l_discount, 0.02::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag, 'O' AS l_linestatus,
  o_orderdate + 10 AS l_shipdate, o_orderdate + 20 AS l_commitdate, o_orderdate + 30 AS l_receiptdate,
  'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, 'c' AS l_comment
FROM (SELECT *, ({h('i * 512 + j', 32)} % {n_part})::INT AS p, ({h('i * 512 + j', 33)} % 4)::INT AS k FROM li) {li_order}"""

for name, sql in [("region", region), ("nation", nation), ("supplier", supplier), ("part", part), ("partsupp", partsupp),
                  ("customer", customer), ("orders", orders), ("lineitem", lineitem)]:
    gendb_case.write_table(run, name, sql, con)
