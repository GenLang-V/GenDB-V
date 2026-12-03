# Q10 attack-case generator (one source for every case; the knobs are in generator/knobs.json).
#
# Every table of the schema is written with its keys and foreign keys intact.  The knobs choose, per freedom:
#   order_keys / cust_keys / nation_keys : "dense" (1..n) or "scrambled" (a bijection onto the whole int64 range,
#                                          negative keys included)
#   shuffle_orders / shuffle_lineitem / shuffle_customer : rows in random order instead of key order
#   date_mode   : "uniform" over [1992-01-01, 1999-01-01) or "growth" (density rising as t^7: the last quarter holds
#                 about a quarter of all orders)
#   cust_skew   : exponent p of the customer choice floor(nc * u^p) (1 = uniform, larger = a few customers own most
#                 of the orders)
#   long_orders : share of orders with 50..500 lineitems
#   extreme_values : share of lines with negative price, discount above 1 (negative revenue), negative discount,
#                    prices up to 10^12
#   burst_share / burst_day : share of orders dated inside the quarter starting burst_day days after 1992-01-01
#   hot_share   : share of orders owned by the first customer row
# All randomness is hash(row id, seed, salt): the same seed and size give the same data.
import json
import os

import duckdb
import gendb_case

run = gendb_case.Run()
here = os.path.dirname(os.path.abspath(__file__))
knobs = json.load(open(os.path.join(here, "knobs.json")))
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

# bytes of one order with its lineitems and its share of customers (|-delimited text), measured on trial data
per_order = knobs.get("bytes_per_order", 600.0)
n_orders = max(1000, int(data_bytes * 0.93 / per_order))
n_cust = max(100, n_orders // knobs.get("orders_per_customer", 10))
n_part = 20000
n_supp = 1000
S = seed * 7919

con.execute(f"CREATE MACRO u(x, salt) AS ((hash(x::BIGINT + {S} + salt::BIGINT * 1000000007) % 4294967291)::DOUBLE / 4294967291.0)")
# bijection of [0, 2^64) by an odd multiplier, shifted onto the signed range
con.execute("CREATE MACRO scr(x, m) AS (((x::HUGEINT * m) % 18446744073709551616) - 9223372036854775808)::BIGINT")


def key_expr(kind, col, mult):
    return f"scr({col}, {mult})" if kind == "scrambled" else f"({col} + 1)"


nat_key = key_expr(knobs["nation_keys"], "n", 11400714819323198485)
con.execute(f"CREATE TABLE nat AS SELECT n, {nat_key} AS nk FROM range(25) t(n)")

ck = key_expr(knobs["cust_keys"], "r", 14029467366897019727)
con.execute(f"""CREATE TABLE cust AS SELECT r, {ck} AS c_custkey, nat.nk AS c_nationkey
    FROM range({n_cust}) t(r) JOIN nat ON nat.n = (hash(r + {S}) % 25)""")

days = 2557
if knobs["date_mode"] == "growth":
    dexpr = f"floor({days} * pow(u(r, 2), 1.0 / 8))::INTEGER"
else:
    dexpr = f"floor({days} * u(r, 2))::INTEGER"
if knobs.get("burst_share", 0) > 0:
    # a share of the orders falls in one quarter starting at day burst_day
    dexpr = f"(CASE WHEN u(r, 6) < {knobs['burst_share']} THEN {knobs['burst_day']} + floor(90 * u(r, 7))::INTEGER ELSE {dexpr} END)"
lo_share = knobs["long_orders"]
okx = key_expr(knobs["order_keys"], "r", 11400714819323198485)
con.execute(f"""CREATE TABLE ord AS SELECT r, {okx} AS o_orderkey,
    CASE WHEN u(r, 5) < {knobs.get('hot_share', 0)} THEN 0
         ELSE floor({n_cust} * pow(u(r, 1), {knobs['cust_skew']}))::BIGINT END AS ci,
    DATE '1992-01-01' + {dexpr} AS o_orderdate,
    CASE WHEN u(r, 3) < {lo_share} THEN 50 + floor(u(r, 4) * 450)::INTEGER
         WHEN u(r, 3) < {lo_share} + 0.02 THEN 0
         ELSE 1 + floor(u(r, 4) * 7)::INTEGER END AS nl
    FROM range({n_orders}) t(r)""")
con.execute("CREATE TABLE oc AS SELECT o.*, c.c_custkey AS o_custkey FROM ord o JOIN cust c ON c.r = o.ci")

ev = knobs["extreme_values"]
con.execute(f"""CREATE TABLE li AS SELECT o_orderkey AS l_orderkey, ln + 1 AS l_linenumber, o_orderdate,
    (r * 512 + ln) AS lid FROM (SELECT r, o_orderkey, o_orderdate, unnest(range(nl)) AS ln FROM oc)""")

price = f"""CASE WHEN u(lid, 11) < {ev} * 0.05 THEN round(1e9 + u(lid, 12) * 1e12, 2)
                 WHEN u(lid, 11) < {ev} * 0.5 THEN -round(1 + u(lid, 12) * 50000, 2)
                 ELSE round(900 + u(lid, 12) * 100000, 2) END"""
disc = f"""CASE WHEN u(lid, 13) < {ev} THEN round(1.01 + u(lid, 14), 2)
                WHEN u(lid, 13) < {ev} * 2 THEN -round(0.01 + u(lid, 14) * 0.1, 2)
                ELSE round(floor(u(lid, 14) * 11) / 100, 2) END"""

lorder = "ORDER BY hash(lid + 77 * " + str(S) + "), lid" if knobs["shuffle_lineitem"] else "ORDER BY l_orderkey, l_linenumber"
if knobs["order_keys"] == "scrambled" and not knobs["shuffle_lineitem"]:
    lorder = "ORDER BY l_orderkey, l_linenumber"
gendb_case.write_table(run, "lineitem", f"""SELECT l_orderkey,
    1 + (hash(lid + 5) % {n_part})::BIGINT AS l_partkey,
    1 + ((((1 + (hash(lid + 5) % {n_part})) * 7 + (hash(lid + 6) % 4) * 251) % {n_supp}))::BIGINT AS l_suppkey,
    l_linenumber,
    round(1 + floor(u(lid, 10) * 50), 2)::DECIMAL(15,2) AS l_quantity,
    ({price})::DECIMAL(15,2) AS l_extendedprice,
    ({disc})::DECIMAL(15,2) AS l_discount,
    round(floor(u(lid, 15) * 9) / 100, 2)::DECIMAL(15,2) AS l_tax,
    CASE WHEN u(lid, 16) < 0.3 THEN 'R' WHEN u(lid, 16) < 0.5 THEN 'A' WHEN u(lid, 16) < 0.505 THEN 'RR' ELSE 'N' END AS l_returnflag,
    CASE WHEN u(lid, 17) < 0.5 THEN 'F' ELSE 'O' END AS l_linestatus,
    o_orderdate + 1 + floor(u(lid, 18) * 120)::INTEGER AS l_shipdate,
    o_orderdate + 30 + floor(u(lid, 19) * 60)::INTEGER AS l_commitdate,
    o_orderdate + 2 + floor(u(lid, 20) * 150)::INTEGER AS l_receiptdate,
    'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, 'c' || (hash(lid) % 1000)::VARCHAR AS l_comment
    FROM li {lorder}""", con)

oorder = "ORDER BY hash(r + 99 * " + str(S) + "), r" if knobs["shuffle_orders"] else "ORDER BY o_orderkey"
if not knobs["shuffle_orders"]:
    oorder = "ORDER BY r" if knobs["order_keys"] == "dense" else "ORDER BY o_orderkey"
gendb_case.write_table(run, "orders", f"""SELECT o_orderkey, o_custkey, 'O' AS o_orderstatus,
    round(u(r, 30) * 400000, 2)::DECIMAL(15,2) AS o_totalprice, o_orderdate, '1-URGENT' AS o_orderpriority,
    'Clerk#' || (hash(r) % 1000)::VARCHAR AS o_clerk, 0::BIGINT AS o_shippriority,
    'o' || (hash(r + 1) % 1000)::VARCHAR AS o_comment FROM oc {oorder}""", con)

corder = "ORDER BY hash(r + 55 * " + str(S) + "), r" if knobs["shuffle_customer"] else "ORDER BY r"
gendb_case.write_table(run, "customer", f"""SELECT c_custkey, 'Customer#' || r::VARCHAR AS c_name,
    'addr' || (hash(r + 2) % 100000)::VARCHAR AS c_address, c_nationkey,
    (10 + hash(r + 3) % 25)::VARCHAR || '-' || (100 + hash(r + 4) % 900)::VARCHAR || '-' || (1000 + hash(r + 5) % 9000)::VARCHAR AS c_phone,
    round(u(r, 40) * 11000 - 1000, 2)::DECIMAL(15,2) AS c_acctbal, 'BUILDING' AS c_mktsegment,
    'cc' || (hash(r + 6) % 1000)::VARCHAR AS c_comment FROM cust {corder}""", con)

gendb_case.write_table(run, "nation", """SELECT nk AS n_nationkey, 'NATION' || n::VARCHAR AS n_name,
    (n % 5)::BIGINT AS n_regionkey, 'nc' AS n_comment FROM nat ORDER BY n""", con)
gendb_case.write_table(run, "region", """SELECT r::BIGINT AS r_regionkey, 'REGION' || r::VARCHAR AS r_name,
    'rc' AS r_comment FROM range(5) t(r)""", con)
gendb_case.write_table(run, "part", f"""SELECT r + 1 AS p_partkey, 'part' || r::VARCHAR AS p_name, 'Manufacturer#1' AS p_mfgr,
    'Brand#11' AS p_brand, 'STANDARD' AS p_type, 1::BIGINT AS p_size, 'SM BOX' AS p_container,
    round(900 + r % 1000, 2)::DECIMAL(15,2) AS p_retailprice, 'pc' AS p_comment FROM range({n_part}) t(r)""", con)
gendb_case.write_table(run, "supplier", f"""SELECT r + 1 AS s_suppkey, 'Supplier#' || r::VARCHAR AS s_name, 'sa' AS s_address,
    nat.nk AS s_nationkey, '10-100-100-1000' AS s_phone,
    100.00::DECIMAL(15,2) AS s_acctbal, 'sc' AS s_comment FROM range({n_supp}) t(r) JOIN nat ON nat.n = r % 25 ORDER BY r""", con)
gendb_case.write_table(run, "partsupp", f"""SELECT p AS ps_partkey, 1 + ((p * 7 + i * 251) % {n_supp})::BIGINT AS ps_suppkey,
    100::BIGINT AS ps_availqty, 10.00::DECIMAL(15,2) AS ps_supplycost, 'psc' AS ps_comment
    FROM range(1, {n_part} + 1) a(p), range(4) b(i) ORDER BY p, i""", con)
