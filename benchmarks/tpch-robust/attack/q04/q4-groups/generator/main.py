"""Q4 case generator: orders + lineitem with chosen key layouts, row orders, date spreads, fan-outs and priorities.

The other tables hold one row each (every foreign key points at it). `generator/config.json` picks the layout:
  mode "scatter": orders stored in date order, keys spread over the whole bigint range (bijective mix of the row
                  number), thousands of distinct priorities (log-uniform ranks, some long texts); lineitem stored in
                  ship-date order, so the lines of one order are scattered; 0..4 lines per order.
  mode "odate":   orders stored in date order, keys a random permutation of 1..N; lineitem stored in key order;
                  1..4 lines per order; the 5 TPC-H priorities.
  mode "corr":    keys ascend with the order date (gaps up to 1000); both tables in key order; 1..7 lines per order
                  plus a few giant orders whose lines are all on time but the last; the 5 TPC-H priorities.
  mode "shuffle": keys ascend with the order date (gaps up to 1000), but orders stored in a random row order;
                  lineitem in key order; 1..7 lines per order; the 5 TPC-H priorities.
  mode "groups":  dense keys in key order, dates random over 2400 days (as TPC-H); both tables in key order; 1..7 lines
                  per order; about 2M distinct 12-character priorities (hex digests).
Sizes scale with GENDB_CASE_DATA_BYTES (bytes of '|'-delimited text).
"""
import json
import os

import duckdb
import gendb_case

HERE = os.path.dirname(os.path.abspath(__file__))
cfg = json.load(open(os.path.join(HERE, "config.json")))
mode = cfg["mode"]
run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")


def rnd(expr, salt):
    """A pseudo-random UBIGINT of an integer expression (deterministic in the seed)."""
    return f"hash(({expr})::BIGINT * 1000003 + {salt * 7919 + seed})"


# Text bytes per order including its lines (measured on trial builds), to scale the row counts.
per_order = cfg["bytes_per_order"]
n_o = max(1000, data_bytes // per_order)

if mode == "scatter":
    days = 730
    key = f"((i::HUGEINT * 11400714819323198485) % 18446744073709551616 - 9223372036854775808)::BIGINT"
    rank = f"floor(exp(({rnd('i', 3)} % 1000000)::DOUBLE / 1e6 * ln(3000)))::BIGINT"
    prio = (f"CASE WHEN {rank} % 3 = 0 THEN 'PRIORITY-CLASS-' || repeat('Z', 24) || {rank}::VARCHAR "
            f"ELSE {rank}::VARCHAR || '-P' END")
    fan = f"({rnd('i', 5)} % 5)::BIGINT"
    order_by_o = "i"
elif mode == "odate":
    days = 365
    key = "k"
    prio = f"(['1-URGENT','2-HIGH','3-MEDIUM','4-NOT SPECIFIED','5-LOW'])[({rnd('i', 3)} % 5)::BIGINT + 1]"
    fan = f"(1 + {rnd('i', 5)} % 4)::BIGINT"
    order_by_o = "i"
elif mode == "corr":
    days = 2400
    key = f"(i * 1000 + ({rnd('i', 9)} % 1000)::BIGINT)"
    prio = f"(['1-URGENT','2-HIGH','3-MEDIUM','4-NOT SPECIFIED','5-LOW'])[({rnd('i', 3)} % 5)::BIGINT + 1]"
    giant_every = max(1, n_o // 40)
    giant_lines = max(10, n_o // 40)
    fan = (f"CASE WHEN i % {giant_every} = {giant_every // 2} THEN {giant_lines} "
           f"ELSE (1 + {rnd('i', 5)} % 7)::BIGINT END")
    order_by_o = "i"
elif mode == "shuffle":
    days = 2400
    key = f"(i * 1000 + ({rnd('i', 9)} % 1000)::BIGINT)"
    prio = f"(['1-URGENT','2-HIGH','3-MEDIUM','4-NOT SPECIFIED','5-LOW'])[({rnd('i', 3)} % 5)::BIGINT + 1]"
    fan = f"(1 + {rnd('i', 5)} % 7)::BIGINT"
    order_by_o = rnd('i', 13)
elif mode == "groups":
    days = 2400
    key = "(i + 1)"
    prio = f"substr(md5(({rnd('i', 3)} % 2000000)::VARCHAR), 1, 12)"
    fan = f"(1 + {rnd('i', 5)} % 7)::BIGINT"
    order_by_o = "i"
else:
    raise SystemExit("unknown mode")

base = f"SELECT range AS i FROM range({n_o})"
date_expr = f"{rnd('i', 17)} % {days}" if mode == "groups" else f"i * {days} // {n_o}"
if mode == "odate":
    # A random permutation of 1..N as keys: rank of a hash.
    base = (f"SELECT i, row_number() OVER (ORDER BY {rnd('i', 11)}, i) AS k "
            f"FROM (SELECT range AS i FROM range({n_o}))")
con.execute(f"""
CREATE TEMP TABLE o AS
SELECT i,
       {key} AS o_orderkey,
       (DATE '1995-01-01' + ({date_expr})::INTEGER) AS o_orderdate,
       {prio} AS o_orderpriority,
       {fan} AS fan
FROM ({base})
ORDER BY {order_by_o}
""")
if mode in ("corr", "shuffle"):
    con.execute(f"UPDATE o SET o_orderdate = DATE '1992-01-01' + (i * {days} // {n_o})::INTEGER")

con.execute("""
CREATE TEMP TABLE l0 AS
SELECT i, o_orderkey, o_orderdate, fan, unnest(range(fan)) AS j FROM o WHERE fan > 0
""")
if mode == "corr":
    late = (f"CASE WHEN fan > 7 THEN (j = fan - 1) "
            f"ELSE ({rnd('i * 8 + j', 21)} % 100) < 55 END")
else:
    late = f"({rnd('i * 8 + j', 21)} % 100) < 55"
ship = f"(o_orderdate + (1 + {rnd('i * 8 + j', 23)} % 120)::INTEGER)"
con.execute(f"""
CREATE TEMP TABLE l AS
SELECT o_orderkey AS l_orderkey, j + 1 AS l_linenumber, i, j,
       {ship} AS l_shipdate,
       {late} AS is_late
FROM l0
""")
con.execute("DROP TABLE l0")
if mode == "scatter":
    l_order = f"l_shipdate, {rnd('i * 8 + j', 29)}"
else:
    l_order = "l_orderkey, l_linenumber"

gendb_case.write_table(run, "lineitem", f"""
SELECT l_orderkey, 1::BIGINT AS l_partkey, 1::BIGINT AS l_suppkey, l_linenumber,
       1.00::DECIMAL(15,2) AS l_quantity, 1.00::DECIMAL(15,2) AS l_extendedprice,
       0.00::DECIMAL(15,2) AS l_discount, 0.00::DECIMAL(15,2) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus, l_shipdate,
       CASE WHEN is_late THEN l_shipdate ELSE l_shipdate + 40 END AS l_commitdate,
       l_shipdate + (1 + {rnd('i * 8 + j', 31)} % 30)::INTEGER AS l_receiptdate,
       'X' AS l_shipinstruct, 'X' AS l_shipmode, '' AS l_comment
FROM l ORDER BY {l_order}
""", con)
con.execute("DROP TABLE l")
o_order = rnd('i', 13) if mode == "shuffle" else "i"
gendb_case.write_table(run, "orders", f"""
SELECT o_orderkey, 1::BIGINT AS o_custkey, 'O' AS o_orderstatus, 1.00::DECIMAL(15,2) AS o_totalprice,
       o_orderdate, o_orderpriority, 'C' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
FROM o ORDER BY {o_order}
""", con)
gendb_case.write_table(run, "customer",
    "SELECT 1::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, 0::BIGINT AS c_nationkey, '' AS c_phone, "
    "0.00::DECIMAL(15,2) AS c_acctbal, 'S' AS c_mktsegment, '' AS c_comment", con)
gendb_case.write_table(run, "part",
    "SELECT 1::BIGINT AS p_partkey, 'P' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type, 1::BIGINT AS p_size, "
    "'C' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment", con)
gendb_case.write_table(run, "partsupp",
    "SELECT 1::BIGINT AS ps_partkey, 1::BIGINT AS ps_suppkey, 1::BIGINT AS ps_availqty, "
    "1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment", con)
gendb_case.write_table(run, "supplier",
    "SELECT 1::BIGINT AS s_suppkey, 'S' AS s_name, '' AS s_address, 0::BIGINT AS s_nationkey, '' AS s_phone, "
    "0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment", con)
gendb_case.write_table(run, "nation",
    "SELECT 0::BIGINT AS n_nationkey, 'N' AS n_name, 0::BIGINT AS n_regionkey, '' AS n_comment", con)
gendb_case.write_table(run, "region",
    "SELECT 0::BIGINT AS r_regionkey, 'R' AS r_name, '' AS r_comment", con)
