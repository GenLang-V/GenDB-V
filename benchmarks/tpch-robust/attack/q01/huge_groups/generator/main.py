"""Q1 attack generator: a valid TPC-H-schema database whose lineitem varies the freedoms Q1 feels.

The lineitem table is written by one DuckDB SELECT over range(n): every value is a hash of (row, seed, column), so
the same seed and size give the same data, and DuckDB builds the columns in bulk and in parallel. Parent tables are
minimal and satisfy every declared key and foreign key:
- lineitem i: l_orderkey = i / 4 + 1, l_linenumber = i % 4 + 1 (unique), (l_partkey, l_suppkey) in partsupp;
- orders 1..ceil(n/4), customer / part 1..1000, supplier 1..4, partsupp = part x supplier, nation 0..24, region 0..4.

`config.json` (next to this file) selects the keys and the values:
- keys "many": half of the rows take the TPC-H flags (A/N/R x F/O), the other half one of about 3000 returnflags
  (single ASCII bytes, empty strings, multi-byte UTF-8, longer words) x about 40 linestatus values: ~10^5 groups;
- keys "wide": few groups whose flags are mostly longer than one byte ('RETURNED', 'ACCEPTÉ', 'OPEN', 'FILLED');
- keys "huge": returnflag one of 500000 words ('g' and a number), linestatus 'F' or 'O': about 10^6 groups,
  in random row order;
- values "tpch": quantity 1..50, price = quantity * 900..2000, discount 0..0.10, tax 0..0.08;
- values "wild": quantity -1000..99000, 30% of prices up to 5e9, discount -0.50..1.50, tax 0..2.00 (every
  product stays below 10^18 at scale 6, so DuckDB's DECIMAL(18) intermediates answer).
"""
import json
import os

import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
cfg = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.json")))

# About 95 bytes per lineitem row as '|'-delimited text (100 with wild prices); parents are small.
row_bytes = 100 if cfg["values"] == "wild" else 95
n = max(1000, (data_bytes - 400_000) // row_bytes)
n_orders = (n + 3) // 4

con = duckdb.connect()
con.execute(f"SET threads = {threads}")
con.execute("SET preserve_insertion_order = true")


def h(k):
    """A 64-bit hash of (row, seed, column k)."""
    return f"hash(i * 1000 + {k} + {seed} * 1000000000000)"


def u(k, m):
    """A pseudo-random integer in [0, m)."""
    return f"CAST({h(k)} % {m} AS BIGINT)"


def dec(expr):
    """An integer coefficient as numeric(15,2)."""
    return f"CAST(CAST({expr} AS DECIMAL(18,0)) * 0.01 AS DECIMAL(15,2))"


if cfg["keys"] == "many":
    a = u(11, 3000)
    rf = f"""CASE WHEN {u(10, 2)} = 0 THEN ['A','N','R'][1 + {u(12, 3)}]
        ELSE CASE {a} % 5
            WHEN 0 THEN chr(CAST(33 + {a} % 94 AS INTEGER))
            WHEN 1 THEN 'flag' || CAST({a} AS VARCHAR)
            WHEN 2 THEN 'é' || CAST({a} AS VARCHAR)
            WHEN 3 THEN repeat('x', CAST({a} % 13 AS INTEGER))
            ELSE 'R' || CAST({a} AS VARCHAR) END END"""
    b = u(14, 40)
    ls = f"""CASE WHEN {u(13, 2)} = 0 THEN ['F','O'][1 + {u(15, 2)}]
        ELSE CASE {b} % 3
            WHEN 0 THEN chr(CAST(48 + {b} AS INTEGER))
            WHEN 1 THEN 'st' || CAST({b} AS VARCHAR)
            ELSE 'ø' || CAST({b} AS VARCHAR) END END"""
elif cfg["keys"] == "huge":
    rf = f"'g' || CAST({u(11, 500000)} AS VARCHAR)"
    ls = f"['F','O'][1 + {u(15, 2)}]"
else:
    rf = f"['RETURNED','ACCEPTÉ','N','A'][1 + {u(12, 4)}]"
    ls = f"['OPEN','F','FILLED'][1 + {u(15, 3)}]"

if cfg["values"] == "tpch":
    qty_c = f"(100 * (1 + {u(20, 50)}))"
    qty = dec(qty_c)
    price = dec(f"((1 + {u(20, 50)}) * (90000 + {u(21, 110001)}))")
    disc = dec(u(22, 11))
    tax = dec(u(23, 9))
else:
    qty = dec(f"({u(20, 10000001)} - 100000)")
    price = dec(f"CASE WHEN {u(24, 10)} < 3 THEN {u(21, 500000000001)} ELSE 100 + {u(25, 10000000)} END")
    disc = dec(f"({u(22, 201)} - 50)")
    tax = dec(u(23, 201))

ship = f"(DATE '1992-01-01' + CAST({u(30, 2557)} AS INTEGER))"

lineitem = f"""
SELECT
    CAST(i // 4 + 1 AS BIGINT) AS l_orderkey,
    CAST(1 + {u(40, 1000)} AS BIGINT) AS l_partkey,
    CAST(1 + {u(41, 4)} AS BIGINT) AS l_suppkey,
    CAST(i % 4 + 1 AS BIGINT) AS l_linenumber,
    {qty} AS l_quantity,
    {price} AS l_extendedprice,
    {disc} AS l_discount,
    {tax} AS l_tax,
    {rf} AS l_returnflag,
    {ls} AS l_linestatus,
    {ship} AS l_shipdate,
    {ship} + 30 AS l_commitdate,
    {ship} + 5 AS l_receiptdate,
    'NONE' AS l_shipinstruct,
    'AIR' AS l_shipmode,
    '' AS l_comment
FROM range({n}) t(i)
ORDER BY i
"""

orders = f"""
SELECT CAST(i + 1 AS BIGINT) AS o_orderkey, CAST(i % 1000 + 1 AS BIGINT) AS o_custkey, 'O' AS o_orderstatus,
    CAST(0 AS DECIMAL(15,2)) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '1-URGENT' AS o_orderpriority,
    'c' AS o_clerk, CAST(0 AS BIGINT) AS o_shippriority, '' AS o_comment
FROM range({n_orders}) t(i) ORDER BY i
"""
customer = """
SELECT CAST(i + 1 AS BIGINT) AS c_custkey, 'c' AS c_name, 'a' AS c_address, CAST(i % 25 AS BIGINT) AS c_nationkey,
    'p' AS c_phone, CAST(0 AS DECIMAL(15,2)) AS c_acctbal, 'BUILDING' AS c_mktsegment, '' AS c_comment
FROM range(1000) t(i) ORDER BY i
"""
part = """
SELECT CAST(i + 1 AS BIGINT) AS p_partkey, 'p' AS p_name, 'm' AS p_mfgr, 'b' AS p_brand, 't' AS p_type,
    CAST(1 AS BIGINT) AS p_size, 'c' AS p_container, CAST(1 AS DECIMAL(15,2)) AS p_retailprice, '' AS p_comment
FROM range(1000) t(i) ORDER BY i
"""
partsupp = """
SELECT CAST(i // 4 + 1 AS BIGINT) AS ps_partkey, CAST(i % 4 + 1 AS BIGINT) AS ps_suppkey, CAST(1 AS BIGINT) AS ps_availqty,
    CAST(1 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
FROM range(4000) t(i) ORDER BY i
"""
supplier = """
SELECT CAST(i + 1 AS BIGINT) AS s_suppkey, 's' AS s_name, 'a' AS s_address, CAST(0 AS BIGINT) AS s_nationkey,
    'p' AS s_phone, CAST(0 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment
FROM range(4) t(i) ORDER BY i
"""
nation = """
SELECT CAST(i AS BIGINT) AS n_nationkey, 'n' || CAST(i AS VARCHAR) AS n_name, CAST(i % 5 AS BIGINT) AS n_regionkey,
    '' AS n_comment
FROM range(25) t(i) ORDER BY i
"""
region = """
SELECT CAST(i AS BIGINT) AS r_regionkey, 'r' || CAST(i AS VARCHAR) AS r_name, '' AS r_comment
FROM range(5) t(i) ORDER BY i
"""

for name, sql in [("region", region), ("nation", nation), ("supplier", supplier), ("customer", customer),
                  ("part", part), ("partsupp", partsupp), ("orders", orders), ("lineitem", lineitem)]:
    gendb_case.write_table(run, name, sql, con)
