# Q12 attack generator: one DuckDB pass per table, deterministic hash randomness (seeded), shape from config.json.
import json, os
import duckdb
import gendb_case

HERE = os.path.dirname(os.path.abspath(__file__))
CFG = json.load(open(os.path.join(HERE, "config.json")))

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

# text bytes per order: its lines (~86 bytes each) and its own row (~46 bytes)
lines_per_order = CFG["lines_per_order"]
n_o = max(1000, int(size / (lines_per_order * 86 + 46)))

def h(expr, salt):
    # deterministic 0..2^63-1 pseudo random value of an integer expression
    return f"((hash({expr}, {seed * 7919 + salt}::BIGINT) >> 1)::BIGINT)"

def u(expr, salt):
    # deterministic uniform double in [0, 1)
    return f"(({h(expr, salt)} % 1000000007)::DOUBLE / 1000000007.0)"

# ---------------------------------------------------------------- orders keys (row j -> key), in stored order
keys = CFG["keys"]
if keys == "dense_shuffled":
    # keys 1..n_o, rows in pseudo random order
    con.execute(f"""CREATE TABLE okeys AS
        SELECT row_number() OVER (ORDER BY {h('j', 11)}, j) - 1 AS j, j + 1 AS k
        FROM range({n_o}) t(j)""")
elif keys == "sparse_sorted":
    # strictly increasing keys from -2^62 with mixed gaps: runs of +1 and jumps up to 2^37
    con.execute(f"""CREATE TABLE okeys AS
        SELECT j, (-4611686018427387904 + sum(g) OVER (ORDER BY j ROWS UNBOUNDED PRECEDING))::BIGINT AS k
        FROM (SELECT j, CASE WHEN {u('j', 12)} < 0.6 THEN 1
                             ELSE 1 + ({h('j', 13)} % 1099511627776) END AS g
              FROM range({n_o}) t(j))""")
elif keys == "sparse_shuffled":
    # the sparse_sorted keys (runs of +1 and jumps up to 2^40 from -2^62), rows in pseudo random order
    con.execute(f"""CREATE TABLE okeys AS
        SELECT row_number() OVER (ORDER BY {h('j', 15)}, j) - 1 AS j, k
        FROM (SELECT j, (-4611686018427387904 + sum(g) OVER (ORDER BY j ROWS UNBOUNDED PRECEDING))::BIGINT AS k
              FROM (SELECT j, CASE WHEN {u('j', 12)} < 0.6 THEN 1
                                   ELSE 1 + ({h('j', 13)} % 1099511627776) END AS g
                    FROM range({n_o}) t(j)))""")
elif keys == "mostly_sorted":
    # dense keys; every key divisible by 16 is removed from the sorted body and appended at the end shuffled
    con.execute(f"""CREATE TABLE okeys AS
        SELECT row_number() OVER (ORDER BY late, CASE WHEN late THEN {h('k', 14)} ELSE k END, k) - 1 AS j, k
        FROM (SELECT j + 1 AS k, (j + 1) % 16 = 0 AS late FROM range({n_o}) t(j))""")
else:
    raise SystemExit("unknown keys " + keys)
con.execute("CREATE TABLE okeys2 AS SELECT * FROM okeys ORDER BY j")

# ---------------------------------------------------------------- lineitem (order, line) pairs
fan = CFG["fanout"]
if fan == "uniform7":
    cnt = f"(1 + {h('k', 21)} % 7)"
elif fan == "skewed":
    # most orders 0..3 lines, a few with up to 600 lines (heavy tail)
    cnt = f"(CASE WHEN {u('k', 22)} < 0.002 THEN 50 + {h('k', 23)} % 550 ELSE {h('k', 24)} % 4 END)"
else:
    raise SystemExit("unknown fanout " + fan)
con.execute(f"""CREATE TABLE lpairs AS
    SELECT k AS l_orderkey, n AS l_linenumber FROM okeys2, range(1, {cnt} + 1) t(n)""")

# dates: day numbers relative to 1992-01-01
ship_days = CFG.get("ship_days", 2526)
con.execute(f"""CREATE TABLE ldates AS SELECT l_orderkey, l_linenumber,
        (DATE '1992-01-01' + ({h('l_orderkey, l_linenumber', 31)} % {ship_days})::INTEGER) AS sd,
        {CFG['commit_off']} AS co, {CFG['receipt_off']} AS ro, r
    FROM (SELECT l_orderkey, l_linenumber, {h('l_orderkey, l_linenumber', 34)} AS r FROM lpairs)""")

modes = CFG["modes"]
mode_case = "CASE r % " + str(len(modes)) + " " + " ".join(
    f"WHEN {i} THEN '{m}'" for i, m in enumerate(modes)) + " END"
order_by = {"key": "l_orderkey, l_linenumber", "random": "r", "receipt": "sd + ro, r"}[CFG["lineitem_order"]]
lineitem_sql = f"""SELECT l_orderkey, 1::BIGINT AS l_partkey, 1::BIGINT AS l_suppkey, l_linenumber::BIGINT AS l_linenumber,
        1.00::DECIMAL(15,2) AS l_quantity, 1.00::DECIMAL(15,2) AS l_extendedprice, 0.00::DECIMAL(15,2) AS l_discount,
        0.00::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag, 'O' AS l_linestatus,
        sd AS l_shipdate, (sd + co)::DATE AS l_commitdate, (sd + ro)::DATE AS l_receiptdate,
        'NONE' AS l_shipinstruct, {mode_case} AS l_shipmode, 'x' AS l_comment
    FROM ldates ORDER BY {order_by}"""

prios = ["1-URGENT", "2-HIGH", "3-MEDIUM", "4-NOT SPECIFIED", "5-LOW"]
prio_case = "CASE " + h('k', 41) + " % 5 " + " ".join(f"WHEN {i} THEN '{p}'" for i, p in enumerate(prios)) + " END"
orders_sql = f"""SELECT k AS o_orderkey, 1::BIGINT AS o_custkey, 'O' AS o_orderstatus, 0.00::DECIMAL(15,2) AS o_totalprice,
        DATE '1995-01-01' AS o_orderdate, {prio_case} AS o_orderpriority, 'C' AS o_clerk, 0::BIGINT AS o_shippriority,
        'x' AS o_comment
    FROM okeys2 ORDER BY j"""

gendb_case.write_table(run, "orders", orders_sql, con)
gendb_case.write_table(run, "lineitem", lineitem_sql, con)
gendb_case.write_table(run, "customer", """SELECT 1::BIGINT AS c_custkey, 'c' AS c_name, 'a' AS c_address, 0::BIGINT AS c_nationkey,
    'p' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, 'm' AS c_mktsegment, 'x' AS c_comment""", con)
gendb_case.write_table(run, "part", """SELECT 1::BIGINT AS p_partkey, 'n' AS p_name, 'm' AS p_mfgr, 'b' AS p_brand, 't' AS p_type,
    1::BIGINT AS p_size, 'c' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice, 'x' AS p_comment""", con)
gendb_case.write_table(run, "partsupp", """SELECT 1::BIGINT AS ps_partkey, 1::BIGINT AS ps_suppkey, 1::BIGINT AS ps_availqty,
    1.00::DECIMAL(15,2) AS ps_supplycost, 'x' AS ps_comment""", con)
gendb_case.write_table(run, "supplier", """SELECT 1::BIGINT AS s_suppkey, 's' AS s_name, 'a' AS s_address, 0::BIGINT AS s_nationkey,
    'p' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, 'x' AS s_comment""", con)
gendb_case.write_table(run, "nation", """SELECT 0::BIGINT AS n_nationkey, 'n' AS n_name, 0::BIGINT AS n_regionkey, 'x' AS n_comment""", con)
gendb_case.write_table(run, "region", """SELECT 0::BIGINT AS r_regionkey, 'r' AS r_name, 'x' AS r_comment""", con)
