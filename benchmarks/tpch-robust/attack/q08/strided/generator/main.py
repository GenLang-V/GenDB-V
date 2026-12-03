# Case "strided": every key is a multiple of 2^22 (Snowflake-style identifiers whose low bits are zero), every table
# is stored in a pseudo-random row order (no key column is sorted, so every key index is hashed), half of the
# customers live in BRAZIL, one part type covers 30% of the parts, and 60% of the orders fall inside the date window
# (many qualifying rows). Columns are computed in bulk by DuckDB SQL from row numbers (no joins); each table is
# written once.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

nl_target = max(2000, data_bytes // 125)
n_orders = max(500, nl_target // 4)
n_cust = max(50, n_orders // 10)
n_part = max(100, nl_target // 30)
n_supp = max(20, nl_target // 600)
SH = 4194304  # 2^22: the stride of every key

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")
M61 = 2305843009213693952
con.execute(f"""CREATE MACRO mix(x, s) AS
    CAST(((CAST(x AS HUGEINT) + CAST(s AS HUGEINT) * 7919) * 11400714819323198485 + CAST(s AS HUGEINT) * 1442695040888963407) % {M61} AS BIGINT)""")
S = seed * 1000

regions = ["AFRICA", "AMERICA", "ASIA", "EUROPE", "MIDDLE EAST"]
nations = [("ALGERIA", 0), ("ARGENTINA", 1), ("BRAZIL", 1), ("CANADA", 1), ("EGYPT", 4), ("ETHIOPIA", 0),
           ("FRANCE", 3), ("GERMANY", 3), ("INDIA", 2), ("INDONESIA", 2), ("IRAN", 4), ("IRAQ", 4), ("JAPAN", 2),
           ("JORDAN", 4), ("KENYA", 0), ("MOROCCO", 0), ("MOZAMBIQUE", 0), ("PERU", 1), ("CHINA", 2),
           ("ROMANIA", 3), ("SAUDI ARABIA", 4), ("VIETNAM", 2), ("RUSSIA", 3), ("UNITED KINGDOM", 3),
           ("UNITED STATES", 1)]
t1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
t2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
t3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
types = [f"{a} {b} {c}" for a in t1 for b in t2 for c in t3]
dominant = types.index("LARGE POLISHED NICKEL")
BRAZIL = 2

con.execute("CREATE TABLE ptypes(i BIGINT, name VARCHAR)")
con.executemany("INSERT INTO ptypes VALUES (?, ?)", list(enumerate(types)))
con.execute("CREATE TABLE region(r_regionkey BIGINT, r_name VARCHAR, r_comment VARCHAR, i BIGINT)")
con.executemany("INSERT INTO region VALUES (?, ?, '', ?)", [((i + 1) * SH, r, i) for i, r in enumerate(regions)])
con.execute("CREATE TABLE nation(n_nationkey BIGINT, n_name VARCHAR, n_regionkey BIGINT, n_comment VARCHAR, i BIGINT)")
con.executemany("INSERT INTO nation VALUES (?, ?, ?, '', ?)", [((i + 1) * SH, n, (r + 1) * SH, i) for i, (n, r) in enumerate(nations)])

con.execute(f"""CREATE TABLE supplier AS
    SELECT (i + 1) * {SH} AS s_suppkey, 'S' || i AS s_name, '' AS s_address,
        (mix(i, {S}+1) % 25 + 1) * {SH} AS s_nationkey,
        '' AS s_phone, CAST((mix(i, {S}+2) % 1000000) / 100.0 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment, i
    FROM range({n_supp}) t(i)""")
con.execute(f"""CREATE TABLE customer AS
    SELECT (i + 1) * {SH} AS c_custkey, 'C' || i AS c_name, '' AS c_address,
        (CASE WHEN mix(i, {S}+3) % 2 = 0 THEN {BRAZIL} ELSE mix(i, {S}+4) % 25 END + 1) * {SH} AS c_nationkey,
        '' AS c_phone, CAST((mix(i, {S}+5) % 1000000) / 100.0 AS DECIMAL(15,2)) AS c_acctbal, 'B' AS c_mktsegment,
        '' AS c_comment, i
    FROM range({n_cust}) t(i)""")
con.execute(f"""CREATE TABLE part AS
    SELECT (t.i + 1) * {SH} AS p_partkey, 'P' || t.i AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
        pt.name AS p_type, 1 + mix(t.i, {S}+7) % 50 AS p_size, 'C' AS p_container,
        CAST(900 + (mix(t.i, {S}+8) % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice, '' AS p_comment, t.i AS i
    FROM range({n_part}) t(i)
    JOIN ptypes pt ON pt.i = CASE WHEN mix(t.i, {S}+6) % 10 < 3 THEN {dominant} ELSE mix(t.i, {S}+9) % 150 END""")
con.execute(f"""CREATE MACRO ps_supp(pi, j) AS (pi + j * ({n_supp} // 4 + 1)) % {n_supp}""")
con.execute(f"""CREATE TABLE partsupp AS
    SELECT (p.i + 1) * {SH} AS ps_partkey, (ps_supp(p.i, j) + 1) * {SH} AS ps_suppkey,
        1 + mix(p.i * 4 + j, {S}+10) % 9999 AS ps_availqty,
        CAST(1 + (mix(p.i * 4 + j, {S}+11) % 100000) / 100.0 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment,
        mix(p.i * 4 + j, {S}+12) AS ord
    FROM range({n_part}) p(i), range(4) r(j)""")
# 60% of the orders inside 1995-01-01 .. 1996-12-31 (731 days), the rest over the other 1675 days
con.execute(f"""CREATE TABLE orders AS
    SELECT (t.i + 1) * {SH} AS o_orderkey, (mix(t.i, {S}+13) % {n_cust} + 1) * {SH} AS o_custkey, 'O' AS o_orderstatus,
        CAST((mix(t.i, {S}+14) % 50000000) / 100.0 AS DECIMAL(15,2)) AS o_totalprice,
        CASE WHEN mix(t.i, {S}+15) % 10 < 6 THEN DATE '1995-01-01' + CAST(mix(t.i, {S}+16) % 731 AS INTEGER)
             ELSE DATE '1992-01-01' + CAST((mix(t.i, {S}+16) % 1675 + (CASE WHEN mix(t.i, {S}+16) % 1675 >= 1096 THEN 731 ELSE 0 END)) AS INTEGER)
        END AS o_orderdate,
        '1' AS o_orderpriority, 'K' AS o_clerk, 0 AS o_shippriority, '' AS o_comment, 1 + mix(t.i, {S}+17) % 7 AS nlines, t.i AS i
    FROM range({n_orders}) t(i)""")
con.execute("""CREATE TABLE li_idx AS SELECT o.i AS oi, o.o_orderdate AS od, ln FROM orders o, range(7) r(ln) WHERE ln < o.nlines""")
con.execute(f"""CREATE TABLE lineitem AS
    SELECT (x.oi + 1) * {SH} AS l_orderkey, (pidx + 1) * {SH} AS l_partkey,
        (ps_supp(pidx, mix(x.oi * 8 + x.ln, {S}+19) % 4) + 1) * {SH} AS l_suppkey,
        x.ln + 1 AS l_linenumber,
        CAST(1 + mix(x.oi * 8 + x.ln, {S}+20) % 50 AS DECIMAL(15,2)) AS l_quantity,
        CAST((1 + mix(x.oi * 8 + x.ln, {S}+20) % 50) * (900 + (mix(pidx, {S}+8) % 100000) / 100.0) AS DECIMAL(15,2)) AS l_extendedprice,
        CAST((mix(x.oi * 8 + x.ln, {S}+21) % 11) / 100.0 AS DECIMAL(15,2)) AS l_discount,
        CAST((mix(x.oi * 8 + x.ln, {S}+22) % 9) / 100.0 AS DECIMAL(15,2)) AS l_tax,
        'N' AS l_returnflag, 'O' AS l_linestatus,
        x.od + 1 + CAST(mix(x.oi * 8 + x.ln, {S}+23) % 120 AS INTEGER) AS l_shipdate,
        x.od + 30 AS l_commitdate, x.od + 150 AS l_receiptdate,
        'D' AS l_shipinstruct, 'A' AS l_shipmode, '' AS l_comment, mix(x.oi * 8 + x.ln, {S}+24) AS ord
    FROM (SELECT oi, od, ln, mix(oi * 8 + ln, {S}+18) % {n_part} AS pidx FROM li_idx) x""")

def out(table, select):
    gendb_case.write_table(run, table, select, con)

out("region", "SELECT r_regionkey, r_name, r_comment FROM region ORDER BY mix(i, %d)" % (S + 30))
out("nation", "SELECT n_nationkey, n_name, n_regionkey, n_comment FROM nation ORDER BY mix(i, %d)" % (S + 31))
out("supplier", "SELECT s_suppkey, s_name, s_address, s_nationkey, s_phone, s_acctbal, s_comment FROM supplier ORDER BY mix(i, %d)" % (S + 32))
out("customer", "SELECT c_custkey, c_name, c_address, c_nationkey, c_phone, c_acctbal, c_mktsegment, c_comment FROM customer ORDER BY mix(i, %d)" % (S + 33))
out("part", "SELECT p_partkey, p_name, p_mfgr, p_brand, p_type, p_size, p_container, p_retailprice, p_comment FROM part ORDER BY mix(i, %d)" % (S + 34))
out("partsupp", "SELECT ps_partkey, ps_suppkey, ps_availqty, ps_supplycost, ps_comment FROM partsupp ORDER BY ord")
out("orders", "SELECT o_orderkey, o_custkey, o_orderstatus, o_totalprice, o_orderdate, o_orderpriority, o_clerk, o_shippriority, o_comment FROM orders ORDER BY mix(i, %d)" % (S + 35))
out("lineitem", """SELECT l_orderkey, l_partkey, l_suppkey, l_linenumber, l_quantity, l_extendedprice, l_discount, l_tax,
    l_returnflag, l_linestatus, l_shipdate, l_commitdate, l_receiptdate, l_shipinstruct, l_shipmode, l_comment
    FROM lineitem ORDER BY ord""")
