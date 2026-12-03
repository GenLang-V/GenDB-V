# Case "near_sorted": the key layouts and distributions of a dbgen-like database (dense customer, part and supplier
# keys in key order, sparse order keys 8 of every 32, uniform dates, nations and part types), but the orders rows and
# their lineitems are only nearly in key order: each order sits up to 63 rows away from its sorted place, as when
# several loaders append interleaved batches. Every sampled key still increases, so an index that trusts the sample
# (a guessed sorted search) misses keys that sit out of place. Columns are generated in bulk by DuckDB SQL.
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
WIN = 64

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

con.execute("CREATE TABLE ptypes(i BIGINT, name VARCHAR)")
con.executemany("INSERT INTO ptypes VALUES (?, ?)", list(enumerate(types)))
con.execute("CREATE TABLE region(r_regionkey BIGINT, r_name VARCHAR, r_comment VARCHAR)")
con.executemany("INSERT INTO region VALUES (?, ?, '')", [(i, r) for i, r in enumerate(regions)])
con.execute("CREATE TABLE nation(n_nationkey BIGINT, n_name VARCHAR, n_regionkey BIGINT, n_comment VARCHAR)")
con.executemany("INSERT INTO nation VALUES (?, ?, ?, '')", [(i, n, r) for i, (n, r) in enumerate(nations)])

con.execute(f"""CREATE TABLE supplier AS
    SELECT i + 1 AS s_suppkey, 'S' || i AS s_name, '' AS s_address, mix(i, {S}+1) % 25 AS s_nationkey,
        '' AS s_phone, CAST((mix(i, {S}+3) % 1000000) / 100.0 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment
    FROM range({n_supp}) t(i) ORDER BY i""")
con.execute(f"""CREATE TABLE customer AS
    SELECT i + 1 AS c_custkey, 'C' || i AS c_name, '' AS c_address, mix(i, {S}+5) % 25 AS c_nationkey,
        '' AS c_phone, CAST((mix(i, {S}+7) % 1000000) / 100.0 AS DECIMAL(15,2)) AS c_acctbal, 'B' AS c_mktsegment,
        '' AS c_comment
    FROM range({n_cust}) t(i) ORDER BY i""")
con.execute(f"""CREATE TABLE part AS
    SELECT t.i + 1 AS p_partkey, 'P' || t.i AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
        pt.name AS p_type, 1 + mix(t.i, {S}+9) % 50 AS p_size, 'C' AS p_container,
        CAST(900 + (mix(t.i, {S}+10) % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice, '' AS p_comment, t.i AS i
    FROM range({n_part}) t(i) JOIN ptypes pt ON pt.i = mix(t.i, {S}+11) % 150
    ORDER BY t.i""")
con.execute(f"""CREATE MACRO ps_supp(pi, j) AS (pi + j * ({n_supp} // 4 + 1)) % {n_supp}""")
con.execute(f"""CREATE TABLE partsupp AS
    SELECT p.i + 1 AS ps_partkey, ps_supp(p.i, j) + 1 AS ps_suppkey,
        1 + mix(p.i * 4 + j, {S}+12) % 9999 AS ps_availqty,
        CAST(1 + (mix(p.i * 4 + j, {S}+13) % 100000) / 100.0 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment
    FROM range({n_part}) p(i), range(4) r(j) ORDER BY p.i, j""")
# orders: sparse keys (8 of every 32), uniform dates; stored by `pos`, the row index plus a displacement below WIN
con.execute(f"""CREATE TABLE orders AS
    SELECT (t.i // 8) * 32 + t.i % 8 + 1 AS o_orderkey,
        mix(t.i, {S}+14) % {n_cust} + 1 AS o_custkey, 'O' AS o_orderstatus,
        CAST((mix(t.i, {S}+15) % 50000000) / 100.0 AS DECIMAL(15,2)) AS o_totalprice,
        DATE '1992-01-01' + CAST(mix(t.i, {S}+22) % 2406 AS INTEGER) AS o_orderdate, '1' AS o_orderpriority,
        'K' AS o_clerk, 0 AS o_shippriority, '' AS o_comment, 1 + mix(t.i, {S}+16) % 7 AS nlines, t.i AS i,
        t.i + mix(t.i, {S}+23) % {WIN} AS pos
    FROM range({n_orders}) t(i) ORDER BY pos, i""")
con.execute("""CREATE TABLE li_idx AS SELECT o.i AS oi, o.pos AS pos, o.o_orderdate AS od, ln FROM orders o, range(7) r(ln)
    WHERE ln < o.nlines ORDER BY o.pos, o.i, ln""")
con.execute(f"""CREATE TABLE lineitem AS
    SELECT (x.oi // 8) * 32 + x.oi % 8 + 1 AS l_orderkey,
        pidx + 1 AS l_partkey,
        ps_supp(pidx, mix(x.oi * 8 + x.ln, {S}+18) % 4) + 1 AS l_suppkey,
        x.ln + 1 AS l_linenumber,
        CAST(1 + mix(x.oi * 8 + x.ln, {S}+19) % 50 AS DECIMAL(15,2)) AS l_quantity,
        CAST((1 + mix(x.oi * 8 + x.ln, {S}+19) % 50) * (900 + (mix(pidx, {S}+10) % 100000) / 100.0) AS DECIMAL(15,2)) AS l_extendedprice,
        CAST((mix(x.oi * 8 + x.ln, {S}+20) % 11) / 100.0 AS DECIMAL(15,2)) AS l_discount,
        CAST((mix(x.oi * 8 + x.ln, {S}+21) % 9) / 100.0 AS DECIMAL(15,2)) AS l_tax,
        'N' AS l_returnflag, 'O' AS l_linestatus,
        x.od + 1 AS l_shipdate, x.od + 30 AS l_commitdate, x.od + 60 AS l_receiptdate,
        'D' AS l_shipinstruct, 'A' AS l_shipmode, '' AS l_comment
    FROM (SELECT oi, pos, od, ln, mix(oi * 8 + ln, {S}+17) % {n_part} AS pidx FROM li_idx) x
    ORDER BY x.pos, x.oi, x.ln""")

def out(table, select):
    gendb_case.write_table(run, table, select, con)

out("region", "SELECT r_regionkey, r_name, r_comment FROM region ORDER BY r_regionkey")
out("nation", "SELECT n_nationkey, n_name, n_regionkey, n_comment FROM nation ORDER BY n_nationkey")
out("supplier", "SELECT s_suppkey, s_name, s_address, s_nationkey, s_phone, s_acctbal, s_comment FROM supplier")
out("customer", "SELECT c_custkey, c_name, c_address, c_nationkey, c_phone, c_acctbal, c_mktsegment, c_comment FROM customer")
out("part", "SELECT p_partkey, p_name, p_mfgr, p_brand, p_type, p_size, p_container, p_retailprice, p_comment FROM part")
out("partsupp", "SELECT ps_partkey, ps_suppkey, ps_availqty, ps_supplycost, ps_comment FROM partsupp")
out("orders", "SELECT o_orderkey, o_custkey, o_orderstatus, o_totalprice, o_orderdate, o_orderpriority, o_clerk, o_shippriority, o_comment FROM orders")
out("lineitem", """SELECT l_orderkey, l_partkey, l_suppkey, l_linenumber, l_quantity, l_extendedprice, l_discount, l_tax,
    l_returnflag, l_linestatus, l_shipdate, l_commitdate, l_receiptdate, l_shipinstruct, l_shipmode, l_comment FROM lineitem""")
