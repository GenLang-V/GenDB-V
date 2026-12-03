# Case "scrambled": every key is a sparse pseudo-random 61-bit value, every table is stored in a pseudo-random
# row order, nation and region are large tables with sparse keys, and p_type is Zipf-like skewed (one type covers
# about a fifth of the parts). All columns are generated in bulk by DuckDB SQL; the output is written once.
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

# about 175 text bytes per lineitem row with its share of the other tables
nl_target = max(2000, data_bytes // 175)
n_orders = max(500, nl_target // 4)
n_cust = max(50, n_orders // 10)
n_part = max(100, nl_target // 30)
n_supp = max(20, nl_target // 600)
n_nation = 20000 if data_bytes > 50_000_000 else 200
n_region = 2000 if data_bytes > 50_000_000 else 40

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

M61 = 2305843009213693952  # 2^61
# bijective scramble of 0..2^61-1 (odd multiplier mod 2^61), salted per use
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

con.execute("CREATE TABLE rname(i BIGINT, name VARCHAR)")
con.executemany("INSERT INTO rname VALUES (?, ?)", list(enumerate(regions)))
con.execute("CREATE TABLE nname(i BIGINT, name VARCHAR, ri BIGINT)")
con.executemany("INSERT INTO nname VALUES (?, ?, ?)", [(i, n, r) for i, (n, r) in enumerate(nations)])
con.execute("CREATE TABLE ptypes(i BIGINT, name VARCHAR)")
con.executemany("INSERT INTO ptypes VALUES (?, ?)", list(enumerate(types)))

# region / nation: the first rows (by index) carry the TPC-H names, the rest synthetic names
con.execute(f"""CREATE TABLE region AS
    SELECT mix(i, {S}+1) + 1 AS r_regionkey, coalesce(rn.name, 'R' || i) AS r_name, '' AS r_comment, i
    FROM range({n_region}) t(i) LEFT JOIN rname rn USING (i)""")
con.execute(f"""CREATE TABLE nation AS
    SELECT mix(i, {S}+2) + 1 AS n_nationkey, coalesce(nn.name, 'N' || i) AS n_name,
        mix(coalesce(nn.ri, mix(i, {S}+3) % {n_region}), {S}+1) + 1 AS n_regionkey, '' AS n_comment, i
    FROM range({n_nation}) t(i) LEFT JOIN nname nn USING (i)""")
# 60% of the referencing rows point at the 25 named nations, the rest anywhere
con.execute(f"""CREATE MACRO pick_nation(x, s) AS
    mix(CASE WHEN mix(x, s) % 10 < 6 THEN mix(x, s + 1) % 25 ELSE mix(x, s + 2) % {n_nation} END, {S}+2) + 1""")

con.execute(f"""CREATE TABLE supplier AS
    SELECT mix(i, {S}+4) + 1 AS s_suppkey, 'S' || i AS s_name, '' AS s_address, pick_nation(i, {S}+5) AS s_nationkey,
        '' AS s_phone, CAST((mix(i, {S}+6) % 1000000) / 100.0 AS DECIMAL(15,2)) AS s_acctbal, '' AS s_comment, i
    FROM range({n_supp}) t(i)""")
con.execute(f"""CREATE TABLE customer AS
    SELECT mix(i, {S}+7) + 1 AS c_custkey, 'C' || i AS c_name, '' AS c_address, pick_nation(i, {S}+8) AS c_nationkey,
        '' AS c_phone, CAST((mix(i, {S}+9) % 1000000) / 100.0 AS DECIMAL(15,2)) AS c_acctbal, 'B' AS c_mktsegment,
        '' AS c_comment, i
    FROM range({n_cust}) t(i)""")
# type rank floor(150 * u^3): rank 0 about 19% of the parts
con.execute(f"""CREATE TABLE part AS
    SELECT mix(t.i, {S}+10) + 1 AS p_partkey, 'P' || t.i AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
        pt.name AS p_type, 1 + mix(t.i, {S}+12) % 50 AS p_size, 'C' AS p_container,
        CAST(900 + (mix(t.i, {S}+13) % 100000) / 100.0 AS DECIMAL(15,2)) AS p_retailprice, '' AS p_comment, t.i AS i
    FROM range({n_part}) t(i)
    JOIN ptypes pt ON pt.i = least(149, CAST(floor(150 * pow((mix(t.i, {S}+11) % 1000003) / 1000003.0, 3)) AS BIGINT))""")
# four suppliers per part, spread over the supplier indexes
con.execute(f"""CREATE MACRO ps_supp(pi, j) AS (pi + j * ({n_supp} // 4 + 1)) % {n_supp}""")
con.execute(f"""CREATE TABLE partsupp AS
    SELECT p.p_partkey AS ps_partkey, s.s_suppkey AS ps_suppkey, 1 + mix(p.i * 4 + j, {S}+14) % 9999 AS ps_availqty,
        CAST(1 + (mix(p.i * 4 + j, {S}+15) % 100000) / 100.0 AS DECIMAL(15,2)) AS ps_supplycost, '' AS ps_comment,
        mix(p.i * 4 + j, {S}+16) AS ord
    FROM part p, range(4) r(j), supplier s WHERE s.i = ps_supp(p.i, j)""")
# order dates uniform over 1992-01-01 .. 1998-08-02 (2405 days)
con.execute(f"""CREATE TABLE orders AS
    SELECT mix(t.i, {S}+17) + 1 AS o_orderkey, c.c_custkey AS o_custkey, 'O' AS o_orderstatus,
        CAST((mix(t.i, {S}+19) % 50000000) / 100.0 AS DECIMAL(15,2)) AS o_totalprice,
        DATE '1992-01-01' + CAST(mix(t.i, {S}+20) % 2406 AS INTEGER) AS o_orderdate, '1' AS o_orderpriority,
        'K' AS o_clerk, 0 AS o_shippriority, '' AS o_comment, 1 + mix(t.i, {S}+21) % 7 AS nlines, t.i AS i
    FROM range({n_orders}) t(i) JOIN customer c ON c.i = mix(t.i, {S}+18) % {n_cust}""")
con.execute(f"""CREATE TABLE lineitem AS
    SELECT o.o_orderkey AS l_orderkey, p.p_partkey AS l_partkey, s.s_suppkey AS l_suppkey, ln + 1 AS l_linenumber,
        CAST(1 + mix(o.i * 8 + ln, {S}+28) % 50 AS DECIMAL(15,2)) AS l_quantity,
        CAST((1 + mix(o.i * 8 + ln, {S}+28) % 50) * (900 + (mix(p.i, {S}+13) % 100000) / 100.0) AS DECIMAL(15,2)) AS l_extendedprice,
        CAST((mix(o.i * 8 + ln, {S}+24) % 11) / 100.0 AS DECIMAL(15,2)) AS l_discount,
        CAST((mix(o.i * 8 + ln, {S}+25) % 9) / 100.0 AS DECIMAL(15,2)) AS l_tax,
        'N' AS l_returnflag, 'O' AS l_linestatus,
        o.o_orderdate + 1 + CAST(mix(o.i * 8 + ln, {S}+26) % 120 AS INTEGER) AS l_shipdate,
        o.o_orderdate + 30 AS l_commitdate, o.o_orderdate + 150 AS l_receiptdate,
        'D' AS l_shipinstruct, 'A' AS l_shipmode, '' AS l_comment, mix(o.i * 8 + ln, {S}+27) AS ord
    FROM (SELECT o_orderkey, o_orderdate, nlines, i FROM orders) o, range(7) r(ln),
        part p, supplier s
    WHERE ln < o.nlines
      AND p.i = mix(o.i * 8 + ln, {S}+22) % {n_part}
      AND s.i = ps_supp(p.i, mix(o.i * 8 + ln, {S}+23) % 4)""")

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
