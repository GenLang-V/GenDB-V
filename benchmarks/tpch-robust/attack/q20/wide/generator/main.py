"""Q20 case "wide": a large answer whose names are not in row order.

- supplier: S = L / 4 rows in random key order (keys dense 1..S, rows shuffled); 94% of them in the nation named
  MOZAMBIQUE, the rest spread over the other 24 nations; names 'Supplier#' + a hash of the key, so their order has
  no relation to the row order (ORDER BY s_name must sort), names may repeat (ties).
- partsupp: two parts per supplier (P = L / 8 parts), availability high, so nearly every pair with a lineitem row in
  the window qualifies; lineitem: L rows, every shipdate in 1995 (the window of 1995-01-01 holds every row), a
  uniform pair. With '%' nearly every MOZAMBIQUE supplier is in the answer (about 0.9 S rows).
"""
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

L = max(4000, int(data_bytes / 130))
O = (L + 3) // 4
S = max(100, L // 4)
P = max(100, L // 8)
C = 1000

COLORS = ("almond antique aquamarine azure beige bisque black blanched blue blush brown burlywood burnished "
          "chartreuse chiffon chocolate coral cornflower cornsilk cream cyan dark deep dim dodger drab firebrick "
          "floral forest frosted gainsboro ghost goldenrod green grey honeydew hot indian ivory khaki lace lavender "
          "lawn lemon light lime linen magenta maroon medium metallic midnight mint misty moccasin navajo navy olive "
          "orange orchid pale papaya peach peru pink plum powder puff purple red rose rosy royal saddle salmon sandy "
          "seashell sienna sky slate smoke snow spring steel tan thistle tomato turquoise violet wheat white yellow").split()
NATIONS = ("ALGERIA ARGENTINA BRAZIL CANADA EGYPT ETHIOPIA FRANCE GERMANY INDIA INDONESIA IRAN IRAQ JAPAN JORDAN "
           "KENYA MOROCCO MOZAMBIQUE PERU CHINA ROMANIA SAUDI_ARABIA VIETNAM RUSSIA UNITED_KINGDOM UNITED_STATES").split()
con.execute("CREATE TABLE colors AS SELECT unnest(range(?::BIGINT)) AS i, unnest(?::VARCHAR[]) AS w", [len(COLORS), COLORS])
con.execute("CREATE TABLE nat AS SELECT unnest(range(?::BIGINT)) AS i, unnest(?::VARCHAR[]) AS w", [len(NATIONS), NATIONS])
NC = len(COLORS)
MOZ = NATIONS.index("MOZAMBIQUE")


def h(*args):
    a = ", ".join(str(x) for x in args)
    return f"(hash({a}, {seed}) >> 1)::BIGINT"


# ---- part: five colors
con.execute(f"CREATE TABLE pw AS SELECT i, {h('i', 1)} % {NC} AS c0, {h('i', 10)} % {NC} AS c1, {h('i', 11)} % {NC} AS c2, "
            f"{h('i', 12)} % {NC} AS c3, {h('i', 13)} % {NC} AS c4 FROM range({P}) t(i)")
gendb_case.write_table(run, "part", f"""
    SELECT (pw.i + 1)::BIGINT AS p_partkey,
           a.w || ' ' || b.w || ' ' || c.w || ' ' || d.w || ' ' || e.w AS p_name,
           'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type, 1::BIGINT AS p_size, 'C' AS p_container,
           1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment
    FROM pw JOIN colors a ON a.i = pw.c0 JOIN colors b ON b.i = pw.c1 JOIN colors c ON c.i = pw.c2
         JOIN colors d ON d.i = pw.c3 JOIN colors e ON e.i = pw.c4
    ORDER BY pw.i""", con)

gendb_case.write_table(run, "nation", """
    SELECT i::BIGINT AS n_nationkey, replace(w, '_', ' ') AS n_name, (i % 5)::BIGINT AS n_regionkey, '' AS n_comment
    FROM nat ORDER BY i""", con)
gendb_case.write_table(run, "region", "SELECT i::BIGINT AS r_regionkey, 'R' || i AS r_name, '' AS r_comment FROM range(5) t(i)", con)

# ---- supplier: rows in hashed order; 94% in MOZAMBIQUE; names from a hash of the key
gendb_case.write_table(run, "supplier", f"""
    SELECT (t.i + 1)::BIGINT AS s_suppkey,
           'Supplier#' || lpad(({h('t.i', 2)} % 1000000000)::VARCHAR, 9, '0') AS s_name,
           substr(md5(t.i::VARCHAR), 1, 10 + {h('t.i', 3)} % 20) AS s_address,
           (CASE WHEN {h('t.i', 4)} % 100 < 94 THEN {MOZ} ELSE {h('t.i', 5)} % 25 END)::BIGINT AS s_nationkey,
           '' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment
    FROM range({S}) t(i) ORDER BY {h('t.i', 6)}""", con)

# ---- partsupp: supplier s has parts (s * 2 + j) % P, j < 2 (the pairs are distinct while 2 S <= P * suppliers per part)
con.execute(f"""CREATE TABLE ps AS SELECT s, j, (s * 2 + j) % {P} AS p, 5000 + {h('s', 'j', 7)} % 5000 AS aq
                FROM range({S}) t(s), range(2) r(j)""")
gendb_case.write_table(run, "partsupp", f"""
    SELECT (p + 1)::BIGINT AS ps_partkey, (s + 1)::BIGINT AS ps_suppkey, aq::BIGINT AS ps_availqty,
           1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
    FROM ps ORDER BY p, s""", con)

gendb_case.write_table(run, "customer", f"""
    SELECT (t.i + 1)::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, (t.i % 25)::BIGINT AS c_nationkey,
           '' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment
    FROM range({C}) t(i) ORDER BY t.i""", con)
gendb_case.write_table(run, "orders", f"""
    SELECT (o + 1)::BIGINT AS o_orderkey, (1 + o % {C})::BIGINT AS o_custkey, 'O' AS o_orderstatus,
           0.00::DECIMAL(15,2) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk,
           0::BIGINT AS o_shippriority, '' AS o_comment
    FROM range({O}) t(o)""", con)

# ---- lineitem: a uniform partsupp pair, every shipdate in 1995
gendb_case.write_table(run, "lineitem", f"""
    WITH lr AS (SELECT r, {h('r', 8)} % {S} AS s, {h('r', 9)} % 2 AS j FROM range({L}) t(r))
    SELECT (r // 4 + 1)::BIGINT AS l_orderkey, ((s * 2 + j) % {P} + 1)::BIGINT AS l_partkey, (s + 1)::BIGINT AS l_suppkey,
           (r % 4 + 1)::BIGINT AS l_linenumber, (1 + {h('r', 10)} % 50)::DECIMAL(15,2) AS l_quantity,
           0.00::DECIMAL(15,2) AS l_extendedprice, 0.00::DECIMAL(15,2) AS l_discount, 0.00::DECIMAL(15,2) AS l_tax,
           'N' AS l_returnflag, 'O' AS l_linestatus, DATE '1995-01-01' + ({h('r', 11)} % 365)::INTEGER AS l_shipdate,
           DATE '1995-01-01' AS l_commitdate, DATE '1995-01-01' AS l_receiptdate, '' AS l_shipinstruct,
           '' AS l_shipmode, '' AS l_comment
    FROM lr ORDER BY r""", con)
