"""Q20 case "intl": part names with non-ASCII characters and a nation table whose names repeat.

- part: every name ends with a word holding a non-ASCII character (UTF-8 multi-byte), the first four words are
  ASCII colors, so ASCII patterns ('%green%', 'forest%') keep their usual selectivity.
- nation: NN rows with unique keys; a quarter of them are named CANADA (n_name is not declared unique), one is
  named PERU, the others have names of their own. Suppliers and customers reference all nation rows.
- keys dense and in key order, two suppliers per part, lineitem pairs uniform, shipdates uniform over 7 years.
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
P = max(100, L // 5)
S = max(100, L // 50)
NN = S
C = 1000

COLORS = ("almond antique aquamarine azure beige bisque black blanched blue blush brown burlywood burnished "
          "chartreuse chiffon chocolate coral cornflower cornsilk cream cyan dark deep dim dodger drab firebrick "
          "floral forest frosted gainsboro ghost goldenrod green grey honeydew hot indian ivory khaki lace lavender "
          "lawn lemon light lime linen magenta maroon medium metallic midnight mint misty moccasin navajo navy olive "
          "orange orchid pale papaya peach peru pink plum powder puff purple red rose rosy royal saddle salmon sandy "
          "seashell sienna sky slate smoke snow spring steel tan thistle tomato turquoise violet wheat white yellow").split()
INTL = ("grün rosé crème café jalapeño smörgås ñandú façade naïve über fiancé mañana œuvre straße déjà piñata "
        "señor blé été år ångström müsli crêpe soufflé").split()
con.execute("CREATE TABLE colors AS SELECT unnest(range(?::BIGINT)) AS i, unnest(?::VARCHAR[]) AS w", [len(COLORS), COLORS])
con.execute("CREATE TABLE intl AS SELECT unnest(range(?::BIGINT)) AS i, unnest(?::VARCHAR[]) AS w", [len(INTL), INTL])
NC = len(COLORS)
NI = len(INTL)


def h(*args):
    a = ", ".join(str(x) for x in args)
    return f"(hash({a}, {seed}) >> 1)::BIGINT"


# ---- part: four ASCII colors and one non-ASCII word
con.execute(f"CREATE TABLE pw AS SELECT i, {h('i', 1)} % {NC} AS c0, {h('i', 10)} % {NC} AS c1, {h('i', 11)} % {NC} AS c2, "
            f"{h('i', 12)} % {NC} AS c3, {h('i', 13)} % {NI} AS c4 FROM range({P}) t(i)")
gendb_case.write_table(run, "part", f"""
    SELECT (pw.i + 1)::BIGINT AS p_partkey,
           a.w || ' ' || b.w || ' ' || c.w || ' ' || d.w || ' ' || e.w AS p_name,
           'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type, 1::BIGINT AS p_size, 'C' AS p_container,
           1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment
    FROM pw JOIN colors a ON a.i = pw.c0 JOIN colors b ON b.i = pw.c1 JOIN colors c ON c.i = pw.c2
         JOIN colors d ON d.i = pw.c3 JOIN intl e ON e.i = pw.c4
    ORDER BY pw.i""", con)

# ---- nation: NN rows, a quarter named CANADA, row 1 named PERU
gendb_case.write_table(run, "nation", f"""
    SELECT i::BIGINT AS n_nationkey,
           CASE WHEN i % 4 = 0 THEN 'CANADA' WHEN i = 1 THEN 'PERU' ELSE 'NATION#' || i::VARCHAR END AS n_name,
           (i % 5)::BIGINT AS n_regionkey, '' AS n_comment
    FROM range({NN}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "region", "SELECT i::BIGINT AS r_regionkey, 'R' || i AS r_name, '' AS r_comment FROM range(5) t(i)", con)

# ---- supplier: nation rows spread by hash; supplier 0 is in PERU so that PERU has suppliers
gendb_case.write_table(run, "supplier", f"""
    SELECT (t.i + 1)::BIGINT AS s_suppkey, 'Supplier#' || lpad(t.i::VARCHAR, 9, '0') AS s_name,
           substr(md5(t.i::VARCHAR), 1, 10 + {h('t.i', 3)} % 20) AS s_address,
           (CASE WHEN t.i % 97 = 0 THEN 1 ELSE {h('t.i', 4)} % {NN} END)::BIGINT AS s_nationkey,
           '' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment
    FROM range({S}) t(i) ORDER BY t.i""", con)

# ---- partsupp: part i has suppliers (i + j * (S // 2 + 1)) % S, j < 2
con.execute(f"""CREATE TABLE ps AS SELECT i, j, (i + j * ({S} // 2 + 1)) % {S} AS s, 1 + {h('i', 'j', 6)} % 9999 AS aq
                FROM range({P}) t(i), range(2) r(j)""")
gendb_case.write_table(run, "partsupp", f"""
    SELECT (i + 1)::BIGINT AS ps_partkey, (s + 1)::BIGINT AS ps_suppkey, aq::BIGINT AS ps_availqty,
           1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
    FROM ps ORDER BY i, j""", con)

# ---- customer, orders
gendb_case.write_table(run, "customer", f"""
    SELECT (t.i + 1)::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, (t.i % {NN})::BIGINT AS c_nationkey,
           '' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment
    FROM range({C}) t(i) ORDER BY t.i""", con)
gendb_case.write_table(run, "orders", f"""
    SELECT (o + 1)::BIGINT AS o_orderkey, (1 + o % {C})::BIGINT AS o_custkey, 'O' AS o_orderstatus,
           0.00::DECIMAL(15,2) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk,
           0::BIGINT AS o_shippriority, '' AS o_comment
    FROM range({O}) t(o)""", con)

# ---- lineitem: row r -> order r // 4, line r % 4 + 1; a uniform part and one of its two suppliers
gendb_case.write_table(run, "lineitem", f"""
    WITH lr AS (SELECT r, {h('r', 7)} % {P} AS i, {h('r', 8)} % 2 AS j FROM range({L}) t(r))
    SELECT (r // 4 + 1)::BIGINT AS l_orderkey, (i + 1)::BIGINT AS l_partkey,
           ((i + j * ({S} // 2 + 1)) % {S} + 1)::BIGINT AS l_suppkey,
           (r % 4 + 1)::BIGINT AS l_linenumber, (1 + {h('r', 10)} % 50)::DECIMAL(15,2) AS l_quantity,
           0.00::DECIMAL(15,2) AS l_extendedprice, 0.00::DECIMAL(15,2) AS l_discount, 0.00::DECIMAL(15,2) AS l_tax,
           'N' AS l_returnflag, 'O' AS l_linestatus, DATE '1992-01-02' + ({h('r', 9)} % 2526)::INTEGER AS l_shipdate,
           DATE '1995-01-01' AS l_commitdate, DATE '1995-01-01' AS l_receiptdate, '' AS l_shipinstruct,
           '' AS l_shipmode, '' AS l_comment
    FROM lr ORDER BY r""", con)
