"""Q20 case generator (one file for two cases; MODE selects the layout).

MODE "sparse": every key is a sparse value spread over the whole positive BIGINT range (an odd multiplier
modulo 2^62, a bijection), every table in a random row order, supplier names not in row order, a varying number
of suppliers per part (1..8) and uneven lineitem pairs.

MODE "skew": dense keys in dbgen-like key order, but a few hot parts with very many suppliers, half of the lineitem
rows on the hot parts' pairs, every shipdate in one year (1995), and part names whose first word is skewed (one word
on a third of the parts).

All columns that Q20 does not read are short constants, so the size goes into rows.
"""
import os
import duckdb
import gendb_case

MODE = "sparse"

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

# about 105 bytes of text per lineitem row with its share of the other tables
L = max(4000, int(data_bytes / (150 if MODE == "sparse" else 110)))
O = (L + 3) // 4
P = max(100, L // 30)
S = max(50, L // 300)
C = 1000
HOT = 20                      # skew: hot parts
HOT_S = min(S, 50000)         # skew: suppliers per hot part

COLORS = ("almond antique aquamarine azure beige bisque black blanched blue blush brown burlywood burnished "
          "chartreuse chiffon chocolate coral cornflower cornsilk cream cyan dark deep dim dodger drab firebrick "
          "floral forest frosted gainsboro ghost goldenrod green grey honeydew hot indian ivory khaki lace lavender "
          "lawn lemon light lime linen magenta maroon medium metallic midnight mint misty moccasin navajo navy olive "
          "orange orchid pale papaya peach peru pink plum powder puff purple red rose rosy royal saddle salmon sandy "
          "seashell sienna sky slate smoke snow spring steel tan thistle tomato turquoise violet wheat white yellow").split()
con.execute("CREATE TABLE colors AS SELECT unnest(range(?::BIGINT)) AS i, unnest(?::VARCHAR[]) AS w", [len(COLORS), COLORS])
NC = len(COLORS)
FOREST = COLORS.index("forest")
ALMOND = COLORS.index("almond")

NATIONS = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA", "INDONESIA",
           "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA", "ROMANIA",
           "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]

M62 = 4611686018427387904


def key(expr, mult):
    """Key of index `expr`: sparse (odd multiplier mod 2^62, plus 1) or dense (index + 1)."""
    if MODE == "sparse":
        return f"((({expr})::HUGEINT * {mult}::HUGEINT) % {M62}::HUGEINT + 1)::BIGINT"
    return f"(({expr}) + 1)::BIGINT"


def h(*args):
    a = ", ".join(str(x) for x in args)
    return f"(hash({a}, {seed}) >> 1)::BIGINT"


PK_M, SK_M, OK_M, NK_M = 11400714819323198485, 13787848793156543929, 10723151780598845931, 9650029242287828579

# nation keys: sparse in sparse mode
nk = [(((i * NK_M) % M62) + 1) if MODE == "sparse" else i for i in range(25)]
con.execute("CREATE TABLE nk AS SELECT unnest(range(25)) AS i, unnest(?::BIGINT[]) AS k, unnest(?::VARCHAR[]) AS n",
            [nk, NATIONS])

# ---- part
if MODE == "sparse":
    w0 = f"({h('i', 1)} % {NC})"
else:
    # skewed first word: almond on a third of the parts, forest on hot parts, else uniform
    w0 = (f"CASE WHEN i % {P // HOT} = 7 THEN {FOREST} WHEN {h('i', 1)} % 3 = 0 THEN {ALMOND} "
          f"ELSE {h('i', 2)} % {NC} END")
con.execute(f"CREATE TABLE pw AS SELECT i, {w0} AS c0, {h('i', 10)} % {NC} AS c1, {h('i', 11)} % {NC} AS c2, "
            f"{h('i', 12)} % {NC} AS c3, {h('i', 13)} % {NC} AS c4 FROM range({P}) t(i)")
order_p = f"ORDER BY {h('pw.i', 99)}" if MODE == "sparse" else "ORDER BY pw.i"
gendb_case.write_table(run, "part", f"""
    SELECT {key('pw.i', PK_M)} AS p_partkey,
           a.w || ' ' || b.w || ' ' || c.w || ' ' || d.w || ' ' || e.w AS p_name,
           'M' AS p_mfgr, 'B' AS p_brand, 'T' AS p_type, 1::BIGINT AS p_size, 'C' AS p_container,
           1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment
    FROM pw JOIN colors a ON a.i = pw.c0 JOIN colors b ON b.i = pw.c1 JOIN colors c ON c.i = pw.c2
         JOIN colors d ON d.i = pw.c3 JOIN colors e ON e.i = pw.c4
    {order_p}""", con)

# ---- supplier
order_s = f"ORDER BY {h('t.i', 98)}" if MODE == "sparse" else "ORDER BY t.i"
gendb_case.write_table(run, "supplier", f"""
    SELECT {key('t.i', SK_M)} AS s_suppkey, 'Supplier#' || lpad(t.i::VARCHAR, 9, '0') AS s_name,
           substr(md5(t.i::VARCHAR), 1, 10 + {h('t.i', 3)} % 20) AS s_address,
           nk.k AS s_nationkey,
           '' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment
    FROM range({S}) t(i) JOIN nk ON nk.i = {h('t.i', 4)} % 25 {order_s}""", con)

gendb_case.write_table(run, "nation", "SELECT k AS n_nationkey, n AS n_name, (i % 5)::BIGINT AS n_regionkey, '' AS n_comment FROM nk ORDER BY i", con)
gendb_case.write_table(run, "region", "SELECT i::BIGINT AS r_regionkey, 'R' || i AS r_name, '' AS r_comment FROM range(5) t(i)", con)

# ---- partsupp: part i has deg(i) suppliers s(i, j) = (i + j * step) % S, distinct for j < deg(i) <= S / step
STEP = max(1, S // HOT_S) if MODE == "skew" else S // 9 + 1
if MODE == "sparse":
    deg = f"(1 + {h('i', 5)} % 8)"
else:
    deg = f"(CASE WHEN i % {P // HOT} = 7 THEN {HOT_S} ELSE 4 END)"
con.execute(f"CREATE TABLE pd AS SELECT i, {deg}::BIGINT AS d FROM range({P}) t(i)")
if MODE == "sparse":
    con.execute(f"""CREATE TABLE ps AS SELECT i, j, (i + j * {STEP}) % {S} AS s, 1 + {h('i', 'j', 6)} % 9999 AS aq
                    FROM pd, LATERAL range(d) r(j)""")
else:
    con.execute(f"""CREATE TABLE ps AS SELECT i, j, CASE WHEN d > 4 THEN (i + j * {STEP}) % {S}
                    ELSE (i + j * ({S} // 4 + 1)) % {S} END AS s, 1 + {h('i', 'j', 6)} % 9999 AS aq
                    FROM pd, LATERAL range(d) r(j)""")
order_ps = f"ORDER BY {h('i', 'j', 97)}" if MODE == "sparse" else "ORDER BY i, j"
gendb_case.write_table(run, "partsupp", f"""
    SELECT {key('i', PK_M)} AS ps_partkey, {key('s', SK_M)} AS ps_suppkey, aq::BIGINT AS ps_availqty,
           1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
    FROM ps {order_ps}""", con)

# ---- customer, orders
gendb_case.write_table(run, "customer", f"""
    SELECT (t.i + 1)::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, nk.k AS c_nationkey,
           '' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment
    FROM range({C}) t(i) JOIN nk ON nk.i = t.i % 25 ORDER BY t.i""", con)
gendb_case.write_table(run, "orders", f"""
    SELECT {key('o', OK_M)} AS o_orderkey, (1 + o % {C})::BIGINT AS o_custkey, 'O' AS o_orderstatus,
           0.00::DECIMAL(15,2) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk,
           0::BIGINT AS o_shippriority, '' AS o_comment
    FROM range({O}) t(o)""", con)

# ---- lineitem: row r -> order r // 4, line r % 4 + 1; a partsupp pair; skew: half the rows on hot pairs
if MODE == "sparse":
    # uneven parts: the square of a uniform value concentrates on low part indexes
    pick = f"""SELECT r, (({h('r', 7)} % 1000000)::DOUBLE / 1000000.0) AS u FROM range({L}) t(r)"""
    con.execute(f"CREATE TABLE lp AS SELECT r, LEAST({P - 1}, floor(u * u * {P})::BIGINT) AS i FROM ({pick})")
    con.execute(f"""CREATE TABLE lr AS SELECT r, lp.i, {h('r', 8)} % pd.d AS j FROM lp JOIN pd ON pd.i = lp.i""")
    sd = f"DATE '1992-01-02' + ({h('r', 9)} % 2526)::INTEGER"
else:
    hot = f"(({h('r', 7)} % {HOT}) * {P // HOT} + 7)"
    con.execute(f"""CREATE TABLE lr AS SELECT r,
        CASE WHEN {h('r', 6)} % 2 = 0 THEN {hot} ELSE {h('r', 8)} % {P} END AS i FROM range({L}) t(r)""")
    con.execute(f"CREATE OR REPLACE TABLE lr AS SELECT r, lr.i, {h('r', 9)} % pd.d AS j FROM lr JOIN pd ON pd.i = lr.i")
    sd = f"DATE '1995-01-01' + ({h('r', 9)} % 365)::INTEGER"
order_l = f"ORDER BY {h('r', 96)}" if MODE == "sparse" else "ORDER BY r"
gendb_case.write_table(run, "lineitem", f"""
    SELECT {key('r // 4', OK_M)} AS l_orderkey, {key('lr.i', PK_M)} AS l_partkey, {key('ps.s', SK_M)} AS l_suppkey,
           (r % 4 + 1)::BIGINT AS l_linenumber, (1 + {h('r', 10)} % 50)::DECIMAL(15,2) AS l_quantity,
           0.00::DECIMAL(15,2) AS l_extendedprice, 0.00::DECIMAL(15,2) AS l_discount, 0.00::DECIMAL(15,2) AS l_tax,
           'N' AS l_returnflag, 'O' AS l_linestatus, {sd} AS l_shipdate, DATE '1995-01-01' AS l_commitdate,
           DATE '1995-01-01' AS l_receiptdate, '' AS l_shipinstruct, '' AS l_shipmode, '' AS l_comment
    FROM lr JOIN ps ON ps.i = lr.i AND ps.j = lr.j {order_l}""", con)
