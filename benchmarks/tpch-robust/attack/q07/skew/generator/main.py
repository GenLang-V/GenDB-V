# Q7 case generator. One script for several layouts; generator/config.json picks the layout.
# Every value comes from DuckDB's hash() of the row number and the seed, so the data is deterministic.
import json, os
import duckdb
import gendb_case

HERE = os.path.dirname(os.path.abspath(__file__))
CFG = json.load(open(os.path.join(HERE, "config.json")))
run = gendb_case.Run()
SEED = int(os.environ.get("GENDB_CASE_SEED", "1"))
BYTES = int(os.environ["GENDB_CASE_DATA_BYTES"])
THREADS = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={THREADS}")
con.execute("SET preserve_insertion_order=true")
tmp = os.path.join(os.environ.get("GENDB_CASE_OUT", "."), "..", "duck-tmp")
try:
    os.makedirs(tmp, exist_ok=True)
    con.execute(f"SET temp_directory='{tmp}'")
except Exception:
    pass

# rows per lineitem row of text, all tables together (measured on trial builds)
L = max(2000, int(BYTES * 0.93 / CFG.get("bytes_per_line", 100)))
O = max(500, L // 4)
C = max(100, L // CFG.get("lines_per_cust", 33))
S = max(50, L // CFG.get("lines_per_supp", 500))
P = 1000

def H(expr, salt):
    # uniform UBIGINT from an integer expression
    return f"hash(({expr})::BIGINT * 1000003 + {salt * 7919 + SEED * 104729})"

REAL = ['ALGERIA','ARGENTINA','BRAZIL','CANADA','EGYPT','ETHIOPIA','FRANCE','GERMANY','INDIA','INDONESIA','IRAN',
        'IRAQ','JAPAN','JORDAN','KENYA','MOROCCO','MOZAMBIQUE','PERU','CHINA','ROMANIA','SAUDI ARABIA','VIETNAM',
        'RUSSIA','UNITED KINGDOM','UNITED STATES']
layout = CFG["layout"]

# ---------------------------------------------------------------- nation
nfill = CFG.get("filler_nations", 0)
con.execute("CREATE TABLE real_n AS SELECT * FROM (VALUES " + ",".join(f"({i},'{n}')" for i, n in enumerate(REAL)) + ") t(ix, name)")
con.execute(f"""CREATE TABLE nat AS
  SELECT ix, name FROM real_n
  UNION ALL SELECT 25 + i AS ix, 'NX' || lpad(i::VARCHAR, 6, '0') AS name FROM range({nfill}) r(i)""")
if CFG.get("nation_keys") == "sparse":
    # distinct keys unrelated to the row position: rows in name order, key a bijection of a hashed rank
    con.execute("""CREATE TABLE nation_t AS
      SELECT ((ix * 7919) % 100003) * 37 + 5 AS n_nationkey, name AS n_name, ix % 5 AS n_regionkey, '' AS n_comment, ix
      FROM nat ORDER BY name""")
else:
    con.execute("CREATE TABLE nation_t AS SELECT ix AS n_nationkey, name AS n_name, ix % 5 AS n_regionkey, '' AS n_comment, ix FROM nat ORDER BY ix")
NN = 25 + nfill

def nation_pick(salt, rowexpr):
    # weights: cfg nation_mix = list of [real index, share]; remaining share uniform over the real nations,
    # filler_share uniform over the filler nations
    mix = CFG.get("nation_mix_" + salt, [])
    fshare = CFG.get("filler_share", 0.0) if nfill > 0 else 0.0
    u = f"(({H(rowexpr, len(salt) * 11 + 3)} % 1000000)::DOUBLE / 1000000.0)"
    v = f"({H(rowexpr, len(salt) * 11 + 4)})"
    cases, acc = [], 0.0
    for ix, share in mix:
        acc += share
        cases.append(f"WHEN {u} < {acc} THEN {ix}")
    acc2 = acc + fshare
    if fshare > 0:
        cases.append(f"WHEN {u} < {acc2} THEN 25 + ({v} % {nfill})")
    if not cases:
        return f"({v} % 25)"
    return "CASE " + " ".join(cases) + f" ELSE ({v} % 25) END"

# ---------------------------------------------------------------- supplier
if CFG.get("supp_keys") == "sparse":
    skey = f"((i * 1099511627689) % 1099511627776) + 1"   # odd multiplier: a bijection of 0 .. 2^40
else:
    skey = "i + 1"
con.execute(f"""CREATE TABLE supp AS SELECT i AS srk, {skey} AS s_suppkey, {nation_pick('supp', 'i')} AS nix FROM range({S}) r(i)""")
con.execute(f"""CREATE TABLE supplier_t AS SELECT s.s_suppkey, 'S' AS s_name, '' AS s_address, n.n_nationkey AS s_nationkey,
    '' AS s_phone, ((srk % 1000)::DECIMAL(15,2)) AS s_acctbal, '' AS s_comment
  FROM supp s JOIN nation_t n ON n.ix = s.nix ORDER BY {H('s.srk', 21) if CFG.get('supp_order') == 'shuffled' else 's.srk'}""")

# ---------------------------------------------------------------- customer
if CFG.get("cust_keys") == "gaps":
    con.execute(f"""CREATE TABLE cust0 AS SELECT i + 1 AS c_custkey FROM range({C * 4 // 3 + 1}) r(i) WHERE {H('i', 31)} % 4 <> 0""")
else:
    con.execute(f"CREATE TABLE cust0 AS SELECT i + 1 AS c_custkey FROM range({C}) r(i)")
con.execute("CREATE TABLE cust AS SELECT row_number() OVER (ORDER BY c_custkey) - 1 AS crk, c_custkey FROM cust0")
C = con.execute("SELECT count(*) FROM cust").fetchone()[0]
con.execute(f"CREATE TABLE custn AS SELECT crk, c_custkey, {nation_pick('cust', 'crk')} AS nix FROM cust")
corder = H('c.crk', 33) if CFG.get("cust_order") == "shuffled" else "c.crk"
con.execute(f"""CREATE TABLE customer_t AS SELECT c.c_custkey, 'C' AS c_name, '' AS c_address, n.n_nationkey AS c_nationkey,
    '' AS c_phone, ((c.crk % 1000)::DECIMAL(15,2)) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment
  FROM custn c JOIN nation_t n ON n.ix = c.nix ORDER BY {corder}""")

# ---------------------------------------------------------------- orders
ok = CFG.get("order_keys")
if ok == "dbgen_sparse":
    con.execute(f"CREATE TABLE ord0 AS SELECT i AS ork, 32 * (i // 8) + i % 8 + 1 AS o_orderkey FROM range({O}) r(i)")
elif ok == "gaps":
    con.execute(f"""CREATE TABLE ordk AS SELECT i + 1 AS o_orderkey FROM range({O * 5 // 4 + 1}) r(i) WHERE {H('i', 41)} % 5 <> 0""")
    con.execute("CREATE TABLE ord0 AS SELECT row_number() OVER (ORDER BY o_orderkey) - 1 AS ork, o_orderkey FROM ordk")
elif ok == "skewed":
    # keys ascending with the row number; the gap is constant inside a segment of 2^16 rows and log-uniform
    # between 1 and 10^5 across segments, so the keys' density varies by 10^5 along the key range
    con.execute(f"""CREATE TABLE ordg AS SELECT i AS ork,
        greatest(1, floor(exp(({H('i // 65536', 43)} % 1000000)::DOUBLE / 1000000.0 * ln(100000.0))))::BIGINT AS gap
      FROM range({O}) r(i)""")
    con.execute("CREATE TABLE ord0 AS SELECT ork, sum(gap) OVER (ORDER BY ork ROWS UNBOUNDED PRECEDING)::BIGINT AS o_orderkey FROM ordg")
else:
    con.execute(f"CREATE TABLE ord0 AS SELECT i AS ork, i + 1 AS o_orderkey FROM range({O}) r(i)")
O = con.execute("SELECT count(*) FROM ord0").fetchone()[0]
oo = CFG.get("order_order", "key")
if oo == "blocks":
    oorder = f"{H('o.o_orderkey // 65536', 45)}, o.o_orderkey"
elif oo == "shuffled":
    oorder = H('o.o_orderkey', 45)
else:
    oorder = "o.o_orderkey"
con.execute(f"""CREATE TABLE ord AS SELECT o.ork, o.o_orderkey, c.c_custkey AS o_custkey,
    (DATE '1992-01-01' + ({H('o.ork', 47)} % 2400)::INTEGER) AS o_orderdate,
    1 + {H('o.ork', 49)} % 7 AS nlines
  FROM ord0 o JOIN cust c ON c.crk = {H('o.ork', 51)} % {C}""")
con.execute(f"""CREATE TABLE orders_t AS SELECT o.o_orderkey, o.o_custkey, 'O' AS o_orderstatus, 1000.00::DECIMAL(15,2) AS o_totalprice,
    o.o_orderdate, '' AS o_orderpriority, '' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment
  FROM ord o ORDER BY {oorder}""")

# ---------------------------------------------------------------- lineitem
win = CFG.get("window_share", None)
if win is None:
    ship = f"(DATE '1992-01-02' + ({H('x.ln * 1000 + x.ork', 61)} % 2525)::INTEGER)"
else:
    u = f"(({H('x.ln * 1000 + x.ork', 63)} % 1000000)::DOUBLE / 1000000.0)"
    ship = (f"CASE WHEN {u} < {win} THEN DATE '1995-01-01' + ({H('x.ln * 1000 + x.ork', 61)} % 731)::INTEGER "
            f"ELSE DATE '1992-01-02' + ({H('x.ln * 1000 + x.ork', 65)} % 2525)::INTEGER END")
lo = CFG.get("line_order", "order")
if lo == "shipdate":
    lorder = f"l_shipdate, {H('l_orderkey * 8 + l_linenumber', 67)}"
elif lo == "shuffled":
    lorder = H('l_orderkey * 8 + l_linenumber', 67)
else:
    lorder = "l_orderkey, l_linenumber"
# lineitem: about 4 rows per order (1..7), ordered as the layout says; the lines of one order follow its rows
con.execute(f"""CREATE TABLE line0 AS
  SELECT o.ork, o.o_orderkey, x.ln, o.o_orderdate
  FROM ord o, (SELECT unnest(range(1, 8)) AS ln) x WHERE x.ln <= o.nlines""")
con.execute(f"""CREATE TABLE line1 AS SELECT x.o_orderkey AS l_orderkey, x.ln AS l_linenumber,
    {H('x.ln * 1000 + x.ork', 71)} % {S} AS srk, {ship} AS l_shipdate,
    ((900 + {H('x.ln * 1000 + x.ork', 73)} % 104000)::DECIMAL(15,2)) AS l_extendedprice,
    (({H('x.ln * 1000 + x.ork', 75)} % 11)::DECIMAL(15,2) / 100) AS l_discount
  FROM line0 x""")
con.execute(f"""CREATE TABLE lineitem_t AS SELECT l.l_orderkey, 1 + l.srk % {P} AS l_partkey, s.s_suppkey AS l_suppkey, l.l_linenumber,
    1.00::DECIMAL(15,2) AS l_quantity, l.l_extendedprice, l.l_discount, 0.00::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag,
    'O' AS l_linestatus, l.l_shipdate, l.l_shipdate AS l_commitdate, l.l_shipdate + 1 AS l_receiptdate,
    '' AS l_shipinstruct, '' AS l_shipmode, '' AS l_comment
  FROM line1 l JOIN supp s ON s.srk = l.srk ORDER BY {lorder}""")
con.execute("DROP TABLE line0"); con.execute("DROP TABLE line1")

# ---------------------------------------------------------------- part, partsupp, region
con.execute(f"""CREATE TABLE part_t AS SELECT i + 1 AS p_partkey, '' AS p_name, '' AS p_mfgr, '' AS p_brand, '' AS p_type,
    1::BIGINT AS p_size, '' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice, '' AS p_comment FROM range({P}) r(i)""")
con.execute(f"""CREATE TABLE partsupp_t AS SELECT 1 + srk % {P} AS ps_partkey, s_suppkey AS ps_suppkey, 1::BIGINT AS ps_availqty,
    1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment FROM supp ORDER BY srk""")
con.execute("""CREATE TABLE region_t AS SELECT * FROM (VALUES (0,'AFRICA',''),(1,'AMERICA',''),(2,'ASIA',''),(3,'EUROPE',''),
    (4,'MIDDLE EAST','')) t(r_regionkey, r_name, r_comment)""")

for t in ["region", "nation", "part", "supplier", "partsupp", "customer", "orders", "lineitem"]:
    cols = {"nation": "n_nationkey, n_name, n_regionkey, n_comment"}.get(t, "*")
    gendb_case.write_table(run, t, f"SELECT {cols} FROM {t}_t", con)
