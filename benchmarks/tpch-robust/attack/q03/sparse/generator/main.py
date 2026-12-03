# Case generator for TPC-H Q3 layouts. One script, the mode is in generator/mode.txt.
#   shuffled: dense keys, every table's rows in a pseudo-random order (no key order, lineitem not clustered by order)
#   gaps:     rows in key order, but deleted customers (key gaps), orders without lineitems, 0..7 lineitems per order,
#             sparse order keys
#   sparse:   keys spread over the whole signed 64-bit range, rows in key order, skewed segments, one huge order
import os, math
import duckdb
import gendb_case

HERE = os.path.dirname(os.path.abspath(__file__))
MODE = open(os.path.join(HERE, "mode.txt")).read().strip()

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

# text bytes per order with its lineitems and 1/10 customer (measured at the trial size)
PER_ORDER = {"shuffled": 320, "gaps": 470, "sparse": 500}[MODE]
NO = max(1000, int(data_bytes / PER_ORDER))
NC = max(100, NO // 10)
NS = 1000
NP = 10000

def coprime(n, a):
    while math.gcd(a, n) != 1:
        a += 1
    return a

S = seed * 1000003
def H(x, k):
    # uniform UBIGINT from an expression and a salt
    return f"hash(({x}) * 7919 + {S + k})"

SEGS = ["AUTOMOBILE", "BUILDING", "FURNITURE", "HOUSEHOLD", "MACHINERY"]
if MODE == "sparse":
    seg_expr = lambda c: f"CASE WHEN {H(c,1)} % 100 < 80 THEN 'BUILDING' ELSE list_extract(['AUTOMOBILE','FURNITURE','HOUSEHOLD','MACHINERY'], ({H(c,2)} % 4)::INTEGER + 1) END"
else:
    seg_expr = lambda c: f"list_extract({SEGS}, ({H(c,1)} % 5)::INTEGER + 1)"

# ---- customer logical index c in [0, NC): key, liveness
if MODE == "shuffled":
    ckey = lambda c: f"(({c}) + 1)"
    alive = lambda c: "TRUE"
elif MODE == "gaps":
    ckey = lambda c: f"(({c}) + 1)"
    alive = lambda c: f"NOT (({c}) % 2 = 0 AND {H(c,3)} % 10 < 2)"   # ~10% of even keys deleted
else:
    CSTEP = (2**63 + 2**62 - 1) // (NC + 1)
    ckey = lambda c: f"((({c})::HUGEINT * {CSTEP} + {H(c,4)} % {CSTEP // 2} - 4611686018427387904)::BIGINT)"
    alive = lambda c: "TRUE"

# a live customer for an order: random c, moved to c+1 when c was deleted (odd c are never deleted)
def ocust(u):
    c = f"({H(u,5)} % {NC})"
    if MODE == "gaps":
        c = f"(CASE WHEN {alive(c)} THEN {c} ELSE ({c} + 1) % {NC} END)"
    return ckey(c)

# ---- order logical index u in [0, NO)
if MODE == "sparse":
    OSTEP = (2**63 + 2**62 - 1) // (NO + 1)
    okey = lambda u: f"((({u})::HUGEINT * {OSTEP} + {H(u,6)} % {OSTEP // 2} - 4611686018427387904)::BIGINT)"
elif MODE == "gaps":
    okey = lambda u: f"(({u}) * 3 + 1 + ({H(u,6)} % 3))"
else:
    okey = lambda u: f"(({u}) // 8 * 32 + ({u}) % 8 + 1)"
odate_days = lambda u: f"({H(u,7)} % 2405)::INTEGER"
odate = lambda u: f"(DATE '1992-01-01' + {odate_days(u)})"
# lineitems per order
if MODE == "gaps":
    lcnt = lambda u: f"(CASE WHEN {H(u,8)} % 100 < 6 THEN 0 ELSE 1 + {H(u,9)} % 7 END)"
elif MODE == "sparse":
    lcnt = lambda u: f"(1 + {H(u,9)} % 7)"
else:
    lcnt = lambda u: f"(1 + {H(u,9)} % 4)"

def wt(table, sql):
    gendb_case.write_table(run, table, sql, con)

wt("region", "SELECT r AS r_regionkey, list_extract(['AFRICA','AMERICA','ASIA','EUROPE','MIDDLE EAST'], r::INTEGER + 1) AS r_name, 'r' AS r_comment FROM range(5) t(r)")
wt("nation", "SELECT n AS n_nationkey, 'NATION' || n AS n_name, n % 5 AS n_regionkey, 'n' AS n_comment FROM range(25) t(n)")
wt("supplier", f"SELECT s + 1 AS s_suppkey, 'Supplier#' || (s + 1) AS s_name, 'addr' AS s_address, s % 25 AS s_nationkey, '10-000-000-0000' AS s_phone, CAST(100.00 AS DECIMAL(15,2)) AS s_acctbal, 's' AS s_comment FROM range({NS}) t(s)")
wt("part", f"SELECT p + 1 AS p_partkey, 'part' || p AS p_name, 'Manufacturer#1' AS p_mfgr, 'Brand#11' AS p_brand, 'STANDARD' AS p_type, 1 + p % 50 AS p_size, 'SM BOX' AS p_container, CAST(900 + p % 1000 AS DECIMAL(15,2)) AS p_retailprice, 'p' AS p_comment FROM range({NP}) t(p)")
# partsupp: part p has suppliers (p + k * NS/4) % NS + 1, k in 0..3
wt("partsupp", f"SELECT p + 1 AS ps_partkey, (p + k * {NS // 4}) % {NS} + 1 AS ps_suppkey, 100 AS ps_availqty, CAST(10.00 AS DECIMAL(15,2)) AS ps_supplycost, 'ps' AS ps_comment FROM range({NP}) t(p), range(4) s(k)")

# customer rows
if MODE == "shuffled":
    a = coprime(NC, 2654435761 % NC + 1)
    crow = f"((r::HUGEINT * {a} + {S % NC}) % {NC})::BIGINT"
else:
    crow = "r"
wt("customer", f"""
SELECT {ckey('c')} AS c_custkey, 'Customer#' || c AS c_name, 'addr' || ({H('c',10)} % 1000) AS c_address,
       ({H('c',11)} % 25)::BIGINT AS c_nationkey, '11-111-111-1111' AS c_phone,
       CAST(({H('c',12)} % 1000000)::BIGINT / 100.0 - 999.99 AS DECIMAL(15,2)) AS c_acctbal,
       {seg_expr('c')} AS c_mktsegment, 'cc' AS c_comment
FROM (SELECT {crow} AS c FROM range({NC}) t(r)) WHERE {alive('c')}
""")

if MODE == "shuffled":
    a = coprime(NO, 2246822519 % NO + 1)
    orow = f"((r::HUGEINT * {a} + {S % NO}) % {NO})::BIGINT"
else:
    orow = "r"
wt("orders", f"""
SELECT {okey('u')} AS o_orderkey, {ocust('u')} AS o_custkey, 'O' AS o_orderstatus,
       CAST(({H('u',13)} % 50000000)::BIGINT / 100.0 + 1000 AS DECIMAL(15,2)) AS o_totalprice,
       {odate('u')} AS o_orderdate, '1-URGENT' AS o_orderpriority, 'Clerk#' || ({H('u',14)} % 1000) AS o_clerk,
       0::BIGINT AS o_shippriority, 'oc' AS o_comment
FROM (SELECT {orow} AS u FROM range({NO}) t(r))
""")

def litem_cols(u, ln, t):
    pk = f"({H(t,20)} % {NP})"
    k = f"({H(t,21)} % 4)"
    ship = f"({odate(u)} + (1 + {H(t,22)} % 121)::INTEGER)"
    return f"""{okey(u)} AS l_orderkey, {pk} + 1 AS l_partkey, ({pk} + {k} * {NS // 4}) % {NS} + 1 AS l_suppkey,
       ({ln}) + 1 AS l_linenumber, CAST(1 + {H(t,23)} % 50 AS DECIMAL(15,2)) AS l_quantity,
       CAST((90000 + {H(t,24)} % 10400000)::BIGINT / 100.0 AS DECIMAL(15,2)) AS l_extendedprice,
       CAST(({H(t,25)} % 11)::BIGINT / 100.0 AS DECIMAL(15,2)) AS l_discount,
       CAST(({H(t,26)} % 9)::BIGINT / 100.0 AS DECIMAL(15,2)) AS l_tax,
       'N' AS l_returnflag, 'O' AS l_linestatus, {ship} AS l_shipdate, {ship} + 10 AS l_commitdate,
       {ship} + 20 AS l_receiptdate, 'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, 'lc' AS l_comment"""

if MODE == "shuffled":
    NT = NO * 4
    a = coprime(NT, 3266489917 % NT + 1)
    wt("lineitem", f"""
SELECT {litem_cols('t // 4', 't % 4', 't')}
FROM (SELECT ((r::HUGEINT * {a} + {S % NT}) % {NT})::BIGINT AS t FROM range({NT}) x(r))
WHERE t % 4 < {lcnt('t // 4')}
""")
else:
    # clustered: slot t of a range in key order; 8 slots per order, the huge order (sparse) gets BIG slots in place
    BIG = 1000000 if MODE == "sparse" else 0
    M = NO // 3
    NT = NO * 8 + BIG
    u = f"(CASE WHEN t < {M * 8} THEN t // 8 WHEN t < {M * 8 + BIG} THEN {M} ELSE (t - {BIG}) // 8 + (CASE WHEN {BIG} > 0 THEN 0 ELSE 0 END) END)"
    ln = f"(CASE WHEN t < {M * 8} THEN t % 8 WHEN t < {M * 8 + BIG} THEN t - {M * 8} ELSE (t - {BIG}) % 8 END)"
    keep = f"(CASE WHEN t >= {M * 8} AND t < {M * 8 + BIG} THEN TRUE WHEN {BIG} > 0 AND t >= {M * 8 + BIG} AND (t - {BIG}) // 8 = {M} THEN FALSE ELSE ln < {lcnt('u')} END)"
    wt("lineitem", f"""
SELECT {litem_cols('u', 'ln', 't')}
FROM (SELECT t, {u} AS u, {ln} AS ln FROM range({NT}) x(t)) WHERE {keep}
""")
