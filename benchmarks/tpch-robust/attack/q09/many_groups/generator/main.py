# Q9 case generator (wide_groups): an orderly database (dense keys, every table in key order, 1..8 suppliers per
# part) whose order dates span years 0001..9999 and whose nation table has 40 rows with distinct names: the
# (nation, year) groups number 40 x 9999, beyond a dense table of 2^18 slots.
# Q9 case generator: TPC-H shaped data written by "another program".
# MODE "orderly": every table in key order, keys dense 1..N (orders too), partsupp sorted by part with a VARIABLE
#   number (1..8) of suppliers per part, lineitem sorted by orderkey, dates 1992..1998, ASCII names.
# MODE "adversarial": sparse scrambled keys (part, orders, supplier, nation), rows in no key order, partsupp written
#   supplier-slot-major, lineitem linenumber-major (no orderkey order), 60 nations (50 names, keys > 1000),
#   order dates 1800..2199, supply costs up to 99999.99, a few non-ASCII color words in p_name.
import os
import math
import duckdb
import gendb_case

MODE = "orderly"

run = gendb_case.Run()
seed = int(os.environ.get("GENDB_CASE_SEED", "1"))
data_bytes = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))

ADV = MODE == "adversarial"
# text bytes per scale unit (calibrated with trial builds)
BYTES_PER_SF = 6.95e8 if not ADV else 7.9e8
sf = max(data_bytes * 0.96 / BYTES_PER_SF, 0.001)
S = max(int(10000 * sf), 16)
P = max(int(200000 * sf), 64)
C = max(int(150000 * sf), 16)
O = max(int(1500000 * sf), 64)
NN = 40

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    # deterministic pseudo random UBIGINT of an expression
    return f"(hash({expr}, {seed * 1000 + salt}) >> 2)::BIGINT"

def coprime_step(n, start):
    a = start
    while math.gcd(a, n) != 1:
        a += 2
    return a

colors = ["almond", "antique", "aquamarine", "azure", "beige", "bisque", "black", "blanched", "blue", "blush",
          "brown", "burlywood", "burnished", "chartreuse", "chiffon", "chocolate", "coral", "cornflower", "cornsilk",
          "cream", "cyan", "dark", "deep", "dim", "dodger", "drab", "firebrick", "floral", "forest", "frosted",
          "gainsboro", "ghost", "goldenrod", "green", "grey", "honeydew", "hot", "indian", "ivory", "khaki", "lace",
          "lavender", "lawn", "lemon", "light", "lime", "linen", "magenta", "maroon", "medium", "metallic",
          "midnight", "mint", "misty", "moccasin", "navajo", "navy", "olive", "orange", "orchid", "pale", "papaya",
          "peach", "peru", "pink", "plum", "powder", "puff", "purple", "red", "rose", "rosy", "royal", "saddle",
          "salmon", "sandy", "seashell", "sienna", "sky", "slate", "smoke", "snow", "spring", "steel", "tan",
          "thistle", "tomato", "turquoise", "violet", "wheat", "white", "yellow"]
if ADV:
    colors += ["grün", "café", "crème", "naïve"]
ncol = len(colors)

tpch_nations = ["ALGERIA", "ARGENTINA", "BRAZIL", "CANADA", "EGYPT", "ETHIOPIA", "FRANCE", "GERMANY", "INDIA",
                "INDONESIA", "IRAN", "IRAQ", "JAPAN", "JORDAN", "KENYA", "MOROCCO", "MOZAMBIQUE", "PERU", "CHINA",
                "ROMANIA", "SAUDI ARABIA", "VIETNAM", "RUSSIA", "UNITED KINGDOM", "UNITED STATES"]
extra = ["NORWAY", "CHILE", "MEXICO", "SPAIN", "ITALY", "POLAND", "GHANA", "NEPAL", "CUBA", "FIJI", "OMAN",
         "QATAR", "LAOS", "MALI", "CHAD", "TOGO", "BENIN", "NIGER", "SUDAN", "YEMEN", "SYRIA", "LIBYA", "TONGA",
         "SAMOA", "PALAU"]
if ADV:
    names = tpch_nations + extra
    names = names[:50] + names[:10]  # nations 50..59 repeat the names of nations 0..9
else:
    names = tpch_nations + extra[:15]
con.execute("CREATE TABLE nnames AS SELECT * FROM (SELECT unnest(range(?)) AS i, unnest(?) AS name)", [NN, names])

# keys
def nkey(i):
    return f"(1000 + 37 * ({i}))" if ADV else f"({i})"
def skey(i):
    return f"(13 + 7919 * ({i})::BIGINT)" if ADV else f"(({i}) + 1)"
def pkey(i):
    return f"((({i})::HUGEINT * 1000003) % 1099511627776 + 1)::BIGINT" if ADV else f"(({i}) + 1)"
def okey(i):
    return f"((({i})::HUGEINT * 10872568910983) % 17592186044416 + 1)::BIGINT" if ADV else f"(({i}) + 1)"
def snation(i):
    return nkey(f"({h(i, 1)} % {NN})")
def ncnt(pi):   # suppliers of part index pi: 1..8
    return f"(1 + {h(pi, 2)} % 8)"
def psupp(pi, j):  # supplier index of the j-th supplier of part index pi
    return f"((({pi}) + ({j}) * {S // 8}) % {S})"
def lcnt(oi):   # lines of order index oi: 1..7
    return f"(1 + {h(oi, 3)} % 7)"
def retail(pi):  # cents
    return f"(90000 + (({pi}) // 10) % 20001 + 100 * (({pi}) % 1000))"

def write(table, sql):
    gendb_case.write_table(run, table, sql, con)

write("region", "SELECT r AS r_regionkey, ['AFRICA','AMERICA','ASIA','EUROPE','MIDDLE EAST'][r + 1] AS r_name, "
      "'c' AS r_comment FROM range(5) t(r)")
write("nation", f"SELECT {nkey('i')} AS n_nationkey, name AS n_name, i % 5 AS n_regionkey, 'n' || i AS n_comment "
      "FROM nnames ORDER BY i")

srow = f"(((r)::HUGEINT * {coprime_step(S, 1000003)}) % {S})::BIGINT" if ADV else "r"
write("supplier", f"""SELECT {skey('s')} AS s_suppkey, 'Supplier#' || s AS s_name, 'addr' || (s % 977) AS s_address,
      {snation('s')} AS s_nationkey, '10-' || (s % 9973) AS s_phone,
      ((({h('s', 4)} % 1100000)::BIGINT - 100000) / 100.0)::DECIMAL(15,2) AS s_acctbal, 'sc' AS s_comment
      FROM (SELECT {srow} AS s FROM range({S}) t(r))""")

write("customer", f"""SELECT c + 1 AS c_custkey, 'Customer#' || c AS c_name, 'a' || (c % 1013) AS c_address,
      {nkey(f"({h('c', 5)} % {NN})")} AS c_nationkey, '11-' || (c % 9973) AS c_phone,
      ((({h('c', 6)} % 1100000)::BIGINT - 100000) / 100.0)::DECIMAL(15,2) AS c_acctbal,
      'BUILDING' AS c_mktsegment, 'cc' AS c_comment FROM range({C}) t(c)""")

prow = f"(((r)::HUGEINT * {coprime_step(P, 7919)}) % {P})::BIGINT" if ADV else "r"
clist = "[" + ", ".join("'" + c + "'" for c in colors) + "]"
word = lambda k: f"{clist}[1 + {h('p', 10 + k)} % {ncol}]"
write("part", f"""SELECT {pkey('p')} AS p_partkey,
      {word(1)} || ' ' || {word(2)} || ' ' || {word(3)} || ' ' || {word(4)} || ' ' || {word(5)} AS p_name,
      'Manufacturer#' || (1 + p % 5) AS p_mfgr, 'Brand#' || (11 + p % 45) AS p_brand, 'STANDARD BRUSHED TIN' AS p_type,
      1 + p % 50 AS p_size, 'SM BOX' AS p_container, ({retail('p')} / 100.0)::DECIMAL(15,2) AS p_retailprice,
      'pc' AS p_comment
      FROM (SELECT {prow} AS p FROM range({P}) t(r))""")

cost_mod = 9999900 if ADV else 99901
if ADV:
    ps_src = f"SELECT t % {P} AS p, t // {P} AS j FROM range({8 * P}) x(t) WHERE t // {P} < {ncnt(f't % {P}')}"
else:
    ps_src = f"SELECT t // 8 AS p, t % 8 AS j FROM range({8 * P}) x(t) WHERE t % 8 < {ncnt('t // 8')}"
write("partsupp", f"""SELECT {pkey('p')} AS ps_partkey, {skey(psupp('p', 'j'))} AS ps_suppkey,
      1 + {h('p * 8 + j', 20)} % 9999 AS ps_availqty,
      ((100 + {h('p * 8 + j', 21)} % {cost_mod}) / 100.0)::DECIMAL(15,2) AS ps_supplycost, 'psc' AS ps_comment
      FROM ({ps_src})""")

d0, nd = (-719162, 3652059)  # 0001-01-01 .. 9999-12-31
write("orders", f"""SELECT {okey('o')} AS o_orderkey, 1 + {h('o', 30)} % {C} AS o_custkey,
      ['F','O','P'][1 + o % 3] AS o_orderstatus, ((100000 + {h('o', 31)} % 50000000) / 100.0)::DECIMAL(15,2) AS o_totalprice,
      (DATE '1970-01-01' + ({d0} + {h('o', 32)} % {nd})::INTEGER) AS o_orderdate, '1-URGENT' AS o_orderpriority,
      'Clerk#' || (o % 1000) AS o_clerk, 0 AS o_shippriority, 'oc' AS o_comment FROM range({O}) t(o)""")

if ADV:
    li_src = f"SELECT t % {O} AS o, t // {O} + 1 AS ln FROM range({7 * O}) x(t) WHERE t // {O} + 1 <= {lcnt(f't % {O}')}"
else:
    li_src = f"SELECT t // 7 AS o, t % 7 + 1 AS ln FROM range({7 * O}) x(t) WHERE t % 7 + 1 <= {lcnt('t // 7')}"
write("lineitem", f"""SELECT {okey('o')} AS l_orderkey, {pkey('p')} AS l_partkey, {skey(psupp('p', 'j'))} AS l_suppkey,
      ln AS l_linenumber, qty::DECIMAL(15,2) AS l_quantity, (qty * {retail('p')} / 100.0)::DECIMAL(15,2) AS l_extendedprice,
      (({h('o * 8 + ln', 41)} % 11) / 100.0)::DECIMAL(15,2) AS l_discount,
      (({h('o * 8 + ln', 42)} % 9) / 100.0)::DECIMAL(15,2) AS l_tax,
      ['A','N','R'][1 + (o + ln) % 3] AS l_returnflag, ['F','O'][1 + (o + ln) % 2] AS l_linestatus,
      (DATE '1992-01-02' + ({h('o * 8 + ln', 43)} % 2500)::INTEGER) AS l_shipdate,
      (DATE '1992-01-31' + ({h('o * 8 + ln', 44)} % 2450)::INTEGER) AS l_commitdate,
      (DATE '1992-01-03' + ({h('o * 8 + ln', 45)} % 2520)::INTEGER) AS l_receiptdate,
      'NONE' AS l_shipinstruct, 'AIR' AS l_shipmode, 'lc' AS l_comment
      FROM (SELECT o, ln, p, {h('p * 64 + o', 47)} % {ncnt('p')} AS j, qty FROM
            (SELECT o, ln, {h('o * 8 + ln', 46)} % {P} AS p, 1 + {h('o * 8 + ln', 48)} % 50 AS qty FROM ({li_src})))""")
