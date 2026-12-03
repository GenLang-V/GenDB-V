"""Case `scattered`: TPC-H shaped Q2 tables whose keys are sparse 63-bit values and whose rows are in random order.

part/supplier/nation/region keys: an odd-multiplier bijection of the row number onto [0, 2^63) (unique, no range
structure); every table is stored in a pseudo-random row order (partsupp rows of one part are scattered, supplier
rows are not in key order). Values follow TPC-H's distributions (types, sizes, costs, balances); text columns that
Q2 never reads are short. lineitem/orders/customer are empty.
"""
import os
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
sf = max(size / 67e6, 0.01)
NP = int(200000 * sf)
NS = max(int(10000 * sf), 8)

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    # deterministic pseudo-random UBIGINT of an integer expression
    return f"hash(({expr})::BIGINT * 7919 + {seed * 1000 + salt})"

def scr(expr, mult):
    # bijection of [0, 2^63): multiply by an odd constant modulo 2^63
    return f"((({expr})::HUGEINT * {mult}::HUGEINT) % 9223372036854775808::HUGEINT)::BIGINT"

PK = 6364136223846793005  # odd
SK = 1442695040888963407  # odd
NK = 3935559000370003845  # odd
RK = 2862933555777941757  # odd

nations = ["ALGERIA",0,"ARGENTINA",1,"BRAZIL",1,"CANADA",1,"EGYPT",4,"ETHIOPIA",0,"FRANCE",3,"GERMANY",3,"INDIA",2,
           "INDONESIA",2,"IRAN",4,"IRAQ",4,"JAPAN",2,"JORDAN",4,"KENYA",0,"MOROCCO",0,"MOZAMBIQUE",0,"PERU",1,"CHINA",2,
           "ROMANIA",3,"SAUDI ARABIA",4,"VIETNAM",2,"RUSSIA",3,"UNITED KINGDOM",3,"UNITED STATES",1]
regions = ["AFRICA", "AMERICA", "ASIA", "EUROPE", "MIDDLE EAST"]
nat_rows = ",".join(f"({i}, '{nations[2*i]}', {nations[2*i+1]})" for i in range(25))
reg_rows = ",".join(f"({i}, '{regions[i]}')" for i in range(5))
con.execute(f"CREATE TABLE nat0 AS SELECT * FROM (VALUES {nat_rows}) t(i, name, r)")
con.execute(f"CREATE TABLE reg0 AS SELECT * FROM (VALUES {reg_rows}) t(i, name)")

gendb_case.write_table(run, "region", f"""
  SELECT {scr('i + 1', RK)} AS r_regionkey, name AS r_name, 'c' AS r_comment
  FROM reg0 ORDER BY {h('i', 1)}""", con)
gendb_case.write_table(run, "nation", f"""
  SELECT {scr('i + 1', NK)} AS n_nationkey, name AS n_name, {scr('r + 1', RK)} AS n_regionkey, 'c' AS n_comment
  FROM nat0 ORDER BY {h('i', 2)}""", con)

con.execute(f"""CREATE TABLE supp0 AS SELECT i, {scr('i + 1', SK)} AS k FROM range({NS}) t(i)""")
gendb_case.write_table(run, "supplier", f"""
  SELECT k AS s_suppkey, 'Supplier#' || lpad((i + 1)::VARCHAR, 9, '0') AS s_name,
         'addr' || (i % 997)::VARCHAR AS s_address,
         {scr(f"({h('i', 3)} % 25)::BIGINT + 1", NK)} AS s_nationkey,
         lpad(((i % 25) + 10)::VARCHAR, 2, '0') || '-' || lpad(({h('i', 4)} % 1000)::VARCHAR, 3, '0') || '-555-1234' AS s_phone,
         ((({h('i', 5)} % 1099999)::BIGINT - 99999) / 100.0)::DECIMAL(15,2) AS s_acctbal,
         'sc' AS s_comment
  FROM supp0 ORDER BY {h('i', 6)}""", con)

syl1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
syl2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
syl3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join(f"'{x}'" for x in xs) + "]"
gendb_case.write_table(run, "part", f"""
  SELECT {scr('i + 1', PK)} AS p_partkey, 'part ' || i::VARCHAR AS p_name,
         'Manufacturer#' || (1 + {h('i', 7)} % 5)::VARCHAR AS p_mfgr,
         'Brand#' || (11 + {h('i', 8)} % 45)::VARCHAR AS p_brand,
         {arr(syl1)}[1 + ({h('i', 9)} % 6)::INT] || ' ' || {arr(syl2)}[1 + ({h('i', 10)} % 5)::INT] || ' '
           || {arr(syl3)}[1 + ({h('i', 11)} % 5)::INT] AS p_type,
         (1 + {h('i', 12)} % 50)::BIGINT AS p_size,
         'SM BOX' AS p_container,
         ((90000 + (i % 200001)) / 100.0)::DECIMAL(15,2) AS p_retailprice,
         'pc' AS p_comment
  FROM range({NP}) t(i) ORDER BY {h('i', 13)}""", con)

# partsupp: TPC-H's four suppliers of part i (distinct for NS >= 4), rows in random order
gendb_case.write_table(run, "partsupp", f"""
  WITH x AS (
    SELECT i, j, (i + (j * ({NS} // 4 + i // {NS}))) % {NS} AS s
    FROM range({NP}) a(i), range(4) b(j))
  SELECT {scr('i + 1', PK)} AS ps_partkey, {scr('s + 1', SK)} AS ps_suppkey,
         (1 + {h('i * 4 + j', 14)} % 9999)::BIGINT AS ps_availqty,
         ((100 + {h('i * 4 + j', 15)} % 99901) / 100.0)::DECIMAL(15,2) AS ps_supplycost,
         '' AS ps_comment
  FROM x ORDER BY {h('i * 4 + j', 16)}""", con)

import json
def duck_ty(ty):
    if ty == "I64": return "BIGINT"
    if ty == "Utf8": return "VARCHAR"
    if ty == "Date32": return "DATE"
    if isinstance(ty, dict) and "Decimal" in ty: return f"DECIMAL({ty['Decimal']['p']},{ty['Decimal']['s']})"
    raise ValueError(ty)
tables = json.load(open(os.environ["GENDB_CASE_TABLES"]))
for t in tables:
    if t["name"] in ("lineitem", "orders", "customer"):
        cols = ", ".join(f"NULL::{duck_ty(f['ty'])} AS {f['name']}" for f in t["fields"])
        gendb_case.write_table(run, t["name"], f"SELECT {cols} WHERE false", con)
