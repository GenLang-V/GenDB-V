"""Case `correlated`: TPC-H shaped Q2 tables in key order with dense keys (as dbgen writes them), but with a
heavy and correlated filter: p_size takes only 4 values, 40% of the part types end in BRASS, and every BRASS part
is supplied only by suppliers of EUROPE nations (the four suppliers follow dbgen's formula over the EUROPE
suppliers). Supply costs take 5 values (ties of the minimum), account balances take 50 values that grow with the
supplier key (ties in the ORDER BY). lineitem/orders/customer are empty.
"""
import os, json
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
sf = max(size / 60e6, 0.02)
NP = int(200000 * sf)
NS = max(int(10000 * sf) // 25 * 25, 100)
NE = NS // 5  # EUROPE suppliers: rows i with i % 25 in EU

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    return f"hash(({expr})::BIGINT * 7919 + {seed * 1000 + salt})"

nations = ["ALGERIA",0,"ARGENTINA",1,"BRAZIL",1,"CANADA",1,"EGYPT",4,"ETHIOPIA",0,"FRANCE",3,"GERMANY",3,"INDIA",2,
           "INDONESIA",2,"IRAN",4,"IRAQ",4,"JAPAN",2,"JORDAN",4,"KENYA",0,"MOROCCO",0,"MOZAMBIQUE",0,"PERU",1,"CHINA",2,
           "ROMANIA",3,"SAUDI ARABIA",4,"VIETNAM",2,"RUSSIA",3,"UNITED KINGDOM",3,"UNITED STATES",1]
EU = [i for i in range(25) if nations[2 * i + 1] == 3]  # 6, 7, 19, 22, 23
regions = ["AFRICA", "AMERICA", "ASIA", "EUROPE", "MIDDLE EAST"]
nat_rows = ",".join(f"({i}, '{nations[2*i]}', {nations[2*i+1]})" for i in range(25))
reg_rows = ",".join(f"({i}, '{regions[i]}')" for i in range(5))
gendb_case.write_table(run, "region", f"SELECT i::BIGINT AS r_regionkey, name AS r_name, 'c' AS r_comment FROM (VALUES {reg_rows}) t(i, name) ORDER BY i", con)
gendb_case.write_table(run, "nation", f"SELECT i::BIGINT AS n_nationkey, name AS n_name, r::BIGINT AS n_regionkey, 'c' AS n_comment FROM (VALUES {nat_rows}) t(i, name, r) ORDER BY i", con)

gendb_case.write_table(run, "supplier", f"""
  SELECT (i + 1)::BIGINT AS s_suppkey, 'Supplier#' || lpad((i + 1)::VARCHAR, 9, '0') AS s_name,
         'addr' || (i % 997)::VARCHAR AS s_address, (i % 25)::BIGINT AS s_nationkey,
         lpad(((i % 25) + 10)::VARCHAR, 2, '0') || '-' || lpad(({h('i', 4)} % 1000)::VARCHAR, 3, '0') || '-555-1234' AS s_phone,
         (1000 + (i * 50) // {NS})::DECIMAL(15,2) AS s_acctbal,
         'sc' AS s_comment
  FROM range({NS}) t(i) ORDER BY i""", con)

syl1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
syl2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
other3 = ["TIN", "NICKEL", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join(f"'{x}'" for x in xs) + "]"
con.execute(f"""CREATE TABLE part0 AS SELECT i, ({h('i', 11)} % 10) < 4 AS brass FROM range({NP}) t(i)""")
gendb_case.write_table(run, "part", f"""
  SELECT (i + 1)::BIGINT AS p_partkey, 'part ' || i::VARCHAR AS p_name,
         'Manufacturer#' || (1 + {h('i', 7)} % 5)::VARCHAR AS p_mfgr,
         'Brand#' || (11 + {h('i', 8)} % 45)::VARCHAR AS p_brand,
         {arr(syl1)}[1 + ({h('i', 9)} % 6)::INT] || ' ' || {arr(syl2)}[1 + ({h('i', 10)} % 5)::INT] || ' '
           || CASE WHEN brass THEN 'BRASS' ELSE {arr(other3)}[1 + ({h('i', 12)} % 4)::INT] END AS p_type,
         (1 + {h('i', 13)} % 4)::BIGINT AS p_size,
         'SM BOX' AS p_container,
         ((90000 + (i % 200001)) / 100.0)::DECIMAL(15,2) AS p_retailprice,
         'pc' AS p_comment
  FROM part0 ORDER BY i""", con)

eu = "[" + ",".join(str(x) for x in EU) + "]"
gendb_case.write_table(run, "partsupp", f"""
  WITH x AS (
    SELECT i, j, CASE WHEN brass
        THEN 25 * (((i + (j * ({NE} // 4 + i // {NE}))) % {NE}) // 5) + {eu}[1 + (((i + (j * ({NE} // 4 + i // {NE}))) % {NE}) % 5)::INT]
        ELSE (i + (j * ({NS} // 4 + i // {NS}))) % {NS} END AS s
    FROM part0, range(4) b(j))
  SELECT (i + 1)::BIGINT AS ps_partkey, (s + 1)::BIGINT AS ps_suppkey,
         (1 + {h('i * 4 + j', 14)} % 9999)::BIGINT AS ps_availqty,
         (1 + {h('i * 4 + j', 15)} % 5)::DECIMAL(15,2) AS ps_supplycost,
         '' AS ps_comment
  FROM x ORDER BY i, j""", con)

def duck_ty(ty):
    if ty == "I64": return "BIGINT"
    if ty == "Utf8": return "VARCHAR"
    if ty == "Date32": return "DATE"
    if isinstance(ty, dict) and "Decimal" in ty: return f"DECIMAL({ty['Decimal']['p']},{ty['Decimal']['s']})"
    raise ValueError(ty)
for t in json.load(open(os.environ["GENDB_CASE_TABLES"])):
    if t["name"] in ("lineitem", "orders", "customer"):
        cols = ", ".join(f"NULL::{duck_ty(f['ty'])} AS {f['name']}" for f in t["fields"])
        gendb_case.write_table(run, t["name"], f"SELECT {cols} WHERE false", con)
