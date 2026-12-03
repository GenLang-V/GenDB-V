"""Case `pruned`: dbgen-shaped tables in key order after deletes, with large dimension tables.

part and supplier: dbgen's keys 1..N in key order, then 10% of the rows deleted (every row whose hash is 0 mod 10),
with the partsupp rows of deleted parts or suppliers; so keys keep their order but have gaps. nation: 10000
nations with keys 0, 2, 4, .. (not base + row), each in one of 1000 regions; regions carry the five TPC-H names,
200 regions each (r_name is not a key). Values otherwise follow TPC-H. lineitem/orders/customer are empty.
"""
import os, json
import duckdb
import gendb_case

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "8"))
sf = max(size / 58e6, 0.05)
NP = int(200000 * sf)
NS = max(int(10000 * sf), 100)
NN = 10000
NR = 1000

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

def h(expr, salt):
    return f"hash(({expr})::BIGINT * 7919 + {seed * 1000 + salt})"

regions = ["AFRICA", "AMERICA", "ASIA", "EUROPE", "MIDDLE EAST"]
gendb_case.write_table(run, "region", f"""
  SELECT (3 * i)::BIGINT AS r_regionkey, {'[' + ','.join(f"'{r}'" for r in regions) + ']'}[1 + (i % 5)::INT] AS r_name,
         'c' AS r_comment FROM range({NR}) t(i) ORDER BY i""", con)
gendb_case.write_table(run, "nation", f"""
  SELECT (2 * i)::BIGINT AS n_nationkey, 'NATION ' || lpad(({h('i', 1)} % 100000)::VARCHAR, 5, '0') || ' ' || i::VARCHAR AS n_name,
         (3 * ({h('i', 2)} % {NR}))::BIGINT AS n_regionkey, 'c' AS n_comment FROM range({NN}) t(i) ORDER BY i""", con)

con.execute(f"CREATE TABLE supp0 AS SELECT i FROM range({NS}) t(i) WHERE {h('i', 3)} % 10 <> 0")
con.execute(f"CREATE TABLE part0 AS SELECT i FROM range({NP}) t(i) WHERE {h('i', 4)} % 10 <> 0")
gendb_case.write_table(run, "supplier", f"""
  SELECT (i + 1)::BIGINT AS s_suppkey, 'Supplier#' || lpad((i + 1)::VARCHAR, 9, '0') AS s_name,
         'addr' || (i % 997)::VARCHAR AS s_address, (2 * ({h('i', 5)} % {NN}))::BIGINT AS s_nationkey,
         lpad(((i % 25) + 10)::VARCHAR, 2, '0') || '-' || lpad(({h('i', 6)} % 1000)::VARCHAR, 3, '0') || '-555-1234' AS s_phone,
         ((({h('i', 7)} % 1099999)::BIGINT - 99999) / 100.0)::DECIMAL(15,2) AS s_acctbal,
         'sc' AS s_comment
  FROM supp0 ORDER BY i""", con)

syl1 = ["STANDARD", "SMALL", "MEDIUM", "LARGE", "ECONOMY", "PROMO"]
syl2 = ["ANODIZED", "BURNISHED", "PLATED", "POLISHED", "BRUSHED"]
syl3 = ["TIN", "NICKEL", "BRASS", "STEEL", "COPPER"]
def arr(xs):
    return "[" + ",".join(f"'{x}'" for x in xs) + "]"
gendb_case.write_table(run, "part", f"""
  SELECT (i + 1)::BIGINT AS p_partkey, 'part ' || i::VARCHAR AS p_name,
         'Manufacturer#' || (1 + {h('i', 8)} % 5)::VARCHAR AS p_mfgr,
         'Brand#' || (11 + {h('i', 9)} % 45)::VARCHAR AS p_brand,
         {arr(syl1)}[1 + ({h('i', 10)} % 6)::INT] || ' ' || {arr(syl2)}[1 + ({h('i', 11)} % 5)::INT] || ' '
           || {arr(syl3)}[1 + ({h('i', 12)} % 5)::INT] AS p_type,
         (1 + {h('i', 13)} % 50)::BIGINT AS p_size,
         'SM BOX' AS p_container,
         ((90000 + (i % 200001)) / 100.0)::DECIMAL(15,2) AS p_retailprice,
         'pc' AS p_comment
  FROM part0 ORDER BY i""", con)

gendb_case.write_table(run, "partsupp", f"""
  WITH x AS (
    SELECT i, j, (i + (j * ({NS} // 4 + i // {NS}))) % {NS} AS s
    FROM part0, range(4) b(j))
  SELECT (i + 1)::BIGINT AS ps_partkey, (s + 1)::BIGINT AS ps_suppkey,
         (1 + {h('i * 4 + j', 14)} % 9999)::BIGINT AS ps_availqty,
         ((100 + {h('i * 4 + j', 15)} % 99901) / 100.0)::DECIMAL(15,2) AS ps_supplycost,
         '' AS ps_comment
  FROM x SEMI JOIN supp0 ON x.s = supp0.i ORDER BY i, j""", con)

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
