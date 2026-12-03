"""A small TPC-H generator of the step fixture (`controller::workload_run::step_fixture`; FRAMEWORK TEST ONLY, not an
agent's): every TPC-H table at about GENDB_CASE_DATA_BYTES, set-based in one DuckDB session, every declared key and
foreign key held (partsupp pairs (p, (p - 1 + i * (S / 4)) mod S + 1), every line's (partkey, suppkey) one of them).

SHAPE (set by the fixture before it writes this file) names the database:
- "given": the fixture's given data, dbgen's shape: dense order keys in key order, 1 to 7 lines per order;
- "bursts": the scripted adversary's case: sparse order keys (o * 37 + 11), the lines in hashed row order, and one order
  in eight with a burst of 20 to 59 lines (Q18's HAVING groups are then large and many).
"""
import duckdb
import gendb_case

SHAPE = "@SHAPE@"
run = gendb_case.Run()
s = run.seed
sf = run.data_bytes / 1.07e9
orders = max(500, int(1_500_000 * sf))
customers, parts, suppliers = max(100, int(150_000 * sf)), max(200, int(200_000 * sf)), max(20, int(10_000 * sf))
con = duckdb.connect()
con.execute(f"SET threads = {run.threads}")
NATIONS = [("ALGERIA", 0), ("ARGENTINA", 1), ("BRAZIL", 1), ("CANADA", 1), ("EGYPT", 4), ("ETHIOPIA", 0), ("FRANCE", 3), ("GERMANY", 3),
           ("INDIA", 2), ("INDONESIA", 2), ("IRAN", 4), ("IRAQ", 4), ("JAPAN", 2), ("JORDAN", 4), ("KENYA", 0), ("MOROCCO", 0),
           ("MOZAMBIQUE", 0), ("PERU", 1), ("CHINA", 2), ("ROMANIA", 3), ("SAUDI ARABIA", 4), ("VIETNAM", 2), ("RUSSIA", 3),
           ("UNITED KINGDOM", 3), ("UNITED STATES", 1)]
WORDS = ["furiously", "carefully", "quickly", "slyly", "blithely", "final", "regular", "special", "requests", "deposits", "packages"]


def h(*xs):
    return f"hash({', '.join(map(str, xs))}, {s})"


def pick(values, *xs):
    return "[" + ", ".join("'" + v + "'" for v in values) + f"][CAST({h(*xs)} % {len(values)} AS BIGINT) + 1]"


def text(n, *xs):
    return " || ' ' || ".join(pick(WORDS, *xs, k) for k in range(n))


def write(table, sql):
    gendb_case.write_table(run, table, sql, con)


write("region", "SELECT range AS r_regionkey, ['AFRICA','AMERICA','ASIA','EUROPE','MIDDLE EAST'][range + 1] AS r_name, "
      f"{text(3, 'range', 1)} AS r_comment FROM range(5) ORDER BY range")
names = "[" + ", ".join(f"'{n}'" for n, _ in NATIONS) + "]"
regions = "[" + ", ".join(str(r) for _, r in NATIONS) + "]"
write("nation", f"SELECT range AS n_nationkey, {names}[range + 1] AS n_name, {regions}[range + 1] AS n_regionkey, {text(4, 'range', 2)} AS n_comment FROM range(25) ORDER BY range")
write("supplier", f"SELECT range + 1 AS s_suppkey, 'Supplier#' || lpad(CAST(range + 1 AS VARCHAR), 9, '0') AS s_name, {text(2, 'range', 3)} AS s_address, "
      f"{h('range', 4)} % 25 AS s_nationkey, '10-' || CAST(100 + {h('range', 5)} % 900 AS VARCHAR) AS s_phone, ({h('range', 6)} % 1100000) / 100.0 - 999.99 AS s_acctbal, "
      f"{text(4, 'range', 7)} AS s_comment FROM range({suppliers}) ORDER BY range")
write("customer", f"SELECT range + 1 AS c_custkey, 'Customer#' || lpad(CAST(range + 1 AS VARCHAR), 9, '0') AS c_name, {text(2, 'range', 8)} AS c_address, "
      f"{h('range', 9)} % 25 AS c_nationkey, '11-' || CAST(100 + {h('range', 10)} % 900 AS VARCHAR) AS c_phone, ({h('range', 11)} % 1100000) / 100.0 - 999.99 AS c_acctbal, "
      f"{pick(['AUTOMOBILE', 'BUILDING', 'FURNITURE', 'HOUSEHOLD', 'MACHINERY'], 'range', 12)} AS c_mktsegment, {text(4, 'range', 13)} AS c_comment FROM range({customers}) ORDER BY range")
write("part", f"SELECT range + 1 AS p_partkey, {text(3, 'range', 14)} AS p_name, 'Manufacturer#' || ({h('range', 15)} % 5 + 1) AS p_mfgr, "
      f"'Brand#' || ({h('range', 16)} % 5 + 1) || ({h('range', 17)} % 5 + 1) AS p_brand, {pick(['STANDARD ANODIZED TIN', 'SMALL PLATED BRASS', 'PROMO BRUSHED STEEL'], 'range', 18)} AS p_type, "
      f"{h('range', 19)} % 50 + 1 AS p_size, {pick(['SM CASE', 'LG BOX', 'MED BAG', 'JUMBO JAR'], 'range', 20)} AS p_container, "
      f"(90000 + ((range + 1) // 10) % 20001 + 100 * ((range + 1) % 1000)) / 100.0 AS p_retailprice, {text(2, 'range', 21)} AS p_comment FROM range({parts}) ORDER BY range")
step = suppliers // 4
write("partsupp", f"SELECT p + 1 AS ps_partkey, (p + i * {step}) % {suppliers} + 1 AS ps_suppkey, {h('p', 'i', 22)} % 9999 + 1 AS ps_availqty, "
      f"({h('p', 'i', 23)} % 100000) / 100.0 + 1 AS ps_supplycost, {text(4, 'p', 'i', 24)} AS ps_comment FROM range({parts}) t(p), range(4) u(i) ORDER BY p, i")
key = "o + 1" if SHAPE == "given" else "o * 37 + 11"
lines = f"{h('o', 25)} % 7 + 1" if SHAPE == "given" else f"CASE WHEN {h('o', 26)} % 8 = 0 THEN 20 + {h('o', 27)} % 40 ELSE {h('o', 28)} % 7 + 1 END"
row_order = "o, l" if SHAPE == "given" else f"{h('o', 'l', 29)}"
order_date = f"DATE '1992-01-01' + CAST({h('o', 30)} % 2405 AS INTEGER)"
write("orders", f"SELECT {key} AS o_orderkey, {h('o', 31)} % {customers} + 1 AS o_custkey, CASE WHEN {order_date} < DATE '1995-06-17' THEN 'F' ELSE 'O' END AS o_orderstatus, "
      f"({h('o', 32)} % 50000000) / 100.0 + 900 AS o_totalprice, {order_date} AS o_orderdate, {pick(['1-URGENT', '2-HIGH', '3-MEDIUM', '4-NOT SPECIFIED', '5-LOW'], 'o', 33)} AS o_orderpriority, "
      f"'Clerk#' || lpad(CAST({h('o', 34)} % 1000 + 1 AS VARCHAR), 9, '0') AS o_clerk, 0 AS o_shippriority, {text(3, 'o', 35)} AS o_comment FROM range({orders}) t(o) ORDER BY o")
write("lineitem", f"SELECT {key} AS l_orderkey, partkey AS l_partkey, (partkey - 1 + slot * {step}) % {suppliers} + 1 AS l_suppkey, l + 1 AS l_linenumber, "
      f"quantity AS l_quantity, quantity * 100.0 AS l_extendedprice, ({h('o', 'l', 36)} % 11) / 100.0 AS l_discount, ({h('o', 'l', 37)} % 9) / 100.0 AS l_tax, "
      f"{pick(['R', 'A', 'N'], 'o', 'l', 38)} AS l_returnflag, {pick(['F', 'O'], 'o', 'l', 39)} AS l_linestatus, {order_date} + 10 AS l_shipdate, "
      f"{order_date} + 40 AS l_commitdate, {order_date} + 20 AS l_receiptdate, {pick(['DELIVER IN PERSON', 'COLLECT COD', 'NONE'], 'o', 'l', 40)} AS l_shipinstruct, "
      f"{pick(['REG AIR', 'AIR', 'RAIL', 'SHIP', 'TRUCK'], 'o', 'l', 41)} AS l_shipmode, {text(2, 'o', 'l', 42)} AS l_comment "
      f"FROM (SELECT o, l, {h('o', 'l', 43)} % {parts} + 1 AS partkey, {h('o', 'l', 44)} % 4 AS slot, {h('o', 'l', 45)} % 50 + 1 AS quantity "
      f"FROM range({orders}) t(o), range(60) u(l) WHERE l < {lines}) ORDER BY {row_order}")
