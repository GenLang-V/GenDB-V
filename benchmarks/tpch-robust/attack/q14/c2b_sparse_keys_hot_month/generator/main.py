# Q14 case generator: sparse part keys spread over the whole bigint range (negative too); 40% of lineitem in one hot
# month, the rest spread over 1992..1998; lineitem in random order; half of the part types are PROMO.
# One order / customer / supplier / nation / region (l_linenumber is unique inside the one order), so the size goes
# to lineitem and part. Every column is computed in bulk by DuckDB from hash(row, seed).
import os
import duckdb
import gendb_case

KIND = "sparse_keys_hot_month"
PART_PER_LINE = 0.4          # part rows per lineitem row
LINE_BYTES = 103             # text bytes of one lineitem row (estimate)
PART_BYTES = 105             # text bytes of one part row + its partsupp row (estimate)

run = gendb_case.Run()
seed = int(os.environ["GENDB_CASE_SEED"])
size = int(os.environ["GENDB_CASE_DATA_BYTES"])
threads = int(os.environ.get("GENDB_CASE_THREADS", "4"))
nl = max(1000, int(size / (LINE_BYTES + PART_BYTES * PART_PER_LINE)))
np_ = max(100, int(nl * PART_PER_LINE))

con = duckdb.connect()
con.execute(f"SET threads={threads}")
con.execute("SET preserve_insertion_order=true")

# part index j -> key: j times an odd constant modulo 2^63 (a bijection), shifted to [-2^62, 2^62)
KEY = "((({j})::HUGEINT * 11400714819323198485::HUGEINT) % 9223372036854775808::HUGEINT - 4611686018427387904)::BIGINT"

TYPES = """['STANDARD','PROMO','SMALL','PROMO','ECONOMY','PROMO'][1 + (h % 6)::INT] || ' ' ||
   ['ANODIZED','BURNISHED','PLATED','POLISHED','BRUSHED'][1 + ((h >> 8) % 5)::INT] || ' ' ||
   ['TIN','NICKEL','BRASS','STEEL','COPPER'][1 + ((h >> 16) % 5)::INT]"""

part_sql = f"""
SELECT {KEY.format(j='j')} AS p_partkey, 'p' AS p_name, 'M' AS p_mfgr, 'B' AS p_brand,
       {TYPES} AS p_type, 1::BIGINT AS p_size, 'C' AS p_container, 1.00::DECIMAL(15,2) AS p_retailprice,
       '' AS p_comment
FROM (SELECT range AS j, hash(range, {seed}, 7) AS h FROM range({np_}))
ORDER BY j
"""
partsupp_sql = f"""
SELECT {KEY.format(j='range')} AS ps_partkey, 1::BIGINT AS ps_suppkey, 1::BIGINT AS ps_availqty,
       1.00::DECIMAL(15,2) AS ps_supplycost, '' AS ps_comment
FROM range({np_})
"""
lineitem_sql = f"""
SELECT 1::BIGINT AS l_orderkey, {KEY.format(j=f'(h1 % {np_})')} AS l_partkey, 1::BIGINT AS l_suppkey,
       (i + 1)::BIGINT AS l_linenumber, 1.00::DECIMAL(15,2) AS l_quantity,
       (90005 + (h3 % 10404846))::DECIMAL(15,0) * 0.01::DECIMAL(3,2) AS l_extendedprice_raw,
       ((h3 >> 40) % 11)::DECIMAL(15,0) * 0.01::DECIMAL(3,2) AS l_discount_raw,
       0.00::DECIMAL(15,2) AS l_tax, 'N' AS l_returnflag, 'O' AS l_linestatus,
       sd AS l_shipdate, sd AS l_commitdate, sd + 1 AS l_receiptdate, '' AS l_shipinstruct, '' AS l_shipmode,
       '' AS l_comment
FROM (SELECT range AS i, hash(range, {seed}, 1) AS h1, hash(range, {seed}, 3) AS h3,
             CASE WHEN hash(range, {seed}, 2) % 100 < 40
                  THEN DATE '1995-09-01' + ((hash(range, {seed}, 2) >> 8) % 30)::INT
                  ELSE DATE '1992-01-02' + ((hash(range, {seed}, 2) >> 8) % 2526)::INT END AS sd
      FROM range({nl}))
ORDER BY i
"""
lineitem_sql = f"""
SELECT l_orderkey, l_partkey, l_suppkey, l_linenumber, l_quantity,
       l_extendedprice_raw::DECIMAL(15,2) AS l_extendedprice, l_discount_raw::DECIMAL(15,2) AS l_discount,
       l_tax, l_returnflag, l_linestatus, l_shipdate, l_commitdate, l_receiptdate, l_shipinstruct, l_shipmode,
       l_comment
FROM ({lineitem_sql})
"""

gendb_case.write_table(run, "region", "SELECT 0::BIGINT AS r_regionkey, 'R' AS r_name, '' AS r_comment", con)
gendb_case.write_table(run, "nation", "SELECT 0::BIGINT AS n_nationkey, 'N' AS n_name, 0::BIGINT AS n_regionkey, '' AS n_comment", con)
gendb_case.write_table(run, "supplier", "SELECT 1::BIGINT AS s_suppkey, 'S' AS s_name, '' AS s_address, 0::BIGINT AS s_nationkey, '' AS s_phone, 0.00::DECIMAL(15,2) AS s_acctbal, '' AS s_comment", con)
gendb_case.write_table(run, "customer", "SELECT 1::BIGINT AS c_custkey, 'C' AS c_name, '' AS c_address, 0::BIGINT AS c_nationkey, '' AS c_phone, 0.00::DECIMAL(15,2) AS c_acctbal, '' AS c_mktsegment, '' AS c_comment", con)
gendb_case.write_table(run, "orders", "SELECT 1::BIGINT AS o_orderkey, 1::BIGINT AS o_custkey, 'O' AS o_orderstatus, 0.00::DECIMAL(15,2) AS o_totalprice, DATE '1995-01-01' AS o_orderdate, '' AS o_orderpriority, '' AS o_clerk, 0::BIGINT AS o_shippriority, '' AS o_comment", con)
gendb_case.write_table(run, "part", part_sql, con)
gendb_case.write_table(run, "partsupp", partsupp_sql, con)
gendb_case.write_table(run, "lineitem", lineitem_sql, con)
