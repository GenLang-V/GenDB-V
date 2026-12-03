# Held-out databases

The 29 held-out databases of the paper (Section 6.1): TPC-H SF10, TPC-H SF10 after eight pairs of the official refresh functions, JCC-H at SF10, and 26 databases with systematic drift of TPC-H SF10 (17 change one property, 9 mixed databases change all properties except the size). This file lists each database, the commands that make it, the checksums of its tables, and how the parameter bindings in `bindings/` are read. The measured times of all 5,060 runs are in [`results/tpch-robust/held-out/times.json`](../../../results/tpch-robust/held-out/times.json).

## The databases

Group and level are the panels and x-axis values of the paper's drift figure. Class B keeps dbgen's value sets (only counts, frequencies, order or pairing change); class A is valid for the schema but has values outside dbgen's value sets (new keys, new categories, dates after 1998).

| Name | Group, level | Kind | SF | Knobs | Data seed | Class | Bindings | Runs |
|---|---|---|---:|---|---|---|---|---:|
| BASE | unchanged TPC-H SF10 (level 0 of every group); Parameters, levels 0, 25%, 50%, 100% beyond qgen | dbgen | 10 | - | - | B | 5 per template (set `drift5`); 20 per template at each Parameters level (set `P7`, levels 0, S, M, L) | 110 + 1,760 |
| P1-S | Size, SF 1 | dbgen | 1 | - | - | B | 5 per template | 110 |
| P1-M | Size, SF 30 | dbgen | 30 | - | - | B | 5 per template | 110 |
| P2-S | Row order, 1% of rows out of order | driftgen | 10 | `--p2 0.01` | 20261119 | B | 5 per template | 110 |
| P2-M | Row order, 10% | driftgen | 10 | `--p2 0.1` | 20261119 | B | 5 per template | 110 |
| P2-L | Row order, 100% | driftgen | 10 | `--p2 1.0` | 20261119 | B | 5 per template | 110 |
| P3-S | Key density, key range 2 x TPC-H | driftgen | 10 | `--p3 2` | 20261119 | A | 5 per template | 110 |
| P3-M | Key density, 8 x | driftgen | 10 | `--p3 8` | 20261119 | A | 5 per template | 110 |
| P3-L | Key density, 32 x | driftgen | 10 | `--p3 32` | 20261119 | A | 5 per template | 110 |
| P4-S | Value skew, Zipf exponent 0.5 | driftgen | 10 | `--p4 0.5` | 20261119 | B | 5 per template | 110 |
| P4-M | Value skew, 1 | driftgen | 10 | `--p4 1.0` | 20261119 | B | 5 per template | 110 |
| P4-L | Value skew, 1.5 | driftgen | 10 | `--p4 1.5` | 20261119 | B | 5 per template | 110 |
| P5-S | Fan-out, about 10% of rows at the top 1% of parents | driftgen | 10 | `--p5 0.5` | 20261119 | B except l_linenumber | 5 per template | 110 |
| P5-M | Fan-out, about 30% | driftgen | 10 | `--p5 0.75` | 20261119 | B except l_linenumber | 5 per template | 110 |
| P5-L | Fan-out, about 70% | driftgen | 10 | `--p5 1.0` | 20261119 | B except l_linenumber | 5 per template | 110 |
| P6-S | Domain size, 2 x distinct values | driftgen | 10 | `--p6 2` | 20261119 | A | 5 per template | 110 |
| P6-M | Domain size, 4 x | driftgen | 10 | `--p6 4` | 20261119 | A | 5 per template | 110 |
| P6-L | Domain size, 8 x | driftgen | 10 | `--p6 8` | 20261119 | A | 5 per template | 110 |
| MIX-S1 | Mixed, S | driftgen | 10 | `--p2 0.01275448545314611 --p3 3 --p4 0.45422328406618484 --p5 0.39800411075031195 --p6 2` | 12552189517711998757 | A | 5 per template, theta 0.25 | 110 |
| MIX-S2 | Mixed, S | driftgen | 10 | `--p2 0.004825594782661334 --p3 2 --p4 0.3358208413506753 --p5 0.47795136774010616 --p6 2` | 15811115711800457187 | A | 5 per template, theta 0.25 | 110 |
| MIX-S3 | Mixed, S | driftgen | 10 | `--p2 0.02629235694917857 --p3 3 --p4 0.532642212334327 --p5 0.5521906434310694 --p6 3` | 5237404046875234055 | A | 5 per template, theta 0.25 | 110 |
| MIX-M1 | Mixed, M | driftgen | 10 | `--p2 0.24062771133974503 --p3 7 --p4 0.8004026576913599 --p5 0.7944915392466229 --p6 4` | 5558195327770976658 | A | 5 per template, theta 0.5 | 110 |
| MIX-M2 | Mixed, M | driftgen | 10 | `--p2 0.04999199386803677 --p3 9 --p4 0.9478574777227506 --p5 0.6672732641073729 --p6 5` | 11682968279598486181 | A | 5 per template, theta 0.5 | 110 |
| MIX-M3 | Mixed, M | driftgen | 10 | `--p2 0.2002716668303047 --p3 12 --p4 0.8049636952235975 --p5 0.7983180821073818 --p6 4` | 17746135758026813069 | A | 5 per template, theta 0.5 | 110 |
| MIX-L1 | Mixed, L | driftgen | 10 | `--p2 0.4029665596314363 --p3 32 --p4 1.6621576742922548 --p5 0.9212617172904719 --p6 6` | 17841729800256995803 | A | 5 per template, theta 1 | 110 |
| MIX-L2 | Mixed, L | driftgen | 10 | `--p2 0.30205658863431445 --p3 23 --p4 1.4583242113212784 --p5 0.9601952438620851 --p6 8` | 13046861363336845522 | A | 5 per template, theta 1 | 110 |
| MIX-L3 | Mixed, L | driftgen | 10 | `--p2 0.8783737710131454 --p3 31 --p4 1.7296926759344282 --p5 0.9973804819563457 --p6 8` | 5665781274145961679 | A | 5 per template, theta 1 | 110 |
| RF8 | Updates, 8 refresh pairs | dbgen -U 8, then rf8apply | 10 | - | - | B | 4 qgen streams (one binding per template each) and the 22 validation bindings | 110 |
| JCCH | JCC-H, normal (N) and skewed (S) bindings | JCC-H dbgen -k | 10 | - | - | - | `normal` and `skewed`: 5 per template each | 220 |

The 5,060 runs: 4,730 under systematic drift (BASE 110 + 1,760, the 17 single-property databases 1,870, the 9 mixed databases 990), 110 after updates (RF8) and 220 on JCC-H. Every run was measured at 32 threads for DuckDB, Umbra, GenDB-V initial and GenDB-V robust.

The knobs and seeds are also in `generator/tools/drift_registry.py` (`python3 drift_registry.py list`). The mixed knobs were drawn once from bands around each level with the hash H under the master seed 20261119 (bands: P2 S 0.3% to 3%, M 3% to 30%, L 30% to 100%, log-uniform; P3 S 2 to 3, M 4 to 15, L 16 to 32, log-uniform then rounded; P4 S 0.25 to 0.75, M 0.75 to 1.25, L 1.25 to 1.75; P5 S 0.375 to 0.625, M 0.625 to 0.875, L 0.875 to 1.0; P6 S {2, 3}, M {4, 5}, L {6, 7, 8}); their data seed is H("mixdata", level, r).

## What each property changes

- **Size (P1).** Plain dbgen at SF 1 or 30 instead of 10.
- **Row order (P2), knob p.** A row with primary key k is displaced when u("order", table, k) < p; displaced rows are removed and appended at the end of the file, sorted by H("order2", table, k). All eight tables, file order only; no value changes. At p = 1 the file is a pseudo-random permutation.
- **Key density (P3), knob g.** The keys of the part, supplier, customer and orders families (and every foreign key to them) are mapped by f(k) = (k - 1) g + 1 + (H("gap", family, k) mod g): strictly increasing, irregular gaps, key order unchanged.
- **Value skew (P4), knob z.** l_quantity, l_discount, l_shipmode, l_shipinstruct, o_orderdate, o_orderpriority, c_mktsegment, c_nationkey, s_nationkey, p_brand, p_type, p_container and p_size are drawn again per row from a Zipf distribution with exponent z over a hashed rank order of the domain. Dates, flags, l_extendedprice and o_totalprice are computed again with dbgen's rules.
- **Fan-out (P5), knob z_f.** o_custkey, the order of each line other than line 1, and (l_partkey, l_suppkey) are drawn again by Zipf with exponent z_f over the parents; row counts and mean fan-out stay the same. Lines are renumbered 1..k inside each order (so l_linenumber can exceed 7), and an order holds at most 64,000 lines (see "P5 cap" below).
- **Domain size (P6), knob m.** Each row of a listed column gets a block number j = H("dom", column, primary key) mod m; block 0 keeps dbgen's value and block j gets a new value: a string v becomes the first W - 1 characters of v (all of v when shorter) followed by the digit j + 1, W its declared width (l_shipmode, l_shipinstruct, o_orderpriority, c_mktsegment, p_container, the third syllable of p_type), p_brand Brand#MN gets N + 5j, p_size + 50j, nation and region get 25m and 5m rows, o_orderdate + 2,557 j days (line dates follow), and the one-letter flags take the letters of the table below.
- **Parameters (P7), level theta.** No new database: on BASE, range parameters are drawn uniformly from [a - theta (a - A), b + theta (B - b)], where [a, b] is qgen's range and [A, B] the full range in the database (theta 0, 0.25, 0.5, 1 for levels 0, 25%, 50%, 100%). Category parameters are those of level 0.
- **Mixed.** P2 to P6 with the knobs above and P7 with theta 0.25 (S), 0.5 (M) or 1 (L) in the bindings.
- **Updates.** The SF10 base after the eight official refresh pairs (RF1 then RF2, sets 1 to 8, in order); orders and lineitem keep dbgen's key order (inserted rows merged by key), the other six tables are those of BASE.

driftgen runs the steps in the fixed order (1) domain size, (2) value skew over the new domain, (3) fan-out, (4) derived columns by dbgen's rules, (5) key mapping, (6) row order. With every knob at its base value it writes the dbgen input byte for byte. It checks every input row against the dbgen rules it recomputes and stops on any mismatch.

### Hash H

Every random choice is H(tag, k1, ..., kn) = mix64(... mix64(mix64(seed + id x 0x9E3779B97F4A7C15) + k1) ... + kn), with mix64 the splitmix64 finalizer (x ^= x >> 30; x *= 0xBF58476D1CE4E5B9; x ^= x >> 27; x *= 0x94D049BB133111EB; x ^= x >> 31) and u = (H >> 11) x 2^-53. The tag id is purpose x 10000 + table x 100 + column (tables: part 1, supplier 2, partsupp 3, customer 4, orders 5, lineitem 6, nation 7, region 8; column 0 is the row's primary key); the ids are listed in `generator/driftgen/src/hash.h` and in each manifest. There is no generator state, so the output does not depend on the thread count. Zipf draws use a cumulative table in 64-bit floats and binary search; floating-point results can differ between platforms, so the checksums below are the reference.

### P5 cap

An order holds at most 64,000 lines (64,000 x 113,345.46 < 9,999,999,999.99, so o_totalprice stays in TPC-H's decimal range). Orders are ranked by H("fanrank", orders, o_orderkey). Each line whose base l_linenumber is not 1 draws a 0-based rank r by the inverse Zipf CDF over all orders at u("fan", lineitem.l_orderkey, base l_orderkey, base l_linenumber). Every order starts with its own base line 1. The other lines are then placed one after the other in the base file order: a line with rank r goes to the order of the smallest rank r' >= r that holds fewer than 64,000 lines at that moment. Lines are then grouped by their new order, keeping base file order inside an order, and renumbered 1..k. Orders per customer and lines per part have no cap.

### P6 flag letters

A one-letter flag gets the letter of its dbgen value (row) in column j, where j = H("dom", column, primary key) mod m is the row's block for that flag column (lineitem key = (base l_orderkey, base l_linenumber), orders key = base o_orderkey). Which row applies is decided by dbgen's rule with CURRENTDATE + 2,557 j' days, where j' is the time block of the order's o_orderdate.

| Column | dbgen value | j = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|---|
| l_returnflag | R | R | B | C | D | E | G | H | I |
| l_returnflag | A | A | J | K | L | M | P | Q | S |
| l_returnflag | N | N | T | U | V | W | X | Y | Z |
| l_linestatus | F | F | B | C | D | E | G | H | I |
| l_linestatus | O | O | J | K | L | M | P | Q | S |
| o_orderstatus | F | F | B | C | D | E | G | H | I |
| o_orderstatus | O | O | J | K | L | M | Q | S | T |
| o_orderstatus | P | P | U | V | W | X | Y | Z | A |

## Make a database

Needed: the official TPC-H Tools 3.0.1 from tpc.org (under the TPC's licence, not included here), g++ with C++17, OpenSSL's libcrypto, make and python3. Put the kit at `kit/` in this folder and build dbgen and qgen in `kit/dbgen`:

```sh
cd kit/dbgen && make -f makefile.suite CC=gcc DATABASE=ORACLE MACHINE=LINUX WORKLOAD=TPCH && cd ../..
make -C generator/driftgen
make -C generator/rf8apply
./make_db.sh BASE        # first: P2..P6, MIX and RF8 are made from it
./make_db.sh P2-M        # any name of the table above except JCCH
./drop_db.sh P2-M        # deletes data/P2-M/*.tbl only
```

`make_db.sh NAME` writes `data/NAME/<table>.tbl` (dbgen's text format), `data/NAME/manifest.json` (knobs, seeds, dbgen command, the SHA-256, bytes and rows of every input and output table), `data/NAME/dbstats.json` (the facts the bindings program needs) and a binding file `data/bindings/NAME.bindings.jsonl`. An SF10 database takes about 11 GB of text, SF30 about 33 GB; `make_db.sh` refuses to start when the free space would fall below `MIN_FREE_GB` (60 GB unless set). What it runs, per kind (paths relative to this folder):

```sh
# dbgen (BASE, P1-S, P1-M), run inside data/NAME
DSS_PATH=data/NAME kit/dbgen/dbgen -s SF -f -b kit/dbgen/dists.dss
generator/driftgen/driftgen --stats-only --in data/NAME --out data/NAME --name NAME --dbgen-command "..." --kit-version "..."
# driftgen (P2..P6, MIX)
generator/driftgen/driftgen --in data/BASE --out data/NAME --name NAME --seed SEED KNOBS --dbgen-command "..." --kit-version "..."
# RF8: the official refresh data once, then the eight pairs in order
DSS_PATH=data/BASE-refresh kit/dbgen/dbgen -s 10 -U 8 -f -b kit/dbgen/dists.dss      # run inside data/BASE-refresh
generator/rf8apply/rf8apply --base data/BASE --refresh data/BASE-refresh --sets 8 --out data/RF8
# every kind
python3 generator/tools/bindgen.py NAME
```

JCCH has no script here. It was made with the JCC-H generator ([github.com/hyrise/jcch-dbgen](https://github.com/hyrise/jcch-dbgen), commit 73224a7119df3da861a0704d09a23db980a604dc), built unchanged with its own Makefile (`make`; its flags set `-DJCCH_SKEW=1`), as ONE dbgen process, because the `-k` output depends on the chunking:

```sh
cd data/JCCH && DSS_PATH=. DSS_CONFIG=JCCH_DBGEN JCCH_DBGEN/dbgen -k -s 10 -f -b JCCH_DBGEN/dists.dss
# its bindings: kind normal without -k, kind skewed with -k, SEED = 123, 124, 125, 126, 127
DSS_QUERY=JCCH_DBGEN/queries DSS_CONFIG=JCCH_DBGEN JCCH_DBGEN/qgen [-k] -s 10 -r SEED -l params.txt -b JCCH_DBGEN/dists.dss 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22
```

The binding files in `bindings/` are the ones that were measured; use them rather than new ones. From the same data, `bindgen.py` writes the same binding lines (the header line names `qgen` by its path), except for RF8: its four qgen streams use SEED0 + s, where SEED0 is the time stamp mmddhhmmss at the end of the SF10 dbgen run (TPC-H clause 2.1.3.3), so a new BASE gives RF8 new streams. The measured streams used SEED0 = 1120033027.

## Bindings

`bindings/NAME.jsonl` has a header line, then one JSON object per binding: `template` (1 to 22), `set`, `index` (or `position` for RF8's streams), `level` and `theta` (drift databases), `seed` and `qgen_seed`, `params` (the values in the order of the placeholders of the TPC-H query text, the order of qgen's `-l` line), `names` (the TPC-H parameter names) and `source` of each value (`qgen`, `validation`, `replaced`, `drawn`, `moved` or `rule`). JCCH's lines have the qgen seed in `seed` and, where JCC-H's query text has a value that the TPC-H template has no place for, `not_expressible` (Q07 and Q08: JCC-H's date window, where the TPC-H text has 1995-01-01 to 1996-12-31; Q10: JCC-H's upper date, where the template takes the lower date + 3 months; Q18: JCC-H's extra `l_quantity` filter in the subquery). The runs use the TPC-H templates with JCC-H's other values.

Rules of the drift bindings (`generator/tools/bindgen.py`): binding 0 has the TPC-H validation values (`qgen -d`), with dates moved to the longer time span on P6 databases and Q11's fraction 0.0001 / SF; bindings 1 to 4 (and the 20 bindings of each P7 level) take the values of the official qgen with the qgen seed 1 + (H("bind", database id, template, level, index) mod 2,147,483,646). The generator replaces a qgen value only for category parameters on P6 databases (drawn from the values the database has) and, on databases with value skew, for category parameters of bindings with an odd index (drawn with probability equal to the row frequency); at theta > 0 it draws the range parameters as described for P7.

`times.json` names each run by template, database, binding id and thread count. The binding id follows from the binding file:

| Database | Binding in the binding file | Binding id in times.json |
|---|---|---|
| all except RF8 and JCCH | `set` `drift5`, `index` i | `b<i>` |
| BASE | `set` `P7`, `level` l (0, S, M, L), `index` i | `p7<l><i, two digits>`, for example `p7S07` |
| RF8 | `set` `stream<k>` (the binding of each template in stream k) | `s<k>` |
| RF8 | `set` `validation-sf1` | `v0` |
| JCCH | `set` `normal` or `skewed`, `index` i | `n<i>` or `s<i>` |

The arguments of the templates in [`benchmarks/tpc-h/queries/`](../../tpc-h/queries/) are formed from `params` (p1, p2, ... in file order) as follows; the schema and the query texts are those of [`benchmarks/tpc-h/`](../../tpc-h/).

| Template | Arguments $1, $2, ... |
|---|---|
| Q01 | 1998-12-01 minus p1 days |
| Q02 | p1, '%' p2, p3 |
| Q03, Q05, Q07, Q17 | p1, p2 |
| Q04, Q10, Q14, Q15, Q18, Q21 | p1 |
| Q06 | p1, p2 as a decimal with a leading zero (.06 is 0.06), p3 |
| Q08, Q12 | p1, p2, p3 |
| Q09 | '%' p1 '%' |
| Q11 | p1, p2 as a decimal (the fraction as written in the file, already divided by the scale factor) |
| Q13 | '%' p1 '%' p2 '%' |
| Q16 | p1, p2 '%', p3, ..., p10 |
| Q19 | p1, p4, p2, p5, p3, p6 (the file lists the three brands first) |
| Q20 | p1 '%', p2, p3 |
| Q22 | p1, ..., p7 |

## Checksums of the tables

Rows, bytes and SHA-256 of each `.tbl` file, as written into each database's manifest by the tools above. BASE, P1-S and P1-M are plain dbgen output. For JCCH only rows and bytes were recorded. The RF8 values come from a later run of the same commands than the copy that was measured.

| Database | Table | Rows | Bytes | SHA-256 |
|---|---|---:|---:|---|
| BASE | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| BASE | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| BASE | supplier | 100,000 | 14,176,368 | 5de31112f00febc38aaa35581a7acf269b55f77b368c6ec3179fc138bf1fc996 |
| BASE | customer | 1,500,000 | 244,847,642 | d4ba00a59ddb3bdaabeb1bcf560a182f8874366c9db51cedc3bd5ec9d64d03bd |
| BASE | part | 2,000,000 | 243,336,157 | 0eba8e6d7787f4dda40916bc4e01871498f3a5c29b9711c00c13bf2231ba2904 |
| BASE | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| BASE | orders | 15,000,000 | 1,749,195,031 | f226ed1f69337bfd0dd2db00aa1c53d31ffb58dc03aa9386a80c7efcc24802c2 |
| BASE | lineitem | 59,986,052 | 7,775,727,688 | 9a7b308b6ca31a88880421f5d1a8a540c6b9ff377d698b0401ed688534c7344d |
| P1-S | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P1-S | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P1-S | supplier | 10,000 | 1,409,184 | 9b99cf155974e6db8773970b40746bfccfa64fa078169574165f3e19e2158391 |
| P1-S | customer | 150,000 | 24,346,144 | 4483680548a965833877c911ed43e795f4d3543c7a3f7d1dba9ccb24ea5989d6 |
| P1-S | part | 200,000 | 24,135,125 | f0e4ccdfb5f6d19428ce54f9c84b17037d20f00ac8d2b2272c8d43b18a0b4880 |
| P1-S | partsupp | 800,000 | 118,984,616 | 43c37f99918f06d4de6b99b05c0a28d5c46f71d66424cffcc595cb059a499254 |
| P1-S | orders | 1,500,000 | 171,952,161 | 8709061d7bbc81932356fdfc664f8d582252747c2d7e204ae6d3cde624586357 |
| P1-S | lineitem | 6,001,215 | 759,863,287 | 96d555e07a1ae8cf5196387d9edd9427f9af70c56fa5f4b18affee5555ddb184 |
| P1-M | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P1-M | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P1-M | supplier | 300,000 | 42,772,451 | ddb85e6737d8317dd4f253d4c0640b6fa286fd7de93234ee834ef5db571edcfa |
| P1-M | customer | 4,500,000 | 736,817,578 | ce7a2acbd7360a4904da92cc1cf36ca499642e688153dad7aa9949735f9df332 |
| P1-M | part | 6,000,000 | 732,201,763 | 6783f905e56fdc854c1fcca1683ff4f2d0b35d484e8456775ef7f18cd53d418e |
| P1-M | partsupp | 24,000,000 | 3,641,163,008 | a98282d903ba7fd084a7442543310b2f106cba6e42d908078b68ec8a1526b014 |
| P1-M | orders | 45,000,000 | 5,295,616,502 | f76e36a082e19c838b0e5600cb9c791828646388d6ada91482b41093a7b7f8a6 |
| P1-M | lineitem | 179,998,372 | 23,634,500,081 | b804f5e102c95a91e7674779d4474a16185c3dab9d3749fce314cf853a572e14 |
| P2-S | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P2-S | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P2-S | supplier | 100,000 | 14,176,368 | ae3ef6cf480edf33b3777f8c8262773e3f909821a4aa937e1640eaf6c55abefa |
| P2-S | customer | 1,500,000 | 244,847,642 | 734e81b57a90246d804fc58ab875078700ac3ef45529676f11fee3e97ad70913 |
| P2-S | part | 2,000,000 | 243,336,157 | ebd7950c94fefbc1c882462be366077fd534256110ed3440bd7cc6525314e9ac |
| P2-S | partsupp | 8,000,000 | 1,204,850,769 | 0eb1cda192cc0ac10cb256c9c792bd15dd595ac7465d783b0bf905fd189daa3d |
| P2-S | orders | 15,000,000 | 1,749,195,031 | d92d155bf00b86c953cbd33bb7be95a0f95ace491c2ff3c6620381c82be81656 |
| P2-S | lineitem | 59,986,052 | 7,775,727,688 | 5cd6fa2cc854748195804e6756d1907eedfd734e2b1f9d8c724b31a37de648c7 |
| P2-M | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P2-M | nation | 25 | 2,224 | 013f025bcd8325c92048ad6455ca5c2d50049be5da796a459ddd781d09a59bff |
| P2-M | supplier | 100,000 | 14,176,368 | b63c6bff18194de171fa566384ebb1e99ce84994c65c883103cb6883414b76ff |
| P2-M | customer | 1,500,000 | 244,847,642 | bd7dba74bc48d90273aedb9c11de32f2fd954b2036aa2b6c53306625c717297b |
| P2-M | part | 2,000,000 | 243,336,157 | 2934caee18695f8f09ff34c23b48b97253ad541380e3f234ff254c5216aac895 |
| P2-M | partsupp | 8,000,000 | 1,204,850,769 | 636af0f1ac8917c309c62216a9acc1948cd088728d4b7764ecf5166b5ef0c2e3 |
| P2-M | orders | 15,000,000 | 1,749,195,031 | 2d6c3b34dfc83159db70135a2cb7f778353ccf94a0bffbbeb05442b56c443d30 |
| P2-M | lineitem | 59,986,052 | 7,775,727,688 | c177624d9e795059c9f2098af7ca047c7fc9207ac1e194c37f938e2b3dfa0cc9 |
| P2-L | region | 5 | 389 | 69efabf50da79a4ba840c68fe4a8d626222acee11df662554b35d9cca42e3c22 |
| P2-L | nation | 25 | 2,224 | f296d87f6669122bdab45b4c8291eb174816163203740a1dfb0f44d5fe49e059 |
| P2-L | supplier | 100,000 | 14,176,368 | c120296bc92dd5ca18408a96f91c06b97a5c200634d3140d20399c67d6318878 |
| P2-L | customer | 1,500,000 | 244,847,642 | 1e35bc51f4e9bdc574bb315f054eed6631f7b8c2e5c20a3210f8e10b3b4f6c4b |
| P2-L | part | 2,000,000 | 243,336,157 | 9a55ed9e1ae0a603e5e7f6860bd93debf04c072a0b3d9eebe6888dc1c8c3596c |
| P2-L | partsupp | 8,000,000 | 1,204,850,769 | e74c8b471143b559499630d96dbc442f2dacf23adc1e77677b37c8b52fc62d46 |
| P2-L | orders | 15,000,000 | 1,749,195,031 | d2c502e510fa426091e08beb84ea6f50c8917f26172ce8d58ca906eb6897bdfa |
| P2-L | lineitem | 59,986,052 | 7,775,727,688 | e4fcf19bf3a67870c1b7b37229862105e1c542014a63e358c0fb577b31fc2027 |
| P3-S | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P3-S | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P3-S | supplier | 100,000 | 14,231,921 | a3be5aac147b5b67a588f5a248efce862ae99d2c0c1f594ae7112b59f9c55cd3 |
| P3-S | customer | 1,500,000 | 245,403,195 | c4379512052e205349629848104a5716bccbdc043e4f8af74d0a964d171738db |
| P3-S | part | 2,000,000 | 243,891,708 | 03ea1a7a124a90ee06bcd2678160309c1b25ab6722a204892234ca4630e0c102 |
| P3-S | partsupp | 8,000,000 | 1,211,517,213 | 05322384dd256636e2e433863a0c49922775e8f8869009750fb5031b59a34cd3 |
| P3-S | orders | 15,000,000 | 1,758,639,542 | 4129f5c5aba895fedd0f40cb02e0b4c2d85631d1aedaba4185d26c3e6788558f |
| P3-S | lineitem | 59,986,052 | 7,841,263,728 | 672c5e234272de20da6ae1ae380c4da58947c88216c9e63f84f53bf63f234cf1 |
| P3-M | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P3-M | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P3-M | supplier | 100,000 | 14,273,585 | 01d6bd7a8b43251059d584469ee74beab7704fc83f55f753e46c181f80efd3ab |
| P3-M | customer | 1,500,000 | 246,069,859 | 14f319b45865386380384169314b0a0540cbd9939e3c4fe0b18c57f0768a4027 |
| P3-M | part | 2,000,000 | 245,058,374 | f08a9e9e4782e69df10488b6296df7f21094cf63c297e90b69dfbc0d52ed7565 |
| P3-M | partsupp | 8,000,000 | 1,219,516,997 | 74b465995c9f58d3736ee47baf3081133100e712bd4df4d58da29933707b96e0 |
| P3-M | orders | 15,000,000 | 1,775,722,012 | 41dfab4e7e25fea7a3d78c750a34dd8692d79ee9ff52f553be9728d22e7aa563 |
| P3-M | lineitem | 59,986,052 | 7,942,910,344 | d85d29f8f444f6d52b175386fcc28838c1159c0fab79d404683095419c2034c8 |
| P3-L | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P3-L | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P3-L | supplier | 100,000 | 14,352,751 | 4bad7d3c0ac7a79a2c0ea8851819c246fbbb26699640fb0e8217028796d76d34 |
| P3-L | customer | 1,500,000 | 247,111,524 | cd5bff0ad3dec27ee47a458d3687179c87e223d0b4a85703abd465952f170816 |
| P3-L | part | 2,000,000 | 246,100,040 | 345695f350131c90da1cd685ba96cc2f7aa29a260e53a75522847b54b2f4f365 |
| P3-L | partsupp | 8,000,000 | 1,230,016,941 | 6af463e60f0d3ac5deb759959dbb21201aa5a85cdd75a45d4e5616ffbd8314ea |
| P3-L | orders | 15,000,000 | 1,795,929,484 | 0fd636c98903584a1191421f8beb01d1fd80ebd7bf6fd87e5cfab9a68a9e9ba1 |
| P3-L | lineitem | 59,986,052 | 8,060,786,927 | dafaba0a501857b39a9304984241bf40f7b927e8e13670c3c40752b2d1dd8b88 |
| P4-S | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P4-S | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P4-S | supplier | 100,000 | 14,180,725 | 82159632990627fecd5214748ff87bba2911f2be27c2f060c49a1d7d4abc0fc0 |
| P4-S | customer | 1,500,000 | 244,968,813 | 3d83420c81e6e9ca57ff3f31429d4bac988a27327b29394db9fb87c24c6bf790 |
| P4-S | part | 2,000,000 | 243,646,155 | bcf841ac1ed322e7ce1b7427981578892043a6b7018523e55fd4d6d50af1accb |
| P4-S | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P4-S | orders | 15,000,000 | 1,755,043,750 | a447fcd96d4f3a55c122ffa98e96f48dfa31aa9b6109e32a350ff74412639389 |
| P4-S | lineitem | 59,986,052 | 7,704,962,627 | b0e78a4d1978e7b784dbfdf288e04b0abf96a483e5d540008d5d66cb633447b9 |
| P4-M | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P4-M | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P4-M | supplier | 100,000 | 14,185,776 | 7dfaa76a96fd37f8ddd277af43066c97794be162dc4fef6339bce9a9ad4a6fc7 |
| P4-M | customer | 1,500,000 | 245,126,005 | 5d400ad145697757f09dd26c82aaa7411b2d6647fa20769d9ac504d6216e98fc |
| P4-M | part | 2,000,000 | 244,257,274 | 44852289702bf0613c2e8b02e1a8b6f13f579263d6301bc0634a051073698f70 |
| P4-M | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P4-M | orders | 15,000,000 | 1,758,666,464 | 63fd3f8fef3bb332eff958c795c348b3ba3e256b0748720d122af2bc0fba3c4e |
| P4-M | lineitem | 59,986,052 | 7,628,766,263 | 3aa188cf4b497461022f2a723103ba171d7304cded037cc5ab0994f339c23849 |
| P4-L | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P4-L | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P4-L | supplier | 100,000 | 14,190,907 | 5c4f5072315b5e6213c27962cab3b83f0f28de3dfb3ec703b50f5199c2bcb751 |
| P4-L | customer | 1,500,000 | 245,280,365 | 0baf54522cc72f6adcc414ebbb3bada8b7d10fe503c427fecdae5150ddae4ad5 |
| P4-L | part | 2,000,000 | 245,227,468 | daed8b0b2c7e3b955df92f15c2f5ecb8e213b49f2fede0276fd8ad8f260ac6b3 |
| P4-L | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P4-L | orders | 15,000,000 | 1,759,886,972 | 66e71c8730ad852fbb705b5fec5fb77cfd41af0e780e5a44b2f083730092dc1d |
| P4-L | lineitem | 59,986,052 | 7,555,771,076 | f0747412563890dbadb40231c4f7d35c662fad46369d09e34cc234b3fd799963 |
| P5-S | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P5-S | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P5-S | supplier | 100,000 | 14,176,368 | 5de31112f00febc38aaa35581a7acf269b55f77b368c6ec3179fc138bf1fc996 |
| P5-S | customer | 1,500,000 | 244,847,642 | d4ba00a59ddb3bdaabeb1bcf560a182f8874366c9db51cedc3bd5ec9d64d03bd |
| P5-S | part | 2,000,000 | 243,336,157 | 0eba8e6d7787f4dda40916bc4e01871498f3a5c29b9711c00c13bf2231ba2904 |
| P5-S | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P5-S | orders | 15,000,000 | 1,748,350,665 | b787f9ce59d4362efd2a1b63b3571f28c047be23cf422d753e8172ce4cd152a6 |
| P5-S | lineitem | 59,986,052 | 7,780,943,655 | f3eb92176b663189666cef3b79ab7cf7e69dfe84149dbb01318c819c8c4bed1c |
| P5-M | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P5-M | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P5-M | supplier | 100,000 | 14,176,368 | 5de31112f00febc38aaa35581a7acf269b55f77b368c6ec3179fc138bf1fc996 |
| P5-M | customer | 1,500,000 | 244,847,642 | d4ba00a59ddb3bdaabeb1bcf560a182f8874366c9db51cedc3bd5ec9d64d03bd |
| P5-M | part | 2,000,000 | 243,336,157 | 0eba8e6d7787f4dda40916bc4e01871498f3a5c29b9711c00c13bf2231ba2904 |
| P5-M | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P5-M | orders | 15,000,000 | 1,745,543,127 | a8d27b43b67f58182cfeab78e629cc74ed41acfc50a31998e222642bebe0aea5 |
| P5-M | lineitem | 59,986,052 | 7,801,141,130 | 89e8aa7a10d73f0f98c6fdf012670a933a2200670790491f48a92e410fafc2c6 |
| P5-L | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| P5-L | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| P5-L | supplier | 100,000 | 14,176,368 | 5de31112f00febc38aaa35581a7acf269b55f77b368c6ec3179fc138bf1fc996 |
| P5-L | customer | 1,500,000 | 244,847,642 | d4ba00a59ddb3bdaabeb1bcf560a182f8874366c9db51cedc3bd5ec9d64d03bd |
| P5-L | part | 2,000,000 | 243,336,157 | 0eba8e6d7787f4dda40916bc4e01871498f3a5c29b9711c00c13bf2231ba2904 |
| P5-L | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P5-L | orders | 15,000,000 | 1,740,262,309 | 10ec6eb82a4af74a5053ad8a56a29241906ce5a8f3f0e4656e9625d0deaeda76 |
| P5-L | lineitem | 59,986,052 | 7,870,563,595 | 1bc3e8dd6528cb71c1c742d6fd77d3662f7c29dcb71e0b6fddb95074fd003822 |
| P6-S | region | 10 | 783 | 2d0a0a9024fd3bcc1b4e16382c77c57faacd42874aba6a339a634b33dfe95e0c |
| P6-S | nation | 50 | 4,483 | b9a83dd845111d99998c0e22af9436c7faa20c4797a8b82eea47eee820ad256e |
| P6-S | supplier | 100,000 | 14,196,277 | 0b4d695a5c58ce9419faffb77ad68bd6befe94e6ff37f6ff6d54b2f5b47bd501 |
| P6-S | customer | 1,500,000 | 245,747,233 | 29b5819202200691673e3f505bcf1fa90e7a67b4c1d8ccc8ae4fe6ffe6a88663 |
| P6-S | part | 2,000,000 | 245,259,013 | d1304392a7af74182005f6fb0ec81f6a5cd47624d63428aacd049dab71bb82a6 |
| P6-S | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P6-S | orders | 15,000,000 | 1,755,193,335 | f07449ea7b4815e43344a815c0eceb378d290bde527bcf4cf2e25bd95db1385b |
| P6-S | lineitem | 59,986,052 | 7,835,714,155 | 2df4cdc040d0aa1007d233fb81d32c3c3a6110fec43e53dcd437b4ea99367e10 |
| P6-M | region | 20 | 1,581 | 127d6c4e9a7b844693f388d8e1a2e5f0a4fae2d15b485c6afe63a995f397c1e0 |
| P6-M | nation | 100 | 9,051 | 0b627ac15ef06df472344a04607db69df14d3d685aa0c725a36e946b03539260 |
| P6-M | supplier | 100,000 | 14,206,379 | dc9560138dafab187db2e3f9d29c7513c627cb745e6230160613b404f2942aed |
| P6-M | customer | 1,500,000 | 246,198,529 | a73273afc9e2fac227bca663d579c60d6ced0c9f4d7579e4ee4bf855a0e794cb |
| P6-M | part | 2,000,000 | 248,001,810 | a7a29cdeff271d7d7784ee8ac64d1b2924290562190b3cf1a3379f8c98c618a6 |
| P6-M | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P6-M | orders | 15,000,000 | 1,758,193,257 | 409d954cbaeeeaba1483530b6314cdc2b61f54ea450b1463318bea0b30f6e84e |
| P6-M | lineitem | 59,986,052 | 7,865,702,754 | 6b8e8e550aa8507f93d512c77c0d3b604367908ed21322418aa3d33c7d3eb588 |
| P6-L | region | 40 | 3,177 | 701d918d50c5f65d336a3a8b0b982ae2aa4957bb0abc6854127570c20b0db3a1 |
| P6-L | nation | 200 | 18,287 | 0812d2f1fb5c65a9e93c6cf5427a187f0df25bda0d24e9a9ab31883af5926e89 |
| P6-L | supplier | 100,000 | 14,261,463 | 3f75b70c1a73e9913f5c71159f54ed0ab79acab2b746683eb993228c3edf86cb |
| P6-L | customer | 1,500,000 | 247,172,694 | ff8ceb4668ab32a51ab600efc1985b769948ec93fc294c2d35a4ae6a08fd3b37 |
| P6-L | part | 2,000,000 | 249,373,399 | 2e42ff40722e5f5281900ed5bc33d2109d849fe5cadde4f87502a9ecc281b793 |
| P6-L | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| P6-L | orders | 15,000,000 | 1,759,693,835 | a0d896be6c10186288271ba97613f24b3d2732f362bc0cf4a147277e42afbc00 |
| P6-L | lineitem | 59,986,052 | 7,880,707,786 | 46fb1645320efb61088cd9030f1dc2bd57cde5d84d30072880eb7b9c8ebe8730 |
| MIX-S1 | region | 10 | 783 | 566cf2d7ff81db3874c3846b1f8176fb52a3f44f1ce1cf16a1c708d1e081b936 |
| MIX-S1 | nation | 50 | 4,483 | 8ee6572971cf0f9c28e6a3a3c38680543633c5ed71e45c1f8ac9772b841c565c |
| MIX-S1 | supplier | 100,000 | 14,273,528 | 04502398c8b4cd6c0fe5bac01b6926c16de886b1fcea06c0e1b15f6e5027cc7e |
| MIX-S1 | customer | 1,500,000 | 246,673,958 | fe14c79904a78baecb650c8bad5e8540ef0281ff8cce32fa466c2698589b4ec1 |
| MIX-S1 | part | 2,000,000 | 245,323,554 | debb72434b20dfd6f28e0e1c6d94eeaefca68ca4a8b82a8767782bca533954e4 |
| MIX-S1 | partsupp | 8,000,000 | 1,213,739,313 | 4e6de926eecc1acd2fa8364cc604ea94acb2497f9f9383812a7f3874564fcb00 |
| MIX-S1 | orders | 15,000,000 | 1,770,028,725 | 64b3108fc2b57292074a99358379196c2c0aaf52833673b44dc8916c6313aa68 |
| MIX-S1 | lineitem | 59,986,052 | 7,865,227,845 | c300ec785df57af7bab2408515b4a95867506d6761d971cd3acccbf673f7a9e6 |
| MIX-S2 | region | 10 | 783 | 2d0a0a9024fd3bcc1b4e16382c77c57faacd42874aba6a339a634b33dfe95e0c |
| MIX-S2 | nation | 50 | 4,483 | b9a83dd845111d99998c0e22af9436c7faa20c4797a8b82eea47eee820ad256e |
| MIX-S2 | supplier | 100,000 | 14,251,597 | ba37602c1ac4bb27aed19095d17e73d6412be968b729ede0fc6ac82d8abf9477 |
| MIX-S2 | customer | 1,500,000 | 246,223,420 | 788d1721cb3bdf474c2a662296e73d18f0df40ef3ff35922b3e5cf59a864bd1c |
| MIX-S2 | part | 2,000,000 | 246,047,714 | f7b3e3906b7174ec2ca3b93826f615a289e98292c9bafe849cefc0b126cd073c |
| MIX-S2 | partsupp | 8,000,000 | 1,211,517,221 | 3c7cdc5ac99cd0d86eb1cd56e3dff66f31b62f83b7654cf65e17c9b9bc14905e |
| MIX-S2 | orders | 15,000,000 | 1,763,599,653 | f8cf566222bc57e655f9e7b32d6d7cf1b4e5624ed9c18321260ed4f628838288 |
| MIX-S2 | lineitem | 59,986,052 | 7,920,830,260 | c33c46013a291ab51e398b5caf6e823eedb12af03085d9394a69d354afc1b79c |
| MIX-S3 | region | 15 | 1,182 | 6f7708952bd05eab6505d5658d5b42a04c98728aa68ea7fd6152942a56a1b799 |
| MIX-S3 | nation | 75 | 6,767 | 25d30ba41a0e00a413e206e53ee89e6adbcd1e15fc3feffd6c83a9c9dd11d849 |
| MIX-S3 | supplier | 100,000 | 14,275,407 | ba5a2439b1d6c32aac886b761dd6f7c0cb66e295b116738fcea269c5e5320b07 |
| MIX-S3 | customer | 1,500,000 | 246,668,899 | 9e1aad953220ee1542ef1bdd0e5b902d88d604440c107c5a4b0663e92f8d9f11 |
| MIX-S3 | part | 2,000,000 | 247,564,140 | cdf75d41fb5529d4bc922233a260ae49b706286a7035dd9354a4729fed2ce245 |
| MIX-S3 | partsupp | 8,000,000 | 1,213,739,313 | bc8306affbf4dd39a025713220714df951bf0dc599b79e5e6b40dfc53d3365e5 |
| MIX-S3 | orders | 15,000,000 | 1,766,248,204 | e9f1651f693630ae2bd557adcdbd72f2d0c2d3fa2d8781789eb55c4cf49ac488 |
| MIX-S3 | lineitem | 59,986,052 | 7,892,136,971 | 7a516d6accacd48d13f62bb0b5d7b572145b8a6559077fea0ba0c301d16fd6d0 |
| MIX-M1 | region | 20 | 1,581 | 072fcae377ab10581aff3ea430f0ac3976db4031522c59601ea31490181a42a7 |
| MIX-M1 | nation | 100 | 9,051 | a2b0fe8233c4adf39a71629bc3d57656e3c783852902f54c9036008854f21279 |
| MIX-M1 | supplier | 100,000 | 14,304,737 | 3485454be54bb00cfe2c22ad9571fdfc238a3e826f3b994b74984a2ca61d9cae |
| MIX-M1 | customer | 1,500,000 | 247,342,032 | 7a491b9fe216694ad5c9b338d9bc89c78039f4a37f9b42afc43302a68538e79d |
| MIX-M1 | part | 2,000,000 | 249,320,740 | 37627a486fd3a66ab58b17f43f822c0f4f2c9138c893f803f80cc2fb893cc249 |
| MIX-M1 | partsupp | 8,000,000 | 1,218,564,625 | 690c2c82282345c7bd068bb12d71e215b3e0462d2b6ddcc70a7bc4c2fa10cf5f |
| MIX-M1 | orders | 15,000,000 | 1,775,560,708 | 3902920ec32cd555f3e43bffec7cae98c6140829dca3c7db7d5cddee95c2db28 |
| MIX-M1 | lineitem | 59,986,052 | 8,045,614,458 | 68ab1332fa88127c8c8c7f690d90a0d04307ed651cc115e61af289fbda8806c6 |
| MIX-M2 | region | 25 | 1,980 | fff9adf79b3175e82b4ea83ff66e1f9ce5899f49816a080dde2d16c99fd678e8 |
| MIX-M2 | nation | 125 | 11,360 | e4cfe5da620c382a8d2153af67b6dd478a30c8a9e41dc6f623adabe1f69d3749 |
| MIX-M2 | supplier | 100,000 | 14,324,175 | 674ba940b54410d506e8fdbbb3dbaf771cc34807256f9c0799f295a8ab9b6e5e |
| MIX-M2 | customer | 1,500,000 | 247,870,881 | 8e67597256c279e64ec4ddcd68139714295994834e9a79801b0b85b43fbc9552 |
| MIX-M2 | part | 2,000,000 | 248,712,411 | 81877847ff28a619c11482797b38da273ae72dcea6db6b0de4cfe80ac4e69cfb |
| MIX-M2 | partsupp | 8,000,000 | 1,220,257,717 | 43ef22314ced9c035099af0080bd202e84b151d4a488cf7a040b88ec66e8470b |
| MIX-M2 | orders | 15,000,000 | 1,790,455,066 | b12afc694e3e15b2b2cfaaf2bd924a50a94f48b684495bfe8688ccb9473a087c |
| MIX-M2 | lineitem | 59,986,052 | 8,052,346,948 | bc9664874e34ba971a9c731f2a34271e0e295927e76b8825d1daa13003f1842b |
| MIX-M3 | region | 20 | 1,581 | 32644be1e209040c918daedf09b61dc6fdce0eb67fc22c38df4bd4a017a9a310 |
| MIX-M3 | nation | 100 | 9,051 | 69ebe38b6f1b404659aae0e5ed369d97df463e594d46489389c2ac5e43d6782f |
| MIX-M3 | supplier | 100,000 | 14,322,847 | 003fa07c93bc1313d1d122492c682a234f57b6980964d487f0dbf8de9abffcaa |
| MIX-M3 | customer | 1,500,000 | 248,055,817 | 50ba0bc99d5edcf137ea054cce4f57281aadb561e49be27fa91f7afd82f4798b |
| MIX-M3 | part | 2,000,000 | 249,953,120 | a16034173557944f2ed3c5fc1d8df16581040f8b5a255a592539ace22a58ea80 |
| MIX-M3 | partsupp | 8,000,000 | 1,223,072,445 | fa8f943a8ebee69ca1dec53ec226781cb0ea62afdff6744f8dcf78b187209c1a |
| MIX-M3 | orders | 15,000,000 | 1,778,355,772 | 21e077aea6469e53c747a947130aedfaec4eae4abce150a2704229dab28ff3b3 |
| MIX-M3 | lineitem | 59,986,052 | 8,071,439,794 | 3399a32adb90bd050c14dcd0083c913f0a6a35825014c97c7024cfac4935e3f7 |
| MIX-L1 | region | 30 | 2,379 | afd4edcc2a3df7ad58795fe6589d1c76115cf10df7b2ea71632a6703d7a51003 |
| MIX-L1 | nation | 150 | 13,669 | df9658d7132bcff3dd84936780222293f8306669b88d5911051d0b3be6a5c204 |
| MIX-L1 | supplier | 100,000 | 14,390,523 | 8267d04794dcb333a30b9a4c05086a468c86e7afe357a541010f03d61be27eb8 |
| MIX-L1 | customer | 1,500,000 | 248,902,879 | fabd9fd547d0c344dc2a5abf2e2a6357a1e387e4cc26b946a628429cc75e206e |
| MIX-L1 | part | 2,000,000 | 253,161,731 | d04f037223f216802190c2229bd5bbb9870b2d41cf1b6e65cdf11f45f6539edf |
| MIX-L1 | partsupp | 8,000,000 | 1,230,016,937 | 9d60b91b16bdf4c9081a6648c53b9c58742307848f7259b987e70fb6e21e8f67 |
| MIX-L1 | orders | 15,000,000 | 1,804,350,348 | 9d0883d54701ff3dff6f8e5b2f09fee43fa0f5eb18856d1614caf09df204ef35 |
| MIX-L1 | lineitem | 59,986,052 | 7,962,437,019 | b72f3f46cebbe16684a8aa66d28162533ae176dcf193cf25ab0ff51fb0aab29a |
| MIX-L2 | region | 40 | 3,177 | 16904b60d0f7c42d762ed0f53148a6511b940a538dcdc6653087ef8c85086bda |
| MIX-L2 | nation | 200 | 18,287 | 135e7435598b7a92cf1c61838d57f6cb927047d17adcb5fd2a0930e0a76a7ae9 |
| MIX-L2 | supplier | 100,000 | 14,390,590 | 8ce5d4b3c8766a4585d744fc3fbc55d51d53a320762835a510aaad8f615daf05 |
| MIX-L2 | customer | 1,500,000 | 249,201,271 | f55deedc217b53392dbd1ff4f29cafefacff4dee430febab2f4c48a7c3f03310 |
| MIX-L2 | part | 2,000,000 | 252,803,856 | ed9c2717c7d8759ed54404778b437769505e993aa7b1e9ea8bb191b289df4781 |
| MIX-L2 | partsupp | 8,000,000 | 1,228,386,421 | d1e58c00ceb9aa20dda68227f0bd51f344eb00103f89514da59321be5f01d894 |
| MIX-L2 | orders | 15,000,000 | 1,784,104,635 | 2d35597ff576c0e7c6b3a0ead6032b5957c0a1f2b2cdd8bbd79b832ed0f6f366 |
| MIX-L2 | lineitem | 59,986,052 | 8,093,214,457 | edddcedd311d6b5f9f43e0e9628dcc1eb5306ebbeb24686da50006b7782d342d |
| MIX-L3 | region | 40 | 3,177 | 10c07d835eeba8619e15fb137e11befec6d443e7c7b6ee4adf6433007482b091 |
| MIX-L3 | nation | 200 | 18,287 | a70460c8c39dc2c5bc980b0e6d887ef7fbf950cd30d93a7ee1626660aee64dd9 |
| MIX-L3 | supplier | 100,000 | 14,398,230 | bf943707cf94fe3de4c447e0993a67fdfb0dd22504c43315364fb6b4bbea4533 |
| MIX-L3 | customer | 1,500,000 | 249,377,990 | f20eef8739f122cdd3177b67c379d6203ef794744067c9a29f5b517ceb116ea7 |
| MIX-L3 | part | 2,000,000 | 248,414,226 | 6659a157b3469e185dd8cc1a56c36a452f873eb26110cad4b90807b91f446c71 |
| MIX-L3 | partsupp | 8,000,000 | 1,229,882,533 | fa22ddf561c7aad04fdc6d8602d7cbbb22952b55e16bc56253652e37ac871d86 |
| MIX-L3 | orders | 15,000,000 | 1,791,219,575 | 320f7f216973b2e7b8dd5b851b3950a058649bcacdc110f5e2579f17862270af |
| MIX-L3 | lineitem | 59,986,052 | 8,065,400,128 | 2089dbf980ed015c35ece49569bd9c9cc13d0916bc01a815de039fe8c89820ab |
| RF8 | region | 5 | 389 | 6022658d673924389b54dcb70fa8c3d6da1b0d7afa3c1c017bab62a019df404f |
| RF8 | nation | 25 | 2,224 | 66f96949939fa8fdf1c4ffed1e5f6c2842fe11a14b51fdc6ed1e17460031e8c5 |
| RF8 | supplier | 100,000 | 14,176,368 | 5de31112f00febc38aaa35581a7acf269b55f77b368c6ec3179fc138bf1fc996 |
| RF8 | customer | 1,500,000 | 244,847,642 | d4ba00a59ddb3bdaabeb1bcf560a182f8874366c9db51cedc3bd5ec9d64d03bd |
| RF8 | part | 2,000,000 | 243,336,157 | 0eba8e6d7787f4dda40916bc4e01871498f3a5c29b9711c00c13bf2231ba2904 |
| RF8 | partsupp | 8,000,000 | 1,204,850,769 | 0c66a4409078d92b2a1c1f66f5349468c32ce4016e4c2d198e1916552b361a60 |
| RF8 | orders | 15,000,000 | 1,749,182,904 | ff287286317a9413c3d33898ecb3edacd8d59dc12f668982e75bf14e78c246ee |
| RF8 | lineitem | 59,984,826 | 7,775,563,873 | 90c9bcfab36df2a4b6023bac1c0dca92fa7407aef344a9d4228573b7fa81fd56 |
| JCCH | region | 5 | 389 | not recorded |
| JCCH | nation | 25 | 2,224 | not recorded |
| JCCH | supplier | 100,000 | 14,175,177 | not recorded |
| JCCH | customer | 1,500,000 | 244,848,562 | not recorded |
| JCCH | part | 2,000,000 | 243,279,301 | not recorded |
| JCCH | partsupp | 8,000,000 | 1,212,921,941 | not recorded |
| JCCH | orders | 15,000,000 | 1,751,833,238 | not recorded |
| JCCH | lineitem | 60,000,000 | 8,060,089,406 | not recorded |
