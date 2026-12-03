# TPC-H: robust code over plain-array storage

The verified plain-array code of the 22 TPC-H templates after robust code synthesis, and its times on three groups of databases. In this step a query agent first attacks the verified code that is fast on the given database (the initial code): it builds databases and parameter bindings on which that code is slow. The agent then rewrites code and proofs so that the code stays fast on them (the robust code). The robust code reads the same plain-array storages as the [initial code](../tpch-sf100/gendb-v-plain-array-storage/README.md), and Verus checks it against the same SQLSpec statements.

| System | Given: Time (s) | Slow | Worst | Attack: Time (s) | Slow | Worst | Held-out: Time (s) | Slow | Worst |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| DuckDB | 1,310 | 47 | 30x | 799 | 45 | 19,082x | 4,018 | 26 | 1,629x |
| Umbra | 567 | 9 | 16x | 930 | 21 | 254x | 3,443 | 22 | 10,702x |
| GenDB-V initial | 165 | 0 | 4x | 31,250 | 595 | 21,371x | 13,827 | 1,215 | 2,084x |
| GenDB-V robust | 182 | 0 | 4x | 213 | 0 | 306x | 141 | 0 | 49x |

`python3 table.py` prints this table from the three time files of this folder. Time is the sum over all runs. A run is very slow (Slow) when it has no result, or takes more than 1 s and more than 10 times the time of the fastest of the four systems on the same run. Worst is the largest ratio of a run's time to the fastest system's time on the same run.

| Group | Databases | Runs |
|---|---|---:|
| Given | TPC-H SF100, the database the code was synthesized for: 3 bindings per template at 1, 32 and 64 threads | 198 |
| Attack | The 86 databases that the agents built against their own code, each with its own bindings (250 template-binding pairs) at 1, 32 and 64 threads | 750 |
| Held-out | 29 databases built independently of the synthesis and never shown to the agents: TPC-H SF10 with systematic drift of size, row order, key density, value skew, fan-out, domain size and query parameters, TPC-H SF10 after the official refresh functions, and JCC-H; 32 threads | 5,060 |

The systems are DuckDB 1.5.6, Umbra 26.08, GenDB-V initial (the [plain-array code](../tpch-sf100/gendb-v-plain-array-storage/README.md) before this step) and GenDB-V robust (this folder). The databases, their generators and their bindings are in [`benchmarks/tpch-robust/`](../../benchmarks/tpch-robust/README.md).

The held-out runs by group, total time in seconds:

| Group | Runs | DuckDB | Umbra | GenDB-V initial | GenDB-V robust |
|---|---:|---:|---:|---:|---:|
| Systematic drift | 4,730 | 967.3 | 302.9 | 13,201.0 | 129.3 |
| TPC-H updates | 110 | 14.8 | 3.8 | 55.8 | 2.8 |
| JCC-H | 220 | 3,036.0 | 3,136.2 | 570.4 | 9.4 |

## Scope and known limits

The goal of robust code synthesis is robustness to realistic drift of the data and of the query parameters, such as changes in table sizes, row order, key density and value distributions. Being fast on every valid database is not the goal. The code is verified, so it returns a correct result on every database that satisfies the schema, but on some of them it is slow:

- **Fast paths are chosen for the whole query.** In 21 of the 22 templates a fast path depends on a property that the code checks on the data in each call, for example that a table is stored in key order. One row that breaks the property sends the whole query to the general path, a parallel hash algorithm with linear cost. On the held-out database with 1% of the rows out of order (`P2-S`), the sum of the 22 per-template medians is 1,114 ms for the robust code and 775 ms for Umbra (unchanged database: 522 ms and 760 ms), and the robust code is slower than Umbra in 13 templates.
- **Last-resort paths.** Some templates keep a serial path with quadratic cost for inputs that their other paths do not cover. Two measured examples on TPC-H SF10: one line item with a discount of -10^12 makes Q15 take 93 s per call for the binding that selects the row (Umbra: 14 ms), and part keys shifted so that the largest is 2^63 - 1 make Q16 return no result within one hour (Umbra: 29 ms). Both databases satisfy the schema; neither is realistic.
- **Hash tables.** 16 templates use a fixed hash function without a bound on the probe length, so keys built against the function can make a build or a lookup slow. This was not measured.

The comments in the code name these paths and say when each one runs. Systematic robust code synthesis, in which the user states which changes of the data are realistic, is future work.

## Runs

- **Given.** Each time is the median of 3 hot calls after 1 warm call. DuckDB and Umbra were timed again for this comparison, so their times differ from those in [`tpch-sf100/`](../tpch-sf100/README.md). The times of the initial code, and the robust times of Q02, Q03, Q09, Q13, Q16, Q20 and Q21, come from the records of their synthesis.
- **Attack.** The time limit is 60 s per call for every system, and a run without a result counts 60 s in the total. DuckDB's answer is the reference. Each time is the median of 3 hot calls after 1 warm call, with one exception: for the initial code, 138 runs were measured with 1 warm and 1 hot call (63 of them have a time). Outcomes without a time: `unfinished` (stopped at 60 s), `crashed` (Umbra's server ended during the call, 3 runs), `above_bound` (initial code, 30 runs: stopped at the larger of 10 s and 10 times the faster baseline's time, when this bound is below 60 s) and `failed` (initial code of Q18, 45 runs: its evaluation on the database did not finish).
- **Held-out.** Each time is the median of 3 timed calls after 1 warm call. The limit per call is 600 s for Umbra, the larger of 10 s and 100 times Umbra's time (at most 600 s) for DuckDB, and the larger of 10 s and 100 times the faster baseline's time (at most 600 s) for GenDB-V. A run without a result (`timeout`, `error`) counts with its limit, `limit_s`. The reference is the answer that DuckDB and Umbra agree on. 13 runs that stopped at their limit were measured a second time and finished, and the file holds the second time: 2 runs of the robust code (Q10 on `P3-M`, with the 600 s limit), 10 runs of the initial code and 1 run of DuckDB (with the storage read into memory before the first call).
- **Q21 with the skewed JCC-H bindings.** Umbra finishes one of the five runs within 600 s. With a limit of 3,600 s it needs 582 to 609 s per binding. DuckDB stops at the cap of 100 GB of temporary files in these runs. In a separate run with a cap of 250 GB and no time limit it stops at the cap after 849 to 879 s.
- **Q02 with the skewed JCC-H bindings.** Direct execution in Umbra 26.08 returns an empty result. Its prepared-statement execution, DuckDB and GenDB-V return the same non-empty result, so the reference is DuckDB's answer.

## Files

| Path | Content |
|---|---|
| [`table.py`](table.py) | Prints the table above from the three time files |
| [`given-tpch-sf100/times.json`](given-tpch-sf100/times.json) | The 198 runs on the given database: per template, binding and thread count, the outcome and time (ms) of each system |
| [`attack/times.json`](attack/times.json) | The 750 runs on the attack databases: per template, database, binding and thread count |
| [`held-out/times.json`](held-out/times.json) | The 5,060 runs on the held-out databases: per template, database and binding, at 32 threads |
| `queries/<query>/` | `query.sql` (the template), `spec.rs` (its SQLSpec statement), `code/` (the verified robust code) |
| [`../tpch-sf100/gendb-v-plain-array-storage/storage/`](../tpch-sf100/gendb-v-plain-array-storage/storage/README.md) | The storages the queries read, the same as the initial code's: layout, `interface/` (the `represents` relation and the readers) and `builder/` |
| [`crates/`](crates/README.md) | The complete crates Verus checked |

## The robust code

| | |
|---|---:|
| Packages verified whole crate (Verus, 0 errors) | 22/22 |
| Stored bytes | 158.62 GB |
| Provider-reported cost of the agents | \$3,219.29 (\$1,284.80 for the initial code, \$1,934.49 for robust code synthesis) |

Per query: the items Verus verified in the complete crate, and the time (ms) on the given database per binding at 1 / 32 / 64 threads.

| Query | Verified items | `v0` | `v1` | `v2` |
|---|---:|---:|---:|---:|
| [Q01](queries/q01/) | 1239 | 9865.542 / 941.284 / 905.083 | 8807.570 / 1055.781 / 935.958 | 8854.483 / 1052.351 / 951.902 |
| [Q02](queries/q02/) | 1598 | 122.633 / 20.972 / 19.398 | 122.178 / 19.715 / 21.005 | 120.854 / 20.173 / 20.722 |
| [Q03](queries/q03/) | 1570 | 1671.792 / 167.127 / 163.403 | 1743.241 / 172.519 / 166.676 | 1739.758 / 176.317 / 159.546 |
| [Q04](queries/q04/) | 1388 | 1753.745 / 186.782 / 172.807 | 1758.558 / 196.545 / 183.722 | 1734.221 / 183.424 / 174.321 |
| [Q05](queries/q05/) | 1618 | 1901.665 / 163.310 / 180.787 | 1907.193 / 177.644 / 197.172 | 1946.507 / 176.546 / 170.738 |
| [Q06](queries/q06/) | 1119 | 2374.245 / 180.482 / 138.671 | 2301.121 / 183.366 / 139.185 | 2287.998 / 191.526 / 144.636 |
| [Q07](queries/q07/) | 1452 | 2262.814 / 248.081 / 247.634 | 2281.419 / 239.284 / 251.418 | 2336.418 / 259.406 / 244.561 |
| [Q08](queries/q08/) | 1730 | 2024.488 / 209.383 / 159.694 | 1948.664 / 204.639 / 160.031 | 1924.421 / 170.969 / 153.198 |
| [Q09](queries/q09/) | 1941 | 11334.682 / 758.258 / 552.699 | 11414.806 / 705.106 / 613.204 | 11416.502 / 780.329 / 539.848 |
| [Q10](queries/q10/) | 1697 | 2051.831 / 209.389 / 198.635 | 2009.721 / 192.698 / 203.329 | 2008.908 / 212.179 / 192.882 |
| [Q11](queries/q11/) | 1378 | 336.259 / 52.782 / 57.413 | 340.982 / 52.560 / 48.897 | 333.166 / 52.935 / 55.481 |
| [Q12](queries/q12/) | 1414 | 1460.600 / 233.185 / 225.819 | 1457.333 / 220.072 / 231.073 | 1465.554 / 217.873 / 208.515 |
| [Q13](queries/q13/) | 1512 | 2945.661 / 173.502 / 163.462 | 2971.903 / 177.473 / 177.815 | 2962.949 / 179.502 / 179.650 |
| [Q14](queries/q14/) | 1486 | 956.339 / 80.989 / 76.359 | 971.892 / 81.843 / 76.984 | 996.203 / 81.783 / 77.018 |
| [Q15](queries/q15/) | 1429 | 1459.427 / 136.491 / 119.633 | 1479.262 / 136.596 / 113.072 | 1653.208 / 139.204 / 120.420 |
| [Q16](queries/q16/) | 1795 | 1151.178 / 80.601 / 85.162 | 1032.091 / 76.122 / 90.208 | 1047.397 / 75.792 / 86.590 |
| [Q17](queries/q17/) | 1432 | 1066.002 / 85.915 / 76.846 | 1053.652 / 80.892 / 82.102 | 1074.908 / 85.958 / 82.188 |
| [Q18](queries/q18/) | 1473 | 1452.699 / 150.626 / 154.460 | 1496.869 / 153.441 / 164.658 | 1471.805 / 151.622 / 170.004 |
| [Q19](queries/q19/) | 1424 | 1267.233 / 110.367 / 93.708 | 1251.217 / 101.364 / 98.396 | 1274.482 / 107.557 / 90.829 |
| [Q20](queries/q20/) | 1889 | 1721.462 / 138.742 / 172.631 | 1494.737 / 146.553 / 144.757 | 1475.963 / 139.326 / 149.909 |
| [Q21](queries/q21/) | 1640 | 2212.086 / 257.253 / 270.520 | 2218.632 / 277.668 / 268.631 | 2215.959 / 315.690 / 263.235 |
| [Q22](queries/q22/) | 1396 | 806.416 / 100.721 / 89.694 | 848.402 / 100.944 / 88.026 | 836.552 / 97.037 / 85.190 |
