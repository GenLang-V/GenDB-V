# Results

| Folder | Content |
|---|---|
| [`tpch-sf100/`](tpch-sf100/README.md) | TPC-H at scale factor 100, 22 query templates: GenDB-V with agent-designed and with plain-array storage, DuckDB and Umbra |
| [`sec-edgar-sf3/`](sec-edgar-sf3/README.md) | SEC-EDGAR at scale factor 3, 6 query templates: the same systems |
| [`tpch-robust/`](tpch-robust/README.md) | TPC-H, 22 query templates after robust code synthesis: the robust code, and its times on the given database, on the attack databases built by the agents and on held-out databases, against DuckDB, Umbra and the initial code |
| [`general-engine/`](general-engine/README.md) | One verified engine for every schema: its source, its storage plans, and its times on TPC-H SF100 and SEC-EDGAR SF3 against DuckDB and Umbra |
| [`example-readings-count/`](example-readings-count/README.md) | One small query end to end: the SQL, the schema and data, its SQLSpec statement, the verified code and the complete crate |
