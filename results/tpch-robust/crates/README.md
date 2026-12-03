# Crates

The complete crates Verus checked, whole: `queries/<query>/` for each query package. A query crate holds the agent's code (`src/agent/`), the statement (`src/query.rs`, the same text as the query's `spec.rs`), the interfaces of the storages it reads (`src/stores/`), the fixed entry (`src/gendb_entry.rs`) with the other fixed and generated files, and the SQLSpec library (`src/spec/`, `src/exec/`, `src/bridge/`, `src/link/`). The queries read the plain-array storages of the TPC-H SF100 results; their crates are in [`tpch-sf100/gendb-v-plain-array-storage/crates/storages/`](../../tpch-sf100/gendb-v-plain-array-storage/crates/storages/).

## The runtime crate `gendb_rt`

The fixed entry of these crates is the query entry v7. It runs the query's tasks (`fork_join` in `src/gendb_entry/parallel.rs`) on a worker pool that lives as long as the process. That pool is the runtime crate `gendb_rt`, every crate here imports it, and its source is [`src/gendb/runtime/verus/rt/`](../../../src/gendb/runtime/verus/rt/) in GenDB's source: `lib.rs` (the interface; its `verus!` block is the only part Verus sees), `pool.rs` (the pool), `placement.rs` (the core each pool thread runs on) and `profile.rs` (an optional profile of each call). Only fixed files name `gendb_rt`: `src/gendb_entry/parallel.rs` (`spawn`, `Handle`) and the trusted shim `src/gendb_shim.rs` (`begin_call`, `end_call`, `prepare`, `set_profiling`, `take_profile`). Agent code cannot name it.

`gendb_rt` holds trusted items, all in `lib.rs`: the type `Handle` (public and opaque; its field is private) and the private functions `spawn_trusted` and `join_trusted` carry `#[verifier::external_body]`, and the private `handle_predicate` is an uninterpreted spec function. The contracts of `spawn_trusted` and `join_trusted` are the contract text of vstd's `spawn` and `JoinHandle::join`, without the `Err` case of `join`. Verus checks the public functions `spawn` and `Handle::join` against these contracts; the public spec function `Handle::predicate` is defined as `handle_predicate`. The rest of the crate is plain Rust that Verus does not see: the pool, the placement, the profile, and the five functions that the shim calls. rustc checks its memory safety (`#![deny(unsafe_code)]`), except for the one `unsafe` call that the crate allows, in `placement::bind_current_thread` (the C library's `sched_setaffinity`). The header of `pool.rs` states the behaviour of the pool that the contracts rest on. Because of the trusted items, Verus checks `gendb_rt` without `--no-cheating`; each query crate is checked with `--no-cheating`. The trusted assumptions of the entry v7 are named in the headers of `src/gendb_entry.rs` (`worker_failure`, `call_progress`) and `src/gendb_entry/parallel.rs` (`threads`, `fair_scheduling`).

## Checking a crate

To check one with the pinned Verus:

```sh
GENDB_VERUS_HOME=/path/to/toolchains scripts/verus-check.sh results/tpch-robust/crates/queries/q06
```

For these crates the script first builds `gendb_rt` with the same Verus, as GenDB built it: Verus checks `gendb_rt`, exports its Verus items (`gendb_rt.vir`) and compiles it (`libgendb_rt.rlib`) in the directory `gendb_rt-verus-check-0.2026.09.13.671956e` of `$GENDB_RT_HOME`, the home of GenDB's runtime crate builds (default `toolchains/gendb-rt` at the repository root). Later checks reuse this build while the four source files are unchanged. The script then checks the crate whole with two more arguments: `--import gendb_rt=<dir>/gendb_rt.vir --extern gendb_rt=<dir>/libgendb_rt.rlib`.

## Compiler options and `gendb import`

Each crate's `compile.json` holds the compiler options of its admitted build (`opt_level`, and `target_cpu` when one was set). The GenDB version that built these crates compiled them with these options. The GenDB source in this repository (`src/gendb/`) has the query entry v7 and `gendb_rt`: it gives every query crate over a schema with declared constraints the entry v7, and it builds `gendb_rt` from `src/gendb/runtime/verus/rt/`. `gendb import` keeps only the agent's code of a published crate and generates every fixed file again with this source.

With this source, `gendb import` of a robust package (checked for Q06) admits it with the query entry v7; the assembled crate has the published agent code and the same fixed files.

From this repository, each crate can be checked as published with the command above.
