#!/usr/bin/env bash
# Re-check one published GenDB-V crate with the pinned Verus release: the whole crate, --no-cheating (verification
# only, no code generation).
#
# usage: GENDB_VERUS_HOME=<toolchain directory> scripts/verus-check.sh CRATE_DIR
#   CRATE_DIR: any published query or storage crate under results/**/crates/, e.g.
#   results/example-readings-count/crates/example-readings-count or results/tpch-sf100/<run>/crates/queries/q06
# The toolchain directory layout is pinned in src/gendb/verification/verus/toolchain.json.
#
# A crate whose src/gendb_entry/parallel.rs has a line `use gendb_rt::` (the query entries v6 and v7, as in the crates
# of results/tpch-robust/) runs its tasks on the worker pool of the runtime crate gendb_rt, whose source is
# src/gendb/runtime/verus/rt/ (found relative to this script). For such a crate the script first builds gendb_rt with
# the pinned Verus as GenDB does: without --no-cheating (gendb_rt holds trusted external_body contracts), its Verus
# items exported to gendb_rt.vir and its code compiled to libgendb_rt.rlib, in the directory
# gendb_rt-verus-check-0.2026.09.13.671956e of $GENDB_RT_HOME, the home of GenDB's runtime crate builds (default
# toolchains/gendb-rt at the repository root), reused while its sources are unchanged. The crate is then checked with
# two more arguments: --import gendb_rt=<dir>/gendb_rt.vir --extern gendb_rt=<dir>/libgendb_rt.rlib. Every other crate
# is checked without them.
set -euo pipefail
crate=$(cd "${1:?usage: scripts/verus-check.sh CRATE_DIR}" && pwd)
home=${GENDB_VERUS_HOME:?set GENDB_VERUS_HOME to the pinned toolchain directory}
rust_verify=$home/verus/0.2026.09.13.671956e/verus-x86-linux/rust_verify
rust_lib=$home/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/lib
z3=$home/z3/4.16.0-manylinux_2_27/z3_solver-4.16.0.0.data/data/bin/z3
if [ -d "$crate/src/agent" ]; then name=gendb_query; else name=gendb_store; fi
runtime=()
if grep -q '^[[:space:]]*use gendb_rt::' "$crate/src/gendb_entry/parallel.rs" 2>/dev/null; then
  repository=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
  rt_src=$(cd "$repository/src/gendb/runtime/verus/rt" && pwd)
  rt=${GENDB_RT_HOME:-$repository/toolchains/gendb-rt}/gendb_rt-verus-check-0.2026.09.13.671956e
  mkdir -p "$rt/src"
  rt=$(cd "$rt" && pwd)
  sums=$(cd "$rt_src" && sha256sum lib.rs pool.rs placement.rs profile.rs)
  if [ "$(cat "$rt/sources.sha256" 2>/dev/null)" != "$sums" ]; then
    echo "verus-check.sh: building the runtime crate gendb_rt in $rt" >&2
    : > "$rt/sources.sha256"
    cp "$rt_src/lib.rs" "$rt_src/pool.rs" "$rt_src/placement.rs" "$rt_src/profile.rs" "$rt/src/"
    (cd "$rt" && env -i PATH=/usr/local/bin:/usr/bin:/bin LD_LIBRARY_PATH="$rust_lib" VSTD_KIND=Imported \
      VERUS_Z3_PATH="$z3" TMPDIR="$rt" "$rust_verify" "$rt/src/lib.rs" --edition=2021 --crate-type=lib \
      --crate-name=gendb_rt --export "$rt/gendb_rt.vir" --compile -o "$rt/libgendb_rt.rlib" -C opt-level=3)
    printf '%s\n' "$sums" > "$rt/sources.sha256"
  fi
  runtime=(--import "gendb_rt=$rt/gendb_rt.vir" --extern "gendb_rt=$rt/libgendb_rt.rlib")
fi
exec env -i PATH=/usr/local/bin:/usr/bin:/bin LD_LIBRARY_PATH="$rust_lib" VSTD_KIND=Imported VERUS_Z3_PATH="$z3" \
  TMPDIR="${TMPDIR:-/tmp}" "$rust_verify" "$crate/src/lib.rs" --edition=2021 --crate-type=cdylib --crate-name="$name" \
  --no-cheating --num-threads 8 ${runtime[@]+"${runtime[@]}"}
