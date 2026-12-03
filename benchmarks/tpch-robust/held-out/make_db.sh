#!/bin/bash
# make_db.sh NAME: makes database NAME of DATABASES.md.
#   data/NAME/<table>.tbl   the eight tables (dbgen format)
#   data/NAME/manifest.json knobs, seeds, kit version, dbgen command, input and output SHA-256, row counts
#   data/NAME/dbstats.json  facts the bindings program needs
#   data/bindings/NAME.bindings.jsonl (+ .sha256)  the binding file (the published ones are in bindings/)
# Drifted databases (P2..P6, MIX) and RF8 need the SF10 base: run "make_db.sh BASE" first.
# Refuses to start when free space would fall below MIN_FREE_GB (60 GB unless set).
set -euo pipefail
DRIFT=$(cd "$(dirname "$0")" && pwd)
KIT=$DRIFT/kit/dbgen
DATA=$DRIFT/data
GEN=$DRIFT/generator
DRIFTGEN=$GEN/driftgen/driftgen
RF8APPLY=$GEN/rf8apply/rf8apply
export TMPDIR=$DRIFT/tmp
export DRIFT_BINDINGS=${DRIFT_BINDINGS:-$DATA/bindings}
MIN_FREE_GB=${MIN_FREE_GB:-60}
KIT_VERSION="TPC-H 3.0.1 kit (dbgen and qgen print 3.0.0)"

[ $# -eq 1 ] || { echo "usage: $0 NAME   (names in databases.md)"; exit 2; }
NAME=$1
eval "$(python3 "$GEN/tools/drift_registry.py" shell "$NAME")"
mkdir -p "$TMPDIR" "$DATA"

need_space() {  # need_space GB: refuse if the free space after writing GB would be below MIN_FREE_GB
    local free
    free=$(df -BG --output=avail "$DRIFT" | tail -1 | tr -dc 0-9)
    if (( free - $1 < MIN_FREE_GB )); then
        echo "make_db: refusing $NAME: ${free} GB free, needs $1 GB, minimum free ${MIN_FREE_GB} GB" >&2
        exit 1
    fi
}

need_base() {
    for t in region nation supplier customer part partsupp orders lineitem; do
        [ -f "$DATA/BASE/$t.tbl" ] || { echo "make_db: $DATA/BASE/$t.tbl missing; run make_db.sh BASE first" >&2; exit 1; }
    done
}

dbgen_db() {  # dbgen_db SF DIR: plain dbgen, then driftgen --stats-only hashes and checks the files
    local sf=$1 dir=$2 start end
    mkdir -p "$dir"
    local cmd="DSS_PATH=$dir $KIT/dbgen -s $sf -f -b $KIT/dists.dss"
    start=$(date -u +%Y-%m-%dT%H:%M:%SZ)
    (cd "$dir" && DSS_PATH=$dir "$KIT/dbgen" -s "$sf" -f -b "$KIT/dists.dss")
    end=$(date -u +%Y-%m-%dT%H:%M:%SZ)
    local seed0
    seed0=$(date +%m%d%H%M%S)  # end of the dbgen run, mmddhhmmss (TPC-H clause 2.1.3.3)
    printf '{"command": "%s", "start_utc": "%s", "end_utc": "%s", "seed0": "%s"}\n' "$cmd" "$start" "$end" "$seed0" > "$dir/dbgen-run.json"
    "$DRIFTGEN" --stats-only --in "$dir" --out "$dir" --name "$NAME" --dbgen-command "$cmd" --kit-version "$KIT_VERSION"
}

case $KIND in
    dbgen)
        need_space $(( SF * 12 / 10 + 1 ))
        dbgen_db "$SF" "$DATA/$NAME"
        ;;
    driftgen)
        need_base
        need_space 13
        mkdir -p "$DATA/$NAME"
        base_cmd=$(python3 -c "import json,sys; print(json.load(open(sys.argv[1]))['command'])" "$DATA/BASE/dbgen-run.json")
        "$DRIFTGEN" --in "$DATA/BASE" --out "$DATA/$NAME" --name "$NAME" --seed "$SEED" "${KNOBS[@]}" \
            --dbgen-command "$base_cmd" --kit-version "$KIT_VERSION"
        ;;
    rf8)
        need_base
        need_space 13
        if [ ! -f "$DATA/BASE-refresh/delete.8" ]; then  # official refresh data: dbgen -U 8 at SF10
            mkdir -p "$DATA/BASE-refresh"
            (cd "$DATA/BASE-refresh" && DSS_PATH=$DATA/BASE-refresh "$KIT/dbgen" -s 10 -U 8 -f -b "$KIT/dists.dss")
        fi
        mkdir -p "$DATA/RF8"
        "$RF8APPLY" --base "$DATA/BASE" --refresh "$DATA/BASE-refresh" --sets 8 --out "$DATA/RF8"
        ;;
    elsewhere)
        echo "make_db: $NAME (SF$SF) exists elsewhere; writing its binding file only"
        ;;
    *)
        echo "make_db: unknown kind $KIND" >&2
        exit 1
        ;;
esac
python3 "$GEN/tools/bindgen.py" "$NAME"
echo "make_db: $NAME done"
