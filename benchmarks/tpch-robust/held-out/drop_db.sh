#!/bin/bash
# drop_db.sh NAME: deletes the .tbl files of database NAME (data/NAME/*.tbl) and nothing else.
# Manifests, dbstats.json, dbgen-run.json and the binding file are kept; make_db.sh NAME makes the same bytes again.
set -euo pipefail
DRIFT=$(cd "$(dirname "$0")" && pwd)
[ $# -eq 1 ] || { echo "usage: $0 NAME"; exit 2; }
NAME=$1
case $NAME in */*|.*|"") echo "drop_db: bad name $NAME" >&2; exit 2 ;; esac
DIR=$DRIFT/data/$NAME
shopt -s nullglob
files=("$DIR"/*.tbl)
if [ ${#files[@]} -eq 0 ]; then
    echo "drop_db: no .tbl files in $DIR"
    exit 0
fi
rm -f -- "${files[@]}"
echo "drop_db: deleted ${#files[@]} .tbl files of $NAME"
