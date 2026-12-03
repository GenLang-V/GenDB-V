#!/usr/bin/env python3
"""TPC-H binding lines (qgen's values) as bindings of the TPC-H templates of `benchmarks/tpc-h/queries/`.

Usage: qgen_bindings.py BINDINGS.jsonl   (prints the bindings as JSON)

BINDINGS.jsonl is a binding file of `benchmarks/tpch-robust/held-out/bindings/`: a header line, then one JSON object per
binding with `template` (1 to 22), `set`, `index` (or `position`), `level` (drift databases) and `params`, qgen's values
in the order of the placeholders `:1 :2 ...` of the TPC-H query text (the order of qgen's `-l` line). `FORMS` turns
them into the templates' `$n` arguments, as the TPC-H SF100 bindings form them (`benchmarks/tpc-h/bindings/
param_forms.json`): Q1's date is 1998-12-01 minus DELTA days; LIKE patterns get their `%`; Q19's brands come first in
qgen's order and alternate with the quantities in the template's; every other value is taken as given.

The binding ids: set `drift5` -> `b<index>`; `stream<s>` -> `s<s>`; `normal` and `skewed` -> `n<index>` and `s<index>`;
a set with levels (`P7`) -> `p7<level><index, two digits>`; any other set (one binding per template) -> `v0`. The
result is `{"queries": {"Q01": [{"binding_id", "arguments", "set"}]}}`, every set of the file together; an id used twice
for a template is refused.
"""
import datetime as dt
import decimal
import json
import sys


def _decimal_text(value):
    """'.06' -> '0.06' (qgen drops the leading zero)."""
    return format(decimal.Decimal(value), "f")


# Per template: qgen's values p[1], p[2], ... (by placeholder number) -> the template's arguments in `$n` order.
FORMS = {
    1: lambda p: [(dt.date(1998, 12, 1) - dt.timedelta(days=int(p[1]))).isoformat()],
    2: lambda p: [p[1], "%" + p[2], p[3]],
    3: lambda p: [p[1], p[2]],
    4: lambda p: [p[1]],
    5: lambda p: [p[1], p[2]],
    6: lambda p: [p[1], _decimal_text(p[2]), p[3]],
    7: lambda p: [p[1], p[2]],
    8: lambda p: [p[1], p[2], p[3]],
    9: lambda p: ["%" + p[1] + "%"],
    10: lambda p: [p[1]],
    11: lambda p: [p[1], _decimal_text(p[2])],
    12: lambda p: [p[1], p[2], p[3]],
    13: lambda p: ["%" + p[1] + "%" + p[2] + "%"],
    14: lambda p: [p[1]],
    15: lambda p: [p[1]],
    16: lambda p: [p[1], p[2] + "%"] + [p[i] for i in range(3, 11)],
    17: lambda p: [p[1], p[2]],
    18: lambda p: [p[1]],
    19: lambda p: [p[1], p[4], p[2], p[5], p[3], p[6]],
    20: lambda p: [p[1] + "%", p[2], p[3]],
    21: lambda p: [p[1]],
    22: lambda p: [p[i] for i in range(1, 8)],
}


def binding_id(line):
    """The binding id of one binding line (module documentation)."""
    kind = line["set"]
    if kind == "drift5":
        return f"b{line['index']}"
    if kind.startswith("stream"):
        return f"s{kind[len('stream'):]}"
    if kind in ("normal", "skewed"):
        return f"{kind[0]}{line['index']}"
    if "level" in line:
        return f"{kind.lower()}{line['level']}{int(line['index']):02d}"
    return "v0"


def read(path):
    """The bindings of the binding file `path` (module documentation)."""
    queries = {}
    with open(path) as f:
        for text in f:
            if not text.strip():
                continue
            line = json.loads(text)
            if "header" in line:
                continue
            template = int(line["template"])
            values = {i + 1: v for i, v in enumerate(line["params"])}
            name, bid = f"Q{template:02d}", binding_id(line)
            listed = queries.setdefault(name, [])
            if any(b["binding_id"] == bid for b in listed):
                raise ValueError(f"{path}: binding {bid} of {name} is given twice")
            listed.append({"binding_id": bid, "arguments": FORMS[template](values), "set": line["set"]})
    return {"queries": queries}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    json.dump(read(sys.argv[1]), sys.stdout, indent=1)
    sys.stdout.write("\n")
