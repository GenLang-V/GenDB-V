"""The databases of the drift benchmark, their knobs and seeds (databases.md).

Also the counter-based hash H (the same function as driftgen's src/hash.h; `check_hash` compares
the two) and the mixed-set knob draws.

    python3 drift_registry.py knobs      prints the 9 x 5 mixed-set knob table
    python3 drift_registry.py list       prints the database list as JSON
    python3 drift_registry.py check-hash DRIFTGEN_BINARY
"""
import json
import math
import subprocess
import sys

MASTER_SEED = 20261119
MASK = (1 << 64) - 1
GOLDEN = 0x9E3779B97F4A7C15

# Purpose codes of tag ids (driftgen src/hash.h): id = purpose * 10000 + table * 100 + column.
PURPOSE_MIX = 11
PURPOSE_MIXDATA = 12
PURPOSE_BIND = 13
PURPOSE_BIND_RANGE = 14     # bindings: uniform draw of an R parameter at theta > 0
PURPOSE_BIND_CATEGORY = 15  # bindings: draw of a C parameter (uniform or by row frequency)


def mix64(x):
    x &= MASK
    x ^= x >> 30
    x = (x * 0xBF58476D1CE4E5B9) & MASK
    x ^= x >> 27
    x = (x * 0x94D049BB133111EB) & MASK
    x ^= x >> 31
    return x


def H(seed, tag_id, *keys):
    """H(tag, k1..kn) = mix64(...mix64(mix64(seed + id * golden) + k1)... + kn)."""
    x = mix64((seed + tag_id * GOLDEN) & MASK)
    for k in keys:
        x = mix64((x + k) & MASK)
    return x


def unit(h):
    """u = H / 2^64, truncated to 53 bits: a float in [0, 1) (same as driftgen's Hasher::unit)."""
    return (h >> 11) * 2.0 ** -53


def tag(purpose, table=0, column=0):
    return purpose * 10000 + table * 100 + column


LEVEL_CODE = {"0": 0, "S": 1, "M": 2, "L": 3}
THETA = {"0": 0.0, "S": 0.25, "M": 0.5, "L": 1.0}

# Single-drift levels.
SINGLE_LEVELS = {
    "P2": {"S": 0.01, "M": 0.10, "L": 1.0},
    "P3": {"S": 2, "M": 8, "L": 32},
    "P4": {"S": 0.5, "M": 1.0, "L": 1.5},
    "P5": {"S": 0.5, "M": 0.75, "L": 1.0},
    "P6": {"S": 2, "M": 4, "L": 8},
}
P1_SCALE = {"S": 1, "M": 30, "L": 100}

# Mixed-set bands.
MIX_BANDS = {
    "P2": {"S": (0.003, 0.03), "M": (0.03, 0.30), "L": (0.30, 1.00)},   # log-uniform
    "P3": {"S": (2, 3), "M": (4, 15), "L": (16, 32)},                   # log-uniform, rounded to an integer
    "P4": {"S": (0.25, 0.75), "M": (0.75, 1.25), "L": (1.25, 1.75)},    # uniform
    "P5": {"S": (0.375, 0.625), "M": (0.625, 0.875), "L": (0.875, 1.0)},  # uniform
    "P6": {"S": (2, 3), "M": (4, 5), "L": (6, 8)},                      # uniform over the integers
}
PROPERTY_CODE = {"P2": 2, "P3": 3, "P4": 4, "P5": 5, "P6": 6}


def mix_knob(level, r, prop):
    """Knob of property prop in mix (level, r): drawn with u("mix", level, r, P) under the master seed."""
    u = unit(H(MASTER_SEED, tag(PURPOSE_MIX), LEVEL_CODE[level], r, PROPERTY_CODE[prop]))
    lo, hi = MIX_BANDS[prop][level]
    if prop == "P2":
        return math.exp(math.log(lo) + u * (math.log(hi) - math.log(lo)))
    if prop == "P3":
        return int(math.floor(math.exp(math.log(lo) + u * (math.log(hi) - math.log(lo))) + 0.5))
    if prop in ("P4", "P5"):
        return lo + u * (hi - lo)
    values = list(range(lo, hi + 1))
    return values[int(u * len(values))]


def mix_data_seed(level, r):
    return H(MASTER_SEED, tag(PURPOSE_MIXDATA), LEVEL_CODE[level], r)


def knob_args(knobs):
    """driftgen arguments for a knob dict; floats are written with repr (shortest text that reads back exactly)."""
    args = []
    for prop, flag in (("P2", "--p2"), ("P3", "--p3"), ("P4", "--p4"), ("P5", "--p5"), ("P6", "--p6")):
        if prop in knobs:
            args += [flag, repr(knobs[prop])]
    return args


def databases():
    """All 29 databases in list order. kind: dbgen, driftgen, rf8 or elsewhere."""
    out = [dict(name="BASE", db_id=1, kind="dbgen", sf=10, level="0", theta=0.0, knobs={}, cls="B",
                note="plain dbgen SF10; level 0 of every property; also carries the P7 binding sets")]
    for lvl, db_id in (("S", 11), ("M", 12), ("L", 13)):
        sf = P1_SCALE[lvl]
        out.append(dict(name="P1-" + lvl, db_id=db_id, kind="elsewhere" if sf == 100 else "dbgen", sf=sf, level=lvl, theta=0.0,
                        knobs={}, cls="B", note="SF100 is home; it exists elsewhere (bindings only here)" if sf == 100 else "plain dbgen"))
    for prop, base_id in (("P2", 21), ("P3", 31), ("P4", 41), ("P5", 51), ("P6", 61)):
        for i, lvl in enumerate(("S", "M", "L")):
            out.append(dict(name=f"{prop}-{lvl}", db_id=base_id + i, kind="driftgen", sf=10, level=lvl, theta=0.0,
                            knobs={prop: SINGLE_LEVELS[prop][lvl]}, data_seed=MASTER_SEED,
                            cls="A" if prop in ("P3", "P6") else ("B except l_linenumber" if prop == "P5" else "B")))
    db_id = 81
    for lvl in ("S", "M", "L"):
        for r in (1, 2, 3):
            knobs = {p: mix_knob(lvl, r, p) for p in ("P2", "P3", "P4", "P5", "P6")}
            out.append(dict(name=f"MIX-{lvl}{r}", db_id=db_id, kind="driftgen", sf=10, level=lvl, theta=THETA[lvl], knobs=knobs,
                            data_seed=mix_data_seed(lvl, r), cls="A"))
            db_id += 1
    out.append(dict(name="RF8", db_id=90, kind="rf8", sf=10, level="0", theta=0.0, knobs={}, cls="B",
                    note="SF10 base after the 8 official refresh pairs (RF1 then RF2, sets 1..8) applied in order"))
    return out


P7_SET_ID = 70  # database id of the P7 binding sets (they run on BASE)


def find(name):
    for d in databases():
        if d["name"] == name:
            return d
    raise SystemExit(f"unknown database {name}")


def check_hash(driftgen):
    """Compares this H with driftgen's on its test vectors."""
    out = subprocess.run([driftgen, "--hash-test"], capture_output=True, text=True, check=True).stdout
    n = 0
    for line in out.splitlines():
        seed, tid, keys, value = line.split()
        ks = [int(k) for k in keys.split(",")]
        mine = H(int(seed), int(tid), *ks)
        if mine != int(value):
            raise SystemExit(f"hash mismatch: {line} python={mine}")
        n += 1
    print(f"hash check: {n} of {n} test values equal")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "list"
    if cmd == "knobs":
        for d in databases():
            if d["name"].startswith("MIX"):
                print(d["name"], json.dumps(d["knobs"]), d["data_seed"])
    elif cmd == "list":
        print(json.dumps(databases(), indent=1))
    elif cmd == "check-hash":
        check_hash(sys.argv[2])
    elif cmd == "shell":
        # Shell assignments for make_db.sh: KIND, SF, SEED, KNOBS (driftgen arguments), DB_ID.
        d = find(sys.argv[2])
        print(f"KIND={d['kind']}; SF={d['sf']}; DB_ID={d['db_id']}; SEED={d.get('data_seed', '')}; "
              f"KNOBS=({' '.join(knob_args(d['knobs']))})")
    else:
        raise SystemExit(__doc__)
