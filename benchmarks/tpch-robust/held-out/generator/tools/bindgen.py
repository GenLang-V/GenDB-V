"""Bindings program: writes the binding file of one database.

    python3 bindgen.py NAME        writes bindings/NAME.bindings.jsonl and NAME.bindings.jsonl.sha256 (make_db.sh: data/bindings/)

Rules:
- Seed of a binding: H("bind", database id, template, level, binding index) under the master seed 20261119;
  its qgen seed is 1 + (seed mod 2,147,483,646).
- Level 0 (theta = 0): the values that the official qgen prints (`qgen -s SF -r QSEED -l FILE T`). The generator replaces a
  value only (a) for category parameters on P6 databases (the domain is the set of values the database has) and (b) on
  skewed databases (P4 > 0), for category parameters of bindings with an odd index (drawn with probability equal to
  the row frequency). Even indices draw uniformly; on a P6 database that is also a generator draw.
- theta > 0: range parameters are drawn uniformly from [a - theta (a - A), b + theta (B - b)] on qgen's grid, where
  [a, b] is qgen's range (moved to the new time span on P6 databases) and [A, B] the full range taken from the database.
  Category parameters are the same at all levels.
- Each drifted database: 5 bindings per template; binding 0 = the validation values (`qgen -d`), with dates moved to the
  P6 time span and Q11's FRACTION = 0.0001 / SF when SF != 1. Bindings 1..4 random. Single drift theta = 0; mixed theta of
  the level.
- BASE also carries the P7 sets: 20 bindings per template for each level 0, S, M, L (database id 70).
- RF8: the 4 qgen streams `qgen -s 10 -p s -r SEED0+s` (s = 0..3), SEED0 from the SF10 base dbgen run, and the
  validation set `qgen -s 1 -d`.
Every value carries its source: qgen, validation, replaced, drawn, moved or rule.
"""
import datetime as dt
import hashlib
import json
import math
import os
import subprocess
import sys
import tempfile

import drift_registry as R

DRIFT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
KIT = os.path.join(DRIFT, "kit", "dbgen")
QGEN = os.path.join(KIT, "qgen")
DATA = os.environ.get("DRIFT_DATA", os.path.join(DRIFT, "data"))          # override only for tests
OUTDIR = os.environ.get("DRIFT_BINDINGS", os.path.join(DRIFT, "bindings"))
TMP = os.path.join(DRIFT, "tmp")

# Parameters of each template in the order of qgen's -l line (the placeholders :1, :2, ...).
# Kinds: R parameters (delta, day, month, year, discount, qty6, fraction, qty18, qty19) and
# C parameters (size, syl3, region_s, region_c, segment, nation_s, nation_c, region_of, type, type2, shipmode, brand,
# container, fixed). nation_s / region_s take row frequencies from suppliers, nation_c / region_c from customers.
TEMPLATES = {
    1: [("DELTA", "delta")],
    2: [("SIZE", "size"), ("TYPE", "syl3"), ("REGION", "region_s")],
    3: [("SEGMENT", "segment"), ("DATE", "day")],
    4: [("DATE", "month")],
    5: [("REGION", "region_c"), ("DATE", "year")],
    6: [("DATE", "year"), ("DISCOUNT", "discount"), ("QUANTITY", "qty6")],
    7: [("NATION1", "nation_s"), ("NATION2", "nation_c")],
    8: [("NATION", "nation_s"), ("REGION", "region_of"), ("TYPE", "type")],
    9: [("COLOR", "fixed")],
    10: [("DATE", "month")],
    11: [("NATION", "nation_s"), ("FRACTION", "fraction")],
    12: [("SHIPMODE1", "shipmode"), ("SHIPMODE2", "shipmode"), ("DATE", "year")],
    13: [("WORD1", "fixed"), ("WORD2", "fixed")],
    14: [("DATE", "month")],
    15: [("DATE", "month")],
    16: [("BRAND", "brand"), ("TYPE", "type2")] + [(f"SIZE{i}", "size") for i in range(1, 9)],
    17: [("BRAND", "brand"), ("CONTAINER", "container")],
    18: [("QUANTITY", "qty18")],
    19: [("BRAND1", "brand"), ("BRAND2", "brand"), ("BRAND3", "brand"), ("QUANTITY1", "qty19"), ("QUANTITY2", "qty19"),
         ("QUANTITY3", "qty19")],
    20: [("COLOR", "fixed"), ("DATE", "year"), ("NATION", "nation_s")],
    21: [("NATION", "nation_s")],
    22: [(f"I{i}", "fixed") for i in range(1, 8)],
}
RANGE_KINDS = {"delta", "day", "month", "year", "discount", "qty6", "fraction", "qty18", "qty19"}
P6_KINDS = {"size", "syl3", "region_s", "region_c", "segment", "nation_s", "nation_c", "type", "shipmode", "brand", "container"}
SKEW_KINDS = P6_KINDS | {"type2"}
DISTINCT = {7: ("NATION1", "NATION2"), 12: ("SHIPMODE1", "SHIPMODE2"), 16: tuple(f"SIZE{i}" for i in range(1, 9))}

# qgen's ranges (varsub.c, clauses 2.4.x.3) in grid units: days and months and years since 1992-01-01 (0-based).
QGEN_RANGE = {
    (1, "DELTA"): (60, 120),
    (3, "DATE"): (1155, 1185),        # March 1995 as day offsets
    (4, "DATE"): (12, 69),            # 1993-01 .. 1997-10 as month offsets
    (5, "DATE"): (1, 5), (6, "DATE"): (1, 5), (12, "DATE"): (1, 5), (20, "DATE"): (1, 5),  # 1993 .. 1997
    (6, "DISCOUNT"): (2, 9),           # hundredths
    (6, "QUANTITY"): (24, 25),
    (10, "DATE"): (13, 36),           # 1993-02 .. 1995-01
    (14, "DATE"): (12, 71),           # 1993-01 .. 1997-12
    (15, "DATE"): (12, 69),           # 1993-01 .. 1997-10
    (18, "QUANTITY"): (312, 315),
    (19, "QUANTITY1"): (1, 10), (19, "QUANTITY2"): (10, 20), (19, "QUANTITY3"): (20, 30),
}
BASE_SPAN_UNITS = {"day": 2557, "month": 84, "year": 7}
START = dt.date(1992, 1, 1)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


# ---------- grid units ----------

def day_to_date(off):
    return START + dt.timedelta(days=off)


def to_units(kind, text):
    d = dt.date.fromisoformat(text)
    if kind == "day":
        return (d - START).days
    if kind == "month":
        return (d.year - 1992) * 12 + d.month - 1
    return d.year - 1992


def from_units(kind, u):
    if kind == "day":
        return day_to_date(u).isoformat()
    if kind == "month":
        return dt.date(1992 + u // 12, u % 12 + 1, 1).isoformat()
    return dt.date(1992 + u, 1, 1).isoformat()


def moved_range(kind, a, b, m):
    """P6: qgen's range keeps its relative place in the time span (span m times longer)."""
    return a * m, (b + 1) * m - 1


def moved_point(kind, a, m):
    return a * m


# ---------- qgen ----------

def run_qgen(sf, args):
    """Runs the official qgen and returns the parameter lines of its -l log as lists of strings."""
    fd, log = tempfile.mkstemp(dir=TMP, prefix="qgen-", suffix=".params")
    os.close(fd)
    os.unlink(log)  # qgen appends to the log; start from no file
    env = dict(os.environ, DSS_QUERY=os.path.join(KIT, "queries"))
    subprocess.run([QGEN, "-s", str(sf)] + args + ["-l", log, "-b", os.path.join(KIT, "dists.dss")], check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env)
    with open(log) as f:
        lines = [line.rstrip("\n").split("\t") for line in f if line.strip()]
    os.unlink(log)
    return lines


def qgen_values(sf, qseed, template):
    lines = run_qgen(sf, ["-r", str(qseed), str(template)])
    assert len(lines) == 1 and int(lines[0][0]) == template, lines
    return lines[0][1:]


def validation_values(sf):
    return {int(line[0]): line[1:] for line in run_qgen(sf, ["-d"])}


# ---------- database facts ----------

class Facts:
    """Category domains, row frequencies and full ranges of one database (from driftgen's dbstats.json)."""

    def __init__(self, stats):
        self.s = stats
        f = stats["frequencies"]
        self.nation_name = {n["key"]: n["name"] for n in stats["nations"]}
        self.nation_region = {n["key"]: n["regionkey"] for n in stats["nations"]}
        self.region_name = {r["key"]: r["name"] for r in stats["regions"]}

        def agg(freq, key):
            out = {}
            for v, c in freq.items():
                out[key(v)] = out.get(key(v), 0) + c
            return out

        def by_nation(freq):
            return {self.nation_name[int(k)]: c for k, c in freq.items()}

        def by_region(freq):
            return agg(freq, lambda k: self.region_name[self.nation_region[int(k)]])

        all_nations = [n["name"] for n in stats["nations"]]
        all_regions = [r["name"] for r in stats["regions"]]
        # (domain in canonical order, frequency dict) per kind. Nation and region parameters compare with n_name and
        # r_name, so their domain is every row of nation / region; frequencies come from suppliers or customers.
        self.kinds = {
            "size": (list(f["p_size"]), f["p_size"]),
            "syl3": self._domain(agg(f["p_type"], lambda v: v.rsplit(" ", 1)[1])),
            "type": (list(f["p_type"]), f["p_type"]),
            "type2": self._domain(agg(f["p_type"], lambda v: v.rsplit(" ", 1)[0])),
            "brand": (list(f["p_brand"]), f["p_brand"]),
            "container": (list(f["p_container"]), f["p_container"]),
            "segment": (list(f["c_mktsegment"]), f["c_mktsegment"]),
            "shipmode": (list(f["l_shipmode"]), f["l_shipmode"]),
            "nation_s": (all_nations, by_nation(f["s_nationkey"])),
            "nation_c": (all_nations, by_nation(f["c_nationkey"])),
            "region_s": (all_regions, by_region(f["s_nationkey"])),
            "region_c": (all_regions, by_region(f["c_nationkey"])),
        }

    @staticmethod
    def _domain(freq):
        return list(freq), freq

    def region_of(self, nation_name):
        key = next(k for k, v in self.nation_name.items() if v == nation_name)
        return self.region_name[self.nation_region[key]]

    def full_range(self, template, name, kind, sf):
        """[A, B] of a range parameter, in grid units."""
        s = self.s
        omin, omax = s["o_orderdate"]["min"], s["o_orderdate"]["max"]
        if kind == "delta":
            d0, d1 = dt.date.fromisoformat(s["l_shipdate"]["min"]), dt.date.fromisoformat(s["l_shipdate"]["max"])
            return 0, (d1 - d0).days
        if kind == "day":
            return to_units("day", omin), to_units("day", s["l_shipdate"]["max"])
        if kind in ("month", "year"):
            return to_units(kind, omin), to_units(kind, omax)
        if kind == "discount":
            return 0, 10
        if kind == "qty6":
            return 1, s["l_quantity"]["max"] + 1
        if kind == "qty18":
            return s["order_quantity_sum"]["median"], s["order_quantity_sum"]["max"] + 1
        if kind == "qty19":
            return 1, s["l_quantity"]["max"]
        raise ValueError(kind)


# ---------- draws ----------

def u_range(db_id, template, level, index, pos):
    return R.unit(R.H(R.MASTER_SEED, R.tag(R.PURPOSE_BIND_RANGE), db_id, template, R.LEVEL_CODE[level], index, pos))


def u_category(db_id, template, level, index, pos, attempt):
    return R.unit(R.H(R.MASTER_SEED, R.tag(R.PURPOSE_BIND_CATEGORY), db_id, template, R.LEVEL_CODE[level], index, pos, attempt))


def draw_category(domain, freq, by_frequency, u):
    if by_frequency:
        total = sum(freq.get(v, 0) for v in domain)
        target = u * total
        acc = 0
        for v in domain:
            acc += freq.get(v, 0)
            if acc > target:
                return v
        return domain[-1]
    return domain[int(u * len(domain))]


def format_range(kind, value):
    if kind in ("day", "month", "year"):
        return from_units(kind, value)
    if kind == "discount":
        return f"0.{value:02d}" if value < 10 else "0.10"
    return str(value)


def draw_range(template, name, kind, theta, facts, sf, mult, u):
    if kind == "fraction":
        a = b = 0.0001 / sf
        lo_full, hi_full = 0.000001 / sf, 0.01 / sf
        lo = math.log(a) - theta * (math.log(a) - math.log(lo_full))
        hi = math.log(b) + theta * (math.log(hi_full) - math.log(b))
        return f"{math.exp(lo + u * (hi - lo)):.10f}"
    a, b = QGEN_RANGE[(template, name)]
    if kind in BASE_SPAN_UNITS and mult > 1:
        a, b = moved_range(kind, a, b, mult)
    A, B = facts.full_range(template, name, kind, sf)
    lo = math.ceil(a - theta * (a - A))
    hi = math.floor(b + theta * (B - b))
    return format_range(kind, lo + int(u * (hi - lo + 1)))


# ---------- binding sets ----------

def binding_seed(db_id, template, level, index):
    seed = R.H(R.MASTER_SEED, R.tag(R.PURPOSE_BIND), db_id, template, R.LEVEL_CODE[level], index)
    return seed, 1 + seed % 2147483646


def make_binding(ctx, template, level, index, theta, c_level=None):
    """One binding. c_level: the level whose qgen run gives the category values (P7: level 0)."""
    db_id, sf, mult, skewed, facts = ctx["db_id"], ctx["sf"], ctx["mult"], ctx["skewed"], ctx["facts"]
    params = TEMPLATES[template]
    seed, qseed = binding_seed(db_id, template, level, index)
    c_seed, c_qseed = binding_seed(db_id, template, c_level or level, index)
    values = qgen_values(sf, c_qseed, template)
    assert len(values) == len(params), (template, values)
    source = ["qgen"] * len(params)
    # Category replacements (level-0 rules).
    by_frequency = skewed and index % 2 == 1
    for pos, (name, kind) in enumerate(params):
        replace = (mult > 1 and kind in P6_KINDS) or (by_frequency and kind in SKEW_KINDS)
        if not replace:
            continue
        domain, freq = facts.kinds[kind]
        group = next((g for t, g in DISTINCT.items() if t == template and name in g), None)
        taken = {values[i] for i, (n, _) in enumerate(params) if group and n in group and i < pos}
        attempt = 0
        while True:
            v = draw_category(domain, freq, by_frequency, u_category(db_id, template, c_level or level, index, pos, attempt))
            if v not in taken:
                break
            attempt += 1
        values[pos], source[pos] = v, "replaced"
    for pos, (name, kind) in enumerate(params):
        if kind == "region_of" and source[pos - 1] == "replaced":
            values[pos], source[pos] = facts.region_of(values[pos - 1]), "replaced"
    # Range draws at theta > 0.
    if theta > 0:
        for pos, (name, kind) in enumerate(params):
            if kind in RANGE_KINDS:
                values[pos] = draw_range(template, name, kind, theta, facts, sf, mult, u_range(db_id, template, level, index, pos))
                source[pos] = "drawn"
    rec = dict(template=template, level=level, theta=theta, index=index, seed=seed, qgen_seed=c_qseed, params=values,
               names=[n for n, _ in params], source=source)
    if c_level and c_level != level:
        rec["category_values_from_level"] = c_level
    return rec


def validation_binding(ctx, template, level, theta, validation):
    sf, mult = ctx["sf"], ctx["mult"]
    params = TEMPLATES[template]
    values = list(validation[template])
    source = ["validation"] * len(params)
    for pos, (name, kind) in enumerate(params):
        if kind in BASE_SPAN_UNITS and mult > 1:
            values[pos] = from_units(kind, moved_point(kind, to_units(kind, values[pos]), mult))
            source[pos] = "moved"
        if kind == "fraction" and sf != 1:
            values[pos] = f"{0.0001 / sf:.10f}"
            source[pos] = "rule"
    return dict(template=template, level=level, theta=theta, index=0, seed=None, qgen_seed=None, params=values,
                names=[n for n, _ in params], source=source)


def load_facts(name, needed):
    path = os.path.join(DATA, name, "dbstats.json")
    if not needed:
        return None, None
    if not os.path.exists(path):
        raise SystemExit(f"{path} is missing: make the database first (driftgen writes it)")
    with open(path) as f:
        return Facts(json.load(f)), sha256_file(path)


def write_file(name, header, records):
    os.makedirs(OUTDIR, exist_ok=True)
    path = os.path.join(OUTDIR, f"{name}.bindings.jsonl")
    with open(path, "w") as f:
        f.write(json.dumps({"header": header}) + "\n")
        for r in records:
            f.write(json.dumps(r) + "\n")
    digest = sha256_file(path)
    with open(path + ".sha256", "w") as f:
        f.write(f"{digest}  {name}.bindings.jsonl\n")
    print(f"{path}: {len(records)} bindings, sha256 {digest}")


def header_for(d, facts_sha, extra=None):
    h = dict(database=d["name"], db_id=d["db_id"], sf=d["sf"], database_level=d["level"], theta=d["theta"], knobs=d["knobs"],
             master_seed=R.MASTER_SEED, qgen=QGEN, qgen_sha256=sha256_file(QGEN), kit_version="TPC-H 3.0.1 kit (qgen v. 3.0.0)",
             dbstats_sha256=facts_sha,
             tag_ids=dict(bind=R.tag(R.PURPOSE_BIND), bind_range=R.tag(R.PURPOSE_BIND_RANGE), bind_category=R.tag(R.PURPOSE_BIND_CATEGORY)),
             seed_rule="seed = H(bind, db_id, template, level code (0,S=1,M=2,L=3), index); qgen seed = 1 + seed mod 2147483646")
    if extra:
        h.update(extra)
    return h


def drifted_set(d, facts, theta):
    """5 bindings per template. Their level is the query level: 0 for single drift (theta = 0), the mix level for mixes."""
    mult = d["knobs"].get("P6", 1)
    ctx = dict(db_id=d["db_id"], sf=d["sf"], mult=mult, skewed=d["knobs"].get("P4", 0) > 0, facts=facts)
    level = "0" if theta == 0 else d["level"]
    validation = validation_values(d["sf"])
    recs = []
    for t in range(1, 23):
        rec = validation_binding(ctx, t, level, theta, validation)
        rec["set"] = "drift5"
        recs.append(rec)
        for i in range(1, 5):
            rec = make_binding(ctx, t, level, i, theta)
            rec["set"] = "drift5"
            recs.append(rec)
    return recs


def p7_sets(facts):
    ctx = dict(db_id=R.P7_SET_ID, sf=10, mult=1, skewed=False, facts=facts)
    recs = []
    for level in ("0", "S", "M", "L"):
        for t in range(1, 23):
            for i in range(20):
                rec = make_binding(ctx, t, level, i, R.THETA[level], c_level="0")
                rec["set"] = "P7"
                recs.append(rec)
    return recs


def rf8_streams():
    with open(os.path.join(DATA, "BASE", "dbgen-run.json")) as f:
        seed0 = int(json.load(f)["seed0"])
    recs = []
    for s in range(4):
        for pos, line in enumerate(run_qgen(10, ["-p", str(s), "-r", str(seed0 + s)])):
            recs.append(dict(set=f"stream{s}", position=pos + 1, template=int(line[0]), qgen_seed=seed0 + s, params=line[1:],
                             names=[n for n, _ in TEMPLATES[int(line[0])]], source=["qgen"] * (len(line) - 1)))
    for t, values in sorted(validation_values(1).items()):
        recs.append(dict(set="validation-sf1", template=t, params=values, names=[n for n, _ in TEMPLATES[t]], source=["validation"] * len(values)))
    return recs, seed0


def main(name):
    os.makedirs(TMP, exist_ok=True)
    d = R.find(name)
    if d["kind"] == "rf8":
        recs, seed0 = rf8_streams()
        write_file(name, header_for(d, None, dict(seed0=seed0, streams="qgen -s 10 -p s -r SEED0+s -l FILE, s = 0..3",
                                                  validation="qgen -s 1 -d")), recs)
        return
    mult = d["knobs"].get("P6", 1)
    needs_facts = name == "BASE" or mult > 1 or d["knobs"].get("P4", 0) > 0 or d["theta"] > 0
    facts, facts_sha = load_facts(name, needs_facts)
    recs = drifted_set(d, facts, d["theta"])
    if name == "BASE":
        recs += p7_sets(facts)
    write_file(name, header_for(d, facts_sha), recs)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    main(sys.argv[1])
