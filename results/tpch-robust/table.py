#!/usr/bin/env python3
"""The summary table of the robustness results, computed from the three time files of this folder.

usage: python3 table.py

Per group of databases (given, attack, held-out) and system:
  Time   the sum of the times of all runs in seconds; a run without a result counts with its time limit
         (attack: 60 s; held-out: the `limit_s` of the run);
  Slow   the number of very slow runs: a run without a result, or a run that takes more than 1 s and more than
         10 times the time of the fastest of the four systems on the same run;
  Worst  the largest ratio of a run's time to the time of the fastest system on the same run (runs with a result).
"""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SYSTEMS = [("DuckDB", "duckdb"), ("Umbra", "umbra"), ("GenDB-V initial", "gendb_v_initial"), ("GenDB-V robust", "gendb_v_robust")]
GROUPS = [("Given", "given-tpch-sf100", None), ("Attack", "attack", 60.0), ("Held-out", "held-out", None)]


def runs(node, path=()):
    """Every run of a time file: (its keys, {system key: entry})."""
    if "duckdb" in node:
        yield path, node
    else:
        for key, child in node.items():
            yield from runs(child, path + (key,))


def summary(folder, default_limit):
    with open(os.path.join(HERE, folder, "times.json")) as f:
        times = json.load(f)
    cells = {key: {"runs": 0, "time": 0.0, "slow": 0, "worst": 0.0, "worst_run": None} for _, key in SYSTEMS}
    for path, run in runs(times):
        fastest = min(run[key]["ms"] for _, key in SYSTEMS if run[key]["outcome"] == "ok")
        for _, key in SYSTEMS:
            entry, cell = run[key], cells[key]
            cell["runs"] += 1
            if entry["outcome"] != "ok":
                cell["time"] += entry.get("limit_s", default_limit)
                cell["slow"] += 1
                continue
            cell["time"] += entry["ms"] / 1000
            cell["slow"] += entry["ms"] > 1000 and entry["ms"] > 10 * fastest
            if entry["ms"] / fastest > cell["worst"]:
                cell["worst"], cell["worst_run"] = entry["ms"] / fastest, "/".join(path)
    return cells


def main():
    results = [(name, summary(folder, limit)) for name, folder, limit in GROUPS]
    print("| System | " + " | ".join(f"{name}: Time (s) | Slow | Worst" for name, _ in results) + " |")
    print("|---|" + "---:|" * (3 * len(results)))
    for label, key in SYSTEMS:
        print(f"| {label} | " + " | ".join(f"{c[key]['time']:,.0f} | {c[key]['slow']:,} | {c[key]['worst']:,.0f}x" for _, c in results) + " |")
    print()
    for name, cells in results:
        print(f"{name}: {cells['duckdb']['runs']:,} runs. Worst run per system: " + "; ".join(f"{label} {cells[key]['worst_run']}" for label, key in SYSTEMS))


if __name__ == "__main__":
    main()
