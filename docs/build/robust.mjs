// The results of the robust TPC-H code (results/tpch-robust), computed from that folder's three time files the way its
// table.py computes them. Used by the home and performance builders, which check the values they show.
//
// Per group of databases (given, attack, held-out) and system: the total time (a run without a result counts with its
// limit), the very slow runs (no result, or more than 1 s and more than 10 times the fastest of the four systems on
// the run) and the worst slowdown (the largest ratio of a run's time to the fastest system's time). On the given
// database: per template and thread count the summed times over the bindings, and the geometric-mean speedups of the
// robust code. Per part of the databases (the held-out groups and the attack databases): the runs in which the
// initial and the robust code are faster than DuckDB (a run of DuckDB without a result counts as slower).
import { geomean } from "./lib.mjs";

export const DIR = "results/tpch-robust";
/** The four systems of the time files, in the paper's order; `id` is the key in the page data. */
export const SYSTEMS = [
  { key: "duckdb", id: "duckdb", name: "DuckDB" },
  { key: "umbra", id: "umbra", name: "Umbra" },
  { key: "gendb_v_initial", id: "initial", name: "GenDB-V initial" },
  { key: "gendb_v_robust", id: "robust", name: "GenDB-V robust" },
];
/** The groups of databases: the time file's folder, and the limit (s) of a run without a result that names none. */
export const GROUPS = [
  { id: "given", dir: "given-tpch-sf100", limit: undefined },
  { id: "attack", dir: "attack", limit: 60 },
  { id: "heldout", dir: "held-out", limit: undefined },
];
/**
 * The parts of the databases in the paper's robustness figure, in its order. A held-out run's part follows from its
 * database (the second key of held-out/times.json): RF8 (TPC-H SF10 after eight pairs of refresh functions) is
 * "updates", JCCH is "jcch", every other database is "drift". The builders check the parts' run counts and times
 * against the folder's README and the paper.
 */
export const PARTS = ["updates", "jcch", "drift", "attack"];
const partOf = (db) => (db === "RF8" ? "updates" : db === "JCCH" ? "jcch" : "drift");
const THREADS = ["1", "32", "64"];

/** Every run of a time file: [its keys, { system key: { outcome, ms, limit_s } }]. */
function* runs(node, keys = []) {
  if ("duckdb" in node) yield [keys, node];
  else for (const [k, child] of Object.entries(node)) yield* runs(child, [...keys, k]);
}

/** Per system id: { runs, time (s), slow, worst }. */
function summary(list, limit) {
  const cells = Object.fromEntries(SYSTEMS.map((s) => [s.id, { runs: 0, time: 0, slow: 0, worst: 0 }]));
  for (const [, run] of list) {
    const fastest = Math.min(...SYSTEMS.filter((s) => run[s.key].outcome === "ok").map((s) => run[s.key].ms));
    for (const s of SYSTEMS) {
      const e = run[s.key], cell = cells[s.id];
      cell.runs++;
      if (e.outcome !== "ok") { cell.time += e.limit_s ?? limit; cell.slow++; continue; }
      cell.time += e.ms / 1000;
      if (e.ms > 1000 && e.ms > 10 * fastest) cell.slow++;
      cell.worst = Math.max(cell.worst, e.ms / fastest);
    }
  }
  return cells;
}

/** Runs in which system `key` has a result and is faster than DuckDB (or DuckDB has none). */
const fasterThanDuckDB = (list, key) => list.filter(([, r]) => r[key].outcome === "ok" && (r.duckdb.outcome !== "ok" || r[key].ms < r.duckdb.ms)).length;

export function robustResults(ctx) {
  const lists = Object.fromEntries(GROUPS.map((g) => [g.id, [...runs(ctx.readJson(`${DIR}/${g.dir}/times.json`))]]));
  for (const g of GROUPS) {
    ctx.check(lists[g.id].length > 0 && lists[g.id].every(([, r]) => SYSTEMS.every((s) => r[s.key] && (r[s.key].outcome !== "ok" || r[s.key].ms > 0))), `robust ${g.id}: every run has the four systems, and every time is positive`);
  }
  const groups = GROUPS.map((g) => {
    const cells = summary(lists[g.id], g.limit);
    ctx.check(Object.values(cells).every((c) => Number.isFinite(c.time) && c.time > 0), `robust ${g.id}: every total time is a number (a run without a result has a limit)`);
    return { id: g.id, runs: lists[g.id].length, cells };
  });
  const databases = {
    attack: new Set(lists.attack.map(([k]) => `${k[0]}/${k[1]}`)).size,
    heldout: new Set(lists.heldout.map(([k]) => k[1])).size,
  };

  // the given database: per template and thread count, the summed times over the bindings
  const given = ctx.readJson(`${DIR}/given-tpch-sf100/times.json`);
  ctx.check(lists.given.every(([, r]) => SYSTEMS.every((s) => r[s.key].outcome === "ok")), "robust given: every run has a result");
  const cells = [];
  for (const q of Object.keys(given).sort()) for (const t of THREADS) {
    const bindings = Object.keys(given[q]);
    const sum = Object.fromEntries(SYSTEMS.map((s) => [s.id, bindings.reduce((x, b) => x + given[q][b][t][s.key].ms, 0)]));
    cells.push({ template: q, threads: t, bindings: bindings.length, sum });
  }
  const speedups = Object.fromEntries(["duckdb", "umbra"].map((b) => {
    const ratios = cells.map((c) => c.sum[b] / c.sum.robust);
    return [b, { value: geomean(ratios), wins: ratios.filter((x) => x > 1).length }];
  }));

  // the parts of the robustness figure
  const byPart = Object.fromEntries(PARTS.map((p) => [p, []]));
  for (const run of lists.heldout) byPart[partOf(run[0][1])].push(run);
  byPart.attack = lists.attack;
  const parts = PARTS.map((id) => ({
    id, runs: byPart[id].length,
    faster: { initial: fasterThanDuckDB(byPart[id], "gendb_v_initial"), robust: fasterThanDuckDB(byPart[id], "gendb_v_robust") },
    cells: summary(byPart[id], id === "attack" ? 60 : undefined),
  }));

  return { groups, databases, given: { templates: Object.keys(given).length, cells, speedups }, parts };
}
