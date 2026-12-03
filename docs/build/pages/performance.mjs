// Performance page data, in the paper's order: robust code (TPC-H SF100, and the attack and held-out databases), joint
// storage and query optimization (TPC-H SF100, SEC-EDGAR SF3) and the general-purpose engine (TPC-H SF100).
//
// Robust code. Computed from this repository's results/tpch-robust (build/robust.mjs, as that folder's table.py): the
// geometric-mean speedups of the robust code on the given database; per group of databases (given, attack, held-out)
// and system the total time, the very slow runs and the worst slowdown; per part of the databases the share of runs in
// which the initial and the robust code are faster than DuckDB. Checked against that folder's README, the top README
// and, with --paper, the paper's robustness table, its figure data and its sentences. Bespoke OLAP's shares are not in
// this repository: they are kept below and, with --paper, must equal the paper's figure data.
//
// Joint storage and query optimization. Per template, worker count and system, the mean time over the template's
// bindings, from this repository's results (times.json of GenDB-V with agent-designed storage, GenDB-V with plain
// arrays (the initial code), DuckDB and Umbra), as the paper computes them. The totals sum these means; the headline
// speedups are geometric means of baseline/GenDB-V over every template and worker count. Checked against the results
// READMEs and the values the paper states; with --paper also against the paper's figure data and its sentences.
//
// Engine. Its version totals (the paper's figure data, figures/data/engine-timeline.csv) are kept below; with --paper
// they must equal that file and engine-progress.csv. Its baselines are the sums over the 22 templates at binding v0 of
// this repository's DuckDB and Umbra times. The latest engine (one engine for every schema, open source in
// results/general-engine), the timeline's last point, is kept below too, per TPC-H template: every time must equal that
// folder's times.json and its totals its README; with --engine-records DIR (the folder of its TPC-H final evaluation,
// score.json) every time must also equal the record there. Its speedups on TPC-H and SEC-EDGAR must give the ranges
// the paper states.
import fs from "node:fs";
import path from "node:path";
import { csv, geomean } from "../lib.mjs";
import { robustResults, SYSTEMS as ROBUST_SYSTEMS, DIR as ROBUST_DIR } from "../robust.mjs";

const THREADS = ["1", "32", "64"];
const ENGINE_THREADS = ["1", "64"];
// Per series: its key in the page's data, its times in the results, and its names in the paper's figure data (the
// per-template means' column and the totals' system).
const SYSTEMS = [
  { key: "agent", dir: "gendb-v-agent-designed-storage", csv: "GenDB_ms", total: "GenDB" },
  { key: "plain", dir: "gendb-v-plain-array-storage", csv: "GenDBPlain_ms", total: "GenDBPlain" },
];
const BASELINES = [
  { key: "duckdb", name: "DuckDB", field: "duckdb_ms", csv: "DuckDB_ms", total: "DuckDB" },
  { key: "umbra", name: "Umbra", field: "umbra_ms", csv: "Umbra_ms", total: "Umbra" },
];
const SERIES = [...SYSTEMS, ...BASELINES];
const WORKLOADS = [
  { id: "tpch", name: "TPC-H", scale: "SF100", dir: "results/tpch-sf100", paperName: "TPC-H SF100", tableName: "TPC-H", stated: ["51.6", "22.0"] },
  { id: "sec", name: "SEC-EDGAR", scale: "SF3", dir: "results/sec-edgar-sf3", paperName: "SEC-EDGAR SF3", tableName: "SEC-EDGAR", stated: ["61.3", "28.3"] },
];
const README = "README.md", ABSTRACT = "sections/00-abstract.tex", INTRO = "sections/01-introduction.tex", EVAL = "sections/06-evaluation.tex";
const TABLE = "figures/eval-runtime-table.tex", MEANS = "figures/data/template-visible-mean.csv", TOTALS = "figures/data/template-visible-totals.csv";
const TIMELINE = "figures/data/engine-timeline.csv", PROGRESS = "figures/data/engine-progress.csv";
const ROBUST_TABLE = "figures/eval-robustness-table.tex", ROBUST_GIVEN = "figures/data/template-robust-given.csv";
const ROBUST_SHARES = "figures/data/robustness-generalization.csv", ROBUST_README = `${ROBUST_DIR}/README.md`;

/**
 * The engine's versions on TPC-H SF100: total time (s) of the 22 templates at 1 and 64 workers. Versions 0 and 1 do
 * not finish every template (the paper's figure data marks them incomplete).
 */
const ENGINE = [
  { v: 0 }, { v: 1 },
  { v: 2, t1: 247.2, t64: 47.1 }, { v: 3, t1: 226.2, t64: 28.2 }, { v: 4, t1: 195.4, t64: 21.6 },
  { v: 5, t1: 166.2, t64: 18.1 }, { v: 6, t1: 162.3, t64: 17.5 }, { v: 7, t1: 150.9, t64: 14.7 },
  { v: 8, t1: 151.1, t64: 12.6 }, { v: 9, t1: 148.1, t64: 12.1 }, { v: 10, t1: 143.6, t64: 11.4 },
  { v: 11, t1: 141.7, t64: 10.8 }, { v: 12, t1: 132.8, t64: 10.8 }, { v: 13, t1: 114.7, t64: 10.4 },
  { v: 14, t1: 115.8, t64: 9.18 }, { v: 15, t1: 115.7, t64: 9.25 }, { v: 16, t1: 109.26, t64: 9.16 },
];

/**
 * The latest engine: one verified engine with one storage code for every schema (results/general-engine).
 * Per TPC-H template Q1-Q22 its time at binding v0 (ns, the median of its timed calls) at 1, 32 and 64 workers.
 */
const LATEST = {
    Q01: [11264763414, 607283200, 464576180], Q02: [411458886, 230728406, 245364622],
    Q03: [6275662535, 487446422, 450073403], Q04: [2386073462, 152154864, 138739142],
    Q05: [4866918654, 342726670, 264271762], Q06: [1836426945, 138011720, 138982982],
    Q07: [4429987767, 369135050, 299465738], Q08: [1674664427, 145829416, 144142417],
    Q09: [17455444417, 1524460279, 1167727154], Q10: [6231308138, 757242591, 756089050],
    Q11: [1630037395, 309308410, 318783783], Q12: [3515743071, 187685363, 176545945],
    Q13: [7107847416, 582491088, 573724751], Q14: [2514999161, 158254764, 143446193],
    Q15: [3042522040, 386383556, 373818260], Q16: [1739132899, 380366706, 294092366],
    Q17: [332567372, 77142920, 72148723], Q18: [6467814034, 341387073, 326226558],
    Q19: [784291660, 149372884, 130965687], Q20: [2332629438, 301581528, 241361084],
    Q21: [5971822957, 559544035, 539093705], Q22: [1372798772, 163805508, 132369594],
};
/** The latest engine's TPC-H totals (s) and speedups as stated with it, at 1, 32 and 64 workers. */
const LATEST_STATED = { time: ["93.64", "8.35", "7.39"], DuckDB: ["4.01", "2.58", "2.21"], Umbra: ["1.77", "1.20", "1.58"] };
/** The latest engine's folder in this repository: its README, its times.json and its source. */
const LATEST_DIR = "results/general-engine";
/** The note beside the latest engine, followed by the link to its folder. */
const LATEST_NOTE = "The engine is open source:";
/** --engine-records DIR: the folder of the latest engine's TPC-H final evaluation (its score.json), else null. */
const ENGINE_RECORDS = (() => { const i = process.argv.indexOf("--engine-records"); return i > 0 ? path.resolve(process.argv[i + 1]) : null; })();

/**
 * Bespoke OLAP: per part of the databases, its runs in which its specialized code is faster than DuckDB, and all its
 * runs (the paper's figure data, robustness-generalization.csv; runs it answers through DuckDB do not count).
 */
const BESPOKE = { updates: [101, 110], jcch: [0, 220], drift: [2578, 4730], attack: [0, 750] };
/** The parts of the databases: the page's name and the name in the paper's figure data. */
const PART_NAMES = { updates: ["TPC-H updates", "TPC-H updates"], jcch: ["JCC-H", "JCC-H"], drift: ["Systematic drift", "Systematic drift"], attack: ["Attack databases", "Attack"] };

const decimals = (text) => (text.split(".")[1] || "").length;
/** `value` printed with as many decimals as `like`. */
const as = (value, like) => value.toFixed(decimals(like));
const same = (a, b) => Math.abs(a - b) <= 1e-6 * Math.max(1, Math.abs(b));
const qnum = (q) => Number(q.replace(/^Q0*/, ""));
const ms6 = (x) => Number(x.toFixed(6));
/** An integer with thousands separators: 1,310 · 19,082. */
const int = (x) => Math.round(x).toLocaleString("en-US");
/** A number with one decimal and thousands separators: 13,201.0. */
const one = (x) => x.toLocaleString("en-US", { minimumFractionDigits: 1, maximumFractionDigits: 1 });
/** A share in percent as the paper's figure prints it: whole percent, one decimal where rounding would reach 0 or 100. */
const pct = (n, of) => { const v = (100 * n) / of, r = Math.round(v); return (r === 100 && n < of) || (r === 0 && n > 0) ? v.toFixed(1) : String(r); };

/** Seconds as the page prints the template totals: three significant digits, at least the milliseconds (368, 4.45). */
const seconds = (s) => (s >= 100 ? s.toFixed(0) : s >= 10 ? s.toFixed(1) : s >= 1 ? s.toFixed(2) : s.toFixed(3));
/** Seconds as the page prints the engine's totals, the paper's precision: 109.3, 47.1, 9.16. */
const engineSeconds = (s) => (s >= 10 ? s.toFixed(1) : s.toFixed(2));

/* ---------------------------------------------------------------- robust code */

/** The groups of databases as the page names them. */
function robustGroups(ctx, r) {
  const c = ctx.claim;
  const n = r.databases;
  ctx.quotePaper(`The \\emph{attack databases} are ${n.attack} databases that the agents built`, EVAL);
  ctx.quotePaper(`The \\emph{held-out databases} are ${n.heldout} databases that we created independently of the synthesis`, EVAL);
  ctx.quote(`The ${n.attack} databases that the agents built against their own code`, ROBUST_README);
  ctx.quote(`${n.heldout} databases built independently of the synthesis`, ROBUST_README);
  return {
    given: { name: c({ text: "Given", paper: [ROBUST_TABLE, "\\multicolumn{3}{c}{Given}"] }), line: c({ text: "TPC-H SF100", paper: [EVAL, "The \\emph{given databases} are TPC-H SF100 and SEC-EDGAR SF3"], repo: [ROBUST_README, "| Given | TPC-H SF100, the database the code was synthesized for"] }) },
    attack: { name: c({ text: "Attack", paper: [ROBUST_TABLE, "\\multicolumn{3}{c}{Attack}"] }), line: c({ text: `${n.attack} databases built by the agents`, paper: [ABSTRACT, "attack databases built by the agents"] }) },
    heldout: { name: c({ text: "Held-out", paper: [ROBUST_TABLE, "\\multicolumn{3}{c}{Held-out}"] }), line: c({ text: `${n.heldout} databases built independently`, paper: [ABSTRACT, "held-out databases built independently"] }) },
  };
}

/** Table 2: per group and system the total time, the very slow runs and the worst slowdown, with the best of each column. */
function robustTable(ctx, r) {
  const c = ctx.claim;
  const names = robustGroups(ctx, r);
  const groups = r.groups.map((g) => {
    const text = Object.fromEntries(ROBUST_SYSTEMS.map((s) => [s.id, { time: int(g.cells[s.id].time), slow: int(g.cells[s.id].slow), worst: int(g.cells[s.id].worst) }]));
    // the best of each column: every system whose printed value equals the lowest printed value (as the paper bolds)
    const best = Object.fromEntries(["time", "slow", "worst"].map((k) => [k, Math.min(...ROBUST_SYSTEMS.map((s) => Number(text[s.id][k].replace(/,/g, ""))))]));
    const cells = Object.fromEntries(ROBUST_SYSTEMS.map((s) => [s.id, Object.fromEntries(["time", "slow", "worst"].map((k) => [k, { text: text[s.id][k], best: Number(text[s.id][k].replace(/,/g, "")) === best[k] }]))]));
    return { id: g.id, ...names[g.id], runs: g.runs, runsText: `${int(g.runs)} runs`, cells };
  });
  // the folder's README table, the top README's total times, and the paper's Table 2 (bold: the best of each column)
  for (const s of ROBUST_SYSTEMS) {
    ctx.quote(`| ${s.name} | ${groups.map((g) => { const x = g.cells[s.id]; return `${x.time.text} | ${x.slow.text} | ${x.worst.text}x`; }).join(" | ")} |`, ROBUST_README);
    ctx.quote(`| ${s.name} | ${groups.map((g) => { const x = g.cells[s.id].time; return x.best ? `**${x.text}**` : x.text; }).join(" | ")} |`, README);
    const tex = (x, suffix = "") => `{\\footnotesize ${x.best ? `\\textbf{${x.text}${suffix}}` : `${x.text}${suffix}`}}`;
    ctx.quotePaper(`${s.name} & ${groups.map((g) => { const x = g.cells[s.id]; return [tex(x.time), tex(x.slow), tex(x.worst, "$\\times$")].join(" & "); }).join(" & ")} \\\\`, ROBUST_TABLE);
  }
  const [given, attack, heldout] = groups;
  ctx.quotePaper(`on the given database (${int(given.runs)} runs), the attack databases (${int(attack.runs)} runs), and the held-out databases (${int(heldout.runs)} runs)`, ROBUST_TABLE);
  // the paper's sentences on the table
  ctx.check(groups.every((g) => g.cells.robust.slow.text === "0") && given.cells.initial.slow.text === "0", "the robust code has no very slow run, the initial code none on the given database");
  ctx.check([attack, heldout].every((g) => g.cells.robust.time.best && ROBUST_SYSTEMS.every((s) => s.id === "robust" || !g.cells[s.id].time.best)), "the robust code alone has the lowest total time on the attack and the held-out databases");
  ctx.quotePaper("The robust code has no very slow run and the lowest total time of all systems.", EVAL);
  ctx.quotePaper(`On TPC-H SF100, the robust code needs ${given.cells.robust.time.text}\\,s in total, compared with ${given.cells.duckdb.time.text}\\,s for DuckDB and ${given.cells.umbra.time.text}\\,s for Umbra`, EVAL);
  ctx.quotePaper(`${attack.cells.initial.slow.text} of its ${int(attack.runs)} runs on the attack databases and ${heldout.cells.initial.slow.text} of its ${int(heldout.runs)} runs on the held-out databases are very slow`, EVAL);
  const share = (g) => Math.round((100 * Number(g.cells.initial.slow.text.replace(/,/g, ""))) / g.runs);
  ctx.quotePaper(`the code before robust code synthesis is very slow in ${share(attack)}\\% and ${share(heldout)}\\% of the runs`, INTRO);
  ctx.quote(`On these, the code before robust code synthesis (GenDB-V initial) is very slow in ${share(attack)}% and ${share(heldout)}% of the runs.`, README);
  return {
    title: c({ text: "Given, attack and held-out databases", paper: [ROBUST_TABLE, "on the given database (198 runs), the attack databases (750 runs), and the held-out databases (5,060 runs)"] }),
    // the headline's second card: the robust code on the attack and the held-out databases (checked above)
    others: {
      name: c({ text: "Attack and held-out databases", paper: [ABSTRACT, "it remains the fastest system on attack databases built by the agents and on held-out databases built independently"], repo: [README, "It remains the fastest system in total time on"] }),
      items: [
        { text: "Fastest", label: c({ text: "in total time", paper: [EVAL, "The robust code has no very slow run and the lowest total time of all systems."], repo: [README, "It remains the fastest system in total time"] }) },
        { text: attack.cells.robust.slow.text, label: c({ text: "very slow runs", paper: [EVAL, "The robust code has no very slow run"] }) },
      ],
    },
    columns: {
      time: c({ text: "Total time (s)", paper: [ROBUST_TABLE, "Total execution time in seconds (Time)"], repo: [ROBUST_README, "Time is the sum over all runs."] }),
      slow: c({ text: "Very slow", paper: [ROBUST_TABLE, "number of very slow runs (Slow)"] }),
      worst: c({ text: "Worst", paper: [ROBUST_TABLE, "worst slowdown against the fastest system on the same run (Worst)"] }),
    },
    systems: ROBUST_SYSTEMS.map((s) => ({ id: s.id, name: s.name })),
    groups,
    notes: [
      c({ text: "Very slow: no result, or over 1 s and over 10× the fastest system.", paper: [EVAL, "A run is \\emph{very slow} when a system takes more than one second and more than 10 times as long as the fastest system on the same run, or when the run is stopped at its time limit."], repo: [ROBUST_README, "A run is very slow (Slow) when it has no result, or takes more than 1 s and more than 10 times the time of the fastest of the four systems on the same run."] }),
      c({ text: "Worst: the largest ratio to the fastest system.", paper: [EVAL, "The worst slowdown is the largest ratio between the time of a system and the time of the fastest system on the same run."], repo: [ROBUST_README, "Worst is the largest ratio of a run's time to the fastest system's time on the same run."] }),
    ],
  };
}
/** The robust code's speedups on the given database, checked against the paper's figure data and its sentences. */
function robustGiven(ctx, r) {
  const sp = r.given.speedups;
  const [d, u] = [sp.duckdb.value.toFixed(2), sp.umbra.value.toFixed(2)];
  const n = r.given.cells.length;
  ctx.quotePaper(`On TPC-H SF100, the robust verified code is ${d}$\\times$ faster than DuckDB and ${u}$\\times$ faster than Umbra`, ABSTRACT);
  ctx.quotePaper(`The robust code outperforms DuckDB on ${sp.duckdb.wins} of the ${n} template--thread combinations and Umbra on ${sp.umbra.wins} of ${n}, with geometric-mean speedups of $${d}\\times$ and $${u}\\times$.`, EVAL);
  ctx.quote(`On TPC-H SF100, the robust verified code is **${d}×** faster than DuckDB and **${u}×** faster than Umbra`, README);
  // the paper's figure data: per template and thread count, the mean over the bindings (ms, 3 decimals)
  const text = ctx.readPaper(ROBUST_GIVEN);
  if (text) {
    const rows = csv(text);
    ctx.check(rows.length === n, `robust given: the paper's figure data has ${rows.length} template-thread rows, the results ${n}`);
    const cols = { duckdb: "DuckDB_ms", umbra: "Umbra_ms", initial: "Initial_ms", robust: "Robust_ms" };
    for (const cell of r.given.cells) {
      const p = rows.find((x) => x.template === cell.template && x.threads === cell.threads);
      const ok = p && Number(p.bindings) === cell.bindings && Object.entries(cols).every(([id, col]) => Math.abs(Number(p[col]) - cell.sum[id] / cell.bindings) <= 0.0006);
      ctx.check(ok, `robust given ${cell.template} ${cell.threads}: the per-template means equal the paper's figure data`);
    }
  }
  // the case study of Q21 (the robust code at 32 threads)
  const q21 = r.given.cells.find((x) => x.template === "Q21" && x.threads === "32");
  const m = (id) => q21.sum[id] / q21.bindings;
  ctx.quotePaper(`On TPC-H SF100, the robust code takes ${m("robust").toFixed(0)}\\,ms at 32 threads, outperforming DuckDB by $${(m("duckdb") / m("robust")).toFixed(1)}\\times$ and Umbra by $${(m("umbra") / m("robust")).toFixed(1)}\\times$.`, EVAL);
  return {
    name: ctx.claim({ text: "Given database", paper: [EVAL, "The \\emph{given databases} are TPC-H SF100 and SEC-EDGAR SF3, for which agents synthesize code."], repo: [ROBUST_README, "| Given | TPC-H SF100, the database the code was synthesized for"] }),
    scale: "TPC-H SF100",
    speedups: [{ baseline: "DuckDB", text: d }, { baseline: "Umbra", text: u }],
  };
}

/** The paper's robustness figure: per part of the databases, the share of runs faster than DuckDB. */
function robustShares(ctx, r) {
  const c = ctx.claim;
  const parts = r.parts.map((p) => {
    ctx.check(BESPOKE[p.id][1] === p.runs, `${p.id}: Bespoke OLAP has the runs of the results (${p.runs})`);
    const values = { bespoke: BESPOKE[p.id][0], initial: p.faster.initial, robust: p.faster.robust };
    return { id: p.id, name: PART_NAMES[p.id][0], runs: p.runs, values, cells: p.cells };
  });
  // the folder's README: the held-out parts' runs and total times
  for (const p of parts.filter((x) => x.id !== "attack")) {
    ctx.quote(`| ${p.name} | ${int(p.runs)} | ${ROBUST_SYSTEMS.map((s) => one(p.cells[s.id].time)).join(" | ")} |`, ROBUST_README);
  }
  // the paper's figure data: every count
  const text = ctx.readPaper(ROBUST_SHARES);
  if (text) {
    const rows = csv(text);
    const ours = { initial: "gendb_before", robust: "gendb_after" };
    for (const p of parts) {
      const mine = rows.filter((x) => x.databases === PART_NAMES[p.id][1]);
      ctx.check(mine.length === 3, `${p.id}: three systems in the paper's figure data`);
      for (const [id, n] of Object.entries(p.values)) {
        const row = id === "bespoke" ? mine.find((x) => !Object.values(ours).includes(x.system)) : mine.find((x) => x.system === ours[id]);
        ctx.check(row && Number(row.measurements) === p.runs && Number(row.faster_than_duckdb) === n, `${p.id} ${id}: ${n} of ${p.runs} runs faster than DuckDB, as the paper's figure data`);
      }
    }
  }
  // the paper's sentences on the figure
  const at = (id) => parts.find((p) => p.id === id);
  const share = (p, id) => Math.round((100 * p.values[id]) / p.runs);
  const heldout = parts.filter((p) => p.id !== "attack");
  const range = (ps, id) => { const xs = ps.map((p) => share(p, id)); return `${Math.min(...xs)}\\% to ${Math.max(...xs)}\\%`; };
  ctx.check(at("jcch").values.bespoke === 0 && at("attack").values.bespoke === 0, "Bespoke OLAP: no run faster than DuckDB on JCC-H and the attack databases");
  ctx.quotePaper(`Its specialized code is therefore faster than DuckDB for ${share(at("drift"), "bespoke")}\\% of the runs under systematic drift and for no run on JCC-H and on the attack databases.`, EVAL);
  ctx.quotePaper(`it is faster than DuckDB for only ${share(at("attack"), "initial")}\\% of the runs on the attack databases and for ${range(heldout, "initial")} of the runs on the held-out databases`, EVAL);
  ctx.quotePaper(`The robust code is faster than DuckDB for ${range(parts, "robust")} of the runs.`, EVAL);
  ctx.quotePaper(`Bespoke OLAP's generated engine rejects the data of all ${r.databases.attack} attack databases and of 19 of the ${r.databases.heldout} held-out databases, and its router then answers the queries through DuckDB.`, EVAL);
  return {
    title: c({ text: "Runs faster than DuckDB", paper: ["figures/generalization-figure.tex", "Percentage of runs in which the specialized code is faster than DuckDB."] }),
    note: c({ text: "Bespoke OLAP: a run answered by its DuckDB fallback does not count.", paper: ["figures/generalization-figure.tex", "DuckDB fallbacks do not count."] }),
    series: [
      { id: "bespoke", name: c({ text: "Bespoke OLAP", paper: [EVAL, "For unverified synthesis, we use Bespoke OLAP"] }) },
      { id: "initial", name: "GenDB-V initial" },
      { id: "robust", name: "GenDB-V robust" },
    ],
    parts: parts.map((p) => ({
      id: p.id, name: p.name, runsText: `${int(p.runs)} runs`,
      values: Object.fromEntries(Object.entries(p.values).map(([id, n]) => [id, { share: Number((n / p.runs).toFixed(6)), text: pct(n, p.runs) }])),
    })),
  };
}

function robust(ctx) {
  const c = ctx.claim;
  // the paper shows the robustness table and figure
  ctx.quotePaper("\\input{figures/eval-robustness-table}", EVAL);
  ctx.quotePaper("\\input{figures/generalization-figure}", EVAL);
  ctx.quotePaper("DuckDB fallbacks do not count.", "figures/generalization-figure.tex");
  const r = robustResults(ctx);
  const { others, ...table } = robustTable(ctx, r);
  // the section's line: two sentences, each with its source
  ctx.quotePaper("Our main setting synthesizes robust query code over fixed plain column arrays.", INTRO);
  ctx.quotePaper("In robust code synthesis, agents therefore construct valid databases and parameter bindings that expose weaknesses of the code, and revise the code and the proofs to remove them.", INTRO);
  return {
    short: c({ text: "Robust code", paper: [EVAL, "the code after this step the \\emph{robust} code"], repo: [README, "**Robust query code over plain arrays.**"] }),
    shortLine: c({ text: "Verified code that stays fast when the data changes", paper: [INTRO, "the robust code remains the fastest system in total time"], repo: [ROBUST_README, "so that the code stays fast on them"] }),
    title: c({ text: "Robust code over plain-array storage", paper: [INTRO, "robust query code over fixed plain column arrays"], repo: [ROBUST_README, "# TPC-H: robust code over plain-array storage"] }),
    line: c({ text: "Agents build databases that expose weaknesses of their code, then revise the code and the proofs.", paper: [INTRO, "agents therefore construct valid databases and parameter bindings that expose weaknesses of the code, and revise the code and the proofs to remove them"], repo: [ROBUST_README, "The robust code reads the same plain-array storages as the"] }),
    headline: robustGiven(ctx, r),
    system: c({ text: "Plain-array storage", repo: ["results/tpch-sf100/gendb-v-plain-array-storage/README.md", "Every column of every table is a plain typed array in the original row order"], paper: [EVAL, "agents synthesize query code over fixed, plain typed columns in the original row order"] }),
    caption: c({ text: "Geometric-mean speedup over all queries and thread counts", paper: [EVAL, "template--thread combinations and Umbra on"], repo: [README, "(geometric mean)"] }),
    others,
    table,
    shares: robustShares(ctx, r),
  };
}

/* ---------------------------------------------------------------- joint storage and query optimization */

/** Per template and worker count: the mean over bindings of every system, from the results' times.json. */
function workloadMeans(ctx, w) {
  const runs = Object.fromEntries(SYSTEMS.map((s) => [s.key, ctx.readJson(`${w.dir}/${s.dir}/times.json`)]));
  const base = ctx.readJson(`${w.dir}/duckdb-umbra-baselines/times.json`);
  const names = Object.keys(base).sort((a, b) => qnum(a) - qnum(b));
  for (const s of SYSTEMS) ctx.check(Object.keys(runs[s.key]).sort().join() === [...names].sort().join(), `${w.name}: ${s.dir} and the baselines have the same templates`);
  return names.map((q) => {
    const bindings = Object.keys(base[q]).sort();
    for (const s of SYSTEMS) ctx.check(Object.keys(runs[s.key][q]).sort().join() === bindings.join(), `${w.name} ${q}: ${s.dir} has the baselines' bindings`);
    const avg = (f) => bindings.reduce((sum, v) => sum + f(v), 0) / bindings.length;
    const ms = {};
    for (const t of THREADS) {
      ms[t] = {};
      for (const s of SYSTEMS) ms[t][s.key] = avg((v) => runs[s.key][q][v][t].gendb_ms);
      for (const b of BASELINES) ms[t][b.key] = avg((v) => base[q][v][t][b.field]);
      ctx.check(Object.values(ms[t]).every((x) => Number.isFinite(x) && x > 0), `${w.name} ${q} ${t}: positive times`);
    }
    return { name: q, id: `Q${qnum(q)}`, bindings: bindings.length, ms };
  });
}

/** With --paper: every per-template mean equals the paper's figure data (template-visible-mean.csv). */
function againstFigureData(ctx, w, queries) {
  const text = ctx.readPaper(MEANS);
  if (!text) return;
  const rows = csv(text).filter((r) => r.workload === w.paperName);
  ctx.check(rows.length === queries.length * THREADS.length, `${w.name}: the paper's figure data has ${rows.length} template-thread rows, the results ${queries.length * THREADS.length}`);
  for (const q of queries) for (const t of THREADS) {
    const r = rows.find((x) => x.template === q.name && x.threads === t);
    const ok = r && Number(r.bindings) === q.bindings && SERIES.every((c) => same(Number(r[c.csv]), q.ms[t][c.key]));
    ctx.check(ok, `${w.name} ${q.name} ${t}: the per-template means equal the paper's figure data`);
  }
}

/** Totals (s) per worker count and system: checked against the results README and, with --paper, the totals data. */
function totals(ctx, w, queries) {
  const sum = {};
  for (const t of THREADS) {
    sum[t] = {};
    for (const { key } of SERIES) sum[t][key] = queries.reduce((s, q) => s + q.ms[t][key], 0) / 1000;
  }
  // the results README: TPC-H states the sum of all medians (3 bindings per template), SEC-EDGAR the sum of the means
  const cols = SERIES.map(({ key }) => THREADS.map((t) => (w.id === "tpch" ? 3 * sum[t][key] : sum[t][key]).toFixed(3)).join(" / "));
  const row = w.id === "tpch" ? "Sum of medians, all 3 bindings, 1 / 32 / 64 workers (s)" : "Total, 1 / 32 / 64 workers (s)";
  if (w.id === "tpch") ctx.check(queries.every((q) => q.bindings === 3), "TPC-H: every template has 3 bindings");
  ctx.quote(`| ${row} | ${cols.join(" | ")} |`, `${w.dir}/README.md`);
  // the paper's runtime table and the totals data
  THREADS.forEach((t, i) => {
    const s = sum[t];
    ctx.quotePaper(`${i ? "" : w.tableName} & ${t} & ${s.duckdb.toFixed(3)} & ${s.umbra.toFixed(3)} & ${s.plain.toFixed(3)} & \\textbf{${s.agent.toFixed(3)}} \\\\`, TABLE);
  });
  const text = ctx.readPaper(TOTALS);
  if (text) {
    const rows = csv(text).filter((r) => r.workload === w.paperName);
    for (const t of THREADS) for (const { key, total } of SERIES) {
      const r = rows.find((x) => x.threads === t && x.system === total);
      ctx.check(r && same(Number(r.total_ms) / 1000, sum[t][key]), `${w.name} ${t} ${total}: the total equals the paper's totals data`);
    }
  }
  return sum;
}

/** Speedups of every template and worker count: baseline time / GenDB-V time. */
const ratios = (queries, system, baseline) => queries.flatMap((q) => THREADS.map((t) => q.ms[t][baseline] / q.ms[t][system]));

function templates(ctx) {
  const c = ctx.claim;
  const all = WORKLOADS.map((w) => {
    const queries = workloadMeans(ctx, w);
    againstFigureData(ctx, w, queries);
    const sum = totals(ctx, w, queries);
    const headline = BASELINES.map((b, i) => {
      const text = geomean(ratios(queries, "agent", b.key)).toFixed(1);
      ctx.check(text === w.stated[i], `${w.name} over ${b.name}: geometric-mean speedup ${text}, the paper states ${w.stated[i]}`);
      return { baseline: b.name, text };
    });
    return { w, queries, sum, headline };
  });

  // the paper's statements on these results, built from the computed values
  const [tpch, sec] = all;
  const hs = all.map((x) => x.headline.map((s) => s.text));
  const further = (x) => geomean(ratios(x.queries, "agent", "plain")).toFixed(1);
  const n = (x) => x.queries.length * THREADS.length;
  ctx.quotePaper(`The geometric-mean speedups across templates and thread counts are $${hs[0][0]}\\times$ over DuckDB and $${hs[0][1]}\\times$ over Umbra, a further $${further(tpch)}\\times$ over the initial plain-array code.`, EVAL);
  ctx.quotePaper(`With joint optimization, the code outperforms both baselines on all ${n(sec)} combinations, with geometric-mean speedups of $${hs[1][0]}\\times$ and $${hs[1][1]}\\times$, a further $${further(sec)}\\times$ over plain arrays.`, EVAL);
  const range = (xs) => `${Math.min(...xs).toFixed(1)}--${Math.max(...xs).toFixed(1)}`;
  ctx.quotePaper(`Joint storage and query optimization raises the speedups to ${range(hs.flat().map(Number))}$\\times$ on both benchmarks`, ABSTRACT);
  ctx.quotePaper(`the speedups grow to ${range(hs.flat().map(Number))}$\\times$ over DuckDB and Umbra across the two benchmarks`, INTRO);
  ctx.check(all.every((x) => BASELINES.every((b) => ratios(x.queries, "agent", b.key).every((r) => r > 1))), "agent-designed storage is faster than both baselines for every template and worker count");
  ctx.quotePaper("With joint optimization, GenDB-V outperforms both baselines on every TPC-H template at all three thread counts.", EVAL);
  // plain arrays on SEC-EDGAR
  const wins = (x, b) => ratios(x.queries, "plain", b).filter((r) => r > 1).length;
  const of = (x, b) => (wins(x, b) === n(x) ? `all ${n(x)}` : `${wins(x, b)} of ${n(x)}`);
  const plainSec = BASELINES.map((b) => geomean(ratios(sec.queries, "plain", b.key)).toFixed(2));
  ctx.quotePaper(`Over plain arrays, the code outperforms DuckDB on ${of(sec, "duckdb")} template--thread combinations and Umbra on ${of(sec, "umbra")}, with geometric-mean speedups of $${plainSec[0]}\\times$ and $${plainSec[1]}\\times$.`, EVAL);
  // the TPC-H totals at 32 threads
  const s32 = tpch.sum["32"], sec32 = (x) => (x >= 1 ? x.toFixed(1) : x.toFixed(2));
  ctx.quotePaper(`At 32 threads, the total TPC-H workload time is ${sec32(s32.duckdb)}\\,s for DuckDB, ${sec32(s32.umbra)}\\,s for Umbra, ${sec32(s32.plain)}\\,s for the initial plain-array code, and ${sec32(s32.agent)}\\,s with joint optimization.`, EVAL);
  // the case study of Q2 (the page shows the same values in its per-query view)
  const q2 = tpch.queries.find((q) => q.id === "Q2").ms["1"];
  ctx.quotePaper(`The implementation takes ${q2.agent.toFixed(2)}\\,ms, compared with ${q2.plain.toFixed(0)}\\,ms for the initial plain-array implementation.`, EVAL);
  ctx.quotePaper("On the given databases, we measure at 1, 32, and 64 threads.", EVAL);
  ctx.quotePaper("We average each template's time across its three bindings", EVAL);

  return {
    title: c({ text: "Joint storage and query optimization", paper: [EVAL, "\\noindent\\textbf{Joint storage and query optimization.}"], repo: [README, "**Joint storage and query optimization.**"] }),
    line: c({ text: "Agents design the storage and the query code together.", paper: [EVAL, "agents co-design physical storage layouts and query code"], repo: [README, "The agents also design the storage, for the given database"] }),
    caption: c({ text: "Geometric-mean speedup over all queries and thread counts", paper: [EVAL, "The geometric-mean speedups across templates and thread counts are"] }),
    totalsTitle: c({ text: "Total time", paper: [EVAL, "the total TPC-H workload time is"] }),
    queriesTitle: c({ text: "Speedup per query", paper: [EVAL, "we report total workload time and geometric-mean speedups across templates"] }),
    systems: {
      agent: c({ text: "Agent-designed storage", repo: ["results/tpch-sf100/gendb-v-agent-designed-storage/README.md", "A workload agent designed the shared storage."], paper: [EVAL, "agents co-design physical storage layouts and query code"] }),
      plain: c({ text: "Plain arrays (initial)", repo: ["results/tpch-sf100/gendb-v-plain-array-storage/README.md", "Every column of every table is a plain typed array in the original row order"], paper: [EVAL, "the initial plain-array code"] }),
    },
    baselines: BASELINES.map((b) => b.name),
    threads: THREADS,
    workloads: all.map(({ w, queries, sum, headline }) => ({
      id: w.id, name: w.name, scale: w.scale, headline,
      totals: Object.fromEntries(THREADS.map((t) => [t, Object.fromEntries(Object.entries(sum[t]).map(([k, s]) => [k, { s: Number(s.toFixed(6)), text: seconds(s) }]))])),
      queries: queries.map((q) => ({ id: q.id, ms: Object.fromEntries(THREADS.map((t) => [t, Object.fromEntries(Object.entries(q.ms[t]).map(([k, v]) => [k, ms6(v)]))])) })),
    })),
  };
}

/* ---------------------------------------------------------------- engine */

/** A workload's baselines at binding v0: per baseline and worker count, the sum over its templates (s). */
function v0Baselines(ctx, w) {
  const base = ctx.readJson(`${w.dir}/duckdb-umbra-baselines/times.json`);
  ctx.check(Object.values(base).every((q) => q.v0), `${w.name}: every template has binding v0`);
  const out = {};
  for (const b of BASELINES) {
    out[b.name] = {};
    for (const t of THREADS) out[b.name][t] = Number((Object.values(base).reduce((s, q) => s + q.v0[t][b.field], 0) / 1000).toFixed(3));
  }
  return { out, base };
}

/** The engine's baselines: the TPC-H sums at binding v0, which the results README states. */
function engineBaselines(ctx) {
  const { out, base } = v0Baselines(ctx, WORKLOADS[0]);
  ctx.check(Object.keys(base).length === 22, "TPC-H: 22 templates");
  const cols = BASELINES.map((b) => THREADS.map((t) => out[b.name][t].toFixed(3)).join(" / "));
  ctx.quote(`| ${cols.join(" | ")} |`, "results/tpch-sf100/README.md");
  return out;
}

/** With --paper: the versions above equal the paper's figure data. */
function engineAgainstPaper(ctx, base) {
  const timeline = ctx.readPaper(TIMELINE), progress = ctx.readPaper(PROGRESS);
  if (!timeline || !progress) return;
  const rows = csv(timeline);
  for (const b of BASELINES) {
    const r = rows.find((x) => x.run === b.name && x.version === "baseline");
    ctx.check(r && THREADS.every((t) => Number(r[`t${t}_s`]) === base[b.name][t]), `engine: the ${b.name} totals equal the paper's engine-timeline.csv`);
  }
  const run = rows.filter((r) => r.run === "coopt");
  const prog = csv(progress);
  for (const e of ENGINE) {
    const name = `v${String(e.v).padStart(3, "0")}`;
    const r = run.find((x) => x.version === name || x.version === `${name}-move`);
    const p = prog.find((x) => x.version === name);
    ctx.check(p, `engine v${e.v}: in the paper's engine-progress.csv`);
    if (e.t1 === undefined) {
      ctx.check(p && !p.sf100_t1_s, `engine v${e.v}: no SF100 total in engine-progress.csv (incomplete)`);
      if (r) ctx.check(ENGINE_THREADS.some((t) => Number(r[`finished${t}`]) < 22), `engine v${e.v}: unfinished templates in engine-timeline.csv`);
      continue;
    }
    ctx.check(r && ENGINE_THREADS.every((t) => Number(r[`t${t}_s`]) === e[`t${t}`] && r[`finished${t}`] === "22"), `engine v${e.v}: the totals equal the paper's engine-timeline.csv`);
    ctx.check(p && ENGINE_THREADS.every((t) => as(Number(p[`sf100_t${t}_s`]), String(e[`t${t}`])) === String(e[`t${t}`]) && p[`sf100_finished${t}`] === "22"), `engine v${e.v}: the totals agree with the paper's engine-progress.csv`);
  }
  ctx.check(run.length === ENGINE.length - 1, `engine: the paper's run has ${run.length} rows, the page ${ENGINE.length - 1} (version 0 has no SF100 row)`);
  ctx.check(prog.find((x) => x.version === "v000")?.sf1_finished1 === "2", "engine v0: 2 of 22 templates finish at SF1");
}

/** Every kept time equals the latest engine's times.json in this repository (TPC-H, binding v0), and its DuckDB and Umbra
 * times there are this repository's baselines. */
function latestAgainstFolder(ctx, base) {
  const times = ctx.readJson(`${LATEST_DIR}/times.json`)["tpch-sf100"];
  ctx.check(times && Object.keys(times).sort().join() === Object.keys(LATEST).sort().join(), `latest: ${LATEST_DIR}/times.json has the kept TPC-H templates`);
  for (const [q, ns] of Object.entries(LATEST)) THREADS.forEach((t, i) => {
    const cell = times?.[q]?.v0?.[t];
    ctx.check(cell && Math.round(cell.gendb_ms * 1e6) === ns[i] && BASELINES.every((b) => cell[b.field] === base[q].v0[t][b.field]), `latest TPC-H ${q} ${t}: the time equals ${LATEST_DIR}/times.json`);
  });
}

/** With --engine-records: every kept time equals the latest engine's TPC-H final evaluation (score.json: binding v0, every
 * cell finished), whose baselines are this repository's (the faster of DuckDB and Umbra per template and worker count). */
function latestAgainstRecords(ctx, base) {
  if (!ENGINE_RECORDS) return;
  const score = JSON.parse(fs.readFileSync(path.join(ENGINE_RECORDS, "score.json"), "utf8"));
  ctx.check(score.binding === "v0", "latest: the records are at binding v0");
  const cells = score.cells.filter((x) => x.template in LATEST);
  ctx.check(cells.length === Object.keys(LATEST).length * THREADS.length, `latest: ${cells.length} records for the kept templates`);
  for (const [q, times] of Object.entries(LATEST)) THREADS.forEach((t, i) => {
    const r = cells.find((x) => x.template === q && String(x.workers) === t);
    const faster = Math.round(Math.min(...BASELINES.map((b) => base[q].v0[t][b.field])) * 1e6);
    ctx.check(r && r.status.status === "finished" && r.time_ns === times[i] && r.faster_baseline_ns === faster, `latest TPC-H ${q} ${t}: the time equals the records`);
  });
}

/** The latest engine's speedups in total time on both workloads (its times.json), against the ranges the paper states. */
function latestRanges(ctx) {
  const times = ctx.readJson(`${LATEST_DIR}/times.json`);
  const ranges = [["tpch-sf100", "TPC-H SF100"], ["sec-edgar-sf3", "SEC-EDGAR SF3"]].map(([key, name]) => {
    const w = times[key];
    const total = (field, t) => Object.values(w).reduce((s, q) => s + q.v0[t][field], 0);
    const x = Object.fromEntries(BASELINES.map((b) => [b.name, THREADS.map((t) => (total(b.field, t) / total("gendb_ms", t)).toFixed(2))]));
    ctx.quote(`| ${name} | ${BASELINES.map((b) => x[b.name].join(" / ")).join(" | ")} |`, `${LATEST_DIR}/README.md`);
    const lohi = (xs) => [xs.reduce((a, b) => (Number(b) < Number(a) ? b : a)), xs.reduce((a, b) => (Number(b) > Number(a) ? b : a))];
    return { name, DuckDB: lohi(x.DuckDB), Umbra: lohi(x.Umbra), all: [...x.DuckDB, ...x.Umbra] };
  });
  const [t, s] = ranges;
  ctx.quotePaper(`the engine is $${t.DuckDB[0]}$--$${t.DuckDB[1]}\\times$ faster than DuckDB and $${t.Umbra[0]}$--$${t.Umbra[1]}\\times$ faster than Umbra on TPC-H SF100, and $${s.DuckDB[0]}$--$${s.DuckDB[1]}\\times$ and $${s.Umbra[0]}$--$${s.Umbra[1]}\\times$ faster on SEC-EDGAR SF3`, EVAL);
  const all = ranges.flatMap((r) => r.all);
  const lo = all.reduce((a, b) => (Number(b) < Number(a) ? b : a)), hi = all.reduce((a, b) => (Number(b) > Number(a) ? b : a));
  ctx.quotePaper(`a verified general-purpose engine outperforms both systems by ${lo}--${hi}$\\times$`, ABSTRACT);
  ctx.quotePaper(`into an engine that outperforms DuckDB and Umbra by ${lo}--${hi}$\\times$ in total workload time`, INTRO);
  ctx.quote(`One verified engine serves both benchmarks and is **${lo}–${hi}×** faster than DuckDB and Umbra in total workload time`, README);
}

/**
 * The latest engine, the timeline's last point and the panels' headline: its TPC-H total time and its speedups over
 * DuckDB and Umbra at 1 and 64 workers, and the note beside it with its folder.
 */
function latest(ctx) {
  const { out, base } = v0Baselines(ctx, WORKLOADS[0]);
  ctx.check(Object.keys(LATEST).sort().join() === Object.keys(base).sort().join(), "latest: every TPC-H template of the results");
  latestAgainstFolder(ctx, base);
  latestAgainstRecords(ctx, base);
  latestRanges(ctx);
  const s = {}, text = {}, speedups = {}, totals = [], ratios = {};
  THREADS.forEach((t, i) => {
    const total = Object.values(LATEST).reduce((sum, times) => sum + times[i], 0) / 1e9;
    totals.push(total);
    ctx.check(as(total, LATEST_STATED.time[i]) === LATEST_STATED.time[i], `latest at ${t} workers: ${as(total, LATEST_STATED.time[i])} s, stated ${LATEST_STATED.time[i]} s`);
    const xs = BASELINES.map((b) => {
      const x = (out[b.name][t] / total).toFixed(2);
      ctx.check(x === LATEST_STATED[b.name][i], `latest over ${b.name} at ${t} workers: ${x}, stated ${LATEST_STATED[b.name][i]}`);
      (ratios[b.name] ||= []).push(x);
      return { baseline: b.name, text: x };
    });
    if (ENGINE_THREADS.includes(t)) { s[t] = Number(total.toFixed(6)); text[t] = engineSeconds(total); speedups[t] = xs; }
  });
  // the folder's README states the same totals and speedups
  const readme = `${LATEST_DIR}/README.md`;
  const three = (xs) => xs.map((x) => x.toFixed(3)).join(" / ");
  ctx.quote(`| TPC-H SF100, 22 templates | ${three(totals)} | ${BASELINES.map((b) => three(THREADS.map((t) => out[b.name][t]))).join(" | ")} |`, readme);
  ctx.quote(`| TPC-H SF100 | ${BASELINES.map((b) => ratios[b.name].join(" / ")).join(" | ")} |`, readme);
  return { label: "Latest", note: LATEST_NOTE, folder: LATEST_DIR, s, text, speedups };
}

/** The section's line; each part of it has a source. */
function engineLine(ctx) {
  ctx.quote("An AI agent writes Rust code and its proofs.", README);
  ctx.quote("a version is accepted only when it is faster in total on the workloads it is tuned for", "GUIDE.md");
  ctx.quotePaper("formally verified for correctness", ABSTRACT);
  return ctx.claim({ text: "One formally verified general-purpose engine in Rust, for every schema, optimized for TPC-H:",
    repo: ["GUIDE.md", "one verified engine that answers every supported query over the schema"],
    paper: [INTRO, "One verified general-purpose engine serves both benchmarks and accepts any well-typed query within SQLSpec's supported fragment"] });
}

function engine(ctx) {
  const c = ctx.claim;
  const base = engineBaselines(ctx);
  engineAgainstPaper(ctx, base);
  ctx.check(ENGINE.every((e, i) => e.v === i), "engine: versions 0 to 16 in order");
  const done = ENGINE.filter((e) => e.t1 !== undefined);
  const first = done[0];
  ctx.check(first.v === 2 && first.t1 < base.DuckDB["1"], "engine: version 2 is the first complete one and is faster than DuckDB at 1 worker");
  ctx.quotePaper("Agents developed the engine iteratively from the verified reference interpreter, which completes only 2 of 22 TPC-H queries within 60\\,s at SF1.", EVAL);
  // the panels' headline: the latest engine
  const { speedups, ...newest } = latest(ctx);
  const panels = ENGINE_THREADS.map((t) => ({ threads: t, label: newest.label, time: newest.text[t], speedups: speedups[t] }));
  return {
    title: c({ text: "General-purpose engine", paper: [EVAL, "\\subsection{Verified General-Purpose Engine Synthesis}"], repo: [README, "**General-purpose engine.**"] }),
    line: engineLine(ctx),
    workload: "TPC-H SF100",
    incomplete: c({ text: "Incomplete", paper: [EVAL, "which completes only 2 of 22 TPC-H queries within 60\\,s at SF1"] }),
    baselines: BASELINES.map((b) => ({ name: b.name, s: Object.fromEntries(ENGINE_THREADS.map((t) => [t, base[b.name][t]])) })),
    versions: ENGINE.map((e) => (e.t1 === undefined ? { v: e.v } : { v: e.v, s: { 1: e.t1, 64: e.t64 }, text: { 1: engineSeconds(e.t1), 64: engineSeconds(e.t64) } })),
    panels,
    latest: newest,
  };
}

export default function build(ctx) {
  const c = ctx.claim;
  const { short, shortLine, ...r } = robust(ctx);
  const t = templates(ctx);
  const e = engine(ctx);
  // the lead's repository sources: every cell of both workloads is faster than the faster baseline
  ctx.quote("| Cells faster than the faster baseline | 48/48 |", "results/sec-edgar-sf3/README.md");
  return {
    title: "Performance",
    lead: c({ text: "Verified code, faster than DuckDB and Umbra.", paper: [ABSTRACT, "the robust verified code is 5.69$\\times$ faster than DuckDB and 2.22$\\times$ faster than Umbra"], repo: ["results/tpch-sf100/README.md", "| Cells faster than the faster baseline | 198/198 |"] }),
    // the three results in the paper's order; the page's sections follow this order
    jump: [
      { id: "robust", title: short, line: shortLine },
      { id: "templates", title: t.title, line: c({ text: "Storage and query code designed together", paper: [EVAL, "agents co-design physical storage layouts and query code"] }) },
      { id: "engine", title: e.title, line: c({ text: "One verified engine for every supported query", repo: [README, "One verified engine answers every supported query over a schema"], paper: [INTRO, "accepts any well-typed query within SQLSpec's supported fragment"] }) },
    ],
    robust: r,
    templates: t,
    engine: e,
  };
}
