// Home page data: the title, and the two story rows (speed, correctness), each a problem and GenDB-V's answer.
//
// Speed: the geometric-mean speedups of the robust TPC-H code on the given database (TPC-H SF100), computed from this
// repository's results (build/robust.mjs: per template and thread count, the summed times over the bindings; their
// geometric mean), and two notes: the robust code has the lowest total time on the attack and the held-out databases;
// joint storage and query optimization gives the range of the speedups of agent-designed storage, recomputed with the
// paper's method (per template and worker count, the mean time over the template's bindings; the geometric mean of
// baseline/GenDB-V over every template and worker count; with --paper the means must equal the paper's figure data).
// Correctness: the verified guarantees, and two examples of wrong answers in mature systems (Umbra 26.08 from the
// paper's experiments; the SQLancer++ study the paper cites). The values must round to those the paper states; the
// repository README states the same values and the story sentences; GUIDE.md states the claim.
import { csv, geomean } from "../lib.mjs";
import { robustResults } from "../robust.mjs";

const THREADS = ["1", "32", "64"];
const BASELINES = [{ id: "duckdb", key: "duckdb_ms", name: "DuckDB", csv: "DuckDB_ms" }, { id: "umbra", key: "umbra_ms", name: "Umbra", csv: "Umbra_ms" }];
const WORKLOADS = [
  { name: "TPC-H", dir: "results/tpch-sf100", paperName: "TPC-H SF100", stated: ["51.6", "22.0"] },
  { name: "SEC-EDGAR", dir: "results/sec-edgar-sf3", paperName: "SEC-EDGAR SF3", stated: ["61.3", "28.3"] },
];
const ABSTRACT = "sections/00-abstract.tex", INTRO = "sections/01-introduction.tex", EVAL = "sections/06-evaluation.tex";
const README = "README.md", GUIDE = "GUIDE.md";
/** The notebook that reproduces Umbra 26.08's wrong result (the paper's footnote). */
const UMBRA_NOTEBOOK = "https://colab.research.google.com/drive/1sGJOLsFNXI859cYUT_wS5eb-oYDqpPp7";

/** Per template and worker count: the mean over bindings of GenDB-V (agent-designed storage) and each baseline. */
function means(ctx, w) {
  const g = ctx.readJson(`${w.dir}/gendb-v-agent-designed-storage/times.json`);
  const b = ctx.readJson(`${w.dir}/duckdb-umbra-baselines/times.json`);
  const rows = [];
  ctx.check(Object.keys(g).sort().join() === Object.keys(b).sort().join(), `${w.name}: GenDB-V and baselines have the same templates`);
  for (const q of Object.keys(g).sort()) {
    const bindings = Object.keys(g[q]).sort();
    ctx.check(bindings.join() === Object.keys(b[q] || {}).sort().join(), `${w.name} ${q}: same bindings`);
    for (const t of THREADS) {
      const avg = (f) => bindings.reduce((s, v) => s + f(v), 0) / bindings.length;
      const gendb = avg((v) => g[q][v][t].gendb_ms);
      const base = BASELINES.map((x) => avg((v) => b[q][v][t][x.key]));
      ctx.check([gendb, ...base].every((x) => Number.isFinite(x) && x > 0), `${w.name} ${q} ${t}: positive times`);
      rows.push({ template: q, threads: t, bindings: bindings.length, gendb, base });
    }
  }
  return rows;
}

/** The paper's figure data (template-visible-mean.csv) must hold the same per-template means. */
function againstPaperData(ctx, w, rows) {
  const text = ctx.readPaper("figures/data/template-visible-mean.csv");
  if (!text) return;
  const paper = csv(text).filter((r) => r.workload === w.paperName);
  const same = (a, b) => Math.abs(a - b) <= 1e-6 * Math.max(1, Math.abs(b));
  ctx.quotePaper(w.paperName, "figures/data/template-visible-mean.csv");
  ctx.check(paper.length === rows.length, `${w.name}: the paper's data has ${paper.length} template-thread rows, the results ${rows.length}`);
  for (const r of rows) {
    const p = paper.find((x) => x.template === r.template && x.threads === r.threads);
    const ok = p && Number(p.bindings) === r.bindings && same(Number(p.GenDB_ms), r.gendb) && BASELINES.every((x, i) => same(Number(p[x.csv]), r.base[i]));
    ctx.check(ok, `${w.name} ${r.template} ${r.threads}: the per-template means equal the paper's figure data`);
  }
}

/** Joint storage and query optimization: the speedups of agent-designed storage per workload and baseline. */
function joint(ctx) {
  const workloads = WORKLOADS.map((w) => {
    const rows = means(ctx, w);
    againstPaperData(ctx, w, rows);
    const speedups = BASELINES.map((x, i) => {
      const text = geomean(rows.map((r) => r.base[i] / r.gendb)).toFixed(1);
      ctx.check(text === w.stated[i], `${w.name} over ${x.name}: geometric-mean speedup ${text}, the paper states ${w.stated[i]}`);
      return text;
    });
    const templates = new Set(rows.map((r) => r.template)).size;
    // the README shows the same speedups
    ctx.quote(`| ${w.name}, ${templates} queries | ${speedups.map((s) => `**${s}×**`).join(" | ")} |`, README);
    return { speedups };
  });
  const all = workloads.flatMap((w) => w.speedups);
  const lo = all.reduce((a, b) => (Number(b) < Number(a) ? b : a)), hi = all.reduce((a, b) => (Number(b) > Number(a) ? b : a));
  ctx.quotePaper(`The geometric-mean speedups across templates and thread counts are $${all[0]}\\times$ over DuckDB and $${all[1]}\\times$ over Umbra`, EVAL);
  ctx.quotePaper(`with geometric-mean speedups of $${all[2]}\\times$ and $${all[3]}\\times$`, EVAL);
  ctx.quotePaper(`Joint storage and query optimization raises the speedups to ${lo}--${hi}$\\times$ on both benchmarks`, ABSTRACT);
  return { lo, hi };
}

function speed(ctx) {
  const r = robustResults(ctx);
  const speedups = BASELINES.map((b) => ({ baseline: b.name, value: Number(r.given.speedups[b.id].value.toFixed(4)), text: r.given.speedups[b.id].value.toFixed(2) }));
  const [d, u] = speedups.map((s) => s.text);
  ctx.quotePaper(`On TPC-H SF100, the robust verified code is ${d}$\\times$ faster than DuckDB and ${u}$\\times$ faster than Umbra`, ABSTRACT);
  ctx.quotePaper(`with geometric-mean speedups of $${d}\\times$ and $${u}\\times$`, EVAL);
  ctx.quote(`On TPC-H SF100, the robust verified code is **${d}×** faster than DuckDB and **${u}×** faster than Umbra`, README);
  // the robust code has the lowest total time of the four systems on the attack and the held-out databases
  const lowest = ["attack", "heldout"].every((id) => {
    const cells = r.groups.find((g) => g.id === id).cells;
    return Object.values(cells).every((c) => cells.robust.time <= c.time);
  });
  ctx.check(lowest, "the robust code has the lowest total time on the attack and on the held-out databases");
  const j = joint(ctx);
  return {
    problem: ctx.claim({ text: "Databases are rebuilt again and again for new workloads and new hardware.", paper: [ABSTRACT, "we repeatedly redesign and rebuild database systems"], repo: [README, "Databases are rebuilt again and again for new workloads and new hardware."] }),
    answer: ctx.claim({ text: "GenDB-V synthesizes a fast engine for your workload and hardware.", paper: [ABSTRACT, "enables AI agents to synthesize database engines specialized to hardware and workloads for performance"], repo: [README, "GenDB-V synthesizes a fast engine for your workload and hardware."] }),
    label: ctx.claim({ text: "Robust code", paper: [ABSTRACT, "the robust verified code"], repo: [README, "**Robust query code over plain arrays.**"] }),
    baselines: BASELINES.map((x) => x.name),
    workloads: [{ name: "TPC-H SF100", templates: r.given.templates, speedups }],
    notes: [
      { icon: "check", text: ctx.claim({ text: "Also the fastest system on attack and held-out databases", paper: [ABSTRACT, "it remains the fastest system on attack databases built by the agents and on held-out databases built independently"], repo: [README, "It remains the fastest system in total time on 86 attack databases built by the agents and on 29 held-out databases built independently."] }) },
      { icon: "hard-drive", text: ctx.claim({ text: `${j.lo}–${j.hi}× with joint storage and query optimization`, paper: [ABSTRACT, `Joint storage and query optimization raises the speedups to ${j.lo}--${j.hi}$\\times$`], repo: [README, "**Joint storage and query optimization.**"] }) },
    ],
  };
}

/** The SQLancer++ study the paper cites (gendb-v.bib, zhong2026scaling): its counts as the introduction states them. */
const SQLANCER = { key: "zhong2026scaling", doi: "10.1145/3779212.3790215", bugs: 196, systems: 18, logic: 140 };

/** Two examples of wrong answers in mature systems: Umbra 26.08 (the paper's experiments) and the SQLancer++ study. */
function examples(ctx) {
  // Umbra 26.08: the version the `latest` tag of its Docker image points to (the paper's footnote), and its wrong result
  ctx.quotePaper("the \\texttt{latest} tag of Umbra's Docker image points to it at the time of writing", INTRO);
  ctx.quotePaper(UMBRA_NOTEBOOK, INTRO);
  ctx.quote(UMBRA_NOTEBOOK, README);
  ctx.quotePaper("JCC-H also exposes a wrong result in Umbra 26.08.", EVAL);
  // SQLancer++: the introduction's counts with its citation, and the DOI of the cited entry
  const s = SQLANCER;
  ctx.quotePaper(`SQLancer++ reported ${s.bugs} bugs across ${s.systems} systems, including ${s.logic} logic bugs~\\cite{${s.key}}`, INTRO);
  const bib = ctx.readPaper("gendb-v.bib");
  if (bib) {
    const entry = bib.split(/\n(?=@)/).find((e) => new RegExp(`^@\\w+\\{${s.key},`).test(e.trim())) || "";
    ctx.check(entry.includes(`doi = {${s.doi}}`), `the paper's gendb-v.bib entry ${s.key} has DOI ${s.doi}`);
  }
  return [
    { id: "umbra", name: "Umbra 26.08", link: { href: UMBRA_NOTEBOOK, text: "Notebook" },
      text: ctx.claim({ text: "Umbra 26.08 (the `latest` tag) returns a wrong query result.", paper: [INTRO, "a wrong query result in Umbra 26.08"], repo: [README, "**Umbra 26.08** (the `latest` tag of its Docker image at the time of writing) returns a wrong query result"] }) },
    { id: "sqlancer", name: "SQLancer++", link: { href: `https://doi.org/${s.doi}`, text: "Paper" },
      text: ctx.claim({ text: `SQLancer++ reports ${s.bugs} bugs in ${s.systems} systems, ${s.logic} of them logic bugs.`, paper: [INTRO, `SQLancer++ reported ${s.bugs} bugs across ${s.systems} systems, including ${s.logic} logic bugs`] }) },
  ];
}

function correctness(ctx) {
  const props = "proving SQL correctness, data preservation, memory and arithmetic safety, race-free parallel execution, and termination";
  return {
    problem: ctx.claim({ text: "Mature systems still return wrong answers, after years of engineering and testing.", paper: [ABSTRACT, "recent studies continue to uncover wrong-answer bugs even in mature database engines, despite years of development and testing"], repo: [README, "Mature systems still return wrong answers, after years of engineering and testing."] }),
    examples: examples(ctx),
    answer: ctx.claim({ text: "GenDB-V formally verifies your engine for correctness and program safety.", paper: [ABSTRACT, "proving SQL correctness and program safety"], repo: [README, "GenDB-V formally verifies your engine for correctness and program safety."] }),
    guarantees: [
      { id: "correctness", label: ctx.claim({ text: "Correctness", paper: [INTRO, props], repo: [GUIDE, "rows that are an allowed answer of the statement's SQLSpec meaning"] }) },
      { id: "memory", label: ctx.claim({ text: "Memory safety", paper: [INTRO, props] }) },
      { id: "arithmetic", label: ctx.claim({ text: "Arithmetic safety", paper: [INTRO, props] }) },
      { id: "races", label: ctx.claim({ text: "No data races", paper: [INTRO, props] }) },
      { id: "termination", label: ctx.claim({ text: "Termination", paper: [INTRO, props], repo: [GUIDE, "The termination checks of Verus prove that every loop and every recursion ends."] }) },
    ],
  };
}

export default function build(ctx) {
  return {
    title: "GenDB-V",
    tagline: ctx.claim({ text: "AI-generated, formally verified database engines", paper: ["main.tex", "AI-Generated and Formally Verified Database Systems"], repo: [README, "AI-generated, formally verified database engines"] }),
    speed: speed(ctx),
    correctness: correctness(ctx),
  };
}
