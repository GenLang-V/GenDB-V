//! The lineitem passes. `sample_window` estimates the window rows from a strided sample of ship dates (a cost
//! decision only). Many window rows (eager): `line_pass`, one fused pass of window test and gather per 64K-row task
//! (the gathers' memory latency overlaps the ship-date stream). Few (lazy), over chunks of `scan::CHUNK` rows:
//! 1. `mask_pass`: one `MaskTask` per chunk: the window masks of its rows, their count and whether any is set;
//! 2. `filter::hit_filter`: the filter of the window rows' part keys (the map then holds only the part rows passing it);
//! 3. `gather_pass`: `GatherTask`s over chunk ranges cut at even shares of the work (window rows plus a fixed cost
//!    per chunk), so that chunks dense in window rows (a table stored in ship-date order) spread over the workers;
//!    the task totals merge in chunk order.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::bounds::*;
use crate::agent::parts::{split_at, lemma_split};
use crate::agent::scan::*;
use crate::agent::common::bits::*;
use crate::agent::common::keymap::{KeyMap, Filter, filter_wf, passes, hkey, mix_exec, fhas, fsub, fpos, psub, ppos, fmw,
    fwords, lemma_fwords, lemma_fhas_keep, lemma_fsub};

verus! {

/// The most bits of the pre-filter (512 KB: it stays in a core's L2 cache beside the streamed keys).
pub const PRE_BITS: u64 = 0x40_0000;

/// The fixed cost of a chunk in the gather cut, in window rows (scanning its 256 mask words).
pub const CHUNK_COST: u64 = 16;

// ------------------------------------------------------------------------------------------------ cuts

/// Cut points `0 = cuts[0] <= .. <= cuts[parts] = n`.
pub open spec fn cuts_ok(cuts: Seq<usize>, parts: int, n: int) -> bool {
    &&& cuts.len() == parts + 1
    &&& cuts[0] == 0
    &&& cuts[parts] == n
    &&& forall|t: int| 0 <= t < parts ==> cuts[t] <= #[trigger] cuts[t + 1]
}

/// Cuts `0..weights.len()` into `parts` ranges of about equal total weight (`weights[j] + extra` per item).
pub fn balanced_cuts(weights: &Vec<u64>, extra: u64, parts: usize) -> (cuts: Vec<usize>)
    requires 1 <= parts <= 1_000_000,
    ensures cuts_ok(cuts@, parts as int, weights@.len() as int),
{
    let n = weights.len();
    // the total, saturating
    let mut total: u64 = 0;
    let mut j: usize = 0;
    while j < n
        invariant j <= n, n == weights@.len(), total < u64::MAX,
        decreases n - j,
    {
        let x = weights[j];
        total = if total < u64::MAX - x && total + x < u64::MAX - extra { total + x + extra } else { u64::MAX - 1 };
        j = j + 1;
    }
    let share: u64 = total / (parts as u64) + 1;
    let mut cuts: Vec<usize> = Vec::new();
    cuts.push(0);
    let mut acc: u64 = 0;
    let mut goal: u64 = share;
    let mut j: usize = 0;
    let mut t: usize = 1;
    while t < parts
        invariant
            1 <= t <= parts, j <= n, n == weights@.len(), cuts@.len() == t, cuts@[0] == 0,
            forall|u: int| 0 <= u < t ==> #[trigger] cuts@[u] <= j,
            forall|u: int| 0 <= u < t - 1 ==> cuts@[u] <= #[trigger] cuts@[u + 1],
        decreases parts - t,
    {
        while j < n && acc < goal
            invariant j <= n, n == weights@.len(),
                forall|u: int| 0 <= u < t ==> #[trigger] cuts@[u] <= j,
            decreases n - j,
        {
            let x = weights[j];
            acc = if acc < u64::MAX - x && acc + x < u64::MAX - extra { acc + x + extra } else { u64::MAX - 1 };
            j = j + 1;
        }
        let ghost c0 = cuts@;
        cuts.push(j);
        proof {
            assert forall|u: int| 0 <= u < t implies #[trigger] cuts@[u] <= cuts@[u + 1] by {
                if u < t - 1 { assert(cuts@[u] == c0[u] && cuts@[u + 1] == c0[u + 1]); } else { assert(cuts@[u] == c0[u]); }
            }
        }
        goal = if goal < u64::MAX - share { goal + share } else { u64::MAX - 1 };
        t = t + 1;
    }
    let ghost c0 = cuts@;
    cuts.push(n);
    proof {
        assert forall|u: int| 0 <= u < parts implies #[trigger] cuts@[u] <= cuts@[u + 1] by {
            if u < parts - 1 { assert(cuts@[u] == c0[u] && cuts@[u + 1] == c0[u + 1]); } else { assert(cuts@[u] == c0[u]); }
        }
    }
    cuts
}

// ------------------------------------------------------------------------------------------------ the eager pass

/// About how many lineitem rows are inside the window: the window test of about 4096 rows at an even stride, scaled
/// (no proof relies on it; it only chooses the plan).
pub fn sample_window(c: &ScanCols, x: &Window, Ghost(sv): Ghost<StoresView>) -> (est: u64)
    requires scan_cols_ok(*c, sv), window_wf(*x),
{
    let nl = c.nl;
    let step: usize = if nl / 4096 > 0 { nl / 4096 } else { 1 };
    let mut hits: u64 = 0;
    let mut r: usize = 0;
    while r < nl
        invariant scan_cols_ok(*c, sv), window_wf(*x), nl == c.nl, step >= 1, hits <= r as u64, r <= nl + step,
        decreases nl + step - r,
    {
        if day_in(x, c.ship[r]) {
            hits = hits + 1;
        }
        if nl - r <= step {
            r = nl;
        } else {
            r = r + step;
        }
    }
    hits.saturating_mul(step as u64)
}

/// Rows per fused scan task.
pub const TASK_ROWS: usize = 65_536;

/// The totals of all lineitem rows in one fused pass: `ScanTask`s over even ranges of about `TASK_ROWS` rows (many
/// more than workers, so ranges dense in window rows spread over the workers), merged in range order; one worker or
/// few rows: the calling thread scans all.
pub fn line_pass(c: ScanCols, x: Window, map: Arc<KeyMap>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Acc)
    requires scan_inputs_ok(c, x, *map, sv), 1 <= workers <= MAX_WORKERS,
    ensures acc_ok(r, tot(sv, win_of(x), 0, n_l(sv) as int)),
{
    let nl = c.nl;
    let ghost w = win_of(x);
    let mut nt = nl / TASK_ROWS;
    if nt > 1_000_000 {
        nt = 1_000_000;
    }
    if workers == 1 || nt <= 1 {
        let mut sel: Vec<u32> = vec![0u32; BLOCK];
        let mut pkb: Vec<i64> = vec![0i64; BLOCK];
        let mut vb: Vec<i128> = vec![0i128; BLOCK];
        return scan_range(&c, &x, &*map, 0, nl, &mut sel, &mut pkb, &mut vb, Ghost(sv));
    }
    let q = nl / nt;
    let rm = nl % nt;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            scan_inputs_ok(c, x, *map, sv), 2 <= nt <= 1_000_000, k <= nt, nl == c.nl,
            q == nl / nt, rm == nl % nt,
            tasks@.len() == k,
            lo == split_at(nl as int, nt as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].win == x && tasks@[t].cols == c
                && tasks@[t].lo == split_at(nl as int, nt as int, t)
                && tasks@[t].hi == split_at(nl as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nl as int, nt as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        tasks.push(ScanTask { cols: c, win: x, map: map.clone(), lo, hi, sv: Ghost(sv) });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies acc_ok(#[trigger] outs0[u],
            tot(sv, w, split_at(nl as int, nt as int, u), split_at(nl as int, nt as int, u + 1))) by {
            assert(tasks0[u].post(outs0[u]));
        }
        lemma_split(nl as int, nt as int, 0);
        lemma_tot_empty(sv, w, 0);
    }
    let mut acc = acc_new();
    let mut t: usize = 0;
    while t < nt
        invariant
            2 <= nt, t <= nt, outs@ == outs0, outs0.len() == nt, nl == c.nl,
            w == win_of(x),
            forall|u: int| 0 <= u < nt ==> acc_ok(#[trigger] outs0[u],
                tot(sv, w, split_at(nl as int, nt as int, u), split_at(nl as int, nt as int, u + 1))),
            acc_ok(acc, tot(sv, w, 0, split_at(nl as int, nt as int, t as int))),
        decreases nt - t,
    {
        let ghost (a, b) = (split_at(nl as int, nt as int, t as int), split_at(nl as int, nt as int, t + 1));
        proof {
            lemma_split(nl as int, nt as int, t as int);
            lemma_tot_bounds(sv, w, 0, b);
            lemma_tot_split(sv, w, 0, a, b);
        }
        acc = acc_merge(acc, outs[t], Ghost(tot(sv, w, 0, a)), Ghost(tot(sv, w, a, b)));
        t = t + 1;
    }
    proof { lemma_split(nl as int, nt as int, (nt - 1) as int); }
    acc
}

// ------------------------------------------------------------------------------------------------ the mask pass

/// The chunks (window masks, set-bit count, any bit set) of every chunk; the counts by chunk and in all; and whether
/// any bit is set.
pub fn mask_pass(c: &ScanCols, x: &Window, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: (Vec<Chunk>, Vec<u64>, u64, bool))
    requires scan_cols_ok(*c, sv), window_wf(*x), 1 <= workers <= MAX_WORKERS,
    ensures
        chunks_ok(r.0@, sv, win_of(*x), c.nl as int),
        r.1@.len() == r.0@.len(),
        !r.3 ==> forall|j: int| 0 <= j < r.0@.len() ==> !(#[trigger] r.0@[j]).2,
{
    let ghost w = win_of(*x);
    let ghost nl = c.nl as int;
    let nch = c.nl / CHUNK + if c.nl % CHUNK != 0 { 1 } else { 0 };
    let mut tasks: Vec<MaskTask> = Vec::new();
    let mut j: usize = 0;
    while j < nch
        invariant
            scan_cols_ok(*c, sv), window_wf(*x), nl == c.nl, nch == nchunks(nl), j <= nch, tasks@.len() == j,
            forall|t: int| 0 <= t < j ==> (#[trigger] tasks@[t]).pre() && tasks@[t].sv@ == sv && tasks@[t].win == *x
                && tasks@[t].lo == crow(t, nl) && tasks@[t].hi == crow(t + 1, nl),
        decreases nch - j,
    {
        proof { lemma_chunk(j as int, nl); }
        let lo = j * CHUNK;
        let hi = if c.nl - lo > CHUNK { lo + CHUNK } else { c.nl };
        tasks.push(MaskTask { cols: *c, win: *x, lo, hi, sv: Ghost(sv) });
        j = j + 1;
    }
    let ghost tasks0 = tasks@;
    let ch = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost ch0 = ch@;
    proof {
        assert forall|t: int| 0 <= t < nch implies tasks0[t].post(#[trigger] ch0[t]) by {}
        assert forall|t: int| 0 <= t < ch0.len() implies masks_ok((#[trigger] ch0[t]).0@, sv, w, crow(t, nl), crow(t + 1, nl)) by {
            assert(tasks0[t].post(ch0[t]));
        }
        assert forall|t: int| 0 <= t < ch0.len() && !(#[trigger] ch0[t]).2 implies no_hit(sv, w, crow(t, nl), crow(t + 1, nl)) by {
            assert(tasks0[t].post(ch0[t]));
        }
    }
    let mut hits: Vec<u64> = Vec::with_capacity(nch);
    let mut total: u64 = 0;
    let mut some = false;
    let mut t: usize = 0;
    while t < nch
        invariant
            t <= nch, ch@ == ch0, ch0.len() == nch, hits@.len() == t,
            !some ==> forall|u: int| 0 <= u < t ==> !(#[trigger] ch0[u]).2,
        decreases nch - t,
    {
        let h = ch[t].1;
        hits.push(h);
        total = total.wrapping_add(h);
        some = some || ch[t].2;
        t = t + 1;
    }
    (ch, hits, total, some)
}

/// Without a set mask bit, no row is inside the window.
pub proof fn lemma_no_hits(ch: Seq<Chunk>, sv: StoresView, w: Win, nl: int, j: int)
    requires
        0 <= nl, chunks_ok(ch, sv, w, nl), 0 <= j <= ch.len(),
        forall|u: int| 0 <= u < ch.len() ==> !(#[trigger] ch[u]).2,
    ensures tot(sv, w, 0, crow(j, nl)) == tot_zero(),
    decreases j,
{
    lemma_chunk(j, nl);
    if j == 0 {
        lemma_tot_empty(sv, w, 0);
    } else {
        lemma_no_hits(ch, sv, w, nl, j - 1);
        lemma_chunk(j - 1, nl);
        assert(!ch[j - 1].2);
        lemma_tot_no_hit(sv, w, crow(j - 1, nl), crow(j, nl));
        lemma_tot_split(sv, w, 0, crow(j - 1, nl), crow(j, nl));
    }
}

// ------------------------------------------------------------------------------------------------ the hit filter

/// Setting bits keeps every set bit.
pub proof fn lemma_or_keeps(w0: Seq<u64>, w1: Seq<u64>, i: int, x: u64)
    requires 0 <= i < w0.len(), w1 == w0.update(i, w0[i] | x),
    ensures
        forall|u: int| #[trigger] word_bit(w0, u) ==> word_bit(w1, u),
        forall|j: int, u: u64| 0 <= j < w0.len() && u < 64 && #[trigger] bit(w0[j], u) ==> bit(w1[j], u),
{
    assert forall|j: int, u: u64| 0 <= j < w0.len() && u < 64 && #[trigger] bit(w0[j], u) implies bit(w1[j], u) by {
        if j == i {
            let a = w0[i];
            assert(u < 64 && (a >> u) & 1u64 == 1u64 ==> ((a | x) >> u) & 1u64 == 1u64) by (bit_vector);
        }
    }
    assert forall|u: int| #[trigger] word_bit(w0, u) implies word_bit(w1, u) by {
        assert(bit(w0[u / 64], (u % 64) as u64));
    }
}

/// Row `r` lies in chunk `r / CHUNK`.
pub proof fn lemma_row_chunk(r: int, nl: int)
    requires 0 <= r < nl,
    ensures 0 <= r / (CHUNK as int) < nchunks(nl), crow(r / (CHUNK as int), nl) <= r < crow(r / (CHUNK as int) + 1, nl),
{
    let j = r / 16384;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, 16384);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nl, 16384);
    assert(j <= nl / 16384) by {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(r, nl, 16384);
    }
    if j == nl / 16384 {
        assert(nl % 16384 != 0) by (nonlinear_arith)
            requires r == 16384 * j + r % 16384, nl == 16384 * (nl / 16384) + nl % 16384, j == nl / 16384, r < nl,
                0 <= r % 16384 < 16384;
    }
    lemma_chunk(j, nl);
    lemma_chunk_mono(j, j + 1, nl);
    assert(j * 16384 <= r) by (nonlinear_arith) requires r == 16384 * j + r % 16384, 0 <= r % 16384;
    assert(r < (j + 1) * 16384) by (nonlinear_arith) requires r == 16384 * j + r % 16384, r % 16384 < 16384;
}

/// Chunk starts grow with the chunk.
pub proof fn lemma_chunk_mono(i: int, j: int, nl: int)
    requires 0 <= i <= j, 0 <= nl,
    ensures crow(i, nl) <= crow(j, nl),
{
    assert(i * 16384 <= j * 16384) by (nonlinear_arith) requires i <= j;
}

/// Cut points stay below the end.
pub proof fn lemma_cuts_le(cuts: Seq<usize>, parts: int, n: int, t: int)
    requires cuts_ok(cuts, parts, n), 0 <= t <= parts,
    ensures cuts[t] <= n,
    decreases parts - t,
{
    if t < parts {
        lemma_cuts_le(cuts, parts, n, t + 1);
        assert(cuts[t] <= cuts[t + 1]);
    }
}

/// The cut range holding item `j`.
pub proof fn lemma_cut_find(cuts: Seq<usize>, parts: int, n: int, j: int) -> (t: int)
    requires cuts_ok(cuts, parts, n), 0 <= j < n, 1 <= parts,
    ensures 0 <= t < parts, cuts[t] <= j < cuts[t + 1],
{
    lemma_cut_find_from(cuts, parts, n, j, 0)
}

proof fn lemma_cut_find_from(cuts: Seq<usize>, parts: int, n: int, j: int, k: int) -> (t: int)
    requires cuts_ok(cuts, parts, n), 0 <= j < n, 0 <= k < parts, cuts[k] <= j,
    ensures 0 <= t < parts, cuts[t] <= j < cuts[t + 1],
    decreases parts - k,
{
    assert(cuts[k] <= cuts[k + 1]);
    if j < cuts[k + 1] {
        k
    } else {
        if k + 1 == parts { assert(false); }
        lemma_cut_find_from(cuts, parts, n, j, k + 1)
    }
}

// ------------------------------------------------------------------------------------------------ the gather pass

/// The totals of all lineitem rows: gather tasks over unit ranges (a unit is a block of a chunk) cut at even shares
/// of the work (a chunk's window rows spread over its units, plus a fixed cost per unit), so that chunks dense in
/// window rows (a table stored in ship-date order) spread over the workers; the task totals merge in unit order.
pub fn gather_pass(c: &ScanCols, x: &Window, map: Arc<KeyMap>, chunks: &Arc<Vec<Chunk>>,
    hits: &Vec<u64>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (r: Acc)
    requires
        scan_inputs_ok(*c, *x, *map, sv),
        chunks_ok((**chunks)@, sv, win_of(*x), c.nl as int), hits@.len() == (**chunks)@.len(),
        1 <= workers <= MAX_WORKERS,
    ensures acc_ok(r, tot(sv, win_of(*x), 0, n_l(sv) as int)),
{
    let ghost w = win_of(*x);
    let ghost nl = c.nl as int;
    let nch = chunks.len();
    proof { lemma_chunk(0, nl); }
    // the work of each unit
    let mut uw: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < nch
        invariant j <= nch, nch == hits@.len(), uw@.len() == UPC * j,
        decreases nch - j,
    {
        let share = hits[j] / (UPC as u64);
        let mut v: usize = 0;
        while v < UPC
            invariant v <= UPC, uw@.len() == UPC * j + v,
            decreases UPC - v,
        {
            uw.push(share);
            v = v + 1;
        }
        j = j + 1;
    }
    let nu = uw.len();
    let ng: usize = if workers == 1 { 1 } else if nu < 4 * workers { if nu > 0 { nu } else { 1 } } else { 4 * workers };
    let cuts = balanced_cuts(&uw, CHUNK_COST / (UPC as u64), ng);
    let mut tasks: Vec<GatherTask> = Vec::new();
    let mut t: usize = 0;
    while t < ng
        invariant
            scan_inputs_ok(*c, *x, *map, sv), chunks_ok((**chunks)@, sv, w, nl), nl == c.nl,
            nch == (**chunks)@.len(), w == win_of(*x), nu == UPC * nch,
            cuts_ok(cuts@, ng as int, nu as int), t <= ng, tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].sv@ == sv && tasks@[u].win == *x
                && tasks@[u].cols == *c && tasks@[u].u_lo == cuts@[u] && tasks@[u].u_hi == cuts@[u + 1],
        decreases ng - t,
    {
        proof { assert(cuts@[t as int] <= cuts@[t + 1]); lemma_cuts_le(cuts@, ng as int, nu as int, t + 1); }
        tasks.push(GatherTask { cols: *c, win: *x, map: map.clone(), chunks: chunks.clone(),
            u_lo: cuts[t], u_hi: cuts[t + 1], sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < ng implies tasks0[u].post(#[trigger] outs0[u]) by {}
        lemma_units_end(nch as int, nl);
        lemma_tot_empty(sv, w, 0);
    }
    let mut acc = acc_new();
    let mut t: usize = 0;
    while t < ng
        invariant
            t <= ng, outs@ == outs0, outs0.len() == ng, nl == c.nl, w == win_of(*x),
            cuts_ok(cuts@, ng as int, nu as int), nu == UPC * nch, nch == nchunks(nl), 0 <= nl,
            forall|u: int| 0 <= u < ng ==> tasks0[u].post(#[trigger] outs0[u]) && tasks0[u].sv@ == sv
                && tasks0[u].win == *x && tasks0[u].cols == *c
                && tasks0[u].u_lo == cuts@[u] && tasks0[u].u_hi == cuts@[u + 1],
            acc_ok(acc, tot(sv, w, 0, urow(cuts@[t as int] as int, nl))),
        decreases ng - t,
    {
        let ghost (a, b) = (urow(cuts@[t as int] as int, nl), urow(cuts@[t + 1] as int, nl));
        proof {
            assert(cuts@[t as int] <= cuts@[t + 1]);
            lemma_urow_mono(cuts@[t as int] as int, cuts@[t + 1] as int, nl);
            lemma_urow_mono(0, cuts@[t as int] as int, nl);
            lemma_unit(cuts@[t + 1] as int, nl);
            lemma_units_end(nch as int, nl);
            lemma_tot_bounds(sv, w, 0, b);
            lemma_tot_split(sv, w, 0, a, b);
        }
        acc = acc_merge(acc, outs[t], Ghost(tot(sv, w, 0, a)), Ghost(tot(sv, w, a, b)));
        t = t + 1;
    }
    proof { lemma_units_end(nch as int, nl); }
    acc
}

} // verus!
