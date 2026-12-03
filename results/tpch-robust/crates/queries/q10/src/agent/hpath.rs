//! The hash path (`hash_path`): the top customers for any row order and any key layout, in parallel, with work
//! that grows with the window's orders and the `R` lines, never with a guess about the keys.
//!
//! 1. The order index: `OTask` producers (`workers` row ranges) take
//!    the orders in the window (64-row date masks) and index
//!    `o_orderkey -> o_custkey` (`omem`, `common::kidx`). No customer is looked up here.
//! 2. `LTask`s take the `R` lines whose `l_orderkey` lies in the window orders' key range (64-row key masks, then
//!    flag masks only where a key is in range: `cand_rows`) and probe the key in the order index; a hit
//!    is `(o_custkey, line value)`, and the hits of a task are split by the hash partition of the custkey (`apsh`,
//!    `apmask`), keeping row order in each slice.
//! 3. `ksum::GTask` (one per partition; a partition with more hits than a worker's share in up to 64 segments of
//!    lineitem tasks) sums the hits per custkey; `ksum::CTask` (customer row ranges) adds each customer's sums over
//!    its partition's segments and keeps a top list; the lists are merged (`plan::merge_tops`).
//! Cost: one pass over `o_orderdate`, one over `l_returnflag`, a probe per `R` line, work per window order and per
//! hit, one pass over `c_custkey`. Memory: per window order and per hit. A weight beyond `i128::MAX` returns `None`
//! (the caller's general path decides).
//! Correctness: a line hits at most one custkey (`o_orderkey` is unique, `lemma_hitk_unique`), and a customer row's
//! hits are its key's hits (`lemma_hitc_hitk`), so the per-key sums are the statement's totals (`exch`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::spec::numeric::abs;
use crate::agent::cols::*;
use crate::agent::normal::*;
use crate::agent::xcols::*;
use crate::agent::exch::*;
use crate::agent::scan::{is_r_exec, win_rows, win_list};
use crate::link::query::text_at;
use crate::agent::general::line_value;
use crate::agent::cagg::COut;
use crate::agent::plan::fast_ok;
use crate::agent::common::topn::*;
use crate::agent::common::filter_sum::*;
use crate::agent::common::csr::*;
use crate::agent::common::kidx::*;
use crate::agent::common::bits::*;
use crate::agent::common::bitlist::*;
use crate::agent::common::tz::tz_table_array;
use crate::agent::ksum::*;

verus! {

// ------------------------------------------------------------------------------------------------ hits by custkey

/// Orders row `j` is in the window and has custkey `k`.
pub open spec fn kmatch(sv: StoresView, dlo: int, dhi: int, k: i64, j: int) -> bool {
    oc(sv)[j] == k && win(sv, dlo, dhi, j)
}

/// Lineitem row `i` is an `R` row of an order in the window with custkey `k`.
pub open spec fn hitk(sv: StoresView, dlo: int, dhi: int, k: i64, i: int) -> bool {
    is_r(sv, i) && exists|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, k, j) && ok(sv)[j] == lk(sv)[i]
}

/// A line's value and weight terms for custkey `k`.
pub open spec fn fvk(sv: StoresView, dlo: int, dhi: int, k: i64) -> spec_fn(int) -> int {
    |i: int| if hitk(sv, dlo, dhi, k, i) { lval(sv, i) } else { 0 }
}

pub open spec fn fwk(sv: StoresView, dlo: int, dhi: int, k: i64) -> spec_fn(int) -> int {
    |i: int| if hitk(sv, dlo, dhi, k, i) { abs(lval(sv, i)) + 1 } else { 0 }
}

/// A line hits at most one custkey (`o_orderkey` is unique).
pub proof fn lemma_hitk_unique(sv: StoresView, dlo: int, dhi: int, k1: i64, k2: i64, i: int)
    requires keys_unique(ok(sv)), ok(sv).len() == n_o(sv), hitk(sv, dlo, dhi, k1, i), hitk(sv, dlo, dhi, k2, i),
    ensures k1 == k2,
{
    let j1 = choose|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, k1, j) && ok(sv)[j] == lk(sv)[i];
    let j2 = choose|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, k2, j) && ok(sv)[j] == lk(sv)[i];
    assert(ok(sv)[j1] == ok(sv)[j2]);
}

/// Customer row `a`'s hits are its key's hits.
pub proof fn lemma_hitc_hitk(sv: StoresView, dlo: int, dhi: int, a: int, i: int)
    requires 0 <= a < n_c(sv),
    ensures hitc(sv, dlo, dhi, a, i) == hitk(sv, dlo, dhi, ck(sv)[a], i),
{
    if hitc(sv, dlo, dhi, a, i) {
        let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
        assert(kmatch(sv, dlo, dhi, ck(sv)[a], j));
    }
    if hitk(sv, dlo, dhi, ck(sv)[a], i) {
        let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, ck(sv)[a], j) && ok(sv)[j] == lk(sv)[i];
        assert(cmatch(sv, dlo, dhi, a, j));
    }
}

/// Customer row `a`'s total and weight are its key's line sums.
pub proof fn lemma_cust_key_sums(sv: StoresView, dlo: int, dhi: int, a: int)
    requires 0 <= a < n_c(sv), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures
        rsum(fvk(sv, dlo, dhi, ck(sv)[a]), 0, n_l(sv)) == ctot(sv, dlo, dhi, a),
        rsum(fwk(sv, dlo, dhi, ck(sv)[a]), 0, n_l(sv)) == ctabs(sv, dlo, dhi, a) + ctcnt(sv, dlo, dhi, a),
{
    let k = ck(sv)[a];
    assert forall|i: int| 0 <= i < n_l(sv) implies #[trigger] fval(sv, dlo, dhi, a)(i) == fvk(sv, dlo, dhi, k)(i) by {
        lemma_hitc_hitk(sv, dlo, dhi, a, i);
    }
    assert forall|i: int| 0 <= i < n_l(sv) implies #[trigger] fwt(sv, dlo, dhi, a)(i) == fwk(sv, dlo, dhi, k)(i) by {
        lemma_hitc_hitk(sv, dlo, dhi, a, i);
    }
    lemma_rsum_ext(fval(sv, dlo, dhi, a), fvk(sv, dlo, dhi, k), 0, n_l(sv));
    lemma_rsum_ext(fwt(sv, dlo, dhi, a), fwk(sv, dlo, dhi, k), 0, n_l(sv));
    lemma_exchange(sv, dlo, dhi, a);
}

// ------------------------------------------------------------------------------------------------ 1. order index

/// Orders row `j` is a window order with key `k` and custkey `v`.
pub open spec fn orow(sv: StoresView, dlo: int, dhi: int, j: int, k: i64, v: i64) -> bool {
    0 <= j < n_o(sv) && win(sv, dlo, dhi, j) && ok(sv)[j] == k && oc(sv)[j] == v
}

/// The order index relation: some window order has key `k` and custkey `v`.
pub open spec fn omem(sv: StoresView, dlo: int, dhi: int) -> spec_fn(i64, i64) -> bool {
    |k: i64, v: i64| exists|j: int| #[trigger] orow(sv, dlo, dhi, j, k, v)
}

/// Orders rows per date-mask batch of a producer.
pub const OBATCH: usize = 1024;

pub struct OTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub psh: u64,
    pub pmask: u64,
    pub sv: Ghost<StoresView>,
}

/// An order producer's split: the pairs `(o_orderkey, o_custkey)` of the window orders of `[lo, hi)`.
pub open spec fn o_out(sv: StoresView, dlo: int, dhi: int, sp: PSplit, lo: int, hi: int, psh: u64, pmask: u64) -> bool {
    &&& split_wf(sp, psh, pmask) && split_same(sp, psh, pmask) && split_rng(sp)
    &&& forall|x: int| 0 <= x < sp.ik@.len() ==> lo <= #[trigger] sp.rows@[x] < hi
            && orow(sv, dlo, dhi, sp.rows@[x], sp.ik@[x], sp.iv@[x])
    &&& forall|j: int| lo <= j < hi && #[trigger] win(sv, dlo, dhi, j) ==> sp.rows@.contains(j)
}

impl WorkerTask for OTask {
    type Output = PSplit;

    open spec fn pre(&self) -> bool {
        cols_ok(self.c, self.sv@) && self.lo <= self.hi <= self.c.no && self.psh < 64 && self.pmask < 0x1_0000
    }

    open spec fn post(&self, out: PSplit) -> bool {
        o_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, self.lo as int, self.hi as int, self.psh, self.pmask)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PSplit) {
        let OTask { c, lo, hi, psh, pmask, sv } = self;
        let ghost sv = sv@;
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        let tzt = tz_table_array();
        // sized once: a vector grown by push re-maps its memory, and re-maps serialize the threads of the process
        let mut keys: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut vals: Vec<i64> = Vec::with_capacity(hi - lo);
        let ghost mut rows: Seq<int> = Seq::empty();
        let mut bi: Vec<usize> = vec![0usize; OBATCH];
        let mut i = lo;
        while i < hi
            invariant
                cols_ok(c, sv), lo <= i <= hi, hi <= c.no, dlo == c.dlo, dhi == c.dhi, bi@.len() == OBATCH, tzt@.len() == 64,
                keys@.len() == rows.len(), vals@.len() == rows.len(),
                forall|x: int| 0 <= x < rows.len() ==> lo <= #[trigger] rows[x] < i && orow(sv, dlo, dhi, rows[x], keys@[x], vals@[x]),
                forall|j: int| lo <= j < i && #[trigger] win(sv, dlo, dhi, j) ==> rows.contains(j),
            decreases hi - i,
        {
            let e = if hi - i > OBATCH { i + OBATCH } else { hi };
            let m = win_rows(&c, i, e, &mut bi, &tzt, Ghost(sv));
            let ghost r0 = rows;
            let mut x: usize = 0;
            while x < m
                invariant
                    cols_ok(c, sv), lo <= i <= e <= hi, hi <= c.no, dlo == c.dlo, dhi == c.dhi, x <= m,
                    win_list(sv, dlo, dhi, bi@, m as int, i as int, e as int),
                    keys@.len() == rows.len(), vals@.len() == rows.len(), rows.len() == r0.len() + x,
                    forall|y: int| 0 <= y < r0.len() ==> #[trigger] rows[y] == r0[y],
                    forall|y: int| 0 <= y < x ==> #[trigger] rows[r0.len() + y] == bi@[y] as int,
                    forall|y: int| 0 <= y < rows.len() ==> lo <= #[trigger] rows[y] < e && orow(sv, dlo, dhi, rows[y], keys@[y], vals@[y]),
                decreases m - x,
            {
                let j = bi[x];
                proof { assert(win(sv, dlo, dhi, j as int) && i <= j < e); }
                let ghost (rk, k0, v0) = (rows, keys@, vals@);
                keys.push(c.ok[j]);
                vals.push(c.oc[j]);
                proof {
                    rows = rows.push(j as int);
                    assert forall|y: int| 0 <= y < rows.len() implies lo <= #[trigger] rows[y] < e
                        && orow(sv, dlo, dhi, rows[y], keys@[y], vals@[y]) by {
                        if y < rk.len() { assert(rows[y] == rk[y] && keys@[y] == k0[y] && vals@[y] == v0[y]); }
                    }
                    assert forall|y: int| 0 <= y < r0.len() implies #[trigger] rows[y] == r0[y] by { assert(rows[y] == rk[y]); }
                    assert forall|y: int| 0 <= y < x + 1 implies #[trigger] rows[r0.len() + y] == bi@[y] as int by {
                        if y < x { assert(rows[r0.len() + y] == rk[r0.len() + y]); }
                    }
                }
                x = x + 1;
            }
            proof {
                assert forall|j: int| lo <= j < e && #[trigger] win(sv, dlo, dhi, j) implies rows.contains(j) by {
                    if j < i {
                        let y = choose|y: int| 0 <= y < r0.len() && r0[y] == j;
                        assert(rows[y] == j);
                    } else {
                        let y = choose|y: int| 0 <= y < m && #[trigger] bi@[y] == j;
                        assert(rows[r0.len() + y] == j);
                    }
                }
            }
            i = e;
        }
        split_parts(&keys, &vals, Ghost(rows), psh, pmask)
    }
}

/// `t` equal ranges over `n` rows: range `u` is `[u * n / t, (u + 1) * n / t)`.
pub open spec fn rbound(u: int, n: int, t: int) -> int { u * n / t }

pub proof fn lemma_rbound(u: int, n: int, t: int)
    requires 0 <= u < t, n >= 0, t >= 1,
    ensures 0 <= rbound(u, n, t) <= rbound(u + 1, n, t) <= n, rbound(0, n, t) == 0, rbound(t, n, t) == n,
{
    assert(0 <= u * n / t <= (u + 1) * n / t) by (nonlinear_arith) requires 0 <= u, n >= 0, t >= 1;
    assert((u + 1) * n / t <= n) by (nonlinear_arith) requires u + 1 <= t, n >= 0, t >= 1;
    assert(0 * n / t == 0) by (nonlinear_arith) requires t >= 1;
    assert(t * n / t == n) by (nonlinear_arith) requires t >= 1;
}

/// The ranges `rbound(u)` cover `[0, n)`: the range of row `i`.
pub proof fn lemma_rfind(n: int, t: int, i: int) -> (u: int)
    requires t >= 1, n >= 0, 0 <= i < n,
    ensures 0 <= u < t, rbound(u, n, t) <= i < rbound(u + 1, n, t),
{
    let s = Seq::new((t + 1) as nat, |u: int| rbound(u, n, t));
    assert forall|w: int| 0 <= w < t implies #[trigger] s[w] <= s[w + 1] by { lemma_rbound(w, n, t); }
    lemma_rbound(0, n, t);
    lemma_rbound(t - 1, n, t);
    crate::agent::plan::lemma_find_range(s, t, i)
}

/// The order producers' splits are a sound and complete input for every partition.
proof fn lemma_oidx_in(sv: StoresView, dlo: int, dhi: int, os: Seq<PSplit>, nt: int, psh: u64, pmask: u64, p: int)
    requires
        nt >= 1, os.len() == nt, 0 <= p <= pmask, psh < 64, pmask < 0x1_0000,
        forall|w: int| 0 <= w < nt ==> o_out(sv, dlo, dhi, #[trigger] os[w], rbound(w, n_o(sv), nt), rbound(w + 1, n_o(sv), nt), psh, pmask),
    ensures ptask_in(os, p, psh, pmask, omem(sv, dlo, dhi)),
{
    let no = n_o(sv);
    let mem = omem(sv, dlo, dhi);
    assert forall|t: int| 0 <= t < os.len() implies split_wf(#[trigger] os[t], psh, pmask) by {}
    assert forall|t: int, q: int| 0 <= t < os.len() && 0 <= q < os[t].keys@.len() implies mem(#[trigger] os[t].keys@[q], os[t].vals@[q]) by {
        assert(o_out(sv, dlo, dhi, os[t], rbound(t, no, nt), rbound(t + 1, no, nt), psh, pmask));
        let x = os[t].src@[q];
        assert(os[t].keys@[q] == os[t].ik@[x] && os[t].vals@[q] == os[t].iv@[x]);
        assert(orow(sv, dlo, dhi, os[t].rows@[x], os[t].ik@[x], os[t].iv@[x]));
    }
    assert forall|k: i64, v: i64| #[trigger] mem(k, v) && kpart(k, psh, pmask) == p implies exists|t: int, q: int|
        0 <= t < os.len() && os[t].off@[p] <= q < os[t].off@[p + 1] && #[trigger] os[t].keys@[q] == k by {
        let j = choose|j: int| #[trigger] orow(sv, dlo, dhi, j, k, v);
        let t = lemma_rfind(no, nt, j);
        assert(o_out(sv, dlo, dhi, os[t], rbound(t, no, nt), rbound(t + 1, no, nt), psh, pmask));
        assert(win(sv, dlo, dhi, j));
        assert(os[t].rows@.contains(j));
        let x = choose|x: int| 0 <= x < os[t].rows@.len() && os[t].rows@[x] == j;
        assert(orow(sv, dlo, dhi, os[t].rows@[x], os[t].ik@[x], os[t].iv@[x]));
        let q = os[t].pos@[x];
        assert(os[t].off@[kpart(os[t].ik@[x], psh, pmask)] <= q < os[t].off@[kpart(os[t].ik@[x], psh, pmask) + 1]
            && os[t].keys@[q] == os[t].ik@[x]);
    }
}

/// The order index (window orders by key, with their custkey).
fn build_oidx(c: &Cols, nt: usize, psh: u64, pmask: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (ix: KIdx)
    requires cols_ok(*c, sv), c.no < 0x8000_0000_0000, 1 <= nt <= 4096, psh < 64, pmask < 0x1_0000,
    ensures kidx_ok(ix), ix.mem@ == omem(sv, c.dlo as int, c.dhi as int), ix.psh == psh, ix.pmask == pmask,
{
    let no = c.no;
    let mut tasks: Vec<OTask> = Vec::with_capacity(nt);
    let mut u: usize = 0;
    while u < nt
        invariant
            cols_ok(*c, sv), no == c.no, no < 0x8000_0000_0000, 1 <= nt <= 4096, u <= nt, tasks@.len() == u,
            psh < 64, pmask < 0x1_0000,
            forall|w: int| 0 <= w < u ==> (#[trigger] tasks@[w]).pre() && tasks@[w].sv@ == sv && tasks@[w].c == *c
                && tasks@[w].lo == rbound(w, no as int, nt as int) && tasks@[w].hi == rbound(w + 1, no as int, nt as int)
                && tasks@[w].psh == psh && tasks@[w].pmask == pmask,
        decreases nt - u,
    {
        proof {
            lemma_rbound(u as int, no as int, nt as int);
            assert((u + 1) * no <= 4096 * 0x8000_0000_0000) by (nonlinear_arith) requires u + 1 <= nt, nt <= 4096, no < 0x8000_0000_0000;
            assert(u * no <= (u + 1) * no) by (nonlinear_arith) requires no >= 0;
        }
        let lo = ((u as u64) * (no as u64) / (nt as u64)) as usize;
        let hi = (((u + 1) as u64) * (no as u64) / (nt as u64)) as usize;
        tasks.push(OTask { c: *c, lo, hi, psh, pmask, sv: Ghost(sv) });
        u = u + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost os = outs@;
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    proof {
        assert forall|w: int| 0 <= w < nt implies o_out(sv, dlo, dhi, #[trigger] os[w], rbound(w, no as int, nt as int),
            rbound(w + 1, no as int, nt as int), psh, pmask) by {
            assert(tv[w].post(os[w]));
        }
        assert forall|p: int| 0 <= p <= pmask implies #[trigger] ptask_in(os, p, psh, pmask, omem(sv, dlo, dhi)) by {
            lemma_oidx_in(sv, dlo, dhi, os, nt as int, psh, pmask, p);
        }
        assert forall|w: int| 0 <= w < os.len() implies split_rng(#[trigger] os[w]) by {
            assert(tv[w].post(os[w]));
        }
    }
    // dense when its slots cost less than the probes save (about a slot per two lines)
    build_order_index(outs, psh, pmask, Ghost(omem(sv, dlo, dhi)), nt, c.nl / 2, dispatch)
}

// ------------------------------------------------------------------------------------------------ 2. line probes

/// The hits of a lineitem task, split by the custkey's partition (`apsh`, `apmask`).
pub struct LOut {
    pub off: Vec<usize>,
    pub ha: Vec<i64>,
    pub hv: Vec<i128>,
    pub hr: Ghost<Seq<int>>,
}

/// The rows of partition `b`'s hits, ascending.
pub open spec fn lrows(o: LOut, b: int) -> Seq<int> { o.hr@.subrange(o.off@[b] as int, o.off@[b + 1] as int) }

/// A line value's bound (`|price| < 10^15`, `|100 - discount| < 10^15 + 100`).
pub open spec fn vbound(v: int) -> bool {
    -2_000_000_000_000_000_000_000_000_000_000 <= v <= 2_000_000_000_000_000_000_000_000_000_000
}

/// A lineitem task's hits: every hit is a line of `[lo, hi)` with its custkey and value; partition slices hold
/// their custkeys' hits in row order, and every hitting line of `[lo, hi)` is in its custkey's slice. Each part is
/// opaque; the `lemma_lout_*` accessors reveal what they need.
pub open spec fn l_out(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, psh: u64, pmask: u64) -> bool {
    &&& l_shape(o, pmask + 1) && l_hits(sv, dlo, dhi, o, lo, hi) && l_bkt(o, psh, pmask) && l_asc(o, pmask + 1)
    &&& l_comp(sv, dlo, dhi, o, lo, hi, psh, pmask)
}

#[verifier::opaque]
pub open spec fn l_shape(o: LOut, nbk: int) -> bool {
    let n = o.ha@.len() as int;
    &&& o.off@.len() == nbk + 1 && o.hv@.len() == n && o.hr@.len() == n && o.off@[0] == 0 && o.off@[nbk] == n
    &&& forall|b: int, d: int| 0 <= b <= d <= nbk ==> #[trigger] o.off@[b] <= #[trigger] o.off@[d]
}

#[verifier::opaque]
pub open spec fn l_hits(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int) -> bool {
    forall|q: int| #![trigger o.hr@[q]] #![trigger o.ha@[q]] #![trigger o.hv@[q]] 0 <= q < o.ha@.len() ==> lo <= o.hr@[q] < hi
        && hitk(sv, dlo, dhi, o.ha@[q], o.hr@[q]) && o.hv@[q] as int == lval(sv, o.hr@[q]) && vbound(o.hv@[q] as int)
}

#[verifier::opaque]
pub open spec fn l_bkt(o: LOut, psh: u64, pmask: u64) -> bool {
    forall|b: int, q: int| #![trigger o.off@[b], o.ha@[q]] 0 <= b <= pmask && o.off@[b] <= q < o.off@[b + 1] ==> kpart(o.ha@[q], psh, pmask) == b
}

#[verifier::opaque]
pub open spec fn l_asc(o: LOut, nbk: int) -> bool {
    forall|b: int, q1: int, q2: int| #![trigger o.off@[b], o.hr@[q1], o.hr@[q2]]
        0 <= b < nbk && o.off@[b] <= q1 < q2 < o.off@[b + 1] ==> o.hr@[q1] < o.hr@[q2]
}

#[verifier::opaque]
pub open spec fn l_comp(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, psh: u64, pmask: u64) -> bool {
    forall|k: i64, i: int| lo <= i < hi && #[trigger] hitk(sv, dlo, dhi, k, i) ==> lrows(o, kpart(k, psh, pmask)).contains(i)
}

/// The shape of a lineitem task's output.
pub proof fn lemma_lout_wf(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, psh: u64, pmask: u64, b: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, psh, pmask), 0 <= b <= pmask,
    ensures
        o.off@.len() == pmask + 2, o.hv@.len() == o.ha@.len(), o.hr@.len() == o.ha@.len(), o.off@[0] == 0,
        o.off@[pmask + 1] == o.ha@.len(), o.off@[b] <= o.off@[b + 1] <= o.ha@.len(),
        lrows(o, b).len() == o.off@[b + 1] - o.off@[b],
{
    reveal(l_shape);
    assert(o.off@[b] <= o.off@[b + 1]);
    assert(o.off@[b + 1] <= o.off@[pmask + 1]);
}

/// Hit `q` of partition `b`'s slice.
pub proof fn lemma_lout_hit(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, psh: u64, pmask: u64, b: int, q: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, psh, pmask), 0 <= b <= pmask, o.off@[b] <= q < o.off@[b + 1],
    ensures
        q < o.ha@.len(), q < o.hv@.len(), lo <= o.hr@[q] < hi, hitk(sv, dlo, dhi, o.ha@[q], o.hr@[q]),
        o.hv@[q] as int == lval(sv, o.hr@[q]), vbound(o.hv@[q] as int), kpart(o.ha@[q], psh, pmask) == b,
        lrows(o, b)[q - o.off@[b]] == o.hr@[q], lrows(o, b).len() == o.off@[b + 1] - o.off@[b],
{
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, psh, pmask, b);
    reveal(l_hits);
    reveal(l_bkt);
    assert(lo <= o.hr@[q] < hi);
    assert(o.off@[b] <= q < o.off@[b + 1]);
}

/// Partition `b`'s rows ascend within `[lo, hi)` and hold every line of `[lo, hi)` hitting a custkey of partition `b`.
pub proof fn lemma_lout_rows(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, psh: u64, pmask: u64, b: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, psh, pmask), 0 <= b <= pmask,
    ensures ({
        let rows = lrows(o, b);
        &&& forall|p: int, r: int| 0 <= p < r < rows.len() ==> #[trigger] rows[p] < #[trigger] rows[r]
        &&& forall|p: int| 0 <= p < rows.len() ==> lo <= #[trigger] rows[p] < hi
        &&& forall|k: i64, j: int| lo <= j < hi && kpart(k, psh, pmask) == b && #[trigger] hitk(sv, dlo, dhi, k, j) ==> rows.contains(j)
    }),
{
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, psh, pmask, b);
    reveal(l_hits);
    reveal(l_asc);
    reveal(l_comp);
    let rows = lrows(o, b);
    assert forall|p: int, r: int| 0 <= p < r < rows.len() implies #[trigger] rows[p] < #[trigger] rows[r] by {
        assert(rows[p] == o.hr@[o.off@[b] + p] && rows[r] == o.hr@[o.off@[b] + r]);
        assert(o.off@[b] <= o.off@[b] + p < o.off@[b] + r < o.off@[b + 1]);
    }
    assert forall|p: int| 0 <= p < rows.len() implies lo <= #[trigger] rows[p] < hi by {
        assert(rows[p] == o.hr@[o.off@[b] + p]);
    }
}

pub struct LTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub ix: Arc<KIdx>,
    pub kmin: i64,
    pub kmax: i64,
    pub usef: bool,
    pub psh: u64,
    pub pmask: u64,
    pub sv: Ghost<StoresView>,
}

/// Every window order's key lies in `[kmin, kmax]`.
pub open spec fn krange(sv: StoresView, dlo: int, dhi: int, kmin: i64, kmax: i64) -> bool {
    forall|k: i64, v: i64| #[trigger] omem(sv, dlo, dhi)(k, v) ==> kmin <= k <= kmax
}

/// The candidate rows of a probe task: with the filter (`usef`), the rows whose key passes the order index's filter
/// (their flag is tested one by one); else the `R` rows whose key lies in `[kmin, kmax]`.
pub open spec fn lpred(sv: StoresView, ix: KIdx, kmin: i64, kmax: i64, usef: bool) -> spec_fn(int) -> bool {
    |r: int| if usef { fpass(ix, lk(sv)[r]) } else { is_r(sv, r) && kmin <= lk(sv)[r] <= kmax }
}

/// The pre-sort hits: rows ascending in `[lo, i)`, each with its custkey, value and partition, complete up to `i`.
pub open spec fn hits_inv(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, i: int, psh: u64, pmask: u64) -> bool {
    &&& ha.len() == hr.len() && hv.len() == hr.len() && hb.len() == hr.len()
    &&& forall|x: int| #![trigger hr[x]] #![trigger ha[x]] #![trigger hv[x]] #![trigger hb[x]] 0 <= x < hr.len() ==> lo <= hr[x] < i
            && hitk(sv, dlo, dhi, ha[x], hr[x]) && hv[x] as int == lval(sv, hr[x]) && vbound(hv[x] as int)
            && hb[x] as int == kpart(ha[x], psh, pmask) && hb[x] <= pmask
    &&& forall|x: int, y: int| 0 <= x < y < hr.len() ==> #[trigger] hr[x] < #[trigger] hr[y]
    &&& forall|k: i64, i2: int| lo <= i2 < i && #[trigger] hitk(sv, dlo, dhi, k, i2) ==>
            exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == k
}

impl WorkerTask for LTask {
    type Output = LOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && self.lo <= self.hi <= self.c.nl
        &&& kidx_ok(*self.ix) && self.ix.mem@ == omem(self.sv@, self.c.dlo as int, self.c.dhi as int)
        &&& krange(self.sv@, self.c.dlo as int, self.c.dhi as int, self.kmin, self.kmax)
        &&& self.psh < 64 && self.pmask < 0x1_0000
    }

    open spec fn post(&self, out: LOut) -> bool {
        l_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, self.lo as int, self.hi as int, self.psh, self.pmask)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: LOut) {
        let LTask { c, lo, hi, ix, kmin, kmax, usef, psh, pmask, sv } = self;
        let ghost sv = sv@;
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        let ix: &KIdx = &*ix;
        let tzt = tz_table_array();
        // sized once: a vector grown by push re-maps its memory, and re-maps serialize the threads of the process
        let mut ha: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut hv: Vec<i128> = Vec::with_capacity(hi - lo);
        let mut hb: Vec<u32> = Vec::with_capacity(hi - lo);
        let ghost mut hr: Seq<int> = Seq::empty();
        // batches of LBATCH rows: the `R` rows from 64-row masks, then a probe per `R` row
        let mut cand: Vec<usize> = vec![0usize; LBATCH];
        let mut i = lo;
        while i < hi
            invariant
                cols_ok(c, sv), lo <= i <= hi, hi <= c.nl, kidx_ok(*ix), ix.mem@ == omem(sv, dlo, dhi),
                dlo == c.dlo, dhi == c.dhi, psh < 64, pmask < 0x1_0000, cand@.len() == LBATCH, tzt@.len() == 64,
                krange(sv, dlo, dhi, kmin, kmax),
                hits_inv(sv, dlo, dhi, ha@, hv@, hb@, hr, lo as int, i as int, psh, pmask),
            decreases hi - i,
        {
            let e = if hi - i > LBATCH { i + LBATCH } else { hi };
            let m = cand_rows(&c, i, e, kmin, kmax, ix, usef, &mut cand, &tzt, Ghost(sv));
            let mut x: usize = 0;
            while x < m
                invariant
                    cols_ok(c, sv), lo <= i <= e <= hi, hi <= c.nl, kidx_ok(*ix), ix.mem@ == omem(sv, dlo, dhi),
                    dlo == c.dlo, dhi == c.dhi, psh < 64, pmask < 0x1_0000, cand@.len() == LBATCH, tzt@.len() == 64,
                    krange(sv, dlo, dhi, kmin, kmax),
                    x <= m, plist(lpred(sv, *ix, kmin, kmax, usef), cand@, m as int, i as int, e as int),
                    hits_inv(sv, dlo, dhi, ha@, hv@, hb@, hr, lo as int, if x == 0 { i as int } else { cand@[x - 1] + 1 }, psh, pmask),
                decreases m - x,
            {
                let r = cand[x];
                proof {
                    assert(lpred(sv, *ix, kmin, kmax, usef)(r as int));
                    let cur = if x == 0 { i as int } else { cand@[x - 1] + 1 };
                    if x > 0 { assert(cand@[x - 1] < cand@[x as int]); }
                    lemma_no_r_range(sv, dlo, dhi, cur, r as int, ha@, hv@, hb@, hr, lo as int, psh, pmask, cand@, m as int, i as int, e as int, kmin, kmax, *ix, usef);
                }
                let isr = if usef { is_r_exec(&c, r, Ghost(sv)) } else { true };
                if !isr {
                    proof { lemma_not_r(sv, dlo, dhi, r as int, ha@, hv@, hb@, hr, lo as int, psh, pmask); }
                } else {
                proof { assert(is_r(sv, r as int)); }
                match kidx_get(ix, c.lk[r]) {
                    Some(v) => {
                        let val = line_value(&c, r, Ghost(sv));
                        let (p, _) = key_slots(v, psh, pmask, 0, 0);
                        proof { lemma_probe_hit(sv, dlo, dhi, ix.mem@, r as int, v); }
                        let ghost (ha0, hv0, hb0, hr0) = (ha@, hv@, hb@, hr);
                        ha.push(v);
                        hv.push(val);
                        hb.push(p as u32);
                        proof {
                            hr = hr.push(r as int);
                            lemma_hits_push(sv, dlo, dhi, ha0, hv0, hb0, hr0, lo as int, r as int, psh, pmask, v, val, p);
                        }
                    },
                    None => {
                        proof { lemma_probe_miss(sv, dlo, dhi, ix.mem@, r as int, ha@, hv@, hb@, hr, lo as int, psh, pmask); }
                    },
                }
                }
                x = x + 1;
            }
            proof {
                let cur = if m == 0 { i as int } else { cand@[m - 1] + 1 };
                lemma_no_r_range(sv, dlo, dhi, cur, e as int, ha@, hv@, hb@, hr, lo as int, psh, pmask, cand@, m as int, i as int, e as int, kmin, kmax, *ix, usef);
            }
            i = e;
        }
        // sort the hits by partition (stable: row order within a partition)
        let nbk = (pmask + 1) as usize;
        proof {
            assert forall|x: int| 0 <= x < hb@.len() implies (#[trigger] hb@[x] as int) < nbk by {
                assert(lo <= hr[x] < hi);
            }
        }
        let (off, perm, Ghost(ls)) = csr_perm(&hb, nbk);
        proof { lemma_csr_wf(hb@, nbk as int, off@, perm@, ls); }
        let n = ha.len();
        let mut ha2: Vec<i64> = Vec::with_capacity(n);
        let mut hv2: Vec<i128> = Vec::with_capacity(n);
        let mut q: usize = 0;
        while q < n
            invariant
                n == ha@.len(), n == hv@.len(), q <= n, perm@.len() == n, ha2@.len() == q, hv2@.len() == q,
                forall|y: int| 0 <= y < n ==> (#[trigger] perm@[y] as int) < n,
                forall|y: int| #![trigger ha2@[y]] #![trigger hv2@[y]] 0 <= y < q ==> ha2@[y] == ha@[perm@[y] as int] && hv2@[y] == hv@[perm@[y] as int],
            decreases n - q,
        {
            let y = perm[q];
            ha2.push(ha[y]);
            hv2.push(hv[y]);
            q = q + 1;
        }
        let ghost hr2 = Seq::new(n as nat, |y: int| hr[perm@[y] as int]);
        let out = LOut { off, ha: ha2, hv: hv2, hr: Ghost(hr2) };
        proof { lemma_lout(sv, dlo, dhi, ha@, hv@, hb@, hr, perm@, ls, out, lo as int, hi as int, psh, pmask); }
        out
    }
}

/// Lineitem rows per probe batch.
pub const LBATCH: usize = 1024;

/// The `R` mask of the `wl` rows from `base`: bit `u` set exactly when row `base + u` is an `R` row. When the rows'
/// flags are one byte each, back to back (checked on the offsets), a byte compare per row; otherwise the text of
/// each row.
pub fn r_mask(c: &Cols, base: usize, wl: usize, Ghost(sv): Ghost<StoresView>) -> (msk: u64)
    requires cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < wl && is_r(sv, base + u)),
{
    let ghost tv = rf_col(sv);
    proof {
        assert(c.rfo@.len() == n_l(sv) + 1);
        assert(0 <= tv.offsets[base as int] <= tv.bytes.len());
    }
    let b0 = c.rfo[base];
    // 1. one byte per row, back to back from b0?
    let mut one = true;
    let mut j: usize = 0;
    while j < wl
        invariant
            cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, j <= wl, b0 == c.rfo@[base as int], tv == rf_col(sv),
            one ==> forall|y: int| 0 <= y <= j ==> #[trigger] c.rfo@[base + y] == b0 + y,
        decreases wl - j,
    {
        proof {
            assert(0 <= tv.offsets[base + j] <= tv.offsets[base + j + 1] <= tv.bytes.len());
        }
        let d = c.rfo[base + j + 1] - c.rfo[base + j];
        let ghost one0 = one;
        one = one && d == 1;
        proof {
            if one {
                let jj = j + 1;
                assert(c.rfo@[base + jj] == c.rfo@[base + j] + 1);
                assert forall|y: int| 0 <= y <= j + 1 implies #[trigger] c.rfo@[base + y] == b0 + y by {
                    if y <= j { assert(one0); }
                }
            }
        }
        j = j + 1;
    }
    let mut msk: u64 = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < 0 && is_r(sv, base + u)) by {
            lemma_bit_zero(u);
        }
    }
    let mut j: usize = 0;
    let nb = c.rfb.len();
    if one && b0 >= 0 && (b0 as u64) + (wl as u64) <= (nb as u64) {
        let bs = b0 as usize;
        while j < wl
            invariant
                cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, j <= wl, tv == rf_col(sv), bs as int == b0, b0 >= 0,
                bs + wl <= c.rfb@.len(),
                forall|y: int| 0 <= y <= wl ==> #[trigger] c.rfo@[base + y] == b0 + y,
                forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < j && is_r(sv, base + u)),
            decreases wl - j,
        {
            let f: u64 = (c.rfb[bs + j] == 82u8) as u64;
            proof {
                let t = text_at(tv, base + j);
                let jj = j + 1;
                assert(c.rfo@[base + j] == b0 + j && c.rfo@[base + jj] == b0 + jj);
                assert(t =~= tv.bytes.subrange(b0 + j, b0 + j + 1));
                assert(t.len() == 1 && t[0] == c.rfb@[bs + j]);
                if c.rfb@[bs + j] == 82u8 { assert(t =~= seq![82u8]); }
                assert((f == 1) == is_r(sv, base + j));
                assert(!bit(msk, j as u64));
                assert forall|u: u64| u < 64 implies #[trigger] bit(msk | (f << (j as u64)), u)
                    == ((u as int) < j + 1 && is_r(sv, base + u)) by {
                    lemma_bit_set(msk, f, j as u64, u);
                }
            }
            msk = msk | (f << (j as u64));
            j = j + 1;
        }
    } else {
        while j < wl
            invariant
                cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, j <= wl,
                forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < j && is_r(sv, base + u)),
            decreases wl - j,
        {
            let f: u64 = if is_r_exec(c, base + j, Ghost(sv)) { 1 } else { 0 };
            proof {
                assert(!bit(msk, j as u64));
                assert forall|u: u64| u < 64 implies #[trigger] bit(msk | (f << (j as u64)), u)
                    == ((u as int) < j + 1 && is_r(sv, base + u)) by {
                    lemma_bit_set(msk, f, j as u64, u);
                }
            }
            msk = msk | (f << (j as u64));
            j = j + 1;
        }
    }
    msk
}

/// The key mask of the `wl` rows from `base`: bit `u` set exactly when `l_orderkey` of row `base + u` lies in
/// `[kmin, kmax]`.
fn k_mask(c: &Cols, base: usize, wl: usize, kmin: i64, kmax: i64, Ghost(sv): Ghost<StoresView>) -> (msk: u64)
    requires cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < wl && kmin <= lk(sv)[base + u] <= kmax),
    no_unwind
{
    let mut msk: u64 = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < 0 && kmin <= lk(sv)[base + u] <= kmax) by {
            lemma_bit_zero(u);
        }
    }
    let mut j: usize = 0;
    while j < wl
        invariant
            cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, j <= wl,
            forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < j && kmin <= lk(sv)[base + u] <= kmax),
        decreases wl - j,
    {
        let k = c.lk[base + j];
        let f: u64 = (k >= kmin) as u64 & (k <= kmax) as u64;
        proof {
            assert(f <= 1 && (f == 1) == (kmin <= k <= kmax)) by (bit_vector)
                requires f == (if k >= kmin { 1u64 } else { 0u64 }) & (if k <= kmax { 1u64 } else { 0u64 });
            assert(!bit(msk, j as u64));
            assert forall|u: u64| u < 64 implies #[trigger] bit(msk | (f << (j as u64)), u)
                == ((u as int) < j + 1 && kmin <= lk(sv)[base + u] <= kmax) by {
                lemma_bit_set(msk, f, j as u64, u);
            }
        }
        msk = msk | (f << (j as u64));
        j = j + 1;
    }
    msk
}

/// The filter mask of the `wl` rows from `base`: bit `u` set exactly when the key of row `base + u` passes the order
/// index's filter (`kidx_maybe`).
pub fn f_mask(c: &Cols, base: usize, wl: usize, ix: &KIdx, Ghost(sv): Ghost<StoresView>) -> (msk: u64)
    requires cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, kidx_ok(*ix),
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < wl && fpass(*ix, lk(sv)[base + u])),
    no_unwind
{
    let mut msk: u64 = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < 0 && fpass(*ix, lk(sv)[base + u])) by {
            lemma_bit_zero(u);
        }
    }
    let mut j: usize = 0;
    while j < wl
        invariant
            cols_ok(*c, sv), 1 <= wl <= 64, base + wl <= c.nl, j <= wl, kidx_ok(*ix),
            forall|u: u64| u < 64 ==> #[trigger] bit(msk, u) == ((u as int) < j && fpass(*ix, lk(sv)[base + u])),
        decreases wl - j,
    {
        let k = c.lk[base + j];
        let f: u64 = if kidx_maybe(ix, k) { 1 } else { 0 };
        proof {
            assert(!bit(msk, j as u64));
            assert forall|u: u64| u < 64 implies #[trigger] bit(msk | (f << (j as u64)), u)
                == ((u as int) < j + 1 && fpass(*ix, lk(sv)[base + u])) by {
                lemma_bit_set(msk, f, j as u64, u);
            }
        }
        msk = msk | (f << (j as u64));
        j = j + 1;
    }
    msk
}

/// The candidate rows of `[i0, i1)` (`lpred`) into `cand[0..m)`: per 64-row word the filter mask (`usef`), or the
/// key mask and the `R` mask only when some key is in range; then the set bits.
fn cand_rows(c: &Cols, i0: usize, i1: usize, kmin: i64, kmax: i64, ix: &KIdx, usef: bool, cand: &mut Vec<usize>,
    tzt: &[u8; 64], Ghost(sv): Ghost<StoresView>) -> (m: usize)
    requires cols_ok(*c, sv), i0 <= i1 <= c.nl, i1 - i0 <= old(cand)@.len(), tzt@.len() == 64, kidx_ok(*ix),
    ensures final(cand)@.len() == old(cand)@.len(), plist(lpred(sv, *ix, kmin, kmax, usef), final(cand)@, m as int, i0 as int, i1 as int),
{
    let ghost q = lpred(sv, *ix, kmin, kmax, usef);
    let mut m: usize = 0;
    let mut base = i0;
    while base < i1
        invariant
            cols_ok(*c, sv), i0 <= base <= i1 <= c.nl, i1 - i0 <= cand@.len(), tzt@.len() == 64, q == lpred(sv, *ix, kmin, kmax, usef),
            kidx_ok(*ix),
            cand@.len() == old(cand)@.len(), m <= base - i0,
            plist(q, cand@, m as int, i0 as int, base as int),
        decreases i1 - base,
    {
        let wl = if i1 - base >= 64 { 64 } else { i1 - base };
        let mut msk: u64 = 0;
        if usef {
            msk = f_mask(c, base, wl, ix, Ghost(sv));
            proof {
                assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)) by {}
            }
        } else {
            let km = k_mask(c, base, wl, kmin, kmax, Ghost(sv));
            if km != 0 {
                let rm = r_mask(c, base, wl, Ghost(sv));
                msk = km & rm;
                proof {
                    assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)) by {
                        lemma_bit_and(km, rm, u);
                    }
                }
            } else {
                proof {
                    assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)) by {
                        lemma_bit_zero(u);
                        assert(!bit(km, u));
                    }
                }
            }
        }
        m = extract_bits(msk, base, wl, cand, m, tzt, Ghost(q), Ghost(i0 as int));
        base = base + wl;
    }
    m
}

/// Rows `[a, b)` of a batch that are not candidates (`lpred`) add no hits.
proof fn lemma_no_r_range(sv: StoresView, dlo: int, dhi: int, a: int, b: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>,
    hr: Seq<int>, lo: int, psh: u64, pmask: u64, cand: Seq<usize>, m: int, i0: int, i1: int, kmin: i64, kmax: i64,
    ix: KIdx, usef: bool)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, a, psh, pmask), lo <= a <= b,
        plist(lpred(sv, ix, kmin, kmax, usef), cand, m, i0, i1), kidx_ok(ix), ix.mem@ == omem(sv, dlo, dhi),
        i0 <= a, b <= i1, krange(sv, dlo, dhi, kmin, kmax),
        forall|x: int| 0 <= x < m ==> (#[trigger] cand[x] < a || cand[x] >= b),
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, b, psh, pmask),
{
    assert forall|x: int| #![trigger hr[x]] #![trigger ha[x]] #![trigger hv[x]] #![trigger hb[x]] 0 <= x < hr.len() implies lo <= hr[x] < b
        && hitk(sv, dlo, dhi, ha[x], hr[x]) && hv[x] as int == lval(sv, hr[x]) && vbound(hv[x] as int)
        && hb[x] as int == kpart(ha[x], psh, pmask) && hb[x] <= pmask by {
        assert(lo <= hr[x] < a);
    }
    assert forall|k: i64, i2: int| lo <= i2 < b && #[trigger] hitk(sv, dlo, dhi, k, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == k by {
        if i2 >= a {
            let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, k, j) && ok(sv)[j] == lk(sv)[i2];
            assert(orow(sv, dlo, dhi, j, lk(sv)[i2], k));
            assert(omem(sv, dlo, dhi)(lk(sv)[i2], k));
            if usef { lemma_fpass(ix, lk(sv)[i2], k); }
            assert(lpred(sv, ix, kmin, kmax, usef)(i2));
            let x = choose|x: int| 0 <= x < m && cand[x] == i2;
            assert(cand[x] < a || cand[x] >= b);
        }
    }
}

/// A row that is not an `R` row hits no custkey.
proof fn lemma_not_r(sv: StoresView, dlo: int, dhi: int, i: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, psh: u64, pmask: u64)
    requires !is_r(sv, i), lo <= i, hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, psh, pmask),
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i + 1, psh, pmask),
{
    assert forall|k: i64, i2: int| lo <= i2 < i + 1 && #[trigger] hitk(sv, dlo, dhi, k, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == k by {
        if i2 == i { assert(!hitk(sv, dlo, dhi, k, i2)); }
    }
}

/// A probe hit: the line hits the custkey `v`.
proof fn lemma_probe_hit(sv: StoresView, dlo: int, dhi: int, mem: spec_fn(i64, i64) -> bool, i: int, v: i64)
    requires mem == omem(sv, dlo, dhi), mem(lk(sv)[i], v), is_r(sv, i), 0 <= i < n_l(sv),
    ensures hitk(sv, dlo, dhi, v, i),
{
    let j = choose|j: int| #[trigger] orow(sv, dlo, dhi, j, lk(sv)[i], v);
    assert(kmatch(sv, dlo, dhi, v, j) && ok(sv)[j] == lk(sv)[i]);
}

proof fn lemma_hits_push(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, i: int, psh: u64, pmask: u64, v: i64, val: i128, p: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, psh, pmask), hitk(sv, dlo, dhi, v, i),
        val as int == lval(sv, i), vbound(val as int), lo <= i, p as int == kpart(v, psh, pmask), p <= pmask, pmask < 0x1_0000,
        keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures hits_inv(sv, dlo, dhi, ha.push(v), hv.push(val), hb.push(p as u32), hr.push(i), lo, i + 1, psh, pmask),
{
    let (ha2, hv2, hb2, hr2) = (ha.push(v), hv.push(val), hb.push(p as u32), hr.push(i));
    assert forall|x: int| #![trigger hr2[x]] #![trigger ha2[x]] #![trigger hv2[x]] #![trigger hb2[x]] 0 <= x < hr2.len() implies lo <= hr2[x] < i + 1
        && hitk(sv, dlo, dhi, ha2[x], hr2[x]) && hv2[x] as int == lval(sv, hr2[x]) && vbound(hv2[x] as int)
        && hb2[x] as int == kpart(ha2[x], psh, pmask) && hb2[x] <= pmask by {
        if x < hr.len() { assert(hr2[x] == hr[x] && ha2[x] == ha[x] && hv2[x] == hv[x] && hb2[x] == hb[x]); }
    }
    assert forall|x: int, y: int| 0 <= x < y < hr2.len() implies #[trigger] hr2[x] < #[trigger] hr2[y] by {
        if y < hr.len() { assert(hr2[x] == hr[x] && hr2[y] == hr[y]); } else { assert(hr2[x] == hr[x]); assert(hr[x] < i); }
    }
    assert forall|k: i64, i2: int| lo <= i2 < i + 1 && #[trigger] hitk(sv, dlo, dhi, k, i2) implies
        exists|x: int| 0 <= x < hr2.len() && #[trigger] hr2[x] == i2 && ha2[x] == k by {
        if i2 < i {
            let x = choose|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == k;
            assert(hr2[x] == i2 && ha2[x] == k);
        } else {
            lemma_hitk_unique(sv, dlo, dhi, k, v, i);
            assert(hr2[hr.len() as int] == i2 && ha2[hr.len() as int] == k);
        }
    }
}

/// A probe miss: no custkey hits the line.
proof fn lemma_probe_miss(sv: StoresView, dlo: int, dhi: int, mem: spec_fn(i64, i64) -> bool, i: int,
    ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>, lo: int, psh: u64, pmask: u64)
    requires
        mem == omem(sv, dlo, dhi), forall|v: i64| !#[trigger] mem(lk(sv)[i], v), 0 <= i < n_l(sv), lo <= i,
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, psh, pmask),
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i + 1, psh, pmask),
{
    assert forall|k: i64, i2: int| lo <= i2 < i + 1 && #[trigger] hitk(sv, dlo, dhi, k, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == k by {
        if i2 == i {
            let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] kmatch(sv, dlo, dhi, k, j) && ok(sv)[j] == lk(sv)[i];
            assert(orow(sv, dlo, dhi, j, lk(sv)[i], k));
            assert(mem(lk(sv)[i], k));
        }
    }
}

/// The sorted hits form the task's output.
proof fn lemma_lout(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_out(sv, dlo, dhi, o, lo, hi, psh, pmask),
{
    lemma_lout_shape(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, psh, pmask);
    lemma_lout_hits(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, psh, pmask);
    lemma_lout_bkt(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, psh, pmask);
    lemma_lout_asc(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, psh, pmask);
    lemma_lout_comp(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, psh, pmask);
}

proof fn lemma_lout_shape(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_shape(o, pmask + 1),
{
    reveal(l_shape);
    lemma_csr_wf(hb, pmask + 1, o.off@, perm, ls);
}

proof fn lemma_lout_hits(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_hits(sv, dlo, dhi, o, lo, hi),
{
    reveal(l_hits);
    lemma_csr_wf(hb, pmask + 1, o.off@, perm, ls);
    assert forall|q: int| #![trigger o.hr@[q]] #![trigger o.ha@[q]] #![trigger o.hv@[q]] 0 <= q < o.ha@.len() implies lo <= o.hr@[q] < hi
        && hitk(sv, dlo, dhi, o.ha@[q], o.hr@[q]) && o.hv@[q] as int == lval(sv, o.hr@[q]) && vbound(o.hv@[q] as int) by {
        let x = perm[q] as int;
        assert(o.ha@[q] == ha[x] && o.hr@[q] == hr[x]);
        assert(lo <= hr[x] < hi);
    }
}

proof fn lemma_lout_bkt(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_bkt(o, psh, pmask),
{
    reveal(l_bkt);
    let nbk = pmask + 1;
    let off = o.off@;
    lemma_csr_wf(hb, nbk, off, perm, ls);
    assert forall|b: int, q: int| #![trigger off[b], o.ha@[q]] 0 <= b <= pmask && off[b] <= q < off[b + 1] implies kpart(o.ha@[q], psh, pmask) == b by {
        lemma_csr_slot(hb, nbk, off, perm, ls, b, q);
        let x = perm[q] as int;
        assert(o.ha@[q] == ha[x]);
        assert(lo <= hr[x] < hi);
    }
}

proof fn lemma_lout_asc(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_asc(o, pmask + 1),
{
    reveal(l_asc);
    let nbk = pmask + 1;
    let off = o.off@;
    lemma_csr_wf(hb, nbk, off, perm, ls);
    assert forall|b: int, q1: int, q2: int| #![trigger off[b], o.hr@[q1], o.hr@[q2]]
        0 <= b < nbk && off[b] <= q1 < q2 < off[b + 1] implies o.hr@[q1] < o.hr@[q2] by {
        lemma_csr_slot(hb, nbk, off, perm, ls, b, q1);
        lemma_csr_slot(hb, nbk, off, perm, ls, b, q2);
        lemma_csr_asc(hb, nbk, off, perm, ls, b, q1 - off[b], q2 - off[b]);
        let x1 = perm[q1] as int;
        let x2 = perm[q2] as int;
        assert(hr[x1] < hr[x2]);
    }
}

proof fn lemma_lout_comp(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, psh: u64, pmask: u64)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, psh, pmask), csr_ok(hb, pmask + 1, o.off@, perm, ls),
        o.ha@.len() == ha.len(),
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_comp(sv, dlo, dhi, o, lo, hi, psh, pmask),
{
    reveal(l_comp);
    let nbk = pmask + 1;
    let off = o.off@;
    lemma_csr_wf(hb, nbk, off, perm, ls);
    assert forall|k: i64, i: int| lo <= i < hi && #[trigger] hitk(sv, dlo, dhi, k, i) implies
        lrows(o, kpart(k, psh, pmask)).contains(i) by {
        let x = choose|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i && ha[x] == k;
        let j = lemma_csr_find(hb, nbk, off, perm, ls, x);
        let b = hb[x] as int;
        let q = off[b] + j;
        assert(o.hr@[q] == hr[x]);
        let l = lrows(o, b);
        assert(l[j] == o.hr@[q]);
    }
}

/// The lineitem tasks' outputs over the ranges `lsr`.
pub open spec fn louts_ok(sv: StoresView, dlo: int, dhi: int, outs: Seq<LOut>, lsr: Seq<int>, psh: u64, pmask: u64) -> bool {
    let nt = outs.len() as int;
    &&& nt >= 1 && lsr.len() == nt + 1 && lsr[0] == 0 && lsr[nt] == n_l(sv)
    &&& forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1]
    &&& forall|u: int| 0 <= u < nt ==> l_out(sv, dlo, dhi, #[trigger] outs[u], lsr[u], lsr[u + 1], psh, pmask)
}

/// The lineitem probe tasks over `workers` equal row ranges.
fn run_probes(c: &Cols, oarc: Arc<KIdx>, kmin: i64, kmax: i64, usef: bool, workers: usize, psh: u64, pmask: u64, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: (Vec<LOut>, Ghost<Seq<int>>))
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.nl < 0x8000_0000_0000,
        kidx_ok(*oarc), oarc.mem@ == omem(sv, c.dlo as int, c.dhi as int), psh < 64, pmask < 0x1_0000,
        krange(sv, c.dlo as int, c.dhi as int, kmin, kmax),
    ensures louts_ok(sv, c.dlo as int, c.dhi as int, r.0@, r.1@, psh, pmask),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let nl = c.nl;
    let lt = workers;
    let mut ltasks: Vec<LTask> = Vec::with_capacity(lt);
    let ghost mut lsr: Seq<int> = seq![0int];
    proof { lemma_rbound(0, nl as int, lt as int); }
    let mut u: usize = 0;
    while u < lt
        invariant
            cols_ok(*c, sv), nl == c.nl, nl < 0x8000_0000_0000, lt == workers, workers <= 64,
            u <= lt, ltasks@.len() == u, lsr.len() == u + 1, lsr[0] == 0, kidx_ok(*oarc), oarc.mem@ == omem(sv, dlo, dhi),
            dlo == c.dlo, dhi == c.dhi, psh < 64, pmask < 0x1_0000, krange(sv, dlo, dhi, kmin, kmax),
            forall|w: int| 0 <= w <= u ==> #[trigger] lsr[w] == rbound(w, nl as int, lt as int),
            forall|w: int| 0 <= w < u ==> (#[trigger] ltasks@[w]).pre() && ltasks@[w].sv@ == sv && ltasks@[w].c == *c
                && ltasks@[w].lo == lsr[w] && ltasks@[w].hi == lsr[w + 1] && ltasks@[w].psh == psh && ltasks@[w].pmask == pmask,
        decreases lt - u,
    {
        proof {
            lemma_rbound(u as int, nl as int, lt as int);
            assert((u + 1) * nl <= 128 * 0x8000_0000_0000) by (nonlinear_arith) requires u + 1 <= lt, lt <= 128, nl < 0x8000_0000_0000;
            assert(u * nl <= (u + 1) * nl) by (nonlinear_arith) requires nl >= 0;
        }
        let lo = ((u as u64) * (nl as u64) / (lt as u64)) as usize;
        let hi = (((u + 1) as u64) * (nl as u64) / (lt as u64)) as usize;
        ltasks.push(LTask { c: *c, lo, hi, ix: oarc.clone(), kmin, kmax, usef, psh, pmask, sv: Ghost(sv) });
        proof { lsr = lsr.push(hi as int); }
        u = u + 1;
    }
    let ghost ltv = ltasks@;
    let louts = match fork_join(dispatch, ltasks) {
        Ok(o) => o,
        Err(_) => { proof { assert(false); } Vec::new() },
    };
    let ghost lo_s = louts@;
    proof {
        assert forall|w: int| 0 <= w < lt implies #[trigger] lsr[w] <= lsr[w + 1] by { lemma_rbound(w, nl as int, lt as int); }
        assert forall|w: int| 0 <= w < lt implies l_out(sv, dlo, dhi, #[trigger] lo_s[w], lsr[w], lsr[w + 1], psh, pmask) by {
            assert(ltv[w].post(lo_s[w]));
        }
        lemma_rbound((lt - 1) as int, nl as int, lt as int);
    }
    (louts, Ghost(lsr))
}

// ------------------------------------------------------------------------------------------------ 4. the path

/// The smallest and the largest key of the index (`kmin > kmax` when it is empty), from its partitions' ranges:
/// every key of its relation lies in `[kmin, kmax]`.
fn key_range(ix: &KIdx) -> (r: (i64, i64))
    requires kidx_ok(*ix),
    ensures forall|k: i64, v: i64| #[trigger] (ix.mem@)(k, v) ==> r.0 <= k <= r.1,
{
    if ix.dn {
        return (ix.dlo, ix.dkmax);
    }
    let mut kmin: i64 = i64::MAX;
    let mut kmax: i64 = i64::MIN;
    let mut p: usize = 0;
    while p < ix.parts.len()
        invariant
            kidx_ok(*ix), p <= ix.parts@.len(),
            forall|p2: int| 0 <= p2 < p ==> kmin <= (#[trigger] ix.parts@[p2]).kmin && ix.parts@[p2].kmax <= kmax,
        decreases ix.parts@.len() - p,
    {
        let pt = &ix.parts[p];
        if pt.kmin < kmin { kmin = pt.kmin; }
        if pt.kmax > kmax { kmax = pt.kmax; }
        p = p + 1;
    }
    proof {
        assert forall|k: i64, v: i64| #[trigger] (ix.mem@)(k, v) implies kmin <= k <= kmax by {
            let p = kpart(k, ix.psh, ix.pmask);
            lemma_and_le(hkey(k) >> ix.psh, ix.pmask);
            reveal(kpart);
            assert(0 <= p <= ix.pmask);
            let pt = ix.parts@[p];
            assert(kpart_ok(pt, p, ix.psh, ix.pmask, ix.mem@));
            let q = choose|q: int| pt.off@[kbkt(k, pt.sh, pt.mask)] <= q < pt.off@[kbkt(k, pt.sh, pt.mask) + 1] && #[trigger] pt.keys@[q] == k;
            lemma_kbkt_le(k, pt.sh, pt.mask);
            assert(pt.off@[0] <= pt.off@[kbkt(k, pt.sh, pt.mask)]);
            assert(pt.off@[kbkt(k, pt.sh, pt.mask) + 1] <= pt.off@[pt.mask + 1]);
            assert(pt.kmin <= pt.keys@[q] <= pt.kmax);
            assert(kmin <= ix.parts@[p].kmin && ix.parts@[p].kmax <= kmax);
        }
    }
    (kmin, kmax)
}

/// Partition bits for about `per` entries per partition and at least `workers` partitions (one task each: every task
/// costs the calling thread a dispatch): the smallest `pb` in `[2, 12]` with `2^pb >= workers` and `2^pb * per >= n` (12 when none); `(psh, pmask) = (64 - pb, 2^pb - 1)`.
fn part_bits(n: usize, per: usize, workers: usize) -> (r: (u64, u64))
    requires 1 <= workers <= MAX_WORKERS, 1 <= per <= 0x10_0000,
    ensures r.0 < 64, r.1 < 0x1_0000,
{
    // partitions needed for `per` entries each: ceil(n / per)
    let q: u64 = (n as u64) / (per as u64);
    proof { assert(q <= n as u64) by (nonlinear_arith) requires q == (n as u64) / (per as u64), per >= 1; }
    let need: u64 = if q < 0xFFFF_FFFF { q + 1 } else { q };
    let mut pb: u64 = 2;
    let mut np: u64 = 4;
    while pb < 12 && np <= 2048 && (np < workers as u64 || np < need)
        invariant 2 <= pb <= 12, 4 <= np <= 4096, workers <= 64, per <= 0x10_0000,
        decreases 12 - pb,
    {
        pb = pb + 1;
        np = np * 2;
    }
    (64 - pb, np - 1)
}

/// The hash path: a top-`TOPN` list of all groups (`fast_ok`), `None` when a weight leaves `i128`.
pub fn hash_path(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<Top>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, 1 <= c.nc < 0x8000_0000, c.no < 0x8000_0000_0000,
        c.nl < 0x8000_0000_0000,
    ensures r matches Ok(Some(t)) ==> fast_ok(t, sv, c.dlo as int, c.dhi as int),
{
    // 1. the order index: partitions of about 2^20 orders of the table
    let (opsh, opmask) = part_bits(c.no, 0x10_0000, workers);
    let oix = build_oidx(c, workers, opsh, opmask, dispatch, Ghost(sv));
    // the window orders: an upper bound of the custkeys with hits; partitions of about 32768 of them (fewer sums
    // tasks: each task has a fixed cost on the calling thread)
    let nwin = kidx_len(&oix);
    let (apsh, apmask) = part_bits(nwin, 32768, workers);
    let (kmin, kmax) = key_range(&oix);
    // 2. line probes
    let oarc = Arc::new(oix);
    // filter first (a key test per line, the flag only of lines that pass) when the window holds at most 1/8 of
    // the orders; else flags first (the flags of every line, a probe per `R` line in the key range)
    let usef = (nwin as u64) * 8 <= c.no as u64;
    let (louts, Ghost(lsr)) = run_probes(c, oarc, kmin, kmax, usef, workers, apsh, apmask, dispatch, Ghost(sv));
    let nt = louts.len();
    // 3. sums per custkey (a hot partition in several segments), 4. customers and merge
    let (aggs, sg) = match run_sums(louts, Ghost(lsr), apsh, apmask, workers, dispatch, Ghost(sv), Ghost(c.dlo as int),
        Ghost(c.dhi as int)) {
        Some(a) => a,
        None => return Ok(None),
    };
    Ok(run_custs(c, aggs, sg, Ghost(lsr), nt, apsh, apmask, workers, dispatch, Ghost(sv)))
}

} // verus!
