//! The row path (`hash_path`): the top customers when the customer keys are positional (`c_custkey[r] ==
//! c_custkey[0] + r` for every row, checked over the whole column; `None` otherwise), for any order of the orders and
//! lineitem rows. A customer's row is its key minus the first key, so the sums are kept per customer row in
//! direct-addressed buckets of `CPB2` rows.
//!
//! 1. The order index: `OTask` producers take the orders in the window whose customer exists and index
//!    `o_orderkey -> customer row` (`omem`, `common::kidx`).
//! 2. `LTask`s (2*workers equal lineitem ranges) take the `R` rows, or (window of at most 1/8 of the orders) the rows
//!    whose key passes the index's filter and then their flag (`l_cands`), probe their key in the order index; a hit
//!    is `(customer row, line value)`, and the hits of a task are sorted by customer bucket (a counting sort keeps
//!    row order).
//! 3. `ATask`s sum each bucket's hits of all `LTask`s per customer in `i128` (`sum`, and the weight
//!    `Σ(|value| + 1)`, checked against `i128::MAX`), and keep their top-`TOPN` customers whose nation exists.
//! 4. The top lists are merged (`plan::merge_tops`).
//! Cost: one pass over `c_custkey`, one over the orders' dates, one over `l_returnflag`, a probe per `R` row, and work
//! per hit; memory per qualifying order and per hit. A weight beyond `i128::MAX` returns `None`.
//! Correctness: the per-customer sums over lines are the statement's totals by `exch::lemma_exchange`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::spec::numeric::abs;
use crate::link::expr::i128_max;
use crate::agent::cols::*;
use crate::agent::normal::*;
use crate::agent::xcols::*;
use crate::agent::answer::*;
use crate::agent::exch::*;
use crate::agent::scan::is_r_exec;
use crate::link::query::text_at;
use crate::agent::general::line_value;
use crate::agent::cagg::{TOPN, cval, cust_pos, grange, lemma_grange, nation_of, sel_inv, lemma_part_top, bstart, COut};
use crate::agent::plan::{fast_ok, part_ok, merge_tops, lemma_find_range};
use crate::agent::common::topn::*;
use crate::agent::common::filter_sum::*;
use crate::agent::common::csr::*;
use crate::agent::common::kidx::*;
use crate::agent::common::bits::*;
use crate::agent::common::bitlist::*;
use crate::agent::common::tz::tz_table_array;

verus! {

/// Customer rows per aggregation bucket: two `i128` accumulators each, 1 MB per bucket.
pub const CPB2: usize = 32768;

// ------------------------------------------------------------------------------------------------ 1. customer map

/// The customer key map: positional keys (the only map of this path).
pub enum CMap {
    Pos,
}

pub open spec fn cmap_ok(m: CMap, c: Cols, sv: StoresView) -> bool {
    match m {
        CMap::Pos => cust_pos(sv, c.cbase as int, 0, n_c(sv)),
    }
}

/// No customer row has key `key`.
pub open spec fn cnone(sv: StoresView, key: i64) -> bool {
    forall|a: int| 0 <= a < n_c(sv) ==> #[trigger] ck(sv)[a] != key
}

pub fn cmap_clone(m: &CMap) -> (r: CMap)
    ensures r == *m,
{
    match m {
        CMap::Pos => CMap::Pos,
    }
}

/// The customer row of key `key`, `None` when there is none.
pub fn cmap_get(m: &CMap, c: &Cols, key: i64, Ghost(sv): Ghost<StoresView>) -> (r: Option<usize>)
    requires cmap_ok(*m, *c, sv), cols_ok(*c, sv), c.nc < 0x8000_0000,
    ensures
        r matches Some(a) ==> a < c.nc && ck(sv)[a as int] == key,
        r is None ==> cnone(sv, key),
    no_unwind
{
    match m {
        CMap::Pos => {
            let d: i128 = key as i128 - c.cbase as i128;
            if d >= 0 && d < c.nc as i128 {
                proof { assert(ck(sv)[d as int] as int == c.cbase + d); }
                Some(d as usize)
            } else {
                proof {
                    assert forall|a: int| 0 <= a < n_c(sv) implies #[trigger] ck(sv)[a] != key by {
                        assert(ck(sv)[a] as int == c.cbase + a);
                    }
                }
                None
            }
        },
    }
}

/// Whether every customer key is positional (`c_custkey[r] == c_custkey[0] + r`).
fn cust_positional(c: &Cols, Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires cols_ok(*c, sv),
    ensures r ==> cust_pos(sv, c.cbase as int, 0, n_c(sv)),
{
    let mut a: usize = 0;
    while a < c.nc
        invariant cols_ok(*c, sv), a <= c.nc, cust_pos(sv, c.cbase as int, 0, a as int),
        decreases c.nc - a,
    {
        if c.ck[a] as i128 != c.cbase as i128 + a as i128 {
            return false;
        }
        a = a + 1;
    }
    true
}

/// `t` equal ranges over `n` rows: range `u` is `[u * n / t, (u + 1) * n / t)`.
pub open spec fn rbound(u: int, n: int, t: int) -> int { u * n / t }

proof fn lemma_rbound(u: int, n: int, t: int)
    requires 0 <= u < t, n >= 0, t >= 1,
    ensures 0 <= rbound(u, n, t) <= rbound(u + 1, n, t) <= n, rbound(0, n, t) == 0, rbound(t, n, t) == n,
{
    assert(0 <= u * n / t <= (u + 1) * n / t) by (nonlinear_arith) requires 0 <= u, n >= 0, t >= 1;
    assert((u + 1) * n / t <= n) by (nonlinear_arith) requires u + 1 <= t, n >= 0, t >= 1;
    assert(0 * n / t == 0) by (nonlinear_arith) requires t >= 1;
    assert(t * n / t == n) by (nonlinear_arith) requires t >= 1;
}

/// The ranges `rbound(u)` cover `[0, n)`: the range of row `i`.
proof fn lemma_rfind(n: int, t: int, i: int) -> (u: int)
    requires t >= 1, n >= 0, 0 <= i < n,
    ensures 0 <= u < t, rbound(u, n, t) <= i < rbound(u + 1, n, t),
{
    let s = Seq::new((t + 1) as nat, |u: int| rbound(u, n, t));
    assert forall|w: int| 0 <= w < t implies #[trigger] s[w] <= s[w + 1] by { lemma_rbound(w, n, t); }
    lemma_rbound(0, n, t);
    lemma_rbound(t - 1, n, t);
    lemma_find_range(s, t, i)
}

/// Orders row `j` is in the window, has key `k`, and its customer is row `v`.
pub open spec fn orow(sv: StoresView, dlo: int, dhi: int, j: int, k: i64, v: i64) -> bool {
    0 <= j < n_o(sv) && win(sv, dlo, dhi, j) && ok(sv)[j] == k && 0 <= v < n_c(sv) && ck(sv)[v as int] == oc(sv)[j]
}

/// The order index relation: some order in the window has key `k` and customer row `v`.
pub open spec fn omem(sv: StoresView, dlo: int, dhi: int) -> spec_fn(i64, i64) -> bool {
    |k: i64, v: i64| exists|j: int| #[trigger] orow(sv, dlo, dhi, j, k, v)
}

pub struct OTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub cm: CMap,
    pub psh: u64,
    pub pmask: u64,
    pub sv: Ghost<StoresView>,
}

/// An order producer's split: the pairs of the window orders of `[lo, hi)` whose customer exists.
pub open spec fn o_out(sv: StoresView, dlo: int, dhi: int, sp: PSplit, lo: int, hi: int, psh: u64, pmask: u64) -> bool {
    &&& split_wf(sp, psh, pmask) && split_same(sp, psh, pmask) && split_rng(sp)
    &&& forall|x: int| 0 <= x < sp.ik@.len() ==> lo <= #[trigger] sp.rows@[x] < hi
            && orow(sv, dlo, dhi, sp.rows@[x], sp.ik@[x], sp.iv@[x])
    &&& forall|j: int| lo <= j < hi && #[trigger] win(sv, dlo, dhi, j) ==> sp.rows@.contains(j) || cnone(sv, oc(sv)[j])
}

impl WorkerTask for OTask {
    type Output = PSplit;

    open spec fn pre(&self) -> bool {
        cols_ok(self.c, self.sv@) && self.lo <= self.hi <= self.c.no && self.c.nc < 0x8000_0000 && self.psh < 64
            && self.pmask < 0x1_0000 && cmap_ok(self.cm, self.c, self.sv@)
    }

    open spec fn post(&self, out: PSplit) -> bool {
        o_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, self.lo as int, self.hi as int, self.psh, self.pmask)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: PSplit) {
        let OTask { c, lo, hi, cm, psh, pmask, sv } = self;
        let ghost sv = sv@;
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        // sized once: a vector grown by push re-maps its memory, and re-maps serialize the threads of the process
        let mut keys: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut vals: Vec<i64> = Vec::with_capacity(hi - lo);
        let ghost mut rows: Seq<int> = Seq::empty();
        let mut j = lo;
        while j < hi
            invariant
                cols_ok(c, sv), lo <= j <= hi, hi <= c.no, c.nc < 0x8000_0000, cmap_ok(cm, c, sv), dlo == c.dlo, dhi == c.dhi,
                keys@.len() == rows.len(), vals@.len() == rows.len(),
                forall|x: int| 0 <= x < rows.len() ==> lo <= #[trigger] rows[x] < j && orow(sv, dlo, dhi, rows[x], keys@[x], vals@[x]),
                forall|j2: int| lo <= j2 < j && #[trigger] win(sv, dlo, dhi, j2) ==> rows.contains(j2) || cnone(sv, oc(sv)[j2]),
            decreases hi - j,
        {
            let d = c.od[j] as i64;
            proof { assert(od(sv)[j as int] == c.od@[j as int]); }
            if d >= c.dlo && d < c.dhi {
                match cmap_get(&cm, &c, c.oc[j], Ghost(sv)) {
                    Some(a) => {
                        let ghost r0 = rows;
                        keys.push(c.ok[j]);
                        vals.push(a as i64);
                        proof {
                            rows = rows.push(j as int);
                            assert(rows[r0.len() as int] == j);
                            assert forall|j2: int| lo <= j2 < j + 1 && #[trigger] win(sv, dlo, dhi, j2) implies
                                rows.contains(j2) || cnone(sv, oc(sv)[j2]) by {
                                if j2 < j && r0.contains(j2) {
                                    let x = choose|x: int| 0 <= x < r0.len() && r0[x] == j2;
                                    assert(rows[x] == j2);
                                }
                            }
                            assert forall|x: int| 0 <= x < rows.len() implies lo <= #[trigger] rows[x] < j + 1
                                && orow(sv, dlo, dhi, rows[x], keys@[x], vals@[x]) by {
                                if x < r0.len() { assert(rows[x] == r0[x]); }
                            }
                        }
                    },
                    None => {},
                }
            }
            j = j + 1;
        }
        split_parts(&keys, &vals, Ghost(rows), psh, pmask)
    }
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
        assert(!cnone(sv, oc(sv)[j])) by { assert(ck(sv)[v as int] == oc(sv)[j]); }
        assert(os[t].rows@.contains(j));
        let x = choose|x: int| 0 <= x < os[t].rows@.len() && os[t].rows@[x] == j;
        assert(orow(sv, dlo, dhi, os[t].rows@[x], os[t].ik@[x], os[t].iv@[x]));
        let q = os[t].pos@[x];
        assert(os[t].off@[kpart(os[t].ik@[x], psh, pmask)] <= q < os[t].off@[kpart(os[t].ik@[x], psh, pmask) + 1]
            && os[t].keys@[q] == os[t].ik@[x]);
    }
}

/// The order index (window orders with a customer, by key).
fn build_oidx(c: &Cols, cm: &CMap, nt: usize, psh: u64, pmask: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>) -> (ix: KIdx)
    requires cols_ok(*c, sv), c.nc < 0x8000_0000, c.no < 0x8000_0000_0000, 1 <= nt <= 4096, psh < 64, pmask < 0x1_0000,
        cmap_ok(*cm, *c, sv),
    ensures kidx_ok(ix), ix.mem@ == omem(sv, c.dlo as int, c.dhi as int),
{
    let no = c.no;
    let mut tasks: Vec<OTask> = Vec::with_capacity(nt);
    let mut u: usize = 0;
    while u < nt
        invariant
            cols_ok(*c, sv), no == c.no, no < 0x8000_0000_0000, c.nc < 0x8000_0000, 1 <= nt <= 4096, u <= nt, tasks@.len() == u,
            psh < 64, pmask < 0x1_0000, cmap_ok(*cm, *c, sv),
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
        tasks.push(OTask { c: *c, lo, hi, cm: cmap_clone(cm), psh, pmask, sv: Ghost(sv) });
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

// ------------------------------------------------------------------------------------------------ 3. line probes

/// The hits of a lineitem task, sorted by customer bucket (`CPB2` rows per bucket).
pub struct LOut {
    pub off: Vec<usize>,
    pub ha: Vec<i64>,
    pub hv: Vec<i128>,
    pub hr: Ghost<Seq<int>>,
}

/// The rows of bucket `b`'s hits, ascending.
pub open spec fn lrows(o: LOut, b: int) -> Seq<int> { o.hr@.subrange(o.off@[b] as int, o.off@[b + 1] as int) }

/// A lineitem task's hits (see `LOut`): every hit is a line of `[lo, hi)` with its customer and value; bucket
/// slices hold their customers' hits in row order, and every hitting line of `[lo, hi)` is in its bucket. Each part
/// is opaque; the `lemma_lout_*` accessors reveal what they need.
pub open spec fn l_out(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, nbk: int) -> bool {
    l_shape(o, nbk) && l_hits(sv, dlo, dhi, o, lo, hi) && l_bkt(o, nbk) && l_asc(o, nbk) && l_comp(sv, dlo, dhi, o, lo, hi)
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
        && 0 <= o.ha@[q] < n_c(sv) && hitc(sv, dlo, dhi, o.ha@[q] as int, o.hr@[q]) && o.hv@[q] as int == lval(sv, o.hr@[q])
}

#[verifier::opaque]
pub open spec fn l_bkt(o: LOut, nbk: int) -> bool {
    forall|b: int, q: int| #![trigger o.off@[b], o.ha@[q]] 0 <= b < nbk && o.off@[b] <= q < o.off@[b + 1] ==> (o.ha@[q] as int) / (CPB2 as int) == b
}

#[verifier::opaque]
pub open spec fn l_asc(o: LOut, nbk: int) -> bool {
    forall|b: int, q1: int, q2: int| #![trigger o.off@[b], o.hr@[q1], o.hr@[q2]]
        0 <= b < nbk && o.off@[b] <= q1 < q2 < o.off@[b + 1] ==> o.hr@[q1] < o.hr@[q2]
}

#[verifier::opaque]
pub open spec fn l_comp(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int) -> bool {
    forall|a: int, i: int| lo <= i < hi && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i) ==>
        lrows(o, a / (CPB2 as int)).contains(i)
}

/// The shape of a lineitem task's output.
pub proof fn lemma_lout_wf(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, nbk: int, b: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, nbk), 0 <= b < nbk,
    ensures
        o.off@.len() == nbk + 1, o.hv@.len() == o.ha@.len(), o.hr@.len() == o.ha@.len(), o.off@[0] == 0,
        o.off@[nbk] == o.ha@.len(), o.off@[b] <= o.off@[b + 1] <= o.ha@.len(),
{
    reveal(l_shape);
    assert(o.off@[b] <= o.off@[b + 1]);
    assert(o.off@[b + 1] <= o.off@[nbk]);
}

/// Hit `q` of bucket `b`'s slice.
pub proof fn lemma_lout_hit(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, nbk: int, b: int, q: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, nbk), 0 <= b < nbk, o.off@[b] <= q < o.off@[b + 1],
    ensures
        q < o.ha@.len(), lo <= o.hr@[q] < hi, 0 <= o.ha@[q] < n_c(sv), hitc(sv, dlo, dhi, o.ha@[q] as int, o.hr@[q]),
        o.hv@[q] as int == lval(sv, o.hr@[q]), (o.ha@[q] as int) / (CPB2 as int) == b,
        lrows(o, b)[q - o.off@[b]] == o.hr@[q], lrows(o, b).len() == o.off@[b + 1] - o.off@[b],
{
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, nbk, b);
    reveal(l_hits);
    reveal(l_bkt);
    assert(lo <= o.hr@[q] < hi);
    assert(o.off@[b] <= q < o.off@[b + 1]);
}

/// Bucket `b`'s rows ascend within `[lo, hi)` and hold every line of `[lo, hi)` hitting a customer `a` of bucket `b`.
pub proof fn lemma_lout_rows(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, nbk: int, b: int, a: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, nbk), 0 <= b < nbk, 0 <= a < n_c(sv), a / (CPB2 as int) == b,
    ensures ({
        let rows = lrows(o, b);
        &&& forall|p: int, r: int| 0 <= p < r < rows.len() ==> #[trigger] rows[p] < #[trigger] rows[r]
        &&& forall|p: int| 0 <= p < rows.len() ==> lo <= #[trigger] rows[p] < hi
        &&& forall|j: int| lo <= j < hi && hitc(sv, dlo, dhi, a, j) ==> #[trigger] rows.contains(j)
    }),
{
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, nbk, b);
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
    assert forall|j: int| lo <= j < hi && hitc(sv, dlo, dhi, a, j) implies #[trigger] rows.contains(j) by {}
}

pub struct LTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub ix: Arc<KIdx>,
    pub usef: bool,
    pub nbk: usize,
    pub sv: Ghost<StoresView>,
}

/// The pre-sort hits: rows ascending in `[lo, i)`, each with its customer and value, and complete up to `i`.
pub open spec fn hits_inv(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, i: int, nbk: int) -> bool {
    &&& ha.len() == hr.len() && hv.len() == hr.len() && hb.len() == hr.len()
    &&& forall|x: int| #![trigger hr[x]] #![trigger ha[x]] #![trigger hv[x]] #![trigger hb[x]] 0 <= x < hr.len() ==> lo <= hr[x] < i && 0 <= ha[x] < n_c(sv)
            && hitc(sv, dlo, dhi, ha[x] as int, hr[x]) && hv[x] as int == lval(sv, hr[x])
            && hb[x] as int == (ha[x] as int) / (CPB2 as int) && hb[x] < nbk
    &&& forall|x: int, y: int| 0 <= x < y < hr.len() ==> #[trigger] hr[x] < #[trigger] hr[y]
    &&& forall|a: int, i2: int| lo <= i2 < i && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i2) ==>
            exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == a
}

impl WorkerTask for LTask {
    type Output = LOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && self.lo <= self.hi <= self.c.nl && self.c.nc < 0x8000_0000
        &&& kidx_ok(*self.ix) && self.ix.mem@ == omem(self.sv@, self.c.dlo as int, self.c.dhi as int)
        &&& 1 <= self.nbk <= 0x1_0000 && self.c.nc <= self.nbk * CPB2
    }

    open spec fn post(&self, out: LOut) -> bool {
        l_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, self.lo as int, self.hi as int, self.nbk as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: LOut) {
        let LTask { c, lo, hi, ix, usef, nbk, sv } = self;
        let ghost sv = sv@;
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        let ix: &KIdx = &*ix;
        let tzt = tz_table_array();
        // sized once: a vector grown by push re-maps its memory, and re-maps serialize the threads of the process
        let mut ha: Vec<i64> = Vec::with_capacity(hi - lo);
        let mut hv: Vec<i128> = Vec::with_capacity(hi - lo);
        let mut hb: Vec<u32> = Vec::with_capacity(hi - lo);
        let ghost mut hr: Seq<int> = Seq::empty();
        // batches of LBATCH rows: the `R` rows without branches, then a probe per `R` row
        let mut cand: Vec<usize> = vec![0usize; LBATCH];
        let mut i = lo;
        while i < hi
            invariant
                cols_ok(c, sv), lo <= i <= hi, hi <= c.nl, c.nc < 0x8000_0000, kidx_ok(*ix), ix.mem@ == omem(sv, dlo, dhi),
                dlo == c.dlo, dhi == c.dhi, 1 <= nbk <= 0x1_0000, c.nc <= nbk * CPB2, cand@.len() == LBATCH, tzt@.len() == 64,
                hits_inv(sv, dlo, dhi, ha@, hv@, hb@, hr, lo as int, i as int, nbk as int),
            decreases hi - i,
        {
            let e = if hi - i > LBATCH { i + LBATCH } else { hi };
            let m = l_cands(&c, i, e, ix, usef, &mut cand, &tzt, Ghost(sv));
            let mut x: usize = 0;
            while x < m
                invariant
                    cols_ok(c, sv), lo <= i <= e <= hi, hi <= c.nl, c.nc < 0x8000_0000, kidx_ok(*ix), ix.mem@ == omem(sv, dlo, dhi),
                    dlo == c.dlo, dhi == c.dhi, 1 <= nbk <= 0x1_0000, c.nc <= nbk * CPB2, cand@.len() == LBATCH, tzt@.len() == 64,
                    x <= m, plist(rlpred(sv, *ix, usef), cand@, m as int, i as int, e as int),
                    hits_inv(sv, dlo, dhi, ha@, hv@, hb@, hr, lo as int, if x == 0 { i as int } else { cand@[x - 1] + 1 }, nbk as int),
                decreases m - x,
            {
                let r = cand[x];
                proof {
                    let cur = if x == 0 { i as int } else { cand@[x - 1] + 1 };
                    if x > 0 { assert(cand@[x - 1] < cand@[x as int]); }
                    lemma_no_r_range(sv, dlo, dhi, cur, r as int, ha@, hv@, hb@, hr, lo as int, nbk as int, cand@, m as int, i as int, e as int, *ix, usef);
                    assert(rlpred(sv, *ix, usef)(r as int));
                }
                let isr = if usef { is_r_exec(&c, r, Ghost(sv)) } else { true };
                if !isr {
                    proof { lemma_no_r(sv, dlo, dhi, r as int, ha@, hv@, hb@, hr, lo as int, nbk as int); }
                } else {
                proof { assert(is_r(sv, r as int)); }
                match kidx_get(ix, c.lk[r]) {
                    Some(v) => {
                        let val = line_value(&c, r, Ghost(sv));
                        proof { lemma_probe_hit(sv, dlo, dhi, ix.mem@, r as int, v); }
                        let ghost (ha0, hv0, hb0, hr0) = (ha@, hv@, hb@, hr);
                        ha.push(v);
                        hv.push(val);
                        hb.push((v as usize / CPB2) as u32);
                        proof {
                            hr = hr.push(r as int);
                            lemma_hits_push(sv, dlo, dhi, ha0, hv0, hb0, hr0, lo as int, r as int, nbk as int, v, val);
                        }
                    },
                    None => {
                        proof { lemma_probe_miss(sv, dlo, dhi, ix.mem@, r as int, ha@, hv@, hb@, hr, lo as int, nbk as int); }
                    },
                }
                }
                x = x + 1;
            }
            proof {
                let cur = if m == 0 { i as int } else { cand@[m - 1] + 1 };
                lemma_no_r_range(sv, dlo, dhi, cur, e as int, ha@, hv@, hb@, hr, lo as int, nbk as int, cand@, m as int, i as int, e as int, *ix, usef);
            }
            i = e;
        }
        // sort the hits by bucket (stable: row order within a bucket)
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
        proof { lemma_lout(sv, dlo, dhi, ha@, hv@, hb@, hr, perm@, ls, out, lo as int, hi as int, nbk as int); }
        out
    }
}

/// Lineitem rows per probe batch.
pub const LBATCH: usize = 1024;

/// The candidate rows of a probe task: with the filter (`usef`), the rows whose key passes the order index's filter
/// (their flag is tested one by one); else the `R` rows.
pub open spec fn rlpred(sv: StoresView, ix: KIdx, usef: bool) -> spec_fn(int) -> bool {
    |r: int| if usef { fpass(ix, lk(sv)[r]) } else { is_r(sv, r) }
}

/// The candidate rows of `[i0, i1)` (`rlpred`) into `cand[0..m)`: a 64-row mask per word (`hpath::f_mask` or
/// `hpath::r_mask`), then its set bits.
fn l_cands(c: &Cols, i0: usize, i1: usize, ix: &KIdx, usef: bool, cand: &mut Vec<usize>, tzt: &[u8; 64],
    Ghost(sv): Ghost<StoresView>) -> (m: usize)
    requires cols_ok(*c, sv), i0 <= i1 <= c.nl, i1 - i0 <= old(cand)@.len(), tzt@.len() == 64, kidx_ok(*ix),
    ensures final(cand)@.len() == old(cand)@.len(), plist(rlpred(sv, *ix, usef), final(cand)@, m as int, i0 as int, i1 as int),
{
    let ghost q = rlpred(sv, *ix, usef);
    let mut m: usize = 0;
    let mut base = i0;
    while base < i1
        invariant
            cols_ok(*c, sv), i0 <= base <= i1 <= c.nl, i1 - i0 <= cand@.len(), tzt@.len() == 64, q == rlpred(sv, *ix, usef),
            kidx_ok(*ix), cand@.len() == old(cand)@.len(), m <= base - i0,
            plist(q, cand@, m as int, i0 as int, base as int),
        decreases i1 - base,
    {
        let wl = if i1 - base >= 64 { 64 } else { i1 - base };
        let mut msk: u64 = 0;
        if usef {
            msk = crate::agent::hpath::f_mask(c, base, wl, ix, Ghost(sv));
            proof {
                assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)) by {}
            }
        } else {
            msk = crate::agent::hpath::r_mask(c, base, wl, Ghost(sv));
            proof {
                assert forall|u: u64| u < 64 implies #[trigger] bit(msk, u) == ((u as int) < wl && q(base + u)) by {}
            }
        }
        m = extract_bits(msk, base, wl, cand, m, tzt, Ghost(q), Ghost(i0 as int));
        base = base + wl;
    }
    m
}

/// Rows `[a, b)` of a batch that are not candidates (`rlpred`, between consecutive candidates) add no hits.
proof fn lemma_no_r_range(sv: StoresView, dlo: int, dhi: int, a: int, b: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>,
    hr: Seq<int>, lo: int, nbk: int, cand: Seq<usize>, m: int, i0: int, i1: int, ix: KIdx, usef: bool)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, a, nbk), lo <= a <= b, plist(rlpred(sv, ix, usef), cand, m, i0, i1),
        i0 <= a, b <= i1, kidx_ok(ix), ix.mem@ == omem(sv, dlo, dhi), n_c(sv) < 0x8000_0000,
        forall|x: int| 0 <= x < m ==> (#[trigger] cand[x] < a || cand[x] >= b),
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, b, nbk),
{
    assert forall|x: int| #![trigger hr[x]] #![trigger ha[x]] #![trigger hv[x]] #![trigger hb[x]] 0 <= x < hr.len() implies lo <= hr[x] < b && 0 <= ha[x] < n_c(sv)
        && hitc(sv, dlo, dhi, ha[x] as int, hr[x]) && hv[x] as int == lval(sv, hr[x])
        && hb[x] as int == (ha[x] as int) / (CPB2 as int) && hb[x] < nbk by {
        assert(lo <= hr[x] < a);
    }
    assert forall|aa: int, i2: int| lo <= i2 < b && 0 <= aa < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, aa, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == aa by {
        if i2 >= a {
            assert(is_r(sv, i2));
            if usef {
                let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] cmatch(sv, dlo, dhi, aa, j) && ok(sv)[j] == lk(sv)[i2];
                assert(orow(sv, dlo, dhi, j, lk(sv)[i2], aa as i64));
                assert(omem(sv, dlo, dhi)(lk(sv)[i2], aa as i64));
                lemma_fpass(ix, lk(sv)[i2], aa as i64);
            }
            assert(rlpred(sv, ix, usef)(i2));
            let x = choose|x: int| 0 <= x < m && cand[x] == i2;
            assert(cand[x] < a || cand[x] >= b);
        }
    }
}

/// A probe hit: the line hits the customer row `v`.
proof fn lemma_probe_hit(sv: StoresView, dlo: int, dhi: int, mem: spec_fn(i64, i64) -> bool, i: int, v: i64)
    requires mem == omem(sv, dlo, dhi), mem(lk(sv)[i], v), is_r(sv, i), 0 <= i < n_l(sv),
    ensures 0 <= v < n_c(sv), hitc(sv, dlo, dhi, v as int, i),
{
    let j = choose|j: int| #[trigger] orow(sv, dlo, dhi, j, lk(sv)[i], v);
    assert(cmatch(sv, dlo, dhi, v as int, j) && ok(sv)[j] == lk(sv)[i]);
}

proof fn lemma_hits_push(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, i: int, nbk: int, v: i64, val: i128)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, nbk), 0 <= v < n_c(sv), hitc(sv, dlo, dhi, v as int, i),
        val as int == lval(sv, i), lo <= i, n_c(sv) <= nbk * CPB2, n_c(sv) < 0x8000_0000,
        keys_unique(ok(sv)), keys_unique(ck(sv)),
    ensures hits_inv(sv, dlo, dhi, ha.push(v), hv.push(val), hb.push((v as usize / CPB2) as u32), hr.push(i), lo, i + 1, nbk),
{
    let (ha2, hv2, hb2, hr2) = (ha.push(v), hv.push(val), hb.push((v as usize / CPB2) as u32), hr.push(i));
    assert((v as int) / (CPB2 as int) < nbk) by (nonlinear_arith) requires 0 <= v < nbk * 32768;
    assert forall|x: int| #![trigger hr2[x]] #![trigger ha2[x]] #![trigger hv2[x]] #![trigger hb2[x]] 0 <= x < hr2.len() implies lo <= hr2[x] < i + 1 && 0 <= ha2[x] < n_c(sv)
        && hitc(sv, dlo, dhi, ha2[x] as int, hr2[x]) && hv2[x] as int == lval(sv, hr2[x])
        && hb2[x] as int == (ha2[x] as int) / (CPB2 as int) && hb2[x] < nbk by {
        if x < hr.len() { assert(hr2[x] == hr[x] && ha2[x] == ha[x] && hv2[x] == hv[x] && hb2[x] == hb[x]); }
    }
    assert forall|x: int, y: int| 0 <= x < y < hr2.len() implies #[trigger] hr2[x] < #[trigger] hr2[y] by {
        if y < hr.len() { assert(hr2[x] == hr[x] && hr2[y] == hr[y]); } else { assert(hr2[x] == hr[x]); assert(hr[x] < i); }
    }
    assert forall|a: int, i2: int| lo <= i2 < i + 1 && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i2) implies
        exists|x: int| 0 <= x < hr2.len() && #[trigger] hr2[x] == i2 && ha2[x] == a by {
        if i2 < i {
            let x = choose|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == a;
            assert(hr2[x] == i2 && ha2[x] == a);
        } else {
            lemma_hit_unique(sv, dlo, dhi, a, v as int, i);
            assert(hr2[hr.len() as int] == i2 && ha2[hr.len() as int] == a);
        }
    }
}

/// A probe miss: no customer row hits the line.
proof fn lemma_probe_miss(sv: StoresView, dlo: int, dhi: int, mem: spec_fn(i64, i64) -> bool, i: int,
    ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>, lo: int, nbk: int)
    requires
        mem == omem(sv, dlo, dhi), forall|v: i64| !#[trigger] mem(lk(sv)[i], v), 0 <= i < n_l(sv), lo <= i,
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, nbk), n_c(sv) < 0x8000_0000,
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i + 1, nbk),
{
    assert forall|a: int, i2: int| lo <= i2 < i + 1 && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == a by {
        if i2 == i {
            let j = choose|j: int| 0 <= j < n_o(sv) && #[trigger] cmatch(sv, dlo, dhi, a, j) && ok(sv)[j] == lk(sv)[i];
            assert(orow(sv, dlo, dhi, j, lk(sv)[i], a as i64));
            assert(mem(lk(sv)[i], a as i64));
        }
    }
}

/// A line that is not `R` hits no customer.
proof fn lemma_no_r(sv: StoresView, dlo: int, dhi: int, i: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    lo: int, nbk: int)
    requires !is_r(sv, i), lo <= i, hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i, nbk),
    ensures hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, i + 1, nbk),
{
    assert forall|a: int, i2: int| lo <= i2 < i + 1 && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i2) implies
        exists|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i2 && ha[x] == a by {
        assert(i2 != i);
    }
}

/// The sorted hits form the task's output.
proof fn lemma_lout(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_out(sv, dlo, dhi, o, lo, hi, nbk),
{
    lemma_lout_shape(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, nbk);
    lemma_lout_hits(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, nbk);
    lemma_lout_bkt(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, nbk);
    lemma_lout_asc(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, nbk);
    lemma_lout_comp(sv, dlo, dhi, ha, hv, hb, hr, perm, ls, o, lo, hi, nbk);
}

proof fn lemma_lout_shape(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_shape(o, nbk),
{
    reveal(l_shape);
    lemma_csr_wf(hb, nbk, o.off@, perm, ls);
}

proof fn lemma_lout_hits(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_hits(sv, dlo, dhi, o, lo, hi),
{
    reveal(l_hits);
    lemma_csr_wf(hb, nbk, o.off@, perm, ls);
    assert forall|q: int| #![trigger o.hr@[q]] #![trigger o.ha@[q]] #![trigger o.hv@[q]] 0 <= q < o.ha@.len() implies lo <= o.hr@[q] < hi
        && 0 <= o.ha@[q] < n_c(sv) && hitc(sv, dlo, dhi, o.ha@[q] as int, o.hr@[q]) && o.hv@[q] as int == lval(sv, o.hr@[q]) by {
        let x = perm[q] as int;
        assert(o.ha@[q] == ha[x] && o.hr@[q] == hr[x]);
        assert(lo <= hr[x] < hi);
    }
}

proof fn lemma_lout_bkt(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_bkt(o, nbk),
{
    reveal(l_bkt);
    let off = o.off@;
    lemma_csr_wf(hb, nbk, off, perm, ls);
    assert forall|b: int, q: int| #![trigger off[b], o.ha@[q]] 0 <= b < nbk && off[b] <= q < off[b + 1] implies (o.ha@[q] as int) / (CPB2 as int) == b by {
        lemma_csr_slot(hb, nbk, off, perm, ls, b, q);
        let x = perm[q] as int;
        assert(o.ha@[q] == ha[x]);
        assert(lo <= hr[x] < hi);
    }
}

proof fn lemma_lout_asc(sv: StoresView, dlo: int, dhi: int, ha: Seq<i64>, hv: Seq<i128>, hb: Seq<u32>, hr: Seq<int>,
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_asc(o, nbk),
{
    reveal(l_asc);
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
    perm: Seq<usize>, ls: Seq<Seq<int>>, o: LOut, lo: int, hi: int, nbk: int)
    requires
        hits_inv(sv, dlo, dhi, ha, hv, hb, hr, lo, hi, nbk), csr_ok(hb, nbk, o.off@, perm, ls),
        o.ha@.len() == ha.len(), o.hv@.len() == ha.len(),
        forall|y: int| #![trigger o.ha@[y]] #![trigger o.hv@[y]] 0 <= y < ha.len() ==> o.ha@[y] == ha[perm[y] as int] && o.hv@[y] == hv[perm[y] as int],
        o.hr@ == Seq::new(ha.len() as nat, |y: int| hr[perm[y] as int]),
    ensures l_comp(sv, dlo, dhi, o, lo, hi),
{
    reveal(l_comp);
    let off = o.off@;
    lemma_csr_wf(hb, nbk, off, perm, ls);
    assert forall|a: int, i: int| lo <= i < hi && 0 <= a < n_c(sv) && #[trigger] hitc(sv, dlo, dhi, a, i) implies
        lrows(o, a / (CPB2 as int)).contains(i) by {
        let x = choose|x: int| 0 <= x < hr.len() && #[trigger] hr[x] == i && ha[x] == a;
        let k = lemma_csr_find(hb, nbk, off, perm, ls, x);
        let b = hb[x] as int;
        let q = off[b] + k;
        assert(o.hr@[q] == hr[x]);
        let l = lrows(o, b);
        assert(l[k] == o.hr@[q]);
    }
}

// ------------------------------------------------------------------------------------------------ 4. aggregation

/// The value and weight of the hits of customer row `a` over the lines `[0, e)`.
pub open spec fn vsum(sv: StoresView, dlo: int, dhi: int, a: int, e: int) -> int { rsum(fval(sv, dlo, dhi, a), 0, e) }

pub open spec fn wsum(sv: StoresView, dlo: int, dhi: int, a: int, e: int) -> int { rsum(fwt(sv, dlo, dhi, a), 0, e) }

/// The accumulators of bucket `b` after the lines `[0, ls[t])` and the first `k` hits of task `t`'s slice.
#[verifier::opaque]
pub open spec fn acc_inv(sv: StoresView, dlo: int, dhi: int, outs: Seq<LOut>, lsr: Seq<int>, b: int, sum: Seq<i128>, wt: Seq<i128>,
    t: int, k: int) -> bool {
    &&& sum.len() == CPB2 && wt.len() == CPB2
    &&& forall|x: int| 0 <= x < CPB2 && b * (CPB2 as int) + x < n_c(sv) ==> #[trigger] sum[x] as int
            == vsum(sv, dlo, dhi, b * (CPB2 as int) + x, lsr[t]) + lsum_of(fval(sv, dlo, dhi, b * (CPB2 as int) + x), lrows(outs[t], b), k)
    &&& forall|x: int| 0 <= x < CPB2 && b * (CPB2 as int) + x < n_c(sv) ==> #[trigger] wt[x] as int
            == wsum(sv, dlo, dhi, b * (CPB2 as int) + x, lsr[t]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + x), lrows(outs[t], b), k)
    &&& forall|x: int| 0 <= x < CPB2 ==> abs(#[trigger] sum[x] as int) <= wt[x]
    &&& forall|x: int| 0 <= x < CPB2 && b * (CPB2 as int) + x >= n_c(sv) ==> #[trigger] sum[x] == 0 && wt[x] == 0
}

/// The accumulator facts of offset `y`.
proof fn lemma_acc_get(sv: StoresView, dlo: int, dhi: int, outs: Seq<LOut>, lsr: Seq<int>, b: int, sum: Seq<i128>, wt: Seq<i128>,
    t: int, k: int, y: int)
    requires acc_inv(sv, dlo, dhi, outs, lsr, b, sum, wt, t, k), 0 <= y < CPB2,
    ensures
        sum.len() == CPB2, wt.len() == CPB2, abs(sum[y] as int) <= wt[y],
        b * (CPB2 as int) + y < n_c(sv) ==> sum[y] as int
            == vsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fval(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(outs[t], b), k)
            && wt[y] as int
            == wsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(outs[t], b), k),
        b * (CPB2 as int) + y >= n_c(sv) ==> sum[y] == 0 && wt[y] == 0,
{
    reveal(acc_inv);
    assert(sum[y] == sum[y] && wt[y] == wt[y]);
}

/// The lineitem tasks' outputs over the ranges `lsr`.
pub open spec fn louts_ok(sv: StoresView, dlo: int, dhi: int, outs: Seq<LOut>, lsr: Seq<int>, nbk: int) -> bool {
    let nt = outs.len() as int;
    &&& nt >= 1 && lsr.len() == nt + 1 && lsr[0] == 0 && lsr[nt] == n_l(sv)
    &&& forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1]
    &&& forall|u: int| 0 <= u < nt ==> l_out(sv, dlo, dhi, #[trigger] outs[u], lsr[u], lsr[u + 1], nbk)
}

pub struct ATask {
    pub c: Cols,
    pub outs: Arc<Vec<LOut>>,
    pub lsr: Ghost<Seq<int>>,
    pub nbk: usize,
    pub b0: usize,
    pub b1: usize,
    pub sv: Ghost<StoresView>,
}

/// An aggregation task's result for the customer rows `[lo, hi)`: a top list of their groups, every group's weight
/// within `i128` (when `ok`).
pub open spec fn a_out(sv: StoresView, dlo: int, dhi: int, o: COut, lo: int, hi: int) -> bool {
    o.ok ==> {
        &&& part_ok(sv, dlo, dhi, o, lo, hi)
        &&& forall|a: int| lo <= a < hi && #[trigger] is_group(sv, dlo, dhi, a) ==> ctabs(sv, dlo, dhi, a) <= i128_max()
    }
}

/// The first customer row of bucket `b` (clipped to the table).
pub open spec fn bstart2(b: int, nc: int) -> int { if b * (CPB2 as int) < nc { b * (CPB2 as int) } else { nc } }

impl WorkerTask for ATask {
    type Output = COut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && self.c.nc < 0x8000_0000 && keys_unique(ok(self.sv@)) && keys_unique(ck(self.sv@))
        &&& louts_ok(self.sv@, self.c.dlo as int, self.c.dhi as int, (*self.outs)@, self.lsr@, self.nbk as int)
        &&& self.b0 <= self.b1 <= self.nbk && 1 <= self.nbk <= 0x1_0000 && self.c.nc <= self.nbk * CPB2
        &&& self.nbk * CPB2 < self.c.nc + CPB2
    }

    open spec fn post(&self, out: COut) -> bool {
        a_out(self.sv@, self.c.dlo as int, self.c.dhi as int, out, bstart2(self.b0 as int, self.c.nc as int),
            bstart2(self.b1 as int, self.c.nc as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.b0 as u64, self.b1 as u64)
    }

    fn run(self) -> (out: COut) {
        let ATask { c, outs, lsr, nbk, b0, b1, sv } = self;
        let ghost sv = sv@;
        let ghost lsr = lsr@;
        let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
        let ghost vf = cval(sv, dlo, dhi);
        let ov: &Vec<LOut> = &*outs;
        let ghost os = ov@;
        let nt = ov.len();
        let nc = c.nc;
        let mut sum: Vec<i128> = vec![0i128; CPB2];
        let mut wt: Vec<i128> = vec![0i128; CPB2];
        let mut top = top_new(TOPN, Ghost(vf));
        let ghost lo = bstart2(b0 as int, nc as int);
        let ghost mut s: Seq<int> = Seq::empty();
        proof {
            lemma_grange(sv, dlo, dhi, lo, lo);
            assert(grange(sv, dlo, dhi, lo, lo) =~= Seq::<int>::empty());
            assert(b0 * CPB2 <= nbk * CPB2) by (nonlinear_arith) requires b0 <= nbk;
        }
        let mut b = b0;
        while b < b1
            invariant
                cols_ok(c, sv), nc == c.nc, nc < 0x8000_0000, keys_unique(ok(sv)), keys_unique(ck(sv)), dlo == c.dlo, dhi == c.dhi,
                louts_ok(sv, dlo, dhi, os, lsr, nbk as int), os == ov@, nt == os.len(), vf == cval(sv, dlo, dhi),
                b0 <= b <= b1 <= nbk, 1 <= nbk <= 0x1_0000, nc <= nbk * CPB2, nbk * CPB2 < nc + CPB2,
                sum@.len() == CPB2, wt@.len() == CPB2,
                forall|x: int| #![trigger sum@[x]] #![trigger wt@[x]] 0 <= x < CPB2 ==> sum@[x] == 0 && wt@[x] == 0,
                sel_inv(top, s, sv, dlo, dhi, lo, bstart2(b as int, nc as int)), lo <= bstart2(b as int, nc as int),
                forall|a: int| lo <= a < bstart2(b as int, nc as int) && #[trigger] is_group(sv, dlo, dhi, a)
                    ==> ctabs(sv, dlo, dhi, a) <= i128_max(),
            decreases b1 - b,
        {
            proof {
                assert(b * CPB2 + CPB2 <= nbk * CPB2) by (nonlinear_arith) requires b < nbk;
            }
            let base = b * CPB2;
            // the bucket's hits of every lineitem task
            proof { lemma_acc_start(sv, dlo, dhi, os, lsr, b as int, sum@, wt@, nbk as int); }
            let mut t: usize = 0;
            while t < nt
                invariant
                    cols_ok(c, sv), nc == c.nc, nc < 0x8000_0000, keys_unique(ok(sv)), keys_unique(ck(sv)), dlo == c.dlo, dhi == c.dhi,
                    louts_ok(sv, dlo, dhi, os, lsr, nbk as int), os == ov@, nt == os.len(), b < nbk, base == b * CPB2,
                    nc <= nbk * CPB2, base < nc, sum@.len() == CPB2, wt@.len() == CPB2,
                    t <= nt, acc_inv(sv, dlo, dhi, os, lsr, b as int, sum@, wt@, t as int, 0),
                decreases nt - t,
            {
                let o = &ov[t];
                proof { lemma_slice(sv, dlo, dhi, os, lsr, nbk as int, t as int, b as int); }
                let q0 = o.off[b];
                let q1 = o.off[b + 1];
                let mut q = q0;
                while q < q1
                    invariant
                        cols_ok(c, sv), nc == c.nc, nc < 0x8000_0000, keys_unique(ok(sv)), keys_unique(ck(sv)), dlo == c.dlo,
                        dhi == c.dhi, louts_ok(sv, dlo, dhi, os, lsr, nbk as int), os == ov@, nt == os.len(), b < nbk,
                        base == b * CPB2, t < nt, *o == os[t as int], q0 == o.off@[b as int], q1 == o.off@[b + 1],
                        nc <= nbk * CPB2, base < nc, sum@.len() == CPB2, wt@.len() == CPB2,
                        q0 <= q <= q1, q1 <= o.ha@.len(), o.hv@.len() == o.ha@.len(),
                        acc_inv(sv, dlo, dhi, os, lsr, b as int, sum@, wt@, t as int, q - q0),
                    decreases q1 - q,
                {
                    let a = o.ha[q];
                    let v = o.hv[q];
                    proof { lemma_hit_at(sv, dlo, dhi, os, lsr, nbk as int, t as int, b as int, q as int); }
                    let x = (a as usize) - base;
                    proof { lemma_acc_get(sv, dlo, dhi, os, lsr, b as int, sum@, wt@, t as int, (q - q0) as int, x as int); }
                    let av: i128 = if v < 0 { -v } else { v };
                    let w0 = wt[x];
                    if w0 > i128::MAX - av - 1 {
                        return COut { ok: false, top, acc: Vec::new() };
                    }
                    let ghost (s0, w0g) = (sum@, wt@);
                    sum.set(x, sum[x] + v);
                    wt.set(x, w0 + av + 1);
                    proof { lemma_acc_step(sv, dlo, dhi, os, lsr, nbk as int, b as int, s0, w0g, t as int, q as int, x as int); }
                    q = q + 1;
                }
                proof { lemma_acc_next(sv, dlo, dhi, os, lsr, nbk as int, b as int, sum@, wt@, t as int); }
                t = t + 1;
            }
            // the bucket's customers: offer the groups, reset the accumulators
            let w = if nc - base < CPB2 { nc - base } else { CPB2 };
            let ghost (sumf, wtf) = (sum@, wt@);
            proof {
                assert(bstart2(b as int, nc as int) == base);
                assert(bstart2(b + 1, nc as int) == base + w);
            }
            let mut x: usize = 0;
            while x < w
                invariant
                    cols_ok(c, sv), nc == c.nc, nc < 0x8000_0000, keys_unique(ok(sv)), dlo == c.dlo, dhi == c.dhi, b < nbk,
                    base == b * CPB2, base < nc, w <= CPB2, base + w <= nc, x <= w, vf == cval(sv, dlo, dhi),
                    sum@.len() == CPB2, wt@.len() == CPB2, lo <= base,
                    acc_inv(sv, dlo, dhi, os, lsr, b as int, sumf, wtf, nt as int, 0), louts_ok(sv, dlo, dhi, os, lsr, nbk as int),
                    nt == os.len(),
                    forall|y: int| #![trigger sum@[y]] #![trigger wt@[y]] 0 <= y < x ==> sum@[y] == 0 && wt@[y] == 0,
                    forall|y: int| #![trigger sum@[y]] #![trigger wt@[y]] x <= y < CPB2 ==> sum@[y] == sumf[y] && wt@[y] == wtf[y],
                    sel_inv(top, s, sv, dlo, dhi, lo, base + x),
                    forall|a: int| lo <= a < base + x && #[trigger] is_group(sv, dlo, dhi, a) ==> ctabs(sv, dlo, dhi, a) <= i128_max(),
                decreases w - x,
            {
                let a = base + x;
                let sa = sum[x];
                let wa = wt[x];
                proof { lemma_acc_final(sv, dlo, dhi, os, lsr, nbk as int, b as int, sumf, wtf, x as int); }
                sum.set(x, 0);
                wt.set(x, 0);
                let gs = offer_h(&c, a, sa, wa > 0, &mut top, Ghost(s), Ghost(sv), Ghost(lo));
                proof { s = gs@; }
                x = x + 1;
            }
            proof {
                assert forall|y: int| #![trigger sum@[y]] #![trigger wt@[y]] 0 <= y < CPB2 implies sum@[y] == 0 && wt@[y] == 0 by {
                    if y >= w { lemma_acc_beyond(sv, dlo, dhi, os, lsr, b as int, sumf, wtf, y); }
                }
            }
            b = b + 1;
        }
        proof {
            lemma_part_top(top, s, sv, dlo, dhi, lo, bstart2(b1 as int, nc as int));
        }
        COut { ok: true, top, acc: Vec::new() }
    }
}

/// One customer row of the selection: offered when it is a group (`has`: some hit) whose value `sa` can enter the
/// buffer and whose nation exists.
fn offer_h(c: &Cols, a: usize, sa: i128, has: bool, top: &mut Top, Ghost(s): Ghost<Seq<int>>, Ghost(sv): Ghost<StoresView>,
    Ghost(lo): Ghost<int>) -> (r: Ghost<Seq<int>>)
    requires
        cols_ok(*c, sv), lo <= a < c.nc, sa as int == ctot(sv, c.dlo as int, c.dhi as int, a as int),
        has == (ctcnt(sv, c.dlo as int, c.dhi as int, a as int) > 0),
        sel_inv(*old(top), s, sv, c.dlo as int, c.dhi as int, lo, a as int),
    ensures sel_inv(*final(top), r@, sv, c.dlo as int, c.dhi as int, lo, a + 1),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let ghost vf = cval(sv, dlo, dhi);
    let ghost s0 = s;
    let ghost t0 = *top;
    let ghost mut s1 = s;
    proof {
        lemma_grange(sv, dlo, dhi, lo, a as int);
        lemma_grange(sv, dlo, dhi, lo, a + 1);
        if top.k == top.cap {
            let r = top.rows@[top.cap - 1] as int;
            assert(tsel(*top)[top.cap - 1] == r);
            assert(s.contains(r));
        }
    }
    if has && (top.k < top.cap || sa > top.vals[top.cap - 1]) {
        if nation_of(c, a, Ghost(sv)).is_some() {
            proof {
                assert(is_group(sv, dlo, dhi, a as int));
                assert(!s.contains(a as int)) by {
                    if s.contains(a as int) { assert(grange(sv, dlo, dhi, lo, a as int).contains(a as int)); }
                }
            }
            top_offer(top, a, sa, Ghost(s), Ghost(vf));
            proof { s1 = s.push(a as int); }
        }
    }
    proof {
        let g0 = grange(sv, dlo, dhi, lo, a as int);
        let g1 = grange(sv, dlo, dhi, lo, a + 1);
        assert forall|y: int| #[trigger] s1.contains(y) implies g1.contains(y) by {
            if s1 != s0 { vstd::seq_lib::lemma_seq_contains_after_push(s0, a as int, y); }
            if y != a as int { assert(s0.contains(y)); assert(g0.contains(y)); }
        }
        assert forall|y: int| #[trigger] g1.contains(y) && !s1.contains(y)
            implies top.k == top.cap && vf(y) <= top.vals@[top.cap - 1] by {
            if s1 != s0 { vstd::seq_lib::lemma_seq_contains_after_push(s0, a as int, y); }
            if y == a as int {
                assert(is_group(sv, dlo, dhi, y));
                assert(s1 == s0);
                assert(t0.k == t0.cap);
            } else {
                assert(g0.contains(y));
                assert(!s0.contains(y));
                assert(t0.k == t0.cap && vf(y) <= t0.vals@[t0.cap - 1]);
            }
        }
    }
    Ghost(s1)
}

/// Bucket `b`'s slice of task `t`.
proof fn lemma_slice(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, nbk: int, t: int, b: int)
    requires louts_ok(sv, dlo, dhi, os, lsr, nbk), 0 <= t < os.len(), 0 <= b < nbk,
    ensures
        os[t].off@.len() == nbk + 1, os[t].off@[b] <= os[t].off@[b + 1] <= os[t].ha@.len(),
        os[t].hv@.len() == os[t].ha@.len(), os[t].hr@.len() == os[t].ha@.len(),
{
    assert(l_out(sv, dlo, dhi, os[t], lsr[t], lsr[t + 1], nbk));
    lemma_lout_wf(sv, dlo, dhi, os[t], lsr[t], lsr[t + 1], nbk, b);
}

/// Hit `q` of bucket `b`'s slice of task `t`: its customer lies in the bucket; its value is bounded.
proof fn lemma_hit_at(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, nbk: int, t: int, b: int, q: int)
    requires louts_ok(sv, dlo, dhi, os, lsr, nbk), 0 <= t < os.len(), 0 <= b < nbk, os[t].off@[b] <= q < os[t].off@[b + 1],
        n_c(sv) <= nbk * CPB2, forall|i: int| 0 <= i < n_l(sv) ==> num15(#[trigger] lp(sv)[i]) && num15(ld(sv)[i]),
    ensures
        0 <= os[t].ha@[q] < n_c(sv), b * CPB2 <= os[t].ha@[q] < b * CPB2 + CPB2, q < os[t].ha@.len(), q < os[t].hv@.len(),
        -2_000_000_000_000_000_000_000_000_000_000 <= os[t].hv@[q] <= 2_000_000_000_000_000_000_000_000_000_000,
{
    let o = os[t];
    assert(l_out(sv, dlo, dhi, o, lsr[t], lsr[t + 1], nbk));
    lemma_lout_hit(sv, dlo, dhi, o, lsr[t], lsr[t + 1], nbk, b, q);
    lemma_lout_wf(sv, dlo, dhi, o, lsr[t], lsr[t + 1], nbk, b);
    let a = o.ha@[q] as int;
    assert(b * 32768 <= a < b * 32768 + 32768) by (nonlinear_arith) requires a / 32768 == b, a >= 0;
    let i = o.hr@[q];
    lemma_lsr_bound(lsr, os.len() as int, t);
    assert(0 <= i < n_l(sv));
    assert(num15(lp(sv)[i]) && num15(ld(sv)[i]));
    let p = lp(sv)[i] as int;
    let d = ld(sv)[i] as int;
    assert(-2_000_000_000_000_000_000_000_000_000_000 <= p * (100 - d) <= 2_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires -1_000_000_000_000_000 < p < 1_000_000_000_000_000, -1_000_000_000_000_000 < d < 1_000_000_000_000_000;
}

proof fn lemma_lsr_bound(lsr: Seq<int>, nt: int, t: int)
    requires lsr.len() == nt + 1, 0 <= t < nt, forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1],
    ensures lsr[t + 1] <= lsr[nt], lsr[0] <= lsr[t],
    decreases nt - t,
{
    if t + 1 < nt { lemma_lsr_bound(lsr, nt, t + 1); }
    if t > 0 { lemma_lsr_lo(lsr, nt, t); }
}

proof fn lemma_lsr_lo(lsr: Seq<int>, nt: int, t: int)
    requires lsr.len() == nt + 1, 0 <= t <= nt, forall|u: int| 0 <= u < nt ==> #[trigger] lsr[u] <= lsr[u + 1],
    ensures lsr[0] <= lsr[t],
    decreases t,
{
    if t > 0 { lemma_lsr_lo(lsr, nt, t - 1); }
}

proof fn lemma_acc_start(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, b: int, sum: Seq<i128>, wt: Seq<i128>, nbk: int)
    requires louts_ok(sv, dlo, dhi, os, lsr, nbk), sum.len() == CPB2, wt.len() == CPB2,
        forall|x: int| #![trigger sum[x]] #![trigger wt[x]] 0 <= x < CPB2 ==> sum[x] == 0 && wt[x] == 0,
    ensures acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, 0, 0),
{
    reveal(acc_inv);
    assert forall|x: int| 0 <= x < CPB2 implies #[trigger] wt[x] == 0 by { assert(sum[x] == 0); }
}

/// Adding hit `q` (customer offset `x`) keeps the accumulator invariant.
proof fn lemma_acc_step(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, nbk: int, b: int,
    sum: Seq<i128>, wt: Seq<i128>, t: int, q: int, x: int)
    requires
        louts_ok(sv, dlo, dhi, os, lsr, nbk), 0 <= t < os.len(), 0 <= b < nbk, n_c(sv) <= nbk * CPB2,
        keys_unique(ok(sv)), keys_unique(ck(sv)),
        os[t].off@[b] <= q < os[t].off@[b + 1],
        acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, t, q - os[t].off@[b]),
        x == os[t].ha@[q] - b * CPB2, 0 <= x < CPB2,
        wt[x] + abs(os[t].hv@[q] as int) + 1 <= i128_max(),
    ensures ({
        let v = os[t].hv@[q];
        acc_inv(sv, dlo, dhi, os, lsr, b, sum.update(x, (sum[x] + v) as i128),
            wt.update(x, (wt[x] + abs(v as int) + 1) as i128), t, q + 1 - os[t].off@[b])
    }),
{
    let o = os[t];
    assert(l_out(sv, dlo, dhi, o, lsr[t], lsr[t + 1], nbk));
    lemma_lout_hit(sv, dlo, dhi, o, lsr[t], lsr[t + 1], nbk, b, q);
    let k = q - o.off@[b];
    let rows = lrows(o, b);
    let i = o.hr@[q];
    let a0 = o.ha@[q] as int;
    let v = o.hv@[q];
    let sum2 = sum.update(x, (sum[x] + v) as i128);
    let wt2 = wt.update(x, (wt[x] + abs(v as int) + 1) as i128);
    assert(rows[k] == i);
    lemma_acc_get(sv, dlo, dhi, os, lsr, b, sum, wt, t, k, x);
    assert forall|y: int| #![trigger sum2[y]] #![trigger wt2[y]] 0 <= y < CPB2 implies
        abs(sum2[y] as int) <= wt2[y]
        && (b * (CPB2 as int) + y < n_c(sv) ==> sum2[y] as int
            == vsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fval(sv, dlo, dhi, b * (CPB2 as int) + y), rows, k + 1)
            && wt2[y] as int
            == wsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + y), rows, k + 1))
        && (b * (CPB2 as int) + y >= n_c(sv) ==> sum2[y] == 0 && wt2[y] == 0) by {
        let a = b * (CPB2 as int) + y;
        lemma_acc_get(sv, dlo, dhi, os, lsr, b, sum, wt, t, k, y);
        if y == x {
            assert(a == a0);
        } else {
            if a < n_c(sv) && hitc(sv, dlo, dhi, a, i) { lemma_hit_unique(sv, dlo, dhi, a, a0, i); }
        }
    }
    lemma_acc_set(sv, dlo, dhi, os, lsr, b, sum2, wt2, t, k + 1);
}

/// The accumulator invariant from its facts per offset.
proof fn lemma_acc_set(sv: StoresView, dlo: int, dhi: int, outs: Seq<LOut>, lsr: Seq<int>, b: int, sum: Seq<i128>, wt: Seq<i128>,
    t: int, k: int)
    requires
        sum.len() == CPB2, wt.len() == CPB2,
        forall|y: int| #![trigger sum[y]] #![trigger wt[y]] 0 <= y < CPB2 ==>
            abs(sum[y] as int) <= wt[y]
            && (b * (CPB2 as int) + y < n_c(sv) ==> sum[y] as int
                == vsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fval(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(outs[t], b), k)
                && wt[y] as int
                == wsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(outs[t], b), k))
            && (b * (CPB2 as int) + y >= n_c(sv) ==> sum[y] == 0 && wt[y] == 0),
    ensures acc_inv(sv, dlo, dhi, outs, lsr, b, sum, wt, t, k),
{
    reveal(acc_inv);
    assert forall|x: int| 0 <= x < CPB2 && b * (CPB2 as int) + x < n_c(sv) implies #[trigger] wt[x] as int
        == wsum(sv, dlo, dhi, b * (CPB2 as int) + x, lsr[t]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + x), lrows(outs[t], b), k) by {
    }
}

/// After task `t`'s whole slice, the accumulators hold the lines `[0, ls[t + 1])`.
proof fn lemma_acc_next(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, nbk: int, b: int,
    sum: Seq<i128>, wt: Seq<i128>, t: int)
    requires
        louts_ok(sv, dlo, dhi, os, lsr, nbk), 0 <= t < os.len(), 0 <= b < nbk, n_c(sv) <= nbk * CPB2,
        acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, t, os[t].off@[b + 1] - os[t].off@[b]),
    ensures acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, t + 1, 0),
{
    let o = os[t];
    let (lo, hi) = (lsr[t], lsr[t + 1]);
    assert(l_out(sv, dlo, dhi, o, lo, hi, nbk));
    lemma_lout_wf(sv, dlo, dhi, o, lo, hi, nbk, b);
    let rows = lrows(o, b);
    assert(rows.len() == o.off@[b + 1] - o.off@[b]);
    lemma_lsr_bound(lsr, os.len() as int, t);
    lemma_acc_get(sv, dlo, dhi, os, lsr, b, sum, wt, t, rows.len() as int, 0);
    assert forall|y: int| #![trigger sum[y]] #![trigger wt[y]] 0 <= y < CPB2 implies
        abs(sum[y] as int) <= wt[y]
        && (b * (CPB2 as int) + y < n_c(sv) ==> sum[y] as int
            == vsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t + 1]) + lsum_of(fval(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(os[t + 1], b), 0)
            && wt[y] as int
            == wsum(sv, dlo, dhi, b * (CPB2 as int) + y, lsr[t + 1]) + lsum_of(fwt(sv, dlo, dhi, b * (CPB2 as int) + y), lrows(os[t + 1], b), 0))
        && (b * (CPB2 as int) + y >= n_c(sv) ==> sum[y] == 0 && wt[y] == 0) by {
        let a = b * (CPB2 as int) + y;
        lemma_acc_get(sv, dlo, dhi, os, lsr, b, sum, wt, t, rows.len() as int, y);
        if a < n_c(sv) {
            assert(a / (CPB2 as int) == b) by (nonlinear_arith) requires a == b * 32768 + y, 0 <= y < 32768;
            lemma_acc_next_one(sv, dlo, dhi, o, lo, hi, nbk, b, a);
        }
    }
    lemma_acc_set(sv, dlo, dhi, os, lsr, b, sum, wt, t + 1, 0);
}

/// The filter law for one customer `a` of bucket `b` over task `t`'s slice.
proof fn lemma_acc_next_one(sv: StoresView, dlo: int, dhi: int, o: LOut, lo: int, hi: int, nbk: int, b: int, a: int)
    requires l_out(sv, dlo, dhi, o, lo, hi, nbk), 0 <= b < nbk, 0 <= a < n_c(sv), a / (CPB2 as int) == b, 0 <= lo <= hi,
    ensures
        vsum(sv, dlo, dhi, a, lo) + lsum_of(fval(sv, dlo, dhi, a), lrows(o, b), lrows(o, b).len() as int) == vsum(sv, dlo, dhi, a, hi),
        wsum(sv, dlo, dhi, a, lo) + lsum_of(fwt(sv, dlo, dhi, a), lrows(o, b), lrows(o, b).len() as int) == wsum(sv, dlo, dhi, a, hi),
{
    let rows = lrows(o, b);
    lemma_lout_rows(sv, dlo, dhi, o, lo, hi, nbk, b, a);
    lemma_filter_sum(fval(sv, dlo, dhi, a), |j: int| hitc(sv, dlo, dhi, a, j), rows, lo, hi);
    lemma_filter_sum(fwt(sv, dlo, dhi, a), |j: int| hitc(sv, dlo, dhi, a, j), rows, lo, hi);
    lemma_rsum_split(fval(sv, dlo, dhi, a), 0, lo, hi);
    lemma_rsum_split(fwt(sv, dlo, dhi, a), 0, lo, hi);
}

/// At the end of the tasks, customer offset `x`'s accumulators are its total and weight.
proof fn lemma_acc_final(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, nbk: int, b: int,
    sum: Seq<i128>, wt: Seq<i128>, x: int)
    requires
        louts_ok(sv, dlo, dhi, os, lsr, nbk), acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, os.len() as int, 0),
        0 <= x < CPB2, 0 <= b * CPB2 + x < n_c(sv), keys_unique(ok(sv)), ok(sv).len() == n_o(sv),
    ensures ({
        let a = b * (CPB2 as int) + x;
        &&& sum[x] as int == ctot(sv, dlo, dhi, a)
        &&& wt[x] as int == ctabs(sv, dlo, dhi, a) + ctcnt(sv, dlo, dhi, a)
        &&& (wt[x] > 0) == (ctcnt(sv, dlo, dhi, a) > 0)
        &&& ctabs(sv, dlo, dhi, a) <= i128_max()
    }),
{
    reveal(acc_inv);
    let a = b * (CPB2 as int) + x;
    assert(sum[x] as int == vsum(sv, dlo, dhi, a, lsr[os.len() as int]) + lsum_of(fval(sv, dlo, dhi, a), lrows(os[os.len() as int], b), 0));
    assert(wt[x] as int == wsum(sv, dlo, dhi, a, lsr[os.len() as int]) + lsum_of(fwt(sv, dlo, dhi, a), lrows(os[os.len() as int], b), 0));
    assert(abs(sum[x] as int) <= wt[x]);
    lemma_exchange(sv, dlo, dhi, a);
    lemma_c_bounds(sv, dlo, dhi, a, 0, n_o(sv));
}

/// Accumulators beyond the table's customers stay zero.
proof fn lemma_acc_beyond(sv: StoresView, dlo: int, dhi: int, os: Seq<LOut>, lsr: Seq<int>, b: int, sum: Seq<i128>, wt: Seq<i128>, y: int)
    requires acc_inv(sv, dlo, dhi, os, lsr, b, sum, wt, os.len() as int, 0), 0 <= y < CPB2, b * CPB2 + y >= n_c(sv),
    ensures sum[y] == 0 && wt[y] == 0,
{
    reveal(acc_inv);
}

// ------------------------------------------------------------------------------------------------ 5. the path

/// The row path: a top-`TOPN` list of all groups (`fast_ok`); `None` when the customer keys are not positional or
/// a weight leaves `i128`.
pub fn hash_path(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<Top>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, 1 <= c.nc < 0x8000_0000, c.no < 0x8000_0000_0000,
        c.nl < 0x8000_0000_0000,
    ensures r matches Ok(Some(t)) ==> fast_ok(t, sv, c.dlo as int, c.dhi as int),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    // partitions: the smallest power of two >= workers (one task each)
    let mut pb: u64 = 2;
    while pb < 12 && ((1usize << pb) as usize) < workers
        invariant 2 <= pb <= 12, workers <= 64,
        decreases 12 - pb,
    {
        pb = pb + 1;
    }
    proof { assert(2 <= pb <= 12 ==> (1u64 << pb) >= 4 && (1u64 << pb) <= 4096) by (bit_vector); }
    let pmask: u64 = ((1u64 << pb) - 1) as u64;
    let psh: u64 = 64 - pb;
    // 1. customers
    if !cust_positional(c, Ghost(sv)) {
        return Ok(None);
    }
    let cm = CMap::Pos;
    // 2. orders
    let oix = build_oidx(c, &cm, workers, psh, pmask, dispatch, Ghost(sv));
    // filter first (a key test per line, the flag only of lines that pass) when the window holds at most 1/8 of
    // the orders; else flags first (the flags of every line, a probe per `R` line)
    let nwin = kidx_len(&oix);
    let usef = (nwin as u64) * 8 <= c.no as u64;
    let oarc = Arc::new(oix);
    // 3. line probes, 4. aggregation and merge
    let nc = c.nc;
    let nbk = (nc + CPB2 - 1) / CPB2;
    proof {
        assert(1 <= nbk <= 0x1_0000) by (nonlinear_arith) requires nbk == (nc + 32767) / 32768, 1 <= nc < 0x8000_0000;
        assert(nc <= nbk * CPB2 && nbk * CPB2 < nc + CPB2) by (nonlinear_arith) requires nbk == (nc + 32767) / 32768, nc >= 1;
    }
    let (louts, Ghost(lsr)) = match run_probes(c, oarc, usef, workers, nbk, dispatch, Ghost(sv)) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    run_agg(c, louts, Ghost(lsr), nbk, workers, dispatch, Ghost(sv))
}

/// The lineitem probe tasks over `workers` equal row ranges.
fn run_probes(c: &Cols, oarc: Arc<KIdx>, usef: bool, workers: usize, nbk: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<(Vec<LOut>, Ghost<Seq<int>>), WorkerFailure>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, 1 <= c.nc < 0x8000_0000, c.nl < 0x8000_0000_0000,
        kidx_ok(*oarc), oarc.mem@ == omem(sv, c.dlo as int, c.dhi as int),
        1 <= nbk <= 0x1_0000, c.nc <= nbk * CPB2,
    ensures r matches Ok((louts, lsr)) ==> louts_ok(sv, c.dlo as int, c.dhi as int, louts@, lsr@, nbk as int),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let nc = c.nc;
    let nl = c.nl;
    let lt = workers;
    let mut ltasks: Vec<LTask> = Vec::with_capacity(lt);
    let ghost mut lsr: Seq<int> = seq![0int];
    proof { lemma_rbound(0, nl as int, lt as int); }
    let mut u: usize = 0;
    while u < lt
        invariant
            cols_ok(*c, sv), nl == c.nl, nl < 0x8000_0000_0000, nc == c.nc, nc < 0x8000_0000, lt == workers, workers <= 64,
            u <= lt, ltasks@.len() == u, lsr.len() == u + 1, lsr[0] == 0, kidx_ok(*oarc), oarc.mem@ == omem(sv, dlo, dhi),
            dlo == c.dlo, dhi == c.dhi, 1 <= nbk <= 0x1_0000, nc <= nbk * CPB2,
            forall|w: int| 0 <= w <= u ==> #[trigger] lsr[w] == rbound(w, nl as int, lt as int),
            forall|w: int| 0 <= w < u ==> (#[trigger] ltasks@[w]).pre() && ltasks@[w].sv@ == sv && ltasks@[w].c == *c
                && ltasks@[w].lo == lsr[w] && ltasks@[w].hi == lsr[w + 1] && ltasks@[w].nbk == nbk,
        decreases lt - u,
    {
        proof {
            lemma_rbound(u as int, nl as int, lt as int);
            assert((u + 1) * nl <= 128 * 0x8000_0000_0000) by (nonlinear_arith) requires u + 1 <= lt, lt <= 128, nl < 0x8000_0000_0000;
            assert(u * nl <= (u + 1) * nl) by (nonlinear_arith) requires nl >= 0;
        }
        let lo = ((u as u64) * (nl as u64) / (lt as u64)) as usize;
        let hi = (((u + 1) as u64) * (nl as u64) / (lt as u64)) as usize;
        ltasks.push(LTask { c: *c, lo, hi, ix: oarc.clone(), usef, nbk, sv: Ghost(sv) });
        proof { lsr = lsr.push(hi as int); }
        u = u + 1;
    }
    let ghost ltv = ltasks@;
    let louts = match fork_join(dispatch, ltasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let ghost lo_s = louts@;
    proof {
        assert forall|w: int| 0 <= w < lt implies #[trigger] lsr[w] <= lsr[w + 1] by { lemma_rbound(w, nl as int, lt as int); }
        assert forall|w: int| 0 <= w < lt implies l_out(sv, dlo, dhi, #[trigger] lo_s[w], lsr[w], lsr[w + 1], nbk as int) by {
            assert(ltv[w].post(lo_s[w]));
        }
        lemma_rbound((lt - 1) as int, nl as int, lt as int);
    }
    Ok((louts, Ghost(lsr)))
}

/// The aggregation tasks over the buckets, then the merge of their top lists.
fn run_agg(c: &Cols, louts: Vec<LOut>, Ghost(lsr): Ghost<Seq<int>>, nbk: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Result<Option<Top>, WorkerFailure>)
    requires
        cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, 1 <= c.nc < 0x8000_0000,
        1 <= nbk <= 0x1_0000, c.nc <= nbk * CPB2, nbk * CPB2 < c.nc + CPB2,
        louts_ok(sv, c.dlo as int, c.dhi as int, louts@, lsr, nbk as int),
    ensures r matches Ok(Some(t)) ==> fast_ok(t, sv, c.dlo as int, c.dhi as int),
{
    let ghost (dlo, dhi) = (c.dlo as int, c.dhi as int);
    let ghost lo_s = louts@;
    let nc = c.nc;
    let larc = Arc::new(louts);
    let np0 = workers;
    let np = if np0 < nbk { np0 } else { nbk };
    let mut atasks: Vec<ATask> = Vec::with_capacity(np);
    let ghost mut cr: Seq<int> = seq![0int];
    proof { lemma_rbound(0, nbk as int, np as int); }
    let mut q: usize = 0;
    while q < np
        invariant
            cols_ok(*c, sv), nc == c.nc, nc < 0x8000_0000, 1 <= np <= nbk, np <= 128, 1 <= nbk <= 0x1_0000, nc <= nbk * CPB2,
            nbk * CPB2 < nc + CPB2, keys_unique(ok(sv)), keys_unique(ck(sv)),
            q <= np, atasks@.len() == q, cr.len() == q + 1, cr[0] == 0, (*larc)@ == lo_s,
            louts_ok(sv, dlo, dhi, lo_s, lsr, nbk as int), dlo == c.dlo, dhi == c.dhi,
            cr[q as int] == bstart2(rbound(q as int, nbk as int, np as int), nc as int),
            forall|w: int| 0 <= w < q ==> #[trigger] cr[w] <= cr[w + 1],
            forall|w: int| 0 <= w < q ==> (#[trigger] atasks@[w]).pre() && atasks@[w].sv@ == sv && atasks@[w].c == *c
                && bstart2(atasks@[w].b0 as int, nc as int) == cr[w] && bstart2(atasks@[w].b1 as int, nc as int) == cr[w + 1],
        decreases np - q,
    {
        proof {
            lemma_rbound(q as int, nbk as int, np as int);
            assert((q + 1) * nbk <= 128 * 0x1_0000) by (nonlinear_arith) requires q + 1 <= np, np <= 128, nbk <= 0x1_0000;
            assert(q * nbk <= (q + 1) * nbk) by (nonlinear_arith) requires nbk >= 0;
        }
        let b0 = ((q as u64) * (nbk as u64) / (np as u64)) as usize;
        let b1 = (((q + 1) as u64) * (nbk as u64) / (np as u64)) as usize;
        atasks.push(ATask { c: *c, outs: larc.clone(), lsr: Ghost(lsr), nbk, b0, b1, sv: Ghost(sv) });
        proof {
            assert(bstart2(b0 as int, nc as int) <= bstart2(b1 as int, nc as int)) by {
                assert(b0 * 32768 <= b1 * 32768) by (nonlinear_arith) requires b0 <= b1;
            }
            cr = cr.push(bstart2(b1 as int, nc as int));
        }
        q = q + 1;
    }
    let ghost atv = atasks@;
    let aouts = match fork_join(dispatch, atasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let mut w: usize = 0;
    while w < np
        invariant w <= np, aouts@.len() == np, forall|v: int| 0 <= v < w ==> (#[trigger] aouts@[v]).ok,
        decreases np - w,
    {
        if !aouts[w].ok {
            return Ok(None);
        }
        w = w + 1;
    }
    let ghost ao = aouts@;
    proof {
        lemma_rbound((np - 1) as int, nbk as int, np as int);
        assert(bstart2(nbk as int, nc as int) == nc);
        assert forall|v: int| 0 <= v < np implies part_ok(sv, dlo, dhi, #[trigger] ao[v], cr[v], cr[v + 1]) by {
            assert(atv[v].post(ao[v]));
        }
    }
    let g = merge_tops(&aouts, np, Ghost(cr), Ghost(sv), Ghost(dlo), Ghost(dhi));
    proof {
        assert forall|a: int| #[trigger] is_group(sv, dlo, dhi, a) implies ctabs(sv, dlo, dhi, a) <= i128_max() by {
            let v = lemma_find_range(cr, np as int, a);
            assert(atv[v].post(ao[v]));
        }
        crate::agent::plan::lemma_grange_glist(sv, dlo, dhi, nc as int);
    }
    Ok(Some(g))
}

} // verus!
