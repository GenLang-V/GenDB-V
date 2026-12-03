//! Fact-last join plans of a FROM block (a bushy plan in left-deep form): when one big input (the fact) is joined
//! to small filtered inputs (the dimensions) that are connected among themselves (directly or through the implied
//! column equalities of `implied_predicates::eq_chains`), the dimensions are joined first (`join_loop::join_loop_w` over every
//! input but the fact), and the fact is added last by a reverse hash step: the table is built over the joined
//! list (its key values translated into the fact's key spaces, `hash_join_keys::bkey_col`) and the fact's rows are scanned
//! once on worker tasks, each candidate row probing the table with its stored keys (`RProbe`, `rrows`). The plan
//! is chosen by the join planner's cost estimates (`step_est`) against the greedy left-deep plan (`plan_first`);
//! otherwise nothing changes. Proof: the scan's pairs (listed tuple, fact row) are exactly the pairs on which the
//! fact row is a candidate and every key is `True` (`rout_ok`), each once; with no residual conjunct these are the
//! good extensions (`from_block::pairs_exact`), gathered into the new list by `from_block::finish_step`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    EqEst, step_est, probe_unit, BIG_ROWS, key_pos, kc_compat_exec, KCol, fin64, ihash, kcol_at, hbucket, kcol_len,
    table_ok, HSEED, mix_exec, bucket_of, kcol_get, CHAIN_END, take_usize, take_u32, Piece, pcs_s, pcs_w, pieces_ok,
    pieces_slt, lemma_pcs_push, JKey, bkey_rel, kc_val, cand_ok, setup_ok, list_exact, keys_conj, resid_ok, tkeys_ok,
    keys_true, ltup, probe_vals, build_vals, good, lemma_good_shaped, kc_range, hkind, hash_conj, tkey_ok,
    lemma_list_id, lemma_build_id, lemma_key_vals, lemma_keys_iff, no_null, pairs_exact, ext, lemma_extend_good,
    pairs_sound, listed, lemma_restrict_good, lemma_good_keys, lemma_cand_lt, kc_int, kc_dk, kc_dict, lemma_tpos_dict,
    kc_is_int, kc_is_dk, input_cands_ok, mask_for, cview, cands_ok, lemma_all_cands, cand_flags, lazy_ok, tpos_ok, ynid,
    finish_step, mview, eq_ok, copy_bools, mask_within, resid_list, materialize, unit_vec, lemma_init_exact, nfalse,
    lemma_nfalse_set, lemma_final
};
use crate::agent::filters::scan_kernels::{Kern, kv, kern_wf, has_like, kern_true};
use crate::agent::filters::kernel_bitmasks::{maskable, kern_maskable, kmask, lemma_set};
use crate::agent::joins::parallel_build_keys::{bk_mode_ok, bkey_one};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::tuple_lists::{bools, input_len_exec, lemma_input_len_bound};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};
use crate::agent::support::bit_words::{mbit, lemma_mbit_or, lemma_mbit_zero};

verus! {

// ------------------------------------------------------------------------------------------- planning

/// Candidates above which a hash table is out of a core's caches.
pub const MISS_ROWS: u64 = 0x0004_0000;

/// Fewest rows of a fact input.
pub const FL_MIN: u64 = 0x0040_0000;

/// The estimated cost of a reverse hash step adding `y` to `card` joined tuples: the table over the tuples (`bw`
/// per entry), one candidate test per row of `y`, one key bitmap test per candidate, a probe for the candidates the
/// bitmaps pass (about the matches, at least a sixteenth), and the output.
pub fn rev_cost(card: u64, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64)
    -> (r: (u64, u64, bool))
    requires
        y < jset@.len(),
        mc@.len() == jset@.len(),
        lens@.len() == jset@.len(),
        scans@.len() == jset@.len(),
{
    let (_, out, conn) = step_est(card, y, jset, ests, mc, lens, scans, bw);
    let pr: u64 = if out > mc[y] / 16 { out } else { mc[y] / 16 };
    let c = card.saturating_mul(bw).saturating_add(lens[y]).saturating_add(mc[y]).saturating_add(pr.saturating_mul(probe_unit(card)))
        .saturating_add(out.saturating_mul(2));
    (c, out, conn)
}

/// The estimated total of the greedy left-deep plan from `x` over the inputs of `want` (every step connected:
/// `None` otherwise), with its final cardinality.
fn greedy_total(n: usize, x: usize, want: &Vec<bool>, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64)
    -> (r: Option<(u64, u64, Vec<bool>)>)
    requires
        x < n,
        want@.len() == n,
        mc@.len() == n,
        lens@.len() == n,
        scans@.len() == n,
    ensures
        r matches Some(o) ==> o.2@.len() == n,
{
    let mut js = bools(n, false);
    js.set(x, true);
    let mut card: u64 = mc[x];
    let mut total: u64 = mc[x].saturating_add(scans[x]);
    let mut step: usize = 1;
    while step < n
        invariant mc@.len() == n, lens@.len() == n, scans@.len() == n, want@.len() == n, js@.len() == n, step <= n,
        decreases n - step,
    {
        let mut y: usize = n;
        let mut yc: u64 = u64::MAX;
        let mut yo: u64 = 0;
        let mut yconn = false;
        let mut k: usize = 0;
        while k < n
            invariant mc@.len() == n, lens@.len() == n, scans@.len() == n, want@.len() == n, js@.len() == n, k <= n,
                y == n || y < n,
            decreases n - k,
        {
            if !js[k] && want[k] {
                let (c, o, cn) = step_est(card, k, &js, ests, mc, lens, scans, bw);
                if y == n || (cn && !yconn) || (cn == yconn && c < yc) {
                    y = k;
                    yc = c;
                    yo = o;
                    yconn = cn;
                }
            }
            k = k + 1;
        }
        if y == n {
            break;
        }
        if !yconn {
            return None;
        }
        // A hash table of more candidates than a core's caches hold waits for memory on every probe (the step
        // estimate charges such a probe as an in-cache one below `BIG_ROWS`).
        let miss: u64 = if mc[y] > MISS_ROWS && mc[y] <= BIG_ROWS { card.saturating_mul(12) } else { 0 };
        total = total.saturating_add(yc).saturating_add(miss);
        card = if yo == 0 { 1 } else { yo };
        js.set(y, true);
        step = step + 1;
    }
    Some((total, card, js))
}

/// Every conjunct reading the fact `f` and another input is a column equality between `f` and one other input
/// whose two columns are integer-key columns of comparable kinds (the reverse step's keys, no residual).
fn fact_keys_ok<'a, 'b>(env: &Env<'a, 'b>, masks: &Vec<Vec<bool>>, eqs: &Vec<(usize, usize, usize, usize)>, f: usize,
    Ghost(db): Ghost<Database>) -> (r: bool)
    requires env_ok(env, db),
{
    let n = env.inputs.len();
    let mut j: usize = 0;
    while j < masks.len()
        invariant env_ok(env, db), n == env.inputs@.len(),
        decreases masks@.len() - j,
    {
        let m = &masks[j];
        if f < m.len() && m[f] {
            let mut other = false;
            let mut k: usize = 0;
            while k < m.len()
                decreases m@.len() - k,
            {
                if k != f && m[k] {
                    other = true;
                }
                k = k + 1;
            }
            if other {
                if j >= eqs.len() {
                    return false;
                }
                let e = eqs[j];
                if !(e.2 < n && e.3 < n && e.2 != e.3 && (e.2 == f || e.3 == f)) {
                    return false;
                }
                match key_pos(env, e.0, Ghost(db)) {
                    Some((ca, da)) => match key_pos(env, e.1, Ghost(db)) {
                        Some((cb, dbb)) => {
                            if da != dbb || !kc_compat_exec(&ca, &cb) {
                                return false;
                            }
                        },
                        None => { return false; },
                    },
                    None => { return false; },
                }
            }
        }
        j = j + 1;
    }
    true
}

/// Rows of an input from which it is added by a reverse step rather than joined among the dimensions.
pub const RV_ROWS: u64 = 0x0010_0000;

/// The next input of a reverse step: not joined, a column equality to a joined input, the fewest rows (`n`: none).
pub fn next_rev(n: usize, jset: &Vec<bool>, eqs: &Vec<(usize, usize, usize, usize)>, lens: &Vec<u64>) -> (y: usize)
    requires jset@.len() == n, lens@.len() == n,
    ensures y == n || (y < n && !jset@[y as int]),
{
    let mut y: usize = n;
    let mut j: usize = 0;
    while j < eqs.len()
        invariant jset@.len() == n, lens@.len() == n, y == n || (y < n && !jset@[y as int]),
        decreases eqs@.len() - j,
    {
        let e = eqs[j];
        if e.2 < n && e.3 < n && e.2 != e.3 {
            let c = if jset[e.2] && !jset[e.3] { e.3 } else if jset[e.3] && !jset[e.2] { e.2 } else { n };
            if c < n && (y == n || lens[c] < lens[y]) {
                y = c;
            }
        }
        j = j + 1;
    }
    y
}

/// The estimated total of reverse steps from the joined inputs `js` (`card` tuples) until every input is joined
/// (`None`: an input is never connected).
fn rev_total(n: usize, js: Vec<bool>, card: u64, eqs: &Vec<(usize, usize, usize, usize)>, ests: &Vec<EqEst>, mc: &Vec<u64>,
    lens: &Vec<u64>, scans: &Vec<u64>, bw: u64) -> (r: Option<u64>)
    requires js@.len() == n, mc@.len() == n, lens@.len() == n, scans@.len() == n,
{
    let mut js = js;
    let mut card = card;
    let mut total: u64 = 0;
    let mut step: usize = 0;
    while step < n
        invariant js@.len() == n, mc@.len() == n, lens@.len() == n, scans@.len() == n,
        decreases n - step,
    {
        let y = next_rev(n, &js, eqs, lens);
        if y == n {
            break;
        }
        let (c, out, conn) = rev_cost(card, y, &js, ests, mc, lens, scans, bw);
        if !conn {
            return None;
        }
        total = total.saturating_add(c);
        card = if out == 0 { 1 } else { out };
        js.set(y, true);
        step = step + 1;
    }
    let mut k: usize = 0;
    while k < n
        invariant js@.len() == n,
        decreases n - k,
    {
        if !js[k] {
            return None;
        }
        k = k + 1;
    }
    Some(total)
}

/// The best start of a plan joining the inputs of `want` first (greedy left-deep), then the others by reverse
/// steps: (total, start) (`n`: no plan).
fn core_plan(n: usize, want: &Vec<bool>, eqs: &Vec<(usize, usize, usize, usize)>, ests: &Vec<EqEst>, mc: &Vec<u64>,
    lens: &Vec<u64>, scans: &Vec<u64>, bw: u64) -> (r: (u64, usize))
    requires want@.len() == n, mc@.len() == n, lens@.len() == n, scans@.len() == n,
    ensures r.1 == n || (r.1 < n && want@[r.1 as int]),
{
    let mut best: u64 = u64::MAX;
    let mut bx: usize = n;
    let mut x: usize = 0;
    while x < n
        invariant n == mc@.len(), n == lens@.len(), n == scans@.len(), want@.len() == n, x <= n,
            bx == n || (bx < n && want@[bx as int]),
        decreases n - x,
    {
        if want[x] {
            match greedy_total(n, x, want, ests, mc, lens, scans, bw) {
                Some((t, card, js)) => {
                    match rev_total(n, js, card, eqs, ests, mc, lens, scans, bw) {
                        Some(rc) => {
                            let tot = t.saturating_add(rc);
                            if tot < best {
                                best = tot;
                                bx = x;
                            }
                        },
                        None => {},
                    }
                },
                None => {},
            }
        }
        x = x + 1;
    }
    (best, bx)
}

/// The fact-last plan of a block, when its estimate beats the greedy left-deep plan: the fact input `f` (the
/// longest base input, at least `FL_MIN` rows, its every join conjunct a typed key), the first dimension `d` and
/// the inputs joined among the dimensions (`want`; the others are added by reverse steps, the fact last): every
/// input but the fact, or only the inputs of fewer than `RV_ROWS` rows when that is estimated cheaper.
pub fn fl_plan<'a, 'b>(env: &Env<'a, 'b>, masks: &Vec<Vec<bool>>, eqs: &Vec<(usize, usize, usize, usize)>, ests: &Vec<EqEst>,
    mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64, Ghost(db): Ghost<Database>) -> (r: Option<(usize, usize, Vec<bool>)>)
    requires
        env_ok(env, db),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
    ensures
        r matches Some((f, d, want)) ==> f < env.inputs@.len() && d < env.inputs@.len() && f != d
            && want@.len() == env.inputs@.len() && want@[d as int] && !want@[f as int],
{
    let n = env.inputs.len();
    if n < 3 {
        return None;
    }
    // The fact: the longest input.
    let mut f: usize = 0;
    let mut k: usize = 1;
    while k < n
        invariant n == lens@.len(), f < n, k <= n,
        decreases n - k,
    {
        if lens[k] > lens[f] {
            f = k;
        }
        k = k + 1;
    }
    let is_base = match &env.inputs[f] { Input::Base(_) => true, _ => false };
    if !is_base || lens[f] < FL_MIN {
        return None;
    }
    let all = bools(n, true);
    let mut normal: u64 = u64::MAX;
    let mut x: usize = 0;
    while x < n
        invariant n == mc@.len(), n == lens@.len(), n == scans@.len(), all@.len() == n, x <= n,
        decreases n - x,
    {
        match greedy_total(n, x, &all, ests, mc, lens, scans, bw) {
            Some((t, _, _)) => { if t < normal { normal = t; } },
            None => {},
        }
        x = x + 1;
    }
    // Every dimension first, the fact last.
    let mut want = bools(n, true);
    want.set(f, false);
    let (best, bx) = core_plan(n, &want, eqs, ests, mc, lens, scans, bw);
    // Only the small dimensions first, the big ones (then the fact) by reverse steps.
    let mut small = bools(n, false);
    let mut nsm: usize = 0;
    let mut k: usize = 0;
    while k < n
        invariant n == lens@.len(), small@.len() == n, k <= n, f < n, !small@[f as int], nsm <= k,
        decreases n - k,
    {
        if k != f && lens[k] < RV_ROWS {
            small.set(k, true);
            nsm = nsm + 1;
        }
        k = k + 1;
    }
    let (best2, bx2) = if nsm > 0 && nsm < n - 1 { core_plan(n, &small, eqs, ests, mc, lens, scans, bw) } else { (u64::MAX, n) };
    let (best, bx, want) = if bx2 < n && best2 < best { (best2, bx2, small) } else { (best, bx, want) };
    if bx == n || best == u64::MAX || best / 4 >= normal / 5 || bx == f {
        return None;
    }
    // Every input added by a reverse step has only typed keys.
    let mut k: usize = 0;
    while k < n
        invariant env_ok(env, db), n == env.inputs@.len(), want@.len() == n, k <= n,
        decreases n - k,
    {
        if !want[k] && !fact_keys_ok(env, masks, eqs, k, Ghost(db)) {
            return None;
        }
        k = k + 1;
    }
    Some((f, bx, want))
}

// ------------------------------------------------------------------------------------------- the reverse probe

/// The read-only state of a reverse hash step adding `y` (shared by the scan tasks): the chained table over the
/// keys `bkeys[k][e]` of the `m` listed tuples (in the key spaces of `y`'s columns `ycols[k]`), and the candidate
/// test of `y`'s `len` rows (`all`, the `flags` or the kernel `kern`).
pub struct RProbe {
    pub nk: usize,
    /// The first `hk` keys are hashed (and filtered by bitmaps); every key is compared.
    pub hk: usize,
    pub m: usize,
    pub len: usize,
    pub bmask: u64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub bkeys: Vec<Vec<i64>>,
    pub ycols: Vec<KCol>,
    pub all: bool,
    pub flags: Vec<bool>,
    pub kern: Option<Kern>,
    /// The kernel computes 64-row pass masks (`kernel_bitmasks::maskable`).
    pub mk: bool,
    /// Per key, whether `bms[k]` is a bitmap of the listed tuples' keys (`bm_ok`): rows whose key is not in it
    /// match no tuple.
    pub bmu: Vec<bool>,
    pub bms: Vec<Vec<u64>>,
    /// A bitmap of the listed tuples' hashed keys (`hf_ok`): a row whose hash bit is clear matches no tuple.
    pub hfm: u64,
    pub hf: Vec<u64>,
}

/// The filter bit of a hash (bits above the bucket's).
pub open spec fn hfbit(h: u64, hfm: u64) -> int {
    ((fin64(h) >> 32u64) & hfm) as int
}

pub open spec fn hf_ok(p: RProbe) -> bool {
    &&& p.hfm < 0x1_0000_0000
    &&& p.hf@.len() * 64 > p.hfm
    &&& forall|e: int| 0 <= e < p.m ==> #[trigger] bmbit(p.hf@, hfbit(ihash(rkh(p, e)), p.hfm))
}

pub open spec fn bmbit(bits: Seq<u64>, x: int) -> bool {
    mbit(bits[x / 64], x % 64)
}

/// Key `x` passes the bitmap: negative, or a set bit.
pub open spec fn bm_key(bits: Seq<u64>, x: i64) -> bool {
    x < 0 || (x < bits.len() * 64 && bmbit(bits, x as int))
}

pub open spec fn bm_ok(bits: Seq<u64>, keys: Seq<i64>, m: int) -> bool {
    &&& keys.len() == m
    &&& forall|e: int| 0 <= e < m ==> #[trigger] bm_key(bits, keys[e])
}

pub open spec fn bm_pass(p: RProbe, row: int) -> bool {
    forall|k: int| 0 <= k < p.nk && p.bmu@[k] ==> #[trigger] bm_key(p.bms@[k]@, kcol_at(p.ycols@[k], row))
}

pub open spec fn rkv(p: RProbe, e: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| p.bkeys@[k]@[e])
}

pub open spec fn ryk(p: RProbe, row: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.ycols@[k], row))
}

pub open spec fn rkh(p: RProbe, e: int) -> Seq<i64> {
    Seq::new(p.hk as nat, |k: int| p.bkeys@[k]@[e])
}

pub open spec fn ryh(p: RProbe, row: int) -> Seq<i64> {
    Seq::new(p.hk as nat, |k: int| kcol_at(p.ycols@[k], row))
}

proof fn lemma_rkh(p: RProbe, row: int, e: int)
    requires p.hk <= p.nk, ryk(p, row) == rkv(p, e),
    ensures ryh(p, row) == rkh(p, e),
{
    assert forall|k: int| 0 <= k < p.hk implies ryh(p, row)[k] == rkh(p, e)[k] by {
        assert(ryk(p, row)[k] == rkv(p, e)[k]);
        assert(ryh(p, row)[k] == kcol_at(p.ycols@[k], row));
        assert(ryk(p, row)[k] == kcol_at(p.ycols@[k], row));
        assert(rkh(p, e)[k] == p.bkeys@[k]@[e]);
        assert(rkv(p, e)[k] == p.bkeys@[k]@[e]);
    }
    assert(ryh(p, row) =~= rkh(p, e));
}

pub open spec fn rmem(p: RProbe, row: int) -> bool {
    p.all || match p.kern {
        Some(k) => kv(k, row) == Truth::True,
        None => p.flags@[row],
    }
}

pub open spec fn rmatch(p: RProbe, row: int, e: int) -> bool {
    rmem(p, row) && ryk(p, row) == rkv(p, e)
}

pub open spec fn rbk(p: RProbe) -> Seq<u32> {
    Seq::new(p.m as nat, |e: int| hbucket(ihash(rkh(p, e)), p.bmask))
}

pub open spec fn rprobe_wf(p: RProbe) -> bool {
    &&& 1 <= p.hk <= p.nk
    &&& p.bkeys@.len() == p.nk
    &&& p.ycols@.len() == p.nk
    &&& p.len < u32::MAX
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.bkeys@[k])@.len() == p.m
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] kcol_len(p.ycols@[k]) == p.len
    &&& (!p.all && p.kern is None ==> p.flags@.len() == p.len)
    &&& (p.kern matches Some(k) ==> kern_wf(k, p.len as nat) && !has_like(k) && (p.mk ==> maskable(k)))
    &&& table_ok(rbk(p), p.bmask, p.head@, p.next@)
    &&& p.bmu@.len() == p.nk
    &&& p.bms@.len() == p.nk
    &&& forall|k: int| 0 <= k < p.nk && #[trigger] p.bmu@[k] ==> bm_ok(p.bms@[k]@, p.bkeys@[k]@, p.m as int)
    &&& hf_ok(p)
}

proof fn lemma_hfbit(h: u64, hfm: u64)
    requires hfm < 0x1_0000_0000,
    ensures 0 <= hfbit(h, hfm) <= hfm,
{
    let f = fin64(h) >> 32u64;
    assert(f & hfm <= hfm) by (bit_vector);
}

#[inline(always)]
fn hf_test(p: &RProbe, h: u64) -> (b: bool)
    requires rprobe_wf(*p),
    ensures b == bmbit(p.hf@, hfbit(h, p.hfm)),
    no_unwind
{
    let f = h ^ (h >> 29u64);
    let x = (f >> 32u64) & p.hfm;
    proof {
        lemma_hfbit(h, p.hfm);
        assert(x as int == hfbit(h, p.hfm));
    }
    let wd = p.hf[(x / 64) as usize];
    proof {
        assert((x / 64) as int == (x as int) / 64);
        assert((x % 64) as int == (x as int) % 64);
    }
    (wd >> (x % 64)) & 1u64 == 1u64
}

pub open spec fn kvs(bkeys: Seq<Vec<i64>>, i: int, hk: int) -> Seq<i64> {
    Seq::new(hk as nat, |k: int| bkeys[k]@[i])
}

fn rkey_buckets(bkeys: &Vec<Vec<i64>>, m: usize, bmask: u64, hfm: u64, hk: usize) -> (r: (Vec<u32>, Vec<u64>))
    requires
        hk <= bkeys@.len(),
        bmask < 0x4000_0000,
        hfm < 0x1_0000_0000,
        forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
    ensures
        r.0@.len() == m,
        forall|i: int| 0 <= i < m ==> #[trigger] r.0@[i] == hbucket(ihash(kvs(bkeys@, i, hk as int)), bmask),
        forall|i: int| 0 <= i < m ==> (#[trigger] r.0@[i]) as int <= bmask,
        r.1@.len() * 64 > hfm,
        forall|i: int| 0 <= i < m ==> #[trigger] bmbit(r.1@, hfbit(ihash(kvs(bkeys@, i, hk as int)), hfm)),
{
    let nk = hk;
    let nw: usize = (hfm / 64) as usize + 1;
    let mut hf: Vec<u64> = vec![0u64; nw];
    let mut bk: Vec<u32> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            nk == hk,
            hk <= bkeys@.len(),
            bmask < 0x4000_0000,
            hfm < 0x1_0000_0000,
            nw == (hfm / 64) as int + 1,
            hf@.len() == nw,
            forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
            i <= m,
            bk@.len() == i,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk@[i2] == hbucket(ihash(kvs(bkeys@, i2, hk as int)), bmask),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] bk@[i2]) as int <= bmask,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bmbit(hf@, hfbit(ihash(kvs(bkeys@, i2, hk as int)), hfm)),
        decreases m - i,
    {
        let ghost s = kvs(bkeys@, i as int, hk as int);
        let mut h: u64 = HSEED;
        let mut k: usize = 0;
        proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
        while k < nk
            invariant
                nk == hk,
                hk <= bkeys@.len(),
                forall|k: int| 0 <= k < bkeys@.len() ==> (#[trigger] bkeys@[k])@.len() == m,
                i < m,
                k <= nk,
                s == kvs(bkeys@, i as int, hk as int),
                h == ihash(s.subrange(0, k as int)),
            decreases nk - k,
        {
            let v = bkeys[k][i];
            proof {
                assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
                assert(s.subrange(0, k + 1).last() == v);
            }
            h = mix_exec(h, v as u64);
            k = k + 1;
        }
        proof { assert(s.subrange(0, nk as int) =~= s); }
        let b = bucket_of(h, bmask);
        bk.push(b);
        let f = h ^ (h >> 29u64);
        let x = (f >> 32u64) & hfm;
        proof {
            lemma_hfbit(h, hfm);
            assert(x as int == hfbit(h, hfm));
        }
        let wi = (x / 64) as usize;
        let bi = x % 64;
        let ghost h0 = hf@;
        proof {
            assert(x / 64 < nw as u64) by (nonlinear_arith) requires x <= hfm, nw == hfm / 64 + 1;
        }
        let old_w = hf[wi];
        hf.set(wi, old_w | (1u64 << bi));
        proof {
            assert((x / 64) as int == (x as int) / 64);
            assert((x % 64) as int == (x as int) % 64);
            assert forall|i2: int| 0 <= i2 < i + 1 implies #[trigger] bmbit(hf@, hfbit(ihash(kvs(bkeys@, i2, hk as int)), hfm)) by {
                let y = hfbit(ihash(kvs(bkeys@, i2, hk as int)), hfm);
                lemma_hfbit(ihash(kvs(bkeys@, i2, hk as int)), hfm);
                assert(y / 64 < nw) by (nonlinear_arith) requires 0 <= y <= hfm, nw == hfm / 64 + 1;
                if i2 == i {
                    assert(kvs(bkeys@, i2, hk as int) == s);
                    assert(y == x as int);
                }
                if y / 64 == wi as int {
                    lemma_mbit_or(old_w, bi, (y % 64) as u64);
                    assert(hf@[y / 64] == old_w | (1u64 << bi));
                    if i2 < i {
                        assert(bmbit(h0, y));
                        assert(h0[y / 64] == old_w);
                    } else {
                        assert(bi as int == y % 64);
                    }
                } else {
                    assert(hf@[y / 64] == h0[y / 64]);
                    assert(i2 < i);
                    assert(bmbit(h0, y));
                }
            }
        }
        i = i + 1;
    }
    (bk, hf)
}

proof fn lemma_bm_match(p: RProbe, row: int, e: int)
    requires rprobe_wf(p), 0 <= e < p.m, ryk(p, row) == rkv(p, e),
    ensures bm_pass(p, row),
{
    assert forall|k: int| 0 <= k < p.nk && p.bmu@[k] implies #[trigger] bm_key(p.bms@[k]@, kcol_at(p.ycols@[k], row)) by {
        assert(ryk(p, row)[k] == rkv(p, e)[k]);
        assert(ryk(p, row)[k] == kcol_at(p.ycols@[k], row));
        assert(rkv(p, e)[k] == p.bkeys@[k]@[e]);
        assert(bm_ok(p.bms@[k]@, p.bkeys@[k]@, p.m as int));
        assert(bm_key(p.bms@[k]@, p.bkeys@[k]@[e]));
    }
}

#[inline(always)]
fn bm_test(p: &RProbe, row: usize) -> (b: bool)
    requires rprobe_wf(*p), row < p.len,
    ensures b == bm_pass(*p, row as int),
    no_unwind
{
    let nk = p.nk;
    let mut k: usize = 0;
    while k < nk
        invariant
            rprobe_wf(*p),
            row < p.len,
            nk == p.nk,
            k <= nk,
            forall|k2: int| 0 <= k2 < k && p.bmu@[k2] ==> #[trigger] bm_key(p.bms@[k2]@, kcol_at(p.ycols@[k2], row as int)),
        decreases nk - k,
    {
        if p.bmu[k] {
            let x = kcol_get(&p.ycols[k], row);
            if x >= 0 {
                let bits = &p.bms[k];
                let nw = bits.len();
                let xu = x as u64;
                if xu / 64 >= nw as u64 {
                    proof {
                        assert(!(x < bits@.len() * 64)) by (nonlinear_arith) requires xu / 64 >= nw, xu == x, nw == bits@.len();
                        assert(!bm_key(p.bms@[k as int]@, kcol_at(p.ycols@[k as int], row as int)));
                    }
                    return false;
                }
                let wd = bits[(xu / 64) as usize];
                let bit = (wd >> (xu % 64)) & 1u64;
                proof {
                    assert((xu / 64) as int == x as int / 64);
                    assert((xu % 64) as int == x as int % 64);
                    assert(x < bits@.len() * 64) by (nonlinear_arith) requires xu / 64 < nw, xu == x, nw == bits@.len(), x >= 0;
                }
                if bit != 1u64 {
                    proof { assert(!bm_key(p.bms@[k as int]@, kcol_at(p.ycols@[k as int], row as int))); }
                    return false;
                }
            }
        }
        k = k + 1;
    }
    true
}

/// The bitmap of the non-negative keys `keys` (`None`: a key at or above `BM_BITS`).
fn build_bm(keys: &Vec<i64>) -> (r: Option<Vec<u64>>)
    ensures r matches Some(b) ==> bm_ok(b@, keys@, keys@.len() as int),
{
    let m = keys.len();
    let mut mx: i64 = -1;
    let mut i: usize = 0;
    while i < m
        invariant m == keys@.len(), i <= m, mx >= -1, forall|e: int| 0 <= e < i ==> #[trigger] keys@[e] <= mx,
        decreases m - i,
    {
        if keys[i] > mx {
            mx = keys[i];
        }
        i = i + 1;
    }
    if mx >= BM_BITS {
        return None;
    }
    let nw: usize = if mx < 0 { 1 } else { (mx as usize) / 64 + 1 };
    let mut bits: Vec<u64> = vec![0u64; nw];
    let mut i: usize = 0;
    while i < m
        invariant
            m == keys@.len(),
            i <= m,
            -1 <= mx < BM_BITS,
            (mx >= 0 ==> nw == (mx as int) / 64 + 1) && (mx < 0 ==> nw == 1),
            bits@.len() == nw,
            forall|e: int| 0 <= e < m ==> #[trigger] keys@[e] <= mx,
            forall|e: int| 0 <= e < i ==> #[trigger] bm_key(bits@, keys@[e]),
        decreases m - i,
    {
        let x = keys[i];
        if x >= 0 {
            let xu = x as usize;
            let wi = xu / 64;
            let b = (xu % 64) as u64;
            let ghost b0 = bits@;
            proof {
                assert(keys@[i as int] <= mx);
                assert(wi <= (mx as int) / 64) by (nonlinear_arith) requires 0 <= xu <= mx as int, wi == xu / 64;
                assert(wi < nw);
            }
            let old_w = bits[wi];
            bits.set(wi, old_w | (1u64 << b));
            proof {
                assert forall|e: int| 0 <= e < i + 1 implies #[trigger] bm_key(bits@, keys@[e]) by {
                    if keys@[e] >= 0 {
                        let y = keys@[e] as int;
                        let yw = y / 64;
                        let yb = (y % 64) as u64;
                        assert(yw <= (mx as int) / 64) by (nonlinear_arith) requires 0 <= y <= mx as int, yw == y / 64;
                        assert(yw < nw);
                        assert(y < nw * 64) by (nonlinear_arith) requires yw == y / 64, yw < nw, 0 <= y;
                        if e < i {
                            assert(bm_key(b0, keys@[e]));
                        }
                        if yw == wi as int {
                            lemma_mbit_or(old_w, b, yb);
                            if e == i {
                                assert(y == xu as int);
                                assert(yb == b);
                            }
                        } else {
                            assert(bits@[yw] == b0[yw]);
                            assert(e < i);
                        }
                    }
                }
            }
        }
        i = i + 1;
    }
    Some(bits)
}

/// Bits of the largest key bitmap.
pub const BM_BITS: i64 = 0x0100_0000;

/// A buffer of `len` entries (contents unspecified), freshly mapped when large (`zeroed_buffers::zv_u64`).
pub fn zv_usize(len: usize) -> (v: Vec<usize>)
    ensures v@.len() == len,
{
    let full = if len >= crate::agent::support::zeroed_buffers::FRESH_MIN_ENTRIES && len < crate::agent::support::zeroed_buffers::FRESH_BYTES / 8 { crate::agent::support::zeroed_buffers::FRESH_BYTES / 8 } else { len };
    let mut v = vec![0usize; full];
    v.truncate(len);
    v
}

#[inline(always)]
fn piece_mask(p: &RProbe, s: usize, plen: usize) -> (m: u64)
    requires rprobe_wf(*p), 1 <= plen <= 64, s + plen <= p.len,
    ensures forall|q: int| 0 <= q < plen ==> #[trigger] mbit(m, q) == rmem(*p, s + q),
    no_unwind
{
    if p.mk && !p.all {
        match &p.kern {
            Some(k) => {
                let m = kmask(k, p.len, s, plen, 0xffff_ffff_ffff_ffffu64);
                proof {
                    assert forall|q: int| 0 <= q < plen implies #[trigger] mbit(m, q) == rmem(*p, s + q) by {
                        let c = q as u64;
                        assert(((0xffff_ffff_ffff_ffffu64 >> c) & 1u64 == 1u64)) by (bit_vector) requires c < 64;
                        assert(mbit(0xffff_ffff_ffff_ffffu64, q));
                    }
                }
                return m;
            },
            None => {},
        }
    }
    let mut m: u64 = 0;
    let mut q: usize = 0;
    proof {
        assert forall|q2: int| 0 <= q2 < 64 implies !#[trigger] mbit(m, q2) by {
            lemma_mbit_zero(q2 as u64);
        }
    }
    while q < plen
        invariant
            rprobe_wf(*p),
            1 <= plen <= 64,
            s + plen <= p.len,
            q <= plen,
            forall|q2: int| 0 <= q2 < 64 ==> #[trigger] mbit(m, q2) == (q2 < q && rmem(*p, s + q2)),
        decreases plen - q,
    {
        let pass = rmem_exec(p, s + q);
        let ghost m0 = m;
        m = m | ((if pass { 1u64 } else { 0u64 }) << (q as u64));
        proof {
            assert forall|q2: int| 0 <= q2 < 64 implies #[trigger] mbit(m, q2) == (q2 < q + 1 && rmem(*p, s + q2)) by {
                lemma_set(m0, q as u64, pass, q2 as u64);
            }
        }
        q = q + 1;
    }
    m
}

#[inline(always)]
fn rmem_exec(p: &RProbe, row: usize) -> (b: bool)
    requires rprobe_wf(*p), row < p.len,
    ensures b == rmem(*p, row as int),
    no_unwind
{
    if p.all {
        true
    } else {
        match &p.kern {
            Some(k) => kern_true(k, row, Ghost(p.len as nat)),
            None => p.flags[row],
        }
    }
}

#[inline(always)]
fn rkey_hash(p: &RProbe, row: usize) -> (h: u64)
    requires rprobe_wf(*p), row < p.len,
    ensures h == ihash(ryh(*p, row as int)),
    no_unwind
{
    let ghost s = ryh(*p, row as int);
    let nk = p.hk;
    let mut h: u64 = HSEED;
    let mut k: usize = 0;
    proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
    while k < nk
        invariant
            rprobe_wf(*p),
            row < p.len,
            nk == p.hk,
            k <= nk,
            s == ryh(*p, row as int),
            h == ihash(s.subrange(0, k as int)),
        decreases nk - k,
    {
        let v = kcol_get(&p.ycols[k], row);
        proof {
            assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
            assert(s.subrange(0, k + 1).last() == v);
        }
        h = mix_exec(h, v as u64);
        k = k + 1;
    }
    proof { assert(s.subrange(0, nk as int) =~= s); }
    h
}

#[inline(always)]
fn rkey_eq(p: &RProbe, row: usize, e: usize) -> (b: bool)
    requires rprobe_wf(*p), row < p.len, e < p.m,
    ensures b == (ryk(*p, row as int) == rkv(*p, e as int)),
    no_unwind
{
    let nk = p.nk;
    let mut k: usize = 0;
    while k < nk
        invariant
            rprobe_wf(*p),
            row < p.len,
            e < p.m,
            nk == p.nk,
            k <= nk,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] ryk(*p, row as int)[k2] == rkv(*p, e as int)[k2],
        decreases nk - k,
    {
        let v = kcol_get(&p.ycols[k], row);
        if v != p.bkeys[k][e] {
            proof { assert(ryk(*p, row as int)[k as int] != rkv(*p, e as int)[k as int]); }
            return false;
        }
        k = k + 1;
    }
    proof { assert(ryk(*p, row as int) =~= rkv(*p, e as int)); }
    true
}

/// The first `n` entries of `s, w` are exactly the pairs (listed tuple `s[q]`, row `w[q]`) that match among the rows
/// `lo .. hi`, ordered by row and then by decreasing listed tuple.
pub open spec fn rout_pre(p: RProbe, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& n <= w.len()
    &&& forall|q: int| 0 <= q < n ==> lo <= #[trigger] w[q] < hi && (s[q] as int) < p.m && rmatch(p, w[q] as int, s[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < n ==> #[trigger] w[q1] < #[trigger] w[q2] || (w[q1] == w[q2] && s[q1] > s[q2])
    &&& forall|row: int, e: int| lo <= row < hi && 0 <= e < p.m && #[trigger] rmatch(p, row, e) ==>
            exists|q: int| 0 <= q < n && w[q] == row && s[q] == e
}

pub open spec fn rout_ok(p: RProbe, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& s.len() == w.len()
    &&& rout_pre(p, lo, hi, s, w, s.len() as int)
}

proof fn lemma_rout_same(p: RProbe, lo: int, hi: int, s0: Seq<usize>, w0: Seq<u32>, s: Seq<usize>, w: Seq<u32>, n: int)
    requires
        rout_pre(p, lo, hi, s0, w0, n),
        n <= s.len(),
        n <= w.len(),
        forall|q: int| 0 <= q < n ==> s[q] == s0[q] && w[q] == w0[q],
    ensures
        rout_pre(p, lo, hi, s, w, n),
{
    assert forall|q: int| 0 <= q < n implies lo <= #[trigger] w[q] < hi && (s[q] as int) < p.m && rmatch(p, w[q] as int, s[q] as int) by {
        assert(w[q] == w0[q]);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < n implies #[trigger] w[q1] < #[trigger] w[q2] || (w[q1] == w[q2] && s[q1] > s[q2]) by {
        assert(w0[q1] < w0[q2] || (w0[q1] == w0[q2] && s0[q1] > s0[q2]));
    }
    assert forall|row: int, e: int| lo <= row < hi && 0 <= e < p.m && #[trigger] rmatch(p, row, e) implies
        exists|q: int| 0 <= q < n && w[q] == row && s[q] == e by {
        let q = choose|q: int| 0 <= q < n && w0[q] == row && s0[q] == e;
        assert(w[q] == row && s[q] == e);
    }
}

proof fn lemma_rout_row(p: RProbe, lo: int, row: int, s: Seq<usize>, w: Seq<u32>, used: int, u: int)
    requires
        lo <= row,
        rout_pre(p, lo, row, s, w, used),
        used <= u <= s.len(),
        u <= w.len(),
        forall|q: int| used <= q < u ==> #[trigger] w[q] == row && (s[q] as int) < p.m && rmatch(p, row, s[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] s[q1] > #[trigger] s[q2],
        forall|e: int| 0 <= e < p.m && rmatch(p, row, e) ==> exists|q: int| used <= q < u && s[q] == e,
    ensures
        rout_pre(p, lo, row + 1, s, w, u),
{
    assert forall|q: int| 0 <= q < u implies lo <= #[trigger] w[q] < row + 1 && (s[q] as int) < p.m && rmatch(p, w[q] as int, s[q] as int) by {
        if q >= used {
            assert(w[q] == row);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < u implies #[trigger] w[q1] < #[trigger] w[q2] || (w[q1] == w[q2] && s[q1] > s[q2]) by {
        if q2 < used {
        } else if q1 < used {
            assert(w[q1] < row);
            assert(w[q2] == row);
        } else {
            assert(w[q1] == row && w[q2] == row);
            assert(s[q1] > s[q2]);
        }
    }
    assert forall|r2: int, e: int| lo <= r2 < row + 1 && 0 <= e < p.m && #[trigger] rmatch(p, r2, e) implies
        exists|q: int| 0 <= q < u && w[q] == r2 && s[q] == e by {
        if r2 < row {
            let q = choose|q: int| 0 <= q < used && w[q] == r2 && s[q] == e;
        } else {
            let q = choose|q: int| used <= q < u && s[q] == e;
            assert(w[q] == r2);
        }
    }
}

proof fn lemma_rout_skip(p: RProbe, lo: int, row: int, s: Seq<usize>, w: Seq<u32>, used: int)
    requires
        lo <= row,
        rout_pre(p, lo, row, s, w, used),
        !rmem(p, row),
    ensures
        rout_pre(p, lo, row + 1, s, w, used),
{
    assert forall|r2: int, e: int| lo <= r2 < row + 1 && 0 <= e < p.m && #[trigger] rmatch(p, r2, e) implies
        exists|q: int| 0 <= q < used && w[q] == r2 && s[q] == e by {
        assert(r2 != row);
    }
}

proof fn lemma_rout_concat(p: RProbe, a: int, b: int, d: int, s1: Seq<usize>, w1: Seq<u32>, s2: Seq<usize>, w2: Seq<u32>, n2: int)
    requires
        a <= b <= d,
        rout_ok(p, a, b, s1, w1),
        rout_pre(p, b, d, s2, w2, n2),
    ensures
        rout_ok(p, a, d, s1 + s2.subrange(0, n2), w1 + w2.subrange(0, n2)),
{
    let s = s1 + s2.subrange(0, n2);
    let w = w1 + w2.subrange(0, n2);
    let l1 = s1.len() as int;
    assert(s.len() == l1 + n2);
    assert(w.len() == l1 + n2);
    assert forall|q: int| 0 <= q < s.len() implies (q < l1 ==> s[q] == s1[q] && w[q] == w1[q])
        && (q >= l1 ==> s[q] == s2[q - l1] && w[q] == w2[q - l1]) by {}
    assert forall|q: int| 0 <= q < s.len() implies a <= #[trigger] w[q] < d && (s[q] as int) < p.m && rmatch(p, w[q] as int, s[q] as int) by {
        if q < l1 {
            assert(s[q] == s1[q] && w[q] == w1[q]);
        } else {
            assert(s[q] == s2[q - l1] && w[q] == w2[q - l1]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] w[q1] < #[trigger] w[q2] || (w[q1] == w[q2] && s[q1] > s[q2]) by {
        if q2 < l1 {
            assert(s[q1] == s1[q1] && w[q1] == w1[q1]);
            assert(s[q2] == s1[q2] && w[q2] == w1[q2]);
        } else if q1 < l1 {
            assert(w[q1] == w1[q1]);
            assert(w[q2] == w2[q2 - l1]);
            assert(w1[q1] < b);
            assert(b <= w2[q2 - l1]);
        } else {
            assert(s[q1] == s2[q1 - l1] && w[q1] == w2[q1 - l1]);
            assert(s[q2] == s2[q2 - l1] && w[q2] == w2[q2 - l1]);
            assert(w2[q1 - l1] < w2[q2 - l1] || (w2[q1 - l1] == w2[q2 - l1] && s2[q1 - l1] > s2[q2 - l1]));
        }
    }
    assert forall|row: int, e: int| a <= row < d && 0 <= e < p.m && #[trigger] rmatch(p, row, e) implies
        exists|q: int| 0 <= q < s.len() && w[q] == row && s[q] == e by {
        if row < b {
            let q = choose|q: int| 0 <= q < s1.len() && w1[q] == row && s1[q] == e;
            assert(w[q] == row && s[q] == e);
        } else {
            let q = choose|q: int| 0 <= q < n2 && w2[q] == row && s2[q] == e;
            assert(w[q + l1] == row && s[q + l1] == e);
        }
    }
}

proof fn lemma_rout_empty(p: RProbe, a: int, s: Seq<usize>, w: Seq<u32>)
    requires s.len() == 0, w.len() == 0,
    ensures rout_ok(p, a, a, s, w),
{
}

/// The pairs of candidate row `row` written at entries `used ..` of the buffers (`no_unwind`): `Some(u)` with the
/// entries `used .. u` exactly its pairs, in decreasing tuple order; `None` when the buffers are full.
fn rrow(p: &RProbe, row: usize, src: &mut Vec<usize>, wid: &mut Vec<u32>, used: usize) -> (r: Option<usize>)
    requires
        rprobe_wf(*p),
        row < p.len,
        rmem(*p, row as int),
        old(src)@.len() == old(wid)@.len(),
        used <= old(src)@.len(),
    ensures
        final(src)@.len() == old(src)@.len(),
        final(wid)@.len() == old(wid)@.len(),
        forall|q: int| 0 <= q < used ==> final(src)@[q] == old(src)@[q] && final(wid)@[q] == old(wid)@[q],
        r matches Some(u) ==> {
            &&& used <= u <= final(src)@.len()
            &&& forall|q: int| used <= q < u ==> #[trigger] final(wid)@[q] == row && (final(src)@[q] as int) < p.m
                    && rmatch(*p, row as int, final(src)@[q] as int)
            &&& forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] final(src)@[q1] > #[trigger] final(src)@[q2]
            &&& forall|e: int| 0 <= e < p.m && rmatch(*p, row as int, e) ==> exists|q: int| used <= q < u && final(src)@[q] == e
        },
    no_unwind
{
    let cap = src.len();
    if !bm_test(p, row) {
        proof {
            assert forall|e: int| 0 <= e < p.m && rmatch(*p, row as int, e) implies exists|q: int| used <= q < used && src@[q] == e by {
                lemma_bm_match(*p, row as int, e);
            }
        }
        return Some(used);
    }
    let hv = rkey_hash(p, row);
    if !hf_test(p, hv) {
        proof {
            assert forall|e: int| 0 <= e < p.m && rmatch(*p, row as int, e) implies exists|q: int| used <= q < used && src@[q] == e by {
                lemma_rkh(*p, row as int, e);
                assert(bmbit(p.hf@, hfbit(ihash(rkh(*p, e)), p.hfm)));
            }
        }
        return Some(used);
    }
    let b = bucket_of(hv, p.bmask) as usize;
    let ghost bi = b as int;
    let ghost bks = rbk(*p);
    let ghost s0 = src@;
    let ghost w0 = wid@;
    let mut cur: u32 = p.head[b];
    let mut u: usize = used;
    while cur != CHAIN_END
        invariant
            rprobe_wf(*p),
            bks == rbk(*p),
            row < p.len,
            rmem(*p, row as int),
            cap == s0.len(),
            cap == w0.len(),
            s0 == old(src)@,
            w0 == old(wid)@,
            src@.len() == cap,
            wid@.len() == cap,
            used <= u <= cap,
            0 <= bi <= p.bmask,
            bi == hbucket(ihash(ryh(*p, row as int)), p.bmask) as int,
            forall|q: int| 0 <= q < used ==> src@[q] == s0[q] && wid@[q] == w0[q],
            cur != CHAIN_END ==> cur < p.m && bks[cur as int] as int == bi,
            forall|q: int| used <= q < u ==> #[trigger] wid@[q] == row && (src@[q] as int) < p.m
                && rmatch(*p, row as int, src@[q] as int) && (cur != CHAIN_END ==> src@[q] > cur),
            forall|q1: int, q2: int| used <= q1 < q2 < u ==> #[trigger] src@[q1] > #[trigger] src@[q2],
            forall|e: int| 0 <= e < p.m && #[trigger] bks[e] as int == bi && (cur == CHAIN_END || e > cur)
                && rmatch(*p, row as int, e) ==> exists|q: int| used <= q < u && src@[q] == e,
        decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
    {
        let e = cur;
        let ghost u0 = u;
        let ghost sp = src@;
        let ghost wp = wid@;
        let hit = rkey_eq(p, row, e as usize);
        if hit {
            if u >= cap {
                return None;
            }
            src[u] = e as usize;
            wid[u] = row as u32;
            u = u + 1;
        }
        let nx = p.next[e as usize];
        proof {
            assert(forall|q: int| 0 <= q < u0 ==> src@[q] == sp[q] && wid@[q] == wp[q]);
            if nx != CHAIN_END {
                assert(nx < e);
                assert(bks[nx as int] == bks[e as int]);
            }
            assert forall|q: int| used <= q < u implies #[trigger] wid@[q] == row && (src@[q] as int) < p.m
                && rmatch(*p, row as int, src@[q] as int) && (nx != CHAIN_END ==> src@[q] > nx) by {
                if q < u0 {
                    assert(wp[q] == row && sp[q] > e);
                }
            }
            assert forall|q1: int, q2: int| used <= q1 < q2 < u implies #[trigger] src@[q1] > #[trigger] src@[q2] by {
                if q2 < u0 {
                    assert(sp[q1] > sp[q2]);
                } else {
                    assert(sp[q1] > e);
                }
            }
            assert forall|e2: int| 0 <= e2 < p.m && #[trigger] bks[e2] as int == bi && (nx == CHAIN_END || e2 > nx)
                && rmatch(*p, row as int, e2) implies exists|q: int| used <= q < u && src@[q] == e2 by {
                if e2 > e {
                    let q = choose|q: int| used <= q < u0 && sp[q] == e2;
                    assert(src@[q] == e2);
                } else if e2 == e {
                    assert(hit);
                    assert(src@[u0 as int] == e2);
                } else {
                    assert(bks[e2] != bks[e as int]);
                }
            }
        }
        cur = nx;
    }
    proof {
        assert forall|e: int| 0 <= e < p.m && rmatch(*p, row as int, e) implies exists|q: int| used <= q < u && src@[q] == e by {
            lemma_rkh(*p, row as int, e);
            assert(bks[e] as int == bi);
        }
    }
    Some(u)
}

/// Scans rows `lo, lo + 1, ...` of `y` into the buffers `src, wid` (`no_unwind`), 64 rows at a time by their
/// pass mask: returns `(used, stop)` with the first `used` entries exactly the pairs of rows `lo .. stop`;
/// `stop < hi` when the buffers are full.
fn rrows(p: &RProbe, lo: usize, hi: usize, src: &mut Vec<usize>, wid: &mut Vec<u32>) -> (res: (usize, usize))
    requires
        rprobe_wf(*p),
        lo <= hi <= p.len,
        old(src)@.len() == old(wid)@.len(),
    ensures
        final(src)@.len() == old(src)@.len(),
        final(wid)@.len() == old(wid)@.len(),
        res.0 <= final(src)@.len(),
        lo <= res.1 <= hi,
        rout_pre(*p, lo as int, res.1 as int, final(src)@, final(wid)@, res.0 as int),
    no_unwind
{
    let cap = src.len();
    let mut used: usize = 0;
    let mut row: usize = lo;
    while row < hi
        invariant
            rprobe_wf(*p),
            lo <= row <= hi,
            hi <= p.len,
            cap == old(src)@.len(),
            cap == old(wid)@.len(),
            src@.len() == cap,
            wid@.len() == cap,
            used <= cap,
            rout_pre(*p, lo as int, row as int, src@, wid@, used as int),
        decreases hi - row,
    {
        let plen: usize = if hi - row < 64 { hi - row } else { 64 };
        let m = piece_mask(p, row, plen);
        if m == 0 {
            proof {
                assert forall|q: int| 0 <= q < plen implies !#[trigger] mbit(m, q) by {
                    lemma_mbit_zero(q as u64);
                }
                assert forall|r2: int, e: int| lo <= r2 < row + plen && 0 <= e < p.m && #[trigger] rmatch(*p, r2, e) implies
                    exists|q: int| 0 <= q < used && wid@[q] == r2 && src@[q] == e by {
                    if r2 >= row {
                        assert(!mbit(m, r2 - row));
                        assert(mbit(m, r2 - row) == rmem(*p, row + (r2 - row)));
                    }
                }
            }
            row = row + plen;
            continue;
        }
        let mut q: usize = 0;
        while q < plen
            invariant
                rprobe_wf(*p),
                lo <= row,
                row + plen <= hi,
                hi <= p.len,
                1 <= plen <= 64,
                forall|q2: int| 0 <= q2 < plen ==> #[trigger] mbit(m, q2) == rmem(*p, row + q2),
                cap == old(src)@.len(),
                cap == old(wid)@.len(),
                src@.len() == cap,
                wid@.len() == cap,
                used <= cap,
                q <= plen,
                rout_pre(*p, lo as int, row + q, src@, wid@, used as int),
            decreases plen - q,
        {
            let r = row + q;
            let bit = (m >> (q as u64)) & 1u64;
            proof { assert(mbit(m, q as int) == (bit == 1u64)); }
            if bit == 1u64 {
                let ghost s0 = src@;
                let ghost w0 = wid@;
                match rrow(p, r, src, wid, used) {
                    Some(u) => {
                        proof {
                            assert forall|q2: int| used <= q2 < u implies #[trigger] wid@[q2] == r as int && (src@[q2] as int) < p.m
                                && rmatch(*p, r as int, src@[q2] as int) by {
                                assert(wid@[q2] == r);
                            }
                            lemma_rout_same(*p, lo as int, r as int, s0, w0, src@, wid@, used as int);
                            lemma_rout_row(*p, lo as int, r as int, src@, wid@, used as int, u as int);
                        }
                        used = u;
                    },
                    None => {
                        proof { lemma_rout_same(*p, lo as int, r as int, s0, w0, src@, wid@, used as int); }
                        return (used, r);
                    },
                }
            } else {
                proof { lemma_rout_skip(*p, lo as int, r as int, src@, wid@, used as int); }
            }
            q = q + 1;
        }
        row = row + plen;
    }
    (used, hi)
}

/// Appends the pairs of rows `lo .. hi` to the pairs `s, w` of rows `a .. lo` (calling thread, growing buffers).
fn rappend(p: &RProbe, a: usize, lo: usize, hi: usize, cap0: usize, s: &mut Vec<usize>, w: &mut Vec<u32>) -> (ok: bool)
    requires
        rprobe_wf(*p),
        a <= lo <= hi <= p.len,
        rout_ok(*p, a as int, lo as int, old(s)@, old(w)@),
    ensures
        ok ==> rout_ok(*p, a as int, hi as int, final(s)@, final(w)@),
{
    let mut at = lo;
    let mut cap: usize = if cap0 < 1024 { 1024 } else if cap0 > 0x1000_0000 { 0x1000_0000 } else { cap0 };
    let mut fuel: usize = 64;
    while at < hi && fuel > 0
        invariant
            rprobe_wf(*p),
            a <= lo <= at <= hi,
            hi <= p.len,
            1024 <= cap <= 0x1000_0000,
            rout_ok(*p, a as int, at as int, s@, w@),
        decreases fuel,
    {
        let mut bs: Vec<usize> = vec![0usize; cap];
        let mut bw: Vec<u32> = vec![0u32; cap];
        let (used, stop) = rrows(p, at, hi, &mut bs, &mut bw);
        let ghost s1 = s@;
        let ghost w1 = w@;
        let ghost bsv = bs@;
        let ghost bwv = bw@;
        take_usize(s, bs, used);
        take_u32(w, bw, used);
        proof {
            lemma_rout_concat(*p, a as int, at as int, stop as int, s1, w1, bsv, bwv, used as int);
        }
        at = stop;
        if cap < 0x0800_0000 {
            cap = cap * 2;
        }
        fuel = fuel - 1;
    }
    at == hi
}

/// One range of rows of `y` scanned into buffers of its own.
pub struct RTask {
    pub p: Arc<RProbe>,
    pub lo: usize,
    pub hi: usize,
    pub src: Vec<usize>,
    pub wid: Vec<u32>,
}

impl WorkerTask for RTask {
    type Output = (Vec<usize>, Vec<u32>, usize, usize);

    open spec fn pre(&self) -> bool {
        &&& rprobe_wf(*self.p)
        &&& self.lo <= self.hi <= (*self.p).len
        &&& self.src@.len() == self.wid@.len()
    }

    open spec fn post(&self, o: (Vec<usize>, Vec<u32>, usize, usize)) -> bool {
        &&& self.lo <= o.3 <= self.hi
        &&& rout_pre(*self.p, self.lo as int, o.3 as int, o.0@, o.1@, o.2 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<usize>, Vec<u32>, usize, usize)) {
        let RTask { p, lo, hi, src, wid } = self;
        let mut src = src;
        let mut wid = wid;
        let pr: &RProbe = &*p;
        let (used, stop) = rrows(pr, lo, hi, &mut src, &mut wid);
        (src, wid, used, stop)
    }
}

proof fn lemma_rpiece_push(p: RProbe, a: int, b: int, d: int, ps: Seq<Piece>, pc: Piece)
    requires
        a <= b <= d <= p.len,
        rout_ok(p, a, b, pcs_s(ps), pcs_w(ps)),
        pieces_ok(ps),
        pieces_slt(ps, p.m as int),
        rout_pre(p, b, d, pc.src@, pc.w@, pc.used as int),
    ensures
        rout_ok(p, a, d, pcs_s(ps.push(pc)), pcs_w(ps.push(pc))),
        pieces_ok(ps.push(pc)),
        pieces_slt(ps.push(pc), p.m as int),
{
    let ps2 = ps.push(pc);
    lemma_pcs_push(ps, pc);
    lemma_rout_concat(p, a, b, d, pcs_s(ps), pcs_w(ps), pc.src@, pc.w@, pc.used as int);
    assert forall|q: int| 0 <= q < ps2.len() implies (#[trigger] ps2[q]).used <= ps2[q].src@.len() && ps2[q].used <= ps2[q].w@.len() by {
        if q < ps.len() { assert(ps2[q] == ps[q]); }
    }
    assert forall|q: int, u: int| 0 <= q < ps2.len() && 0 <= u < ps2[q].used implies (#[trigger] ps2[q].src@[u] as int) < p.m by {
        if q < ps.len() {
            assert(ps2[q] == ps[q]);
        } else {
            assert(ps2[q] == pc);
            assert(b <= pc.w@[u] < d);
        }
    }
}

/// Matches per 1024 rows of the rows `lo .. hi`, from about `ns` strided samples (buffer sizing only).
fn rsample(p: &RProbe, lo: usize, hi: usize, ns: usize) -> (r: u64)
    requires rprobe_wf(*p), lo <= hi <= p.len, ns >= 1,
    no_unwind
{
    if hi <= lo {
        return 0;
    }
    let span = hi - lo;
    let step = if span / ns == 0 { 1 } else { span / ns };
    let mut hits: u64 = 0;
    let mut rows: u64 = 0;
    let mut row = lo;
    while row < hi
        invariant rprobe_wf(*p), lo <= row, hi <= p.len, step >= 1, rows <= 0x1_0000,
        decreases hi - row,
    {
        if rows >= 0x1_0000 {
            break;
        }
        rows = rows + 1;
        if rmem_exec(p, row) {
            let hv = rkey_hash(p, row);
            let b = bucket_of(hv, p.bmask) as usize;
            let mut cur: u32 = p.head[b];
            let mut fuel: usize = 4096;
            while cur != CHAIN_END && fuel > 0
                invariant rprobe_wf(*p), row < p.len, cur != CHAIN_END ==> (cur as int) < p.m,
                decreases fuel,
            {
                if rkey_eq(p, row, cur as usize) && hits < 0x1_0000_0000 {
                    hits = hits + 1;
                }
                proof {
                    let bks = rbk(*p);
                    assert(cur < p.m);
                }
                cur = p.next[cur as usize];
                fuel = fuel - 1;
            }
        }
        row = if hi - row <= step { hi } else { row + step };
    }
    if rows == 0 { 0 } else { hits.saturating_mul(1024) / rows }
}

/// Estimated probe work of the rows `lo .. hi` (x16 per row), from about 64 strided samples: a row costs 1, a
/// candidate passing the key bitmaps 8 more (buffer and range planning only).
fn rwork(p: &RProbe, lo: usize, hi: usize) -> (r: u64)
    requires rprobe_wf(*p), lo <= hi <= p.len,
    no_unwind
{
    if hi <= lo {
        return 0;
    }
    let span = hi - lo;
    let step = if span / 64 == 0 { 1 } else { span / 64 };
    let mut units: u64 = 0;
    let mut rows: u64 = 0;
    let mut row = lo;
    while row < hi
        invariant rprobe_wf(*p), lo <= row, hi <= p.len, step >= 1, rows <= 0x1_0000, units <= rows * 9,
        decreases hi - row,
    {
        if rows >= 0x1_0000 {
            break;
        }
        rows = rows + 1;
        units = units + 1;
        if rmem_exec(p, row) && bm_test(p, row) {
            units = units + 8;
        }
        row = if hi - row <= step { hi } else { row + step };
    }
    if rows == 0 { 0 } else { ((span as u64).saturating_mul(units) / rows).saturating_mul(16) }
}

pub open spec fn bnds_ok(bnd: Seq<usize>, nt: int, len: int) -> bool {
    &&& bnd.len() == nt + 1
    &&& bnd[0] == 0
    &&& bnd[nt] == len
    &&& forall|q: int| 0 <= q < nt ==> #[trigger] bnd[q] <= bnd[q + 1]
}

/// The sampled work (`rwork`) and match rate (`rsample`, 16 samples) of the chunks `c0 .. c1` of `g` chunks of
/// `csz` rows (the last one takes the rest), written to `ws, hs` (`no_unwind`).
fn chunk_samples(p: &RProbe, c0: usize, c1: usize, g: usize, csz: usize, ws: &mut Vec<u64>, hs: &mut Vec<u64>)
    requires
        rprobe_wf(*p),
        g >= 1,
        csz == p.len / g,
        c0 <= c1 <= g,
        old(ws)@.len() == c1 - c0,
        old(hs)@.len() == c1 - c0,
    ensures
        final(ws)@.len() == c1 - c0,
        final(hs)@.len() == c1 - c0,
    no_unwind
{
    let len = p.len;
    let mut c: usize = c0;
    while c < c1
        invariant
            rprobe_wf(*p),
            len == p.len,
            g >= 1,
            csz == len / g,
            c0 <= c <= c1,
            c1 <= g,
            ws@.len() == c1 - c0,
            hs@.len() == c1 - c0,
        decreases c1 - c,
    {
        proof {
            assert(c * csz <= len) by (nonlinear_arith) requires c <= g, csz == len / g, g >= 1;
            assert((c + 1) * csz <= len) by (nonlinear_arith) requires c + 1 <= g, csz == len / g, g >= 1;
            assert((c + 1) * csz == c * csz + csz) by (nonlinear_arith);
        }
        let lo = c * csz;
        let hi = if c + 1 == g { len } else { lo + csz };
        let w = rwork(p, lo, hi);
        let h = rsample(p, lo, hi, 64);
        // A sampled match (chain walk and pair write) weighs as much as 4 rows.
        ws[c - c0] = w.saturating_add(((hi - lo) as u64).saturating_mul(h) / 16);
        hs[c - c0] = h;
        c = c + 1;
    }
}

/// The samples of the chunks `c0 .. c1` on a worker task.
pub struct STask {
    pub p: Arc<RProbe>,
    pub c0: usize,
    pub c1: usize,
    pub g: usize,
    pub csz: usize,
    pub ws: Vec<u64>,
    pub hs: Vec<u64>,
}

impl WorkerTask for STask {
    type Output = (Vec<u64>, Vec<u64>);

    open spec fn pre(&self) -> bool {
        &&& rprobe_wf(*self.p)
        &&& self.g >= 1
        &&& self.csz == (*self.p).len / self.g
        &&& self.c0 <= self.c1 <= self.g
        &&& self.ws@.len() == self.c1 - self.c0
        &&& self.hs@.len() == self.c1 - self.c0
    }

    open spec fn post(&self, o: (Vec<u64>, Vec<u64>)) -> bool {
        &&& o.0@.len() == self.c1 - self.c0
        &&& o.1@.len() == self.c1 - self.c0
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.c0 as u64, self.c1 as u64)
    }

    fn run(self) -> (o: (Vec<u64>, Vec<u64>)) {
        let STask { p, c0, c1, g, csz, ws, hs } = self;
        let mut ws = ws;
        let mut hs = hs;
        let pr: &RProbe = &*p;
        chunk_samples(pr, c0, c1, g, csz, &mut ws, &mut hs);
        (ws, hs)
    }
}

/// The samples of every chunk: on `nt` worker tasks (`None` when the tasks fail).
fn all_samples(p: &Arc<RProbe>, nt: usize, g: usize, csz: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<u64>, Vec<u64>)>)
    requires
        rprobe_wf(**p),
        1 <= nt <= MAX_WORKERS,
        g >= 1,
        csz == (**p).len / g,
    ensures
        r matches Some(o) ==> o.0@.len() == g && o.1@.len() == g,
{
    if nt < 2 || g < 2 * nt {
        let mut ws: Vec<u64> = vec![0u64; g];
        let mut hs: Vec<u64> = vec![0u64; g];
        chunk_samples(&**p, 0, g, g, csz, &mut ws, &mut hs);
        return Some((ws, hs));
    }
    let per0 = g / nt;
    let per = if per0 < usize::MAX { per0 + 1 } else { per0 };
    let mut tasks: Vec<STask> = Vec::with_capacity(nt);
    let mut c0: usize = 0;
    while c0 < g && tasks.len() < nt
        invariant
            rprobe_wf(**p),
            g >= 1,
            csz == (**p).len / g,
            per >= 1,
            c0 <= g,
            tasks@.len() <= nt,
            1 <= nt <= MAX_WORKERS,
            forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre(),
            forall|t: int| 0 <= t < tasks@.len() ==> #[trigger] tasks@[t].c1 <= c0,
        decreases g - c0,
    {
        let c1 = if g - c0 < per { g } else { c0 + per };
        let ws: Vec<u64> = vec![0u64; c1 - c0];
        let hs: Vec<u64> = vec![0u64; c1 - c0];
        tasks.push(STask { p: p.clone(), c0, c1, g, csz, ws, hs });
        c0 = c1;
    }
    if c0 < g {
        return None;
    }
    let ghost ts = tasks@;
    let nts = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut ws: Vec<u64> = Vec::with_capacity(g);
    let mut hs: Vec<u64> = Vec::with_capacity(g);
    let mut outs = outs;
    let mut t: usize = 0;
    while t < nts
        invariant
            t <= nts,
            nts == ts.len(),
            outs@.len() == nts,
        decreases nts - t,
    {
        let mut o: (Vec<u64>, Vec<u64>) = (Vec::new(), Vec::new());
        outs.set_and_swap(t, &mut o);
        let (mut a, mut b) = o;
        ws.append(&mut a);
        hs.append(&mut b);
        t = t + 1;
    }
    if ws.len() != g || hs.len() != g {
        return None;
    }
    Some((ws, hs))
}

/// `nt` contiguous ranges of the rows of `y` with about equal estimated work (`rwork` of `16 nt` equal chunks),
/// and the estimated matches of every range (`None` when the sampling tasks fail).
#[verifier::spinoff_prover]
fn plan_bnds(p: &Arc<RProbe>, nt: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<usize>, Vec<u64>)>)
    requires rprobe_wf(**p), 1 <= nt <= MAX_WORKERS,
    ensures r matches Some(o) ==> bnds_ok(o.0@, nt as int, (**p).len as int) && o.1@.len() == nt,
{
    let len = p.len;
    let g: usize = if len / 1024 < nt * 16 { if len / 1024 == 0 { 1 } else { len / 1024 } } else { nt * 16 };
    let csz = len / g;
    // The work of every chunk (the last one takes the rest).
    let (ws, hs) = all_samples(p, nt, g, csz, dispatch)?;
    let mut total: u64 = 0;
    let mut c: usize = 0;
    while c < g
        invariant ws@.len() == g, c <= g,
        decreases g - c,
    {
        total = total.saturating_add(ws[c]);
        c = c + 1;
    }
    // Cut after the chunk where the running work passes the next share.
    let share = (total / (nt as u64)).saturating_add(1);
    let mut bnd: Vec<usize> = Vec::with_capacity(nt + 1);
    bnd.push(0);
    let mut acc: u64 = 0;
    let mut c: usize = 0;
    while c < g && bnd.len() < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            len == p.len,
            g >= 1,
            csz == len / g,
            ws@.len() == g,
            c <= g,
            1 <= bnd@.len() <= nt,
            bnd@[0] == 0,
            forall|q: int| 0 <= q < bnd@.len() - 1 ==> #[trigger] bnd@[q] <= bnd@[q + 1],
            forall|q: int| 0 <= q < bnd@.len() ==> #[trigger] bnd@[q] <= len,
        decreases g - c,
    {
        acc = acc.saturating_add(ws[c]);
        proof {
            assert((c + 1) * csz <= len) by (nonlinear_arith) requires c + 1 <= g, csz == len / g, g >= 1;
        }
        let end = if c + 1 == g { len } else { (c + 1) * csz };
        let last = bnd[bnd.len() - 1];
        if acc >= share.saturating_mul(bnd.len() as u64) && end >= last {
            let ghost b0 = bnd@;
            bnd.push(end);
            proof {
                assert forall|q: int| 0 <= q < bnd@.len() - 1 implies #[trigger] bnd@[q] <= bnd@[q + 1] by {
                    if q < b0.len() - 1 { assert(bnd@[q] == b0[q] && bnd@[q + 1] == b0[q + 1]); }
                }
            }
        }
        c = c + 1;
    }
    while bnd.len() < nt + 1
        invariant
            1 <= nt <= MAX_WORKERS,
            len == p.len,
            1 <= bnd@.len() <= nt + 1,
            bnd@[0] == 0,
            forall|q: int| 0 <= q < bnd@.len() - 1 ==> #[trigger] bnd@[q] <= bnd@[q + 1],
            forall|q: int| 0 <= q < bnd@.len() ==> #[trigger] bnd@[q] <= len,
        decreases nt + 1 - bnd@.len(),
    {
        let ghost b0 = bnd@;
        bnd.push(len);
        proof {
            assert forall|q: int| 0 <= q < bnd@.len() - 1 implies #[trigger] bnd@[q] <= bnd@[q + 1] by {
                if q < b0.len() - 1 { assert(bnd@[q] == b0[q] && bnd@[q + 1] == b0[q + 1]); }
            }
        }
    }
    let nb = bnd.len();
    let ghost b1 = bnd@;
    bnd.set(nb - 1, len);
    proof {
        assert forall|q: int| 0 <= q < nt as int implies #[trigger] bnd@[q] <= bnd@[q + 1] by {
            if q + 1 < nt as int { assert(bnd@[q] == b1[q] && bnd@[q + 1] == b1[q + 1]); } else { assert(b1[q] <= len); }
        }
    }
    // The estimated matches of every range: its chunks' rates times their rows.
    let mut est: Vec<u64> = vec![0u64; nt];
    let mut q: usize = 0;
    let mut c: usize = 0;
    while c < g
        invariant
            g >= 1,
            csz == len / g,
            c <= g,
            hs@.len() == g,
            est@.len() == nt,
            q < nt,
            bnd@.len() == nt + 1,
        decreases g - c,
    {
        proof {
            assert(c * csz <= len) by (nonlinear_arith) requires c <= g, csz == len / g, g >= 1;
            assert((c + 1) * csz <= len) by (nonlinear_arith) requires c + 1 <= g, csz == len / g, g >= 1;
            assert((c + 1) * csz == c * csz + csz) by (nonlinear_arith);
        }
        let lo = c * csz;
        let hi = if c + 1 == g { len } else { lo + csz };
        while q + 1 < nt && lo >= bnd[q + 1]
            invariant q < nt, bnd@.len() == nt + 1,
            decreases nt - q,
        {
            q = q + 1;
        }
        let x = (((hi - lo) as u64).saturating_mul(hs[c]) / 1024).saturating_add(est[q]);
        est.set(q, x);
        c = c + 1;
    }
    Some((bnd, est))
}

/// The pairs of every row of `y` as pieces: `nt` worker tasks over contiguous row ranges of about equal estimated
/// work (a range whose buffers fill up is finished on the calling thread as one more piece).
#[verifier::spinoff_prover]
fn rprobe_pieces(p: Arc<RProbe>, nt: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<Piece>>)
    requires
        rprobe_wf(*p),
        1 <= nt <= MAX_WORKERS,
    ensures
        r matches Some(ps) ==> rout_ok(*p, 0, (*p).len as int, pcs_s(ps@), pcs_w(ps@))
            && pieces_ok(ps@) && pieces_slt(ps@, (*p).m as int),
{
    let pr: &RProbe = &*p;
    let len = pr.len;
    let mut ps: Vec<Piece> = Vec::new();
    proof {
        lemma_rout_empty(*pr, 0, pcs_s(ps@), pcs_w(ps@));
    }
    let nt = if len < nt * 1024 { 1 } else { nt };
    let (bnd, ests) = plan_bnds(&p, nt, dispatch)?;
    let mut tasks: Vec<RTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            nt <= MAX_WORKERS,
            nt >= 1,
            bnds_ok(bnd@, nt as int, len as int),
            ests@.len() == nt,
            len == (*p).len,
            rprobe_wf(*p),
            *pr == *p,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& *tasks@[q].p == *p
                &&& tasks@[q].lo == bnd@[q]
                &&& tasks@[q].hi == bnd@[q + 1]
            },
        decreases nt - i,
    {
        let lo = bnd[i];
        let hi = bnd[i + 1];
        proof {
            assert(bnd@[i as int] <= bnd@[i + 1]);
            lemma_bnd_le(bnd@, nt as int, len as int, i as int + 1);
        }
        // The sampled pairs of the range, with slack.
        let span = hi - lo;
        let est: u64 = ests[i].saturating_mul(2).saturating_add((span as u64) / 32);
        let cap: usize = if est > 0x0400_0000 { 0x0400_0000 } else { est as usize + 4096 };
        let src: Vec<usize> = zv_usize(cap);
        let wid: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(cap);
        let task = RTask { p: p.clone(), lo, hi, src, wid };
        proof {
            assert(*task.p == *p);
            assert(task.pre());
        }
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs0 = if nt == 1 {
        let mut o: Vec<(Vec<usize>, Vec<u32>, usize, usize)> = Vec::new();
        let t = tasks.remove(0);
        proof { assert(t == ts[0]); }
        let r = t.run();
        o.push(r);
        proof { assert(o@[0] == r); }
        o
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let ghost ov = outs0@;
    proof {
        assert(ov.len() == nt);
        assert forall|j: int| 0 <= j < nt implies (#[trigger] ts[j]).post(ov[j]) by {}
    }
    let mut outs = outs0;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            nt >= 1,
            bnds_ok(bnd@, nt as int, len as int),
            *pr == *p,
            len == (*p).len,
            rprobe_wf(*p),
            ov.len() == nt,
            ts.len() == nt,
            outs@ == ov.subrange(q as int, nt as int),
            forall|j: int| 0 <= j < nt ==> (#[trigger] ts[j]).post(ov[j]) && *ts[j].p == *p
                && ts[j].lo == bnd@[j]
                && ts[j].hi == bnd@[j + 1],
            rout_ok(*p, 0, bnd@[q as int] as int, pcs_s(ps@), pcs_w(ps@)),
            pieces_ok(ps@),
            pieces_slt(ps@, (*p).m as int),
        decreases nt - q,
    {
        proof {
            assert(ts[q as int].post(ov[q as int]));
        }
        let o = outs.remove(0);
        proof {
            assert(o == ov[q as int]);
            assert(outs@ =~= ov.subrange(q + 1, nt as int));
        }
        let lo = bnd[q];
        let hi = bnd[q + 1];
        proof {
            assert(bnd@[q as int] <= bnd@[q + 1]);
            lemma_bnd_le(bnd@, nt as int, len as int, q as int + 1);
        }
        let (src, wid, used, stop) = o;
        let pc = Piece { src, w: wid, used };
        proof { lemma_rpiece_push(*pr, 0, lo as int, stop as int, ps@, pc); }
        ps.push(pc);
        if stop < hi {
            let mut s2: Vec<usize> = Vec::new();
            let mut w2: Vec<u32> = Vec::new();
            let cap = if (hi - stop) / 8 < 1024 { 1024 } else { (hi - stop) / 8 };
            proof { lemma_rout_empty(*pr, stop as int, s2@, w2@); }
            if !rappend(pr, stop, stop, hi, cap, &mut s2, &mut w2) {
                return None;
            }
            let u2 = s2.len();
            let pc2 = Piece { src: s2, w: w2, used: u2 };
            proof { lemma_rpiece_push(*pr, 0, stop as int, hi as int, ps@, pc2); }
            ps.push(pc2);
        }
        q = q + 1;
    }
    Some(ps)
}

proof fn lemma_bnd_le(bnd: Seq<usize>, nt: int, len: int, q: int)
    requires bnds_ok(bnd, nt, len), 0 <= q <= nt,
    ensures bnd[q] <= len,
    decreases nt - q,
{
    if q < nt {
        lemma_bnd_le(bnd, nt, len, q + 1);
        assert(bnd[q] <= bnd[q + 1]);
    }
}

// ------------------------------------------------------------------------------------------- the step

/// The reverse probe state belongs to the step adding `y` with keys `ks` to the exact list `ids` over `jset`: its
/// listed tuples are the list's, its keys stand for the probe values in `y`'s key spaces, its candidate test is
/// that of `y`.
pub open spec fn rprobe_for<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: RProbe) -> bool {
    &&& p.nk == ks.len()
    &&& p.m == cnt
    &&& p.len == input_len(db, &env.inputs@[y])
    &&& p.ycols@ == bcs
    &&& forall|k: int, e: int| 0 <= k < ks.len() && 0 <= e < cnt ==>
            bkey_rel(bcs[k], dates[k], kc_val(pcs[k], dates[k], kcol_at(pcs[k], ids[ks[k].x as int]@[e] as int)), #[trigger] p.bkeys@[k]@[e])
    &&& forall|row: int| 0 <= row < p.len ==> #[trigger] rmem(p, row) == cand_ok(db, env, pv, ms, y, row as u32)
}

/// The facts of a reverse step (the residual list is empty).
pub open spec fn rstep_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, ks: Seq<JKey>) -> bool {
    &&& setup_ok(db, env, pv, ms)
    &&& list_exact(db, env, pv, ms, jset, ids, cnt)
    &&& 0 <= y < env.inputs@.len()
    &&& !jset[y]
    &&& keys_conj(env, pv, ms, jset, y, ks)
    &&& resid_ok(ms, env.inputs@.len(), jset, y, ks, Seq::<usize>::empty())
}

proof fn lemma_rmatch_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: RProbe,
    row: int, e: int)
    requires
        rstep_ok(db, env, pv, ms, jset, ids, cnt, y, ks),
        tkeys_ok(env, ks, pcs, bcs, dates),
        rprobe_for(db, env, pv, ms, jset, ids, cnt, y, ks, pcs, bcs, dates, p),
        0 <= row < p.len,
        0 <= e < cnt,
    ensures
        rmatch(p, row, e) == (cand_ok(db, env, pv, ms, y, row as u32)
            && keys_true(db, env, pv, ks, ltup(ids, jset, e).update(y, row as u32))),
{
    let id = row as u32;
    assert(rmem(p, row) == cand_ok(db, env, pv, ms, y, id));
    if cand_ok(db, env, pv, ms, y, id) {
        let t = ltup(ids, jset, e);
        let pvs = probe_vals(db, env, t, ks);
        let bvs = build_vals(db, env, y, id, ks);
        let a = ryk(p, id as int);
        let b = rkv(p, e);
        assert(id as int == row);
        assert(good(db, env, pv, ms, jset, t));
        lemma_good_shaped(db, env, pv, ms, jset, t);
        assert forall|k: int| 0 <= k < ks.len() implies #[trigger] bvs[k] == kc_val(bcs[k], dates[k], a[k]) && kc_range(bcs[k], a[k])
            && bkey_rel(bcs[k], dates[k], pvs[k], b[k]) && hkind(pvs[k]) by {
            assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
            assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
            lemma_list_id(db, env, pv, ms, jset, ids, cnt, y, ks[k], pcs[k], dates[k], e);
            lemma_build_id(db, env, pv, ms, jset, y, ks[k], bcs[k], dates[k], id);
            assert(p.ycols@[k] == bcs[k]);
            assert(bkey_rel(bcs[k], dates[k], kc_val(pcs[k], dates[k], kcol_at(pcs[k], ids[ks[k].x as int]@[e] as int)), p.bkeys@[k]@[e]));
        }
        lemma_key_vals(bvs, pvs, a, b, bcs, dates);
        lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, id);
        assert((a == b) == (pvs == bvs && no_null(pvs)));
    }
}

proof fn lemma_rpairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    ids: Seq<Vec<u32>>, cnt: nat, y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: RProbe,
    s: Seq<usize>, w: Seq<u32>)
    requires
        rstep_ok(db, env, pv, ms, jset, ids, cnt, y, ks),
        tkeys_ok(env, ks, pcs, bcs, dates),
        rprobe_for(db, env, pv, ms, jset, ids, cnt, y, ks, pcs, bcs, dates, p),
        rout_ok(p, 0, p.len as int, s, w),
    ensures
        pairs_exact(db, env, pv, ms, jset, ids, cnt, y, s, w),
{
    let j2 = jset.update(y, true);
    let resid = Seq::<usize>::empty();
    assert forall|q: int| 0 <= q < s.len() implies good(db, env, pv, ms, j2, #[trigger] ext(ids, jset, y, s, w, q)) by {
        let e = s[q] as int;
        let row = w[q] as int;
        lemma_rmatch_keys(db, env, pv, ms, jset, ids, cnt, y, ks, pcs, bcs, dates, p, row, e);
        let t = ltup(ids, jset, e);
        assert(good(db, env, pv, ms, jset, t));
        assert((row as u32) == w[q]);
        lemma_extend_good(db, env, pv, ms, jset, y, t, w[q], ks, resid);
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies (#[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2]) by {
        assert(w[q1] < w[q2] || (w[q1] == w[q2] && s[q1] > s[q2]));
    }
    assert(pairs_sound(db, env, pv, ms, jset, ids, y, s, w));
    assert forall|q: int| 0 <= q < s.len() implies (#[trigger] s[q]) < cnt by {
        assert(0 <= w[q] < p.len);
    }
    assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies listed(ids, jset, y, s, w, t2) by {
        lemma_restrict_good(db, env, pv, ms, jset, y, t2);
        let t0 = t2.update(y, NULL_ID);
        let id = t2[y];
        let r0 = choose|r0: int| 0 <= r0 < cnt && ltup(ids, jset, r0) == t0;
        lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
        lemma_cand_lt(db, env, pv, ms, y, id);
        assert(ltup(ids, jset, r0).update(y, id) == t2);
        lemma_rmatch_keys(db, env, pv, ms, jset, ids, cnt, y, ks, pcs, bcs, dates, p, id as int, r0);
        assert((id as int) as u32 == id);
        assert(rmatch(p, id as int, r0));
        let q0 = choose|q0: int| 0 <= q0 < s.len() && w[q0] == id as int && s[q0] == r0;
        assert(ext(ids, jset, y, s, w, q0) == t2);
    }
}

/// One key column of the listed tuples translated on a worker task: the rows `ids[x]` of `bc` in the key space of
/// `pc`.
pub struct KTask {
    pub pc: KCol,
    pub bc: KCol,
    pub date: Ghost<bool>,
    pub mode: u8,
    pub map: Arc<Vec<i64>>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub x: usize,
    pub lo: usize,
    pub hi: usize,
    pub out: Vec<i64>,
}

impl WorkerTask for KTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& bk_mode_ok(self.pc, self.bc, self.date@, self.mode, (*self.map)@)
        &&& self.x < (*self.ids)@.len()
        &&& self.lo <= self.hi <= (*self.ids)@[self.x as int]@.len()
        &&& self.out@.len() == self.hi - self.lo
        &&& forall|e: int| 0 <= e < (*self.ids)@[self.x as int]@.len() ==>
                (#[trigger] (*self.ids)@[self.x as int]@[e] as int) < kcol_len(self.bc)
                && kc_range(self.bc, kcol_at(self.bc, (*self.ids)@[self.x as int]@[e] as int))
    }

    open spec fn post(&self, o: Vec<i64>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|e: int| 0 <= e < o@.len() ==>
                bkey_rel(self.pc, self.date@, kc_val(self.bc, self.date@, kcol_at(self.bc, (*self.ids)@[self.x as int]@[self.lo + e] as int)),
                    #[trigger] o@[e])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<i64>) {
        let KTask { pc, bc, date, mode, map, ids, x, lo, hi, out } = self;
        let mut out = out;
        let xr: &Vec<u32> = &ids[x];
        let mr: &Vec<i64> = &*map;
        let m = hi - lo;
        let mut e: usize = 0;
        while e < m
            invariant
                bk_mode_ok(pc, bc, date@, mode, mr@),
                m == out@.len(),
                m == hi - lo,
                lo <= hi <= xr@.len(),
                forall|e2: int| 0 <= e2 < xr@.len() ==>
                    (#[trigger] xr@[e2] as int) < kcol_len(bc) && kc_range(bc, kcol_at(bc, xr@[e2] as int)),
                e <= m,
                forall|e2: int| 0 <= e2 < e ==>
                    bkey_rel(pc, date@, kc_val(bc, date@, kcol_at(bc, xr@[lo + e2] as int)), #[trigger] out@[e2]),
            decreases m - e,
        {
            let id = xr[lo + e];
            let v = bkey_one(&pc, &bc, date, mode, mr, id as usize);
            out[e] = v;
            e = e + 1;
        }
        out
    }
}

pub open spec fn kt_for(t: KTask, bc: KCol, pc: KCol, date: bool, ida: Arc<Vec<Vec<u32>>>, x: usize) -> bool {
    &&& t.pre()
    &&& t.pc == bc
    &&& t.bc == pc
    &&& t.date@ == date
    &&& t.ids == ida
    &&& t.x == x
}

pub open spec fn kt_chain(ts: Seq<KTask>, s: int, e: int, cnt: int) -> bool {
    &&& 0 <= s < e <= ts.len()
    &&& ts[s].lo == 0
    &&& ts[e - 1].hi == cnt
    &&& forall|t: int| s <= t < e - 1 ==> (#[trigger] ts[t]).hi == ts[t + 1].lo
}

pub open spec fn kseg_ok(ts: Seq<KTask>, st: Seq<usize>, k: int, bcs: Seq<KCol>, pcs: Seq<KCol>, dates: Seq<bool>,
    ida: Arc<Vec<Vec<u32>>>, ks: Seq<JKey>, cnt: int) -> bool {
    &&& 0 <= k < st.len() - 1
    &&& kt_chain(ts, st[k] as int, st[k + 1] as int, cnt)
    &&& forall|t: int| st[k] <= t < st[k + 1] ==> kt_for(#[trigger] ts[t], bcs[k], pcs[k], dates[k], ida, ks[k].x)
}

proof fn lemma_kseg_ext(ts0: Seq<KTask>, ts: Seq<KTask>, st0: Seq<usize>, st: Seq<usize>, k: int, bcs: Seq<KCol>, pcs: Seq<KCol>,
    dates: Seq<bool>, ida: Arc<Vec<Vec<u32>>>, ks: Seq<JKey>, cnt: int)
    requires
        kseg_ok(ts0, st0, k, bcs, pcs, dates, ida, ks, cnt),
        ts0.len() <= ts.len(),
        ts.subrange(0, ts0.len() as int) == ts0,
        st0.len() <= st.len(),
        st[k] == st0[k],
        st[k + 1] == st0[k + 1],
    ensures
        kseg_ok(ts, st, k, bcs, pcs, dates, ida, ks, cnt),
{
    let s = st[k] as int;
    let e = st[k + 1] as int;
    assert forall|t: int| 0 <= t < ts0.len() implies ts[t] == ts0[t] by {
        assert(ts.subrange(0, ts0.len() as int)[t] == ts[t]);
    }
    assert(ts[s] == ts0[s]);
    assert(ts[e - 1] == ts0[e - 1]);
    assert forall|t: int| s <= t < e - 1 implies (#[trigger] ts[t]).hi == ts[t + 1].lo by {
        assert(ts[t] == ts0[t] && ts[t + 1] == ts0[t + 1]);
        assert(ts0[t].hi == ts0[t + 1].lo);
    }
    assert forall|t: int| s <= t < e implies kt_for(#[trigger] ts[t], bcs[k], pcs[k], dates[k], ida, ks[k].x) by {
        assert(ts[t] == ts0[t]);
        assert(kt_for(ts0[t], bcs[k], pcs[k], dates[k], ida, ks[k].x));
    }
}

/// Fewest listed tuples whose key columns are translated on worker tasks.
pub const KT_MIN: usize = 0x1_0000;

/// Appends the tasks translating key column `pc` of input `x` of the listed tuples (`cnt`) in ranges of `seg`
/// tuples, while fewer than `workers` tasks; returns the end of the covered tuples.
fn key_tasks(tasks: &mut Vec<KTask>, workers: usize, seg: usize, cnt: usize, ida: &Arc<Vec<Vec<u32>>>, ma: &Arc<Vec<i64>>,
    bc: KCol, pc: KCol, Ghost(date): Ghost<bool>, mode: u8, x: usize) -> (lo: usize)
    requires
        old(tasks)@.len() <= workers,
        seg >= 1,
        x < (**ida)@.len(),
        (**ida)@[x as int]@.len() == cnt,
        bk_mode_ok(bc, pc, date, mode, (**ma)@),
        forall|e: int| 0 <= e < (**ida)@[x as int]@.len() ==>
            (#[trigger] (**ida)@[x as int]@[e] as int) < kcol_len(pc) && kc_range(pc, kcol_at(pc, (**ida)@[x as int]@[e] as int)),
    ensures
        final(tasks)@.len() <= workers,
        lo <= cnt,
        old(tasks)@.len() <= final(tasks)@.len(),
        final(tasks)@.subrange(0, old(tasks)@.len() as int) == old(tasks)@,
        lo == cnt && cnt > 0 ==> kt_chain(final(tasks)@, old(tasks)@.len() as int, final(tasks)@.len() as int, cnt as int),
        forall|t: int| old(tasks)@.len() <= t < final(tasks)@.len() ==> kt_for(#[trigger] final(tasks)@[t], bc, pc, date, *ida, x),
{
    let ghost tv0 = tasks@;
    let t0 = tasks.len();
    let mut lo: usize = 0;
    while lo < cnt && tasks.len() < workers
        invariant
            tasks@.len() <= workers,
            seg >= 1,
            lo <= cnt,
            t0 <= tasks@.len(),
            t0 == tv0.len(),
            tasks@.subrange(0, t0 as int) == tv0,
            (**ida)@[x as int]@.len() == cnt,
            x < (**ida)@.len(),
            bk_mode_ok(bc, pc, date, mode, (**ma)@),
            forall|e: int| 0 <= e < (**ida)@[x as int]@.len() ==>
                (#[trigger] (**ida)@[x as int]@[e] as int) < kcol_len(pc) && kc_range(pc, kcol_at(pc, (**ida)@[x as int]@[e] as int)),
            lo == 0 <==> tasks@.len() == t0,
            tasks@.len() > t0 ==> tasks@[t0 as int].lo == 0,
            tasks@.len() > t0 ==> tasks@[tasks@.len() - 1].hi == lo,
            forall|t: int| t0 <= t < tasks@.len() - 1 ==> (#[trigger] tasks@[t]).hi == tasks@[t + 1].lo,
            forall|t: int| t0 <= t < tasks@.len() ==> kt_for(#[trigger] tasks@[t], bc, pc, date, *ida, x),
        decreases cnt - lo,
    {
        let hi: usize = if cnt - lo < seg { cnt } else { lo + seg };
        let out: Vec<i64> = crate::agent::support::zeroed_buffers::zv_i64(hi - lo);
        let t = KTask { pc: bc, bc: pc, date: Ghost(date), mode, map: ma.clone(), ids: ida.clone(), x, lo, hi, out };
        proof {
            assert(t.pre());
        }
        let ghost tb = tasks@;
        tasks.push(t);
        proof {
            assert(tasks@.subrange(0, t0 as int) =~= tv0) by {
                assert(tb.subrange(0, t0 as int) == tv0);
                assert forall|i: int| 0 <= i < t0 implies tasks@[i] == tb[i] by {
                    assert(tb.subrange(0, t0 as int)[i] == tb[i]);
                }
            }
            assert forall|t2: int| t0 <= t2 < tasks@.len() - 1 implies (#[trigger] tasks@[t2]).hi == tasks@[t2 + 1].lo by {
                if t2 + 1 < tb.len() {
                    assert(tasks@[t2] == tb[t2] && tasks@[t2 + 1] == tb[t2 + 1]);
                } else {
                    assert(tasks@[t2] == tb[t2]);
                }
            }
            assert forall|t2: int| t0 <= t2 < tasks@.len() implies kt_for(#[trigger] tasks@[t2], bc, pc, date, *ida, x) by {
                if t2 < tb.len() { assert(tasks@[t2] == tb[t2]); }
            }
        }
        lo = hi;
    }
    lo
}

/// The keys of the listed tuples `ids` (`cnt` of them) in the key spaces of `y`'s key columns: per key, its joined
/// input's column values translated (`hash_join_keys`); one worker task per key for long lists.
#[verifier::spinoff_prover]
fn list_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, ida: &Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, ks: &Vec<JKey>, pcs: &Vec<KCol>,
    bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<Vec<i64>>>)
    requires
        1 <= workers <= MAX_WORKERS,
        rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
    ensures
        r matches Some(bkeys) ==> {
            &&& bkeys@.len() == ks@.len()
            &&& forall|k2: int| 0 <= k2 < ks@.len() ==> (#[trigger] bkeys@[k2])@.len() == cnt
            &&& forall|k2: int, e: int| 0 <= k2 < ks@.len() && 0 <= e < cnt ==>
                bkey_rel(bcs@[k2], dates[k2], kc_val(pcs@[k2], dates[k2], kcol_at(pcs@[k2], (**ida)@[ks@[k2].x as int]@[e] as int)),
                    #[trigger] bkeys@[k2]@[e])
        },
{
    let nk = ks.len();
    if workers >= 2 && nk >= 2 && nk <= workers && cnt >= KT_MIN {
        // Per key: its mode and dictionary map, then `workers / nk` tasks over ranges of the listed tuples.
        let per: usize = workers / nk;
        proof {
            assert(per >= 1) by (nonlinear_arith) requires nk <= workers, nk >= 1, per == workers / nk;
            assert(cnt / per <= cnt) by (nonlinear_arith) requires per >= 1;
        }
        let seg: usize = if cnt / per < cnt { cnt / per + 1 } else { cnt };
        // The dictionary maps of every dictionary key, in one round of worker tasks.
        let mut want: Vec<bool> = Vec::with_capacity(nk);
        let mut k: usize = 0;
        while k < nk
            invariant
                rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
                tkeys_ok(env, ks@, pcs@, bcs@, dates),
                nk == ks@.len(),
                k <= nk,
                want@.len() == k,
                forall|k2: int| 0 <= k2 < k ==> #[trigger] want@[k2] == (!(kc_int(bcs@[k2]) && kc_int(pcs@[k2])) && kc_dk(pcs@[k2])),
                forall|k2: int| 0 <= k2 < k && #[trigger] want@[k2] ==> kc_dk(bcs@[k2]) && kc_dk(pcs@[k2]) && kc_dict(bcs@[k2]) && kc_dict(pcs@[k2]) && !dates[k2],
            decreases nk - k,
        {
            let bc = bcs[k];
            let pc = pcs[k];
            let kq = ks[k];
            proof {
                assert(hash_conj(env, pv, ms, jset, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
                assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dates[k as int]));
                lemma_tpos_dict(db, env, kq.pp as int, pc, dates[k as int]);
                lemma_tpos_dict(db, env, kq.bp as int, bc, dates[k as int]);
            }
            let w = !(kc_is_int(&bc) && kc_is_int(&pc)) && kc_is_dk(&pc);
            proof {
                if w {
                    assert(bk_mode_ok(bc, pc, dates[k as int], 2u8, Seq::<i64>::empty()) || !bk_mode_ok(bc, pc, dates[k as int], 2u8, Seq::<i64>::empty()));
                }
            }
            want.push(w);
            k = k + 1;
        }
        let mut maps = crate::agent::joins::hash_join_keys::dk_maps(bcs, pcs, &want, workers, dispatch);
        let mut tasks: Vec<KTask> = Vec::with_capacity(workers);
        let mut starts: Vec<usize> = Vec::with_capacity(nk + 1);
        starts.push(0);
        let mut ok = true;
        let mut k: usize = 0;
        while k < nk && ok
            invariant
                rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
                tkeys_ok(env, ks@, pcs@, bcs@, dates),
                nk == ks@.len(),
                want@.len() == nk,
                maps@.len() == nk,
                forall|k2: int| 0 <= k2 < nk ==> #[trigger] want@[k2] == (!(kc_int(bcs@[k2]) && kc_int(pcs@[k2])) && kc_dk(pcs@[k2])),
                forall|k2: int| k <= k2 < nk && #[trigger] want@[k2] ==> crate::agent::joins::hash_join_keys::map_all(bcs@[k2], pcs@[k2], maps@[k2]@),
                1 <= workers <= MAX_WORKERS,
                cnt >= KT_MIN,
                seg >= 1,
                k <= nk,
                tasks@.len() <= workers,
                forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre(),
                ok ==> starts@.len() == k + 1,
                ok ==> starts@[k as int] == tasks@.len(),
                ok ==> forall|k2: int| 0 <= k2 < k ==> #[trigger] kseg_ok(tasks@, starts@, k2, bcs@, pcs@, dates, *ida, ks@, cnt as int),
            decreases nk - k,
        {
            let bc = bcs[k];
            let pc = pcs[k];
            let kq = ks[k];
            proof {
                assert(hash_conj(env, pv, ms, jset, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
                assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dates[k as int]));
                lemma_tpos_dict(db, env, kq.pp as int, pc, dates[k as int]);
                lemma_tpos_dict(db, env, kq.bp as int, bc, dates[k as int]);
                assert forall|e: int| 0 <= e < (**ida)@[kq.x as int]@.len() implies
                    (#[trigger] (**ida)@[kq.x as int]@[e] as int) < kcol_len(pc) && kc_range(pc, kcol_at(pc, (**ida)@[kq.x as int]@[e] as int)) by {
                    lemma_list_id(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, kq, pc, dates[k as int], e);
                }
                assert(jset[kq.x as int]);
                assert((**ida)@[kq.x as int]@.len() == cnt);
            }
            let (mode, map): (u8, Vec<i64>) = if kc_is_int(&bc) && kc_is_int(&pc) {
                (0u8, Vec::new())
            } else if !kc_is_dk(&pc) {
                (1u8, Vec::new())
            } else {
                let mut mp: Vec<i64> = Vec::new();
                proof { assert(want@[k as int]); }
                maps.set_and_swap(k, &mut mp);
                (2u8, mp)
            };
            proof {
                if mode == 2 {
                    assert(crate::agent::joins::hash_join_keys::map_all(bc, pc, map@));
                }
                assert(bk_mode_ok(bc, pc, dates[k as int], mode, map@));
            }
            let ghost mv = maps@;
            let ma: Arc<Vec<i64>> = Arc::new(map);
            let t0 = tasks.len();
            let ghost tv0 = tasks@;
            let lo = key_tasks(&mut tasks, workers, seg, cnt, ida, &ma, bc, pc, Ghost(dates[k as int]), mode, kq.x);
            proof {
                assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() by {
                    if t < t0 {
                        assert(tasks@.subrange(0, t0 as int)[t] == tasks@[t]);
                        assert(tv0[t].pre());
                    } else {
                        assert(kt_for(tasks@[t], bc, pc, dates[k as int], *ida, kq.x));
                    }
                }
            }
            if lo < cnt {
                ok = false;
            } else {
                let ghost sv0 = starts@;
                starts.push(tasks.len());
                proof {
                    assert(tasks@.len() > t0);
                    assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] kseg_ok(tasks@, starts@, k2, bcs@, pcs@, dates, *ida, ks@, cnt as int) by {
                        if k2 < k {
                            assert(kseg_ok(tv0, sv0, k2, bcs@, pcs@, dates, *ida, ks@, cnt as int));
                            assert(starts@[k2] == sv0[k2] && starts@[k2 + 1] == sv0[k2 + 1]);
                            lemma_kseg_ext(tv0, tasks@, sv0, starts@, k2, bcs@, pcs@, dates, *ida, ks@, cnt as int);
                        } else {
                            assert(starts@[k2] == t0 && starts@[k2 + 1] == tasks@.len());
                            assert(bcs@[k2] == bc && pcs@[k2] == pc && ks@[k2] == kq);
                        }
                    }
                }
            }
            k = k + 1;
        }
        if ok {
            let ghost ts = tasks@;
            let ghost sv = starts@;
            let outs = match fork_join(dispatch, tasks) {
                Ok(o) => o,
                Err(_) => { return None; },
            };
            let ghost ov = outs@;
            let mut outs = outs;
            let mut bkeys: Vec<Vec<i64>> = Vec::with_capacity(nk);
            let mut k: usize = 0;
            while k < nk
                invariant
                    rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
                    nk == ks@.len(),
                    sv.len() == nk + 1,
                    starts@ == sv,
                    ts.len() == ov.len(),
                    outs@.len() == ov.len(),
                    forall|t: int| 0 <= t < ts.len() ==> (#[trigger] ts[t]).post(ov[t]),
                    forall|k2: int| 0 <= k2 < nk ==> #[trigger] kseg_ok(ts, sv, k2, bcs@, pcs@, dates, *ida, ks@, cnt as int),
                    forall|t: int| sv[k as int] <= t < ts.len() ==> outs@[t] == ov[t],
                    k <= nk,
                    bkeys@.len() == k,
                    forall|k2: int| 0 <= k2 < k ==> (#[trigger] bkeys@[k2])@.len() == cnt,
                    forall|k2: int, e: int| 0 <= k2 < k && 0 <= e < cnt ==>
                        bkey_rel(bcs@[k2], dates[k2], kc_val(pcs@[k2], dates[k2], kcol_at(pcs@[k2], (**ida)@[ks@[k2].x as int]@[e] as int)),
                            #[trigger] bkeys@[k2]@[e]),
                decreases nk - k,
            {
                proof {
                    assert(kseg_ok(ts, sv, k as int, bcs@, pcs@, dates, *ida, ks@, cnt as int));
                }
                let s0 = starts[k];
                let s1 = starts[k + 1];
                let mut col: Vec<i64> = Vec::with_capacity(cnt);
                let mut t: usize = s0;
                while t < s1
                    invariant
                        kseg_ok(ts, sv, k as int, bcs@, pcs@, dates, *ida, ks@, cnt as int),
                        k < nk,
                        s0 == sv[k as int],
                        s1 == sv[k + 1],
                        ts.len() == ov.len(),
                        outs@.len() == ov.len(),
                        forall|t2: int| 0 <= t2 < ts.len() ==> (#[trigger] ts[t2]).post(ov[t2]),
                        forall|t2: int| t <= t2 < ts.len() ==> outs@[t2] == ov[t2],
                        s0 <= t <= s1,
                        t < s1 ==> col@.len() == ts[t as int].lo,
                        t == s1 ==> col@.len() == cnt,
                        forall|e: int| 0 <= e < col@.len() ==>
                            bkey_rel(bcs@[k as int], dates[k as int], kc_val(pcs@[k as int], dates[k as int], kcol_at(pcs@[k as int], (**ida)@[ks@[k as int].x as int]@[e] as int)),
                                #[trigger] col@[e]),
                    decreases s1 - t,
                {
                    let mut o: Vec<i64> = Vec::new();
                    outs.set_and_swap(t, &mut o);
                    let ghost c0 = col@;
                    proof {
                        assert(o == ov[t as int]);
                        assert(ts[t as int].post(ov[t as int]));
                        assert(kt_for(ts[t as int], bcs@[k as int], pcs@[k as int], dates[k as int], *ida, ks@[k as int].x));
                    }
                    col.append(&mut o);
                    proof {
                        let tk = ts[t as int];
                        assert forall|e: int| 0 <= e < col@.len() implies
                            bkey_rel(bcs@[k as int], dates[k as int], kc_val(pcs@[k as int], dates[k as int], kcol_at(pcs@[k as int], (**ida)@[ks@[k as int].x as int]@[e] as int)),
                                #[trigger] col@[e]) by {
                            if e >= c0.len() {
                                assert(col@[e] == ov[t as int]@[e - tk.lo]);
                                assert(tk.lo + (e - tk.lo) == e);
                            }
                        }
                        if t + 1 < s1 {
                            assert(ts[t as int].hi == ts[t + 1].lo);
                        }
                        assert forall|t2: int| t + 1 <= t2 < ts.len() implies outs@[t2] == ov[t2] by {}
                    }
                    t = t + 1;
                }
                let ghost b0 = bkeys@;
                bkeys.push(col);
                proof {
                    assert forall|k2: int, e: int| 0 <= k2 < k + 1 && 0 <= e < cnt implies
                        bkey_rel(bcs@[k2], dates[k2], kc_val(pcs@[k2], dates[k2], kcol_at(pcs@[k2], (**ida)@[ks@[k2].x as int]@[e] as int)),
                            #[trigger] bkeys@[k2]@[e]) by {
                        if k2 < k { assert(bkeys@[k2] == b0[k2]); }
                    }
                    assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] bkeys@[k2])@.len() == cnt by {
                        if k2 < k { assert(bkeys@[k2] == b0[k2]); }
                    }
                    assert(kseg_ok(ts, sv, k + 1 as int, bcs@, pcs@, dates, *ida, ks@, cnt as int) || k + 1 == nk);
                    assert forall|t2: int| sv[k + 1] <= t2 < ts.len() implies outs@[t2] == ov[t2] by {}
                }
                k = k + 1;
            }
            return Some(bkeys);
        }
    }
    let mut bkeys: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
            tkeys_ok(env, ks@, pcs@, bcs@, dates),
            nk == ks@.len(),
            1 <= workers <= MAX_WORKERS,
            k <= nk,
            bkeys@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] bkeys@[k2])@.len() == cnt,
            forall|k2: int, e: int| 0 <= k2 < k && 0 <= e < cnt ==>
                bkey_rel(bcs@[k2], dates[k2], kc_val(pcs@[k2], dates[k2], kcol_at(pcs@[k2], (**ida)@[ks@[k2].x as int]@[e] as int)),
                    #[trigger] bkeys@[k2]@[e]),
        decreases nk - k,
    {
        let bc = bcs[k];
        let pc = pcs[k];
        let kq = ks[k];
        proof {
            assert(hash_conj(env, pv, ms, jset, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dates[k as int]));
            lemma_tpos_dict(db, env, kq.pp as int, pc, dates[k as int]);
            lemma_tpos_dict(db, env, kq.bp as int, bc, dates[k as int]);
            assert forall|e: int| 0 <= e < (**ida)@[kq.x as int]@.len() implies
                (#[trigger] (**ida)@[kq.x as int]@[e] as int) < kcol_len(pc) && kc_range(pc, kcol_at(pc, (**ida)@[kq.x as int]@[e] as int)) by {
                lemma_list_id(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, kq, pc, dates[k as int], e);
            }
        }
        let xc: &Vec<u32> = &ida[kq.x];
        let col = crate::agent::joins::hash_join_keys::bkey_col(&bc, &pc, Ghost(dates[k as int]), xc, workers, dispatch);
        let ghost b0 = bkeys@;
        proof {
            assert(xc@.len() == cnt) by {
                assert(jset[kq.x as int]);
                assert(list_exact(db, env, pv, ms, jset, (**ida)@, cnt as nat));
            }
        }
        bkeys.push(col);
        proof {
            assert forall|k2: int, e: int| 0 <= k2 < k + 1 && 0 <= e < cnt implies
                bkey_rel(bcs@[k2], dates[k2], kc_val(pcs@[k2], dates[k2], kcol_at(pcs@[k2], (**ida)@[ks@[k2].x as int]@[e] as int)),
                    #[trigger] bkeys@[k2]@[e]) by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] bkeys@[k2])@.len() == cnt by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
        }
        k = k + 1;
    }
    Some(bkeys)
}

fn build_rprobe<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, ida: &Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, cyv: Vec<u32>, fy: bool, lzy: Option<Kern>,
    ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, hk: usize, workers: usize,
    dispatch: &mut Dispatch)
    -> (r: Option<RProbe>)
    requires
        1 <= workers <= MAX_WORKERS,
        1 <= hk <= ks@.len(),
        rstep_ok(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        input_cands_ok(db, env, pv, ms, y as int, cyv@, fy, lzy),
    ensures
        r matches Some(p) ==> rprobe_wf(p) && rprobe_for(db, env, pv, ms, jset, (**ida)@, cnt as nat, y as int, ks@, pcs@, bcs@, dates, p),
{
    let ghost ids = (**ida)@;
    let nk = ks.len();
    let len = input_len_exec(env, y, Ghost(db));
    proof { lemma_input_len_bound(db, env, y as int); }
    if cnt >= 0xffff_fff0 {
        return None;
    }
    let bkeys = list_keys(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset), ida, cnt, y, ks, pcs, bcs, Ghost(dates), workers, dispatch)?;
    let bmask = mask_for(cnt);
    // The hash filter: about 8 bits per listed tuple (at least 2^12, at most 2^30).
    let mut hfb: u64 = 0x1000;
    while hfb < (cnt as u64).saturating_mul(8) && hfb < 0x2000_0000
        invariant 0x1000 <= hfb <= 0x4000_0000,
        decreases 0x4000_0000 - hfb,
    {
        hfb = hfb * 2;
    }
    let hfm: u64 = hfb - 1;
    let (bk, hf) = rkey_buckets(&bkeys, cnt, bmask, hfm, hk);
    let ghost bkv = bk@;
    let bka: Arc<Vec<u32>> = Arc::new(bk);
    let (head, next) = crate::agent::joins::parallel_hash_table::build_table_par(&bka, bmask, workers, dispatch);
    // The candidate test of `y`'s rows: every row, the listed candidates as flags, or the kernel.
    let ghost cyg = cview(cyv@, fy, len as nat);
    let all = lzy.is_none() && (fy || cyv.len() == len);
    proof {
        if lzy is None {
            assert(cands_ok(db, env, pv, ms, y as int, cyg));
            if all {
                if fy {
                    assert(cyg.len() == len);
                }
                lemma_all_cands(db, env, pv, ms, y as int, cyg);
            }
            assert forall|i: int| 0 <= i < cyg.len() implies (#[trigger] cyg[i] as int) < len by {
                assert(cand_ok(db, env, pv, ms, y as int, cyg[i]));
                lemma_cand_lt(db, env, pv, ms, y as int, cyg[i]);
            }
        }
    }
    let flags: Vec<bool> = if all || lzy.is_some() { Vec::new() } else { cand_flags(&cyv, len) };
    let ghost fv = flags@;
    let mut ycols: Vec<KCol> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            bcs@.len() == nk,
            k <= nk,
            ycols@ == bcs@.subrange(0, k as int),
        decreases nk - k,
    {
        ycols.push(bcs[k]);
        proof { assert(ycols@ =~= bcs@.subrange(0, k + 1)); }
        k = k + 1;
    }
    proof { assert(ycols@ =~= bcs@); }
    let mk = match &lzy { Some(kn) => kern_maskable(kn), None => false };
    let mut bmu: Vec<bool> = Vec::with_capacity(nk);
    let mut bms: Vec<Vec<u64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == bkeys@.len(),
            forall|k2: int| 0 <= k2 < nk ==> (#[trigger] bkeys@[k2])@.len() == cnt,
            k <= nk,
            bmu@.len() == k,
            bms@.len() == k,
            forall|k2: int| 0 <= k2 < k && #[trigger] bmu@[k2] ==> bm_ok(bms@[k2]@, bkeys@[k2]@, cnt as int),
        decreases nk - k,
    {
        // Only the hashed keys get a bitmap (each reads another column of `y`).
        let b = if k < hk { build_bm(&bkeys[k]) } else { None };
        match b {
            Some(b) => { bmu.push(true); bms.push(b); },
            None => { bmu.push(false); bms.push(Vec::new()); },
        }
        k = k + 1;
    }
    let p = RProbe { nk, hk, m: cnt, len, bmask, head, next, bkeys, ycols, all, flags, kern: lzy, mk, bmu, bms, hfm, hf };
    proof {
        assert forall|e: int| 0 <= e < cnt implies #[trigger] rkh(p, e) == kvs(p.bkeys@, e, hk as int) by {
            assert(rkh(p, e) =~= kvs(p.bkeys@, e, hk as int));
        }
        assert(rbk(p) =~= bkv) by {
            assert forall|e: int| 0 <= e < cnt implies rbk(p)[e] == bkv[e] by {
                assert(rkh(p, e) == kvs(p.bkeys@, e, hk as int));
            }
        }
        assert(hf_ok(p)) by {
            assert forall|e: int| 0 <= e < p.m implies #[trigger] bmbit(p.hf@, hfbit(ihash(rkh(p, e)), p.hfm)) by {
                assert(rkh(p, e) == kvs(p.bkeys@, e, hk as int));
            }
        }
        assert forall|k: int| 0 <= k < nk implies #[trigger] kcol_len(p.ycols@[k]) == len by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_tpos_len(db, env, ks@[k].bp as int, bcs@[k], dates[k], y as int);
        }
        assert forall|row: int| 0 <= row < p.len implies #[trigger] rmem(p, row) == cand_ok(db, env, pv, ms, y as int, row as u32) by {
            match lzy {
                Some(kn) => {
                    assert(lazy_ok(db, env, pv, ms, y as int, kn));
                    assert((row as u32) as int == row);
                    assert((kv(kn, (row as u32) as int) == Truth::True) == cand_ok(db, env, pv, ms, y as int, row as u32));
                },
                None => {
                    if all {
                        assert(cand_ok(db, env, pv, ms, y as int, row as u32));
                    } else {
                        assert(!fy && cyv@ == cyg);
                        if fv[row] {
                            let i2 = choose|i2: int| 0 <= i2 < cyv@.len() && cyv@[i2] as int == row;
                            assert(cand_ok(db, env, pv, ms, y as int, cyv@[i2]));
                            assert(cyv@[i2] == row as u32);
                        }
                        if cand_ok(db, env, pv, ms, y as int, row as u32) {
                            let i2 = choose|i2: int| 0 <= i2 < cyv@.len() && cyv@[i2] == row as u32;
                            assert(fv[cyv@[i2] as int]);
                        }
                    }
                },
            }
        }
    }
    Some(p)
}

proof fn lemma_tpos_len<'a, 'b>(db: Database, env: &Env<'a, 'b>, pos: int, kc: KCol, date: bool, y: int)
    requires
        env_ok(env, db),
        tpos_ok(env, pos, kc, date),
        env.posmap@[pos - env.ctx@.len()].0 == y,
    ensures
        kcol_len(kc) == input_len(db, &env.inputs@[y]),
{
    lemma_tpos_dict(db, env, pos, kc, date);
}

/// A reverse step adding `y` with typed keys `ks` and no residual: the table over the listed tuples, the rows of
/// `y` scanned on worker tasks; the new list.
pub fn rev_step<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ida: Arc<Vec<Vec<u32>>>, cnt: usize, y: usize, cyv: Vec<u32>, fy: bool, lzy: Option<Kern>,
    ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, hk: usize, workers: usize,
    dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        rstep_ok(db, env, pv, ms, jset@, (*ida)@, cnt as nat, y as int, ks@),
        1 <= hk <= ks@.len(),
        tkeys_ok(env, ks@, pcs@, bcs@, dates),
        input_cands_ok(db, env, pv, ms, y as int, cyv@, fy, lzy),
    ensures
        res matches Some(o) ==> list_exact(db, env, pv, ms, jset@.update(y as int, true), o.0@, o.1 as nat),
{
    let idr: &Vec<Vec<u32>> = &*ida;
    let p = build_rprobe(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), &ida, cnt, y, cyv, fy, lzy, ks, pcs, bcs,
        Ghost(dates), hk, workers, dispatch)?;
    let ghost pg = p;
    let nt = if workers > 1 { workers } else { 1 };
    let pa: Arc<RProbe> = Arc::new(p);
    let ps = rprobe_pieces(pa, nt, dispatch)?;
    proof {
        lemma_rpairs(db, env, pv, ms, jset@, (*ida)@, cnt as nat, y as int, ks@, pcs@, bcs@, dates, pg, pcs_s(ps@), pcs_w(ps@));
        let nv = pcs_w(ps@);
        assert(ynid(Seq::<u32>::empty(), true, nv) =~= nv);
    }
    let bid: Arc<Vec<u32>> = Arc::new(Vec::new());
    proof {
        assert((*bid)@ == Seq::<u32>::empty());
    }
    finish_step(env, Ghost(db), Ghost(pv), Ghost(ms), jset, ida, cnt, y, ps, bid, true, workers, dispatch)
}

// ------------------------------------------------------------------------------------------- the plan

/// The typed keys of the step adding `f` to the inputs `jset`: every column equality between `f` and a joined
/// input, read as integer keys on both sides (`None` when one is not, or when another conjunct becomes applicable).
fn rev_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    masks: &Vec<Vec<bool>>, eqs: &Vec<(usize, usize, usize, usize)>, jset: &Vec<bool>, f: usize)
    -> (r: Option<(Vec<JKey>, Vec<KCol>, Vec<KCol>, Ghost<Seq<bool>>, usize)>)
    requires
        setup_ok(db, env, pv, ms),
        ms == mview(masks@),
        masks@.len() == pv.len(),
        jset@.len() == env.inputs@.len(),
        f < env.inputs@.len(),
        !jset@[f as int],
        eqs@.len() == pv.len(),
        forall|j2: int| 0 <= j2 < pv.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, pv[j2], eqs@[j2]),
    ensures
        r matches Some((ks, pcs, bcs, dates, hk)) ==> {
            &&& keys_conj(env, pv, ms, jset@, f as int, ks@)
            &&& tkeys_ok(env, ks@, pcs@, bcs@, dates@)
            &&& ks@.len() > 0
            &&& 1 <= hk <= ks@.len()
            &&& resid_ok(ms, env.inputs@.len(), jset@, f as int, ks@, Seq::<usize>::empty())
        },
{
    let n = env.inputs.len();
    let nc = masks.len();
    let mut jplus = copy_bools(jset);
    jplus.set(f, true);
    let mut tks: Vec<JKey> = Vec::new();
    let mut pcs: Vec<KCol> = Vec::new();
    let mut bcs: Vec<KCol> = Vec::new();
    let mut dts: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            n == env.inputs@.len(),
            nc == pv.len(),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            masks@.len() == nc,
            jset@.len() == n,
            f < n,
            !jset@[f as int],
            jplus@ == jset@.update(f as int, true),
            eqs@.len() == nc,
            forall|j2: int| 0 <= j2 < nc && (#[trigger] eqs@[j2]).2 < n ==> eq_ok(env, pv[j2], eqs@[j2]),
            j <= nc,
            keys_conj(env, pv, ms, jset@, f as int, tks@),
            tkeys_ok(env, tks@, pcs@, bcs@, dts@),
        decreases nc - j,
    {
        let e = eqs[j];
        proof { assert(ms[j as int] == masks@[j as int]@); }
        if e.2 < n && e.3 < n && ((e.2 == f && jset[e.3]) || (e.3 == f && jset[e.2])) && mask_within(&masks[j], &jplus) {
            let kq = if e.2 == f { JKey { h: j, pp: e.1, bp: e.0, x: e.3 } } else { JKey { h: j, pp: e.0, bp: e.1, x: e.2 } };
            proof {
                assert(eq_ok(env, pv[j as int], e));
                assert(hash_conj(env, pv, ms, jset@, f as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            }
            match key_pos(env, kq.pp, Ghost(db)) {
                Some((pc, pd)) => match key_pos(env, kq.bp, Ghost(db)) {
                    Some((bc, bd)) => {
                        if pd == bd && kc_compat_exec(&pc, &bc) {
                            let ghost t0 = tks@;
                            let ghost p0 = pcs@;
                            let ghost b0 = bcs@;
                            let ghost d0 = dts@;
                            tks.push(kq);
                            pcs.push(pc);
                            bcs.push(bc);
                            dts.push(pd);
                            proof {
                                assert forall|k2: int| 0 <= k2 < tks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, f as int,
                                    tks@[k2].h as int, tks@[k2].pp as int, tks@[k2].bp as int, tks@[k2].x as int) by {
                                    if k2 < t0.len() { assert(tks@[k2] == t0[k2]); }
                                }
                                assert forall|k2: int| 0 <= k2 < tks@.len() implies #[trigger] tkey_ok(env, tks@[k2], pcs@[k2], bcs@[k2], dts@[k2]) by {
                                    if k2 < t0.len() {
                                        assert(tks@[k2] == t0[k2] && pcs@[k2] == p0[k2] && bcs@[k2] == b0[k2] && dts@[k2] == d0[k2]);
                                        assert(tkey_ok(env, t0[k2], p0[k2], b0[k2], d0[k2]));
                                    }
                                }
                            }
                        }
                    },
                    None => {},
                },
                None => {},
            }
        }
        j = j + 1;
    }
    if tks.len() == 0 {
        return None;
    }
    // The keys reading a column of `f` no earlier key reads first (the hashed keys), then the others.
    let nt = tks.len();
    let mut first: Vec<bool> = Vec::with_capacity(nt);
    let mut k: usize = 0;
    while k < nt
        invariant nt == tks@.len(), k <= nt, first@.len() == k,
        decreases nt - k,
    {
        let mut seen = false;
        let mut k2: usize = 0;
        while k2 < k
            invariant nt == tks@.len(), k < nt, k2 <= k,
            decreases k - k2,
        {
            if tks[k2].bp == tks[k].bp {
                seen = true;
            }
            k2 = k2 + 1;
        }
        first.push(!seen);
        k = k + 1;
    }
    let mut ks2: Vec<JKey> = Vec::with_capacity(nt);
    let mut pc2: Vec<KCol> = Vec::with_capacity(nt);
    let mut bc2: Vec<KCol> = Vec::with_capacity(nt);
    let mut dt2: Vec<bool> = Vec::with_capacity(nt);
    let mut pass: usize = 0;
    let mut hk: usize = 0;
    while pass < 2
        invariant
            nt == tks@.len(),
            first@.len() == nt,
            keys_conj(env, pv, ms, jset@, f as int, tks@),
            tkeys_ok(env, tks@, pcs@, bcs@, dts@),
            keys_conj(env, pv, ms, jset@, f as int, ks2@),
            tkeys_ok(env, ks2@, pc2@, bc2@, dt2@),
            ks2@.len() <= pass * nt,
            hk <= ks2@.len(),
            pass <= 2,
        decreases 2 - pass,
    {
        let mut k: usize = 0;
        while k < nt
            invariant
                nt == tks@.len(),
                first@.len() == nt,
                keys_conj(env, pv, ms, jset@, f as int, tks@),
                tkeys_ok(env, tks@, pcs@, bcs@, dts@),
                keys_conj(env, pv, ms, jset@, f as int, ks2@),
                tkeys_ok(env, ks2@, pc2@, bc2@, dt2@),
                ks2@.len() <= pass * nt + k,
                hk <= ks2@.len(),
                pass < 2,
                k <= nt,
            decreases nt - k,
        {
            if first[k] == (pass == 0) {
                let ghost t0 = ks2@;
                let ghost p0 = pc2@;
                let ghost b0 = bc2@;
                let ghost d0 = dt2@;
                ks2.push(tks[k]);
                pc2.push(pcs[k]);
                bc2.push(bcs[k]);
                dt2.push(dts[k]);
                proof {
                    assert(hash_conj(env, pv, ms, jset@, f as int, tks@[k as int].h as int, tks@[k as int].pp as int,
                        tks@[k as int].bp as int, tks@[k as int].x as int));
                    assert(tkey_ok(env, tks@[k as int], pcs@[k as int], bcs@[k as int], dts@[k as int]));
                    assert forall|k2: int| 0 <= k2 < ks2@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, f as int,
                        ks2@[k2].h as int, ks2@[k2].pp as int, ks2@[k2].bp as int, ks2@[k2].x as int) by {
                        if k2 < t0.len() { assert(ks2@[k2] == t0[k2]); }
                    }
                    assert forall|k2: int| 0 <= k2 < ks2@.len() implies #[trigger] tkey_ok(env, ks2@[k2], pc2@[k2], bc2@[k2], dt2@[k2]) by {
                        if k2 < t0.len() {
                            assert(ks2@[k2] == t0[k2] && pc2@[k2] == p0[k2] && bc2@[k2] == b0[k2] && dt2@[k2] == d0[k2]);
                            assert(tkey_ok(env, t0[k2], p0[k2], b0[k2], d0[k2]));
                        }
                    }
                }
            }
            k = k + 1;
        }
        if pass == 0 {
            hk = ks2.len();
        }
        pass = pass + 1;
    }
    if hk == 0 || ks2.len() == 0 {
        return None;
    }
    proof {
        assert forall|j2: int| 0 <= j2 < masks@.len() implies (#[trigger] masks@[j2])@.len() == jset@.len() by {
            assert(ms[j2] == masks@[j2]@);
        }
    }
    let resid = resid_list(masks, jset, f, &ks2);
    if resid.len() != 0 {
        return None;
    }
    proof { assert(resid@ =~= Seq::<usize>::empty()); }
    Some((ks2, pc2, bc2, Ghost(dt2@), hk))
}

/// The block by the fact-last plan: the inputs of `want` joined from `d` by the join loop, then every other input
/// by a reverse step (the connected one with the fewest rows first; when its keys do not allow one, the join loop
/// joins the rest).
pub fn fl_run<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, cands: Vec<Vec<u32>>, full: &Vec<bool>, lazy: Vec<Option<Kern>>,
    eqs: &Vec<(usize, usize, usize, usize)>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, ests: &Vec<EqEst>,
    d: usize, want: &Vec<bool>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<RowSet>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        cands@.len() == env.inputs@.len(),
        full@.len() == env.inputs@.len(),
        lazy@.len() == env.inputs@.len(),
        forall|k2: int| 0 <= k2 < env.inputs@.len() ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        eqs@.len() == conjs@.len(),
        forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, conj_views(conjs@)[j2], eqs@[j2]),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
        d < env.inputs@.len(),
        want@.len() == env.inputs@.len(),
    ensures
        r matches Some(rs) ==> rowset_wf(db, env.inputs@, &rs) && block_exact(db, env, conj_views(conjs@), &rs),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let ghost cold = cands@;
    let ghost lold = lazy@;
    let mut cands = cands;
    let mut lazy = lazy;
    // The first dimension's candidates as the first list.
    let mut c0: Vec<u32> = Vec::new();
    cands.set_and_swap(d, &mut c0);
    let mut lz0: Option<Kern> = None;
    lazy.set_and_swap(d, &mut lz0);
    let len0 = input_len_exec(env, d, Ghost(db));
    proof {
        lemma_input_len_bound(db, env, d as int);
        assert(input_cands_ok(db, env, pv, ms, d as int, cold[d as int]@, full@[d as int], lold[d as int]));
        assert(lz0 == lold[d as int]);
        assert(c0@ == cold[d as int]@);
    }
    let c0 = match lz0 {
        Some(kn) => crate::agent::joins::deferred_filters::lazy_rows(env, d, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms))?,
        None => materialize(c0, full[d], len0),
    };
    let ghost c0v = c0@;
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant k <= n, ids@.len() == k,
        decreases n - k,
    {
        ids.push(Vec::new());
        k = k + 1;
    }
    let cnt: usize = c0.len();
    ids.set(d, c0);
    let jset = unit_vec(n, d);
    proof {
        assert(cands_ok(db, env, pv, ms, d as int, c0v));
        lemma_init_exact(db, env, pv, ms, d as int, c0v, ids@);
        assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies
            input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
            assert(k2 != d);
            assert(cands@[k2] == cold[k2]);
            assert(lazy@[k2] == lold[k2]);
        }
    }
    let (ids, cnt, jset, cands, lazy) = crate::agent::joins::join_loop::join_loop_w(env, conjs, subs, Ghost(db), Ghost(ms), masks, cands,
        full, lazy, eqs, mc, lens, scans, ests, ids, cnt, jset, Vec::new(), Vec::new(), 0, false, want, workers, dispatch)?;
    let mut ids = ids;
    let mut cnt = cnt;
    let mut jset = jset;
    let mut cands = cands;
    let mut lazy = lazy;
    loop
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            n == env.inputs@.len(),
            pv == conj_views(conjs@),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            masks@.len() == conjs@.len(),
            jset@.len() == n,
            list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
            cands@.len() == n,
            full@.len() == n,
            lazy@.len() == n,
            forall|k2: int| 0 <= k2 < n && !jset@[k2] ==>
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
            eqs@.len() == conjs@.len(),
            forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < n ==> eq_ok(env, pv[j2], eqs@[j2]),
            mc@.len() == n,
            lens@.len() == n,
            scans@.len() == n,
        decreases nfalse(jset@),
    {
        let y = next_rev(n, &jset, eqs, lens);
        if y == n {
            break;
        }
        match rev_keys(env, Ghost(db), Ghost(pv), Ghost(ms), masks, eqs, &jset, y) {
            Some((ks, pcs, bcs, dates, hk)) => {
                let ghost cb = cands@;
                let ghost lb = lazy@;
                let mut cyv: Vec<u32> = Vec::new();
                cands.set_and_swap(y, &mut cyv);
                let mut lzy: Option<Kern> = None;
                lazy.set_and_swap(y, &mut lzy);
                proof {
                    assert(input_cands_ok(db, env, pv, ms, y as int, cb[y as int]@, full@[y as int], lb[y as int]));
                    assert(cyv@ == cb[y as int]@);
                    assert(lzy == lb[y as int]);
                }
                let ida: Arc<Vec<Vec<u32>>> = Arc::new(ids);
                let (ids2, cnt2) = rev_step(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, ida, cnt, y, cyv, full[y], lzy, &ks, &pcs,
                    &bcs, dates, hk, workers, dispatch)?;
                proof {
                    lemma_nfalse_set(jset@, y as int);
                    assert forall|k2: int| 0 <= k2 < n && !jset@.update(y as int, true)[k2] implies
                        input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                        assert(k2 != y && !jset@[k2]);
                        assert(cands@[k2] == cb[k2]);
                        assert(lazy@[k2] == lb[k2]);
                    }
                }
                ids = ids2;
                cnt = cnt2;
                jset.set(y, true);
            },
            None => {
                break;
            },
        }
    }
    // The rest (none, unless an input had no reverse step) by the join loop.
    let (ids, cnt, jset) = crate::agent::joins::join_loop::join_loop(env, conjs, subs, Ghost(db), Ghost(ms), masks, cands, full,
        lazy, eqs, mc, lens, scans, ests, ids, cnt, jset, Vec::new(), Vec::new(), 0, false, workers, dispatch)?;
    let rs = RowSet { n: cnt, ids };
    proof {
        lemma_final(db, env, pv, ms, jset@, &rs);
    }
    Some(rs)
}

} // verus!
