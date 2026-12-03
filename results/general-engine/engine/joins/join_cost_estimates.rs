//! Join planning estimates of a FROM block (`from_block::eval_block`) for steps with several column equalities.
//!
//! The output of a step adding input `y` is estimated from the most selective of its keys; every other key filters
//! that output. Two refinements over treating the keys as independent filters:
//! - Keys that compare the same column of `y` (with columns of different joined inputs, e.g. through implied
//!   equalities) filter once: on the joined tuples their probe values are usually already equal.
//! - The keys between `y` and one joined input `x` that compare several columns of `y` (a composite key) are
//!   usually correlated (a composite foreign key matches about one row, not the product of the single-column
//!   shares). Their joint fan-out is sampled (`pair_fanouts`): sampled rows of `x` are looked up in a key index of
//!   `y` on one key column and the rows agreeing on every key of the pair are counted, scaled by `y`'s candidate
//!   share. Steps keyed by such a pair use the sampled fan-out (`step_est`).
//!
//! These are planning heuristics: they decide only the join order and the step kinds, never which tuples are
//! produced.
use vstd::prelude::*;
use crate::spec::eval::*;
use crate::spec::value::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    EqEst, hash_cost, ix_cost, KCol, kcol_len_exec, kcol_get, xrange, typed_pos, col_index, lemma_ix_col, mean_bucket
};
use crate::agent::storage_access::key_indexes::*;

verus! {

/// Sampled rows of the probe input of a pair.
pub const PF_SAMPLES: u64 = 1024;

/// Most index positions read per sampled row.
pub const PF_SCAN: usize = 256;

/// Most equalities between one pair of inputs that the sampler compares.
pub const PF_KEYS: usize = 8;

/// The key of connecting equality `e` when `y` is added to `jset`: (matches per probe tuple x1024, index bucket
/// x1024, position of `y`'s column, the joined input, the sampled joint fan-out of that input's keys or
/// `u64::MAX`); `None` when `e` does not connect `y` to `jset`.
fn ckey(e: EqEst, y: usize, jset: &Vec<bool>) -> (r: Option<(u64, u64, usize, usize, u64)>)
    ensures r matches Some(k) ==> k.3 < jset@.len(),
{
    let n = jset.len();
    if e.a < n && e.b < n && e.a != e.b {
        if e.a == y && jset[e.b] {
            return Some((e.fo_a, e.bk_a, e.pa, e.b, e.cf_a));
        } else if e.b == y && jset[e.a] {
            return Some((e.fo_b, e.bk_b, e.pb, e.a, e.cf_b));
        }
    }
    None
}

/// The smallest matches-per-tuple among the connecting keys on `y`'s column at position `p`.
fn pos_min(p: usize, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>) -> (f: u64) {
    let mut f: u64 = u64::MAX;
    let mut j: usize = 0;
    while j < ests.len()
        decreases ests@.len() - j,
    {
        match ckey(ests[j], y, jset) {
            Some(k) => { if k.2 == p && k.0 < f { f = k.0; } },
            None => {},
        }
        j = j + 1;
    }
    f
}

/// Connecting key `j` is the first one on its column of `y`.
fn pos_first(j: usize, p: usize, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>) -> (r: bool)
    requires j <= ests@.len(),
{
    let mut i: usize = 0;
    while i < j
        invariant j <= ests@.len(),
        decreases j - i,
    {
        match ckey(ests[i], y, jset) {
            Some(k) => { if k.2 == p { return false; } },
            None => {},
        }
        i = i + 1;
    }
    true
}

/// Some connecting key from joined input `x` is on `y`'s column at position `p`.
fn pos_covered(p: usize, x: usize, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>) -> (r: bool) {
    let mut j: usize = 0;
    while j < ests.len()
        decreases ests@.len() - j,
    {
        match ckey(ests[j], y, jset) {
            Some(k) => { if k.2 == p && k.3 == x { return true; } },
            None => {},
        }
        j = j + 1;
    }
    false
}

/// `out` filtered by every column of `y` (each once, its most selective key) other than `skip_p` and, when
/// `x < n`, other than the columns `x`'s keys cover: the share `f / 1024 / dm` each, as if independent.
fn filter_rest(out: u64, skip_p: usize, x: usize, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>, dm: u64) -> (o: u64)
    requires dm >= 1,
{
    let n = jset.len();
    let mut o = out;
    let mut j: usize = 0;
    while j < ests.len()
        invariant dm >= 1, n == jset@.len(),
        decreases ests@.len() - j,
    {
        match ckey(ests[j], y, jset) {
            Some(k) => {
                let p = k.2;
                if p != skip_p && pos_first(j, p, y, jset, ests) && !(x < n && pos_covered(p, x, y, jset, ests)) {
                    let f2 = pos_min(p, y, jset, ests);
                    let o2 = o.saturating_mul(f2) / 1024 / dm;
                    o = if o2 < o { o2 } else { o };
                }
            },
            None => {},
        }
        j = j + 1;
    }
    o
}

/// The estimated cost (with its output) and output size of adding input `y` to the joined inputs `jset` holding
/// `card` tuples, and whether a column equality connects `y` to them (`from_block::step_est`).
pub fn step_est(card: u64, y: usize, jset: &Vec<bool>, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, bw: u64) -> (r: (u64, u64, bool))
    requires
        y < jset@.len(),
        mc@.len() == jset@.len(),
        lens@.len() == jset@.len(),
        scans@.len() == jset@.len(),
{
    let n = jset.len();
    let mut conn = false;
    let mut fo: u64 = u64::MAX;
    let mut fp: usize = usize::MAX;
    let mut bk: u64 = u64::MAX;
    let mut nkeys: u64 = 0;
    let mut j: usize = 0;
    while j < ests.len()
        invariant n == jset@.len(),
        decreases ests@.len() - j,
    {
        match ckey(ests[j], y, jset) {
            Some(k) => {
                conn = true;
                if nkeys < 8 { nkeys = nkeys + 1; }
                if k.0 < fo { fo = k.0; fp = k.2; }
                if k.1 < bk { bk = k.1; }
            },
            None => {},
        }
        j = j + 1;
    }
    let my = mc[y];
    let ly = lens[y];
    if !conn {
        let out = card.saturating_mul(my);
        return (out.saturating_mul(2).saturating_add(my), out, false);
    }
    let dm: u64 = if my == 0 { 1 } else { my };
    // The most selective key, filtered by the other columns of `y`.
    let mut out = filter_rest(card.saturating_mul(fo) / 1024, fp, n, y, jset, ests, dm);
    // A sampled joint fan-out of the keys from one joined input replaces their product of shares.
    let mut oc: u64 = u64::MAX;
    let mut j: usize = 0;
    while j < ests.len()
        invariant n == jset@.len(), dm >= 1,
        decreases ests@.len() - j,
    {
        match ckey(ests[j], y, jset) {
            Some(k) => {
                if k.4 != u64::MAX {
                    let o1 = filter_rest(card.saturating_mul(k.4) / 1024, usize::MAX, k.3, y, jset, ests, dm);
                    if o1 < oc { oc = o1; }
                }
            },
            None => {},
        }
        j = j + 1;
    }
    if oc != u64::MAX {
        out = oc;
    }
    // A deferred filter lists its candidates (one scan) before they are hashed.
    // Every key column beyond the first is one more read of each probing and each building tuple's key.
    let more = if nkeys > 1 { card.saturating_add(my).saturating_mul(nkeys - 1) } else { 0 };
    let hc = hash_cost(card, my, bw).saturating_add(scans[y]).saturating_add(more);
    let xc = if bk == u64::MAX { u64::MAX } else { ix_cost(card, bk, my, ly) };
    let c = if xc < hc { xc } else { hc };
    (c.saturating_add(out.saturating_mul(2)), out, true)
}

/// The joint fan-out (x1024, per row of input `x`, before `y`'s candidate share) of the equalities between `x`
/// and `y` sampled through the key index of `y`'s column at key `ki`: `xp`/`yp` hold, per equality, the key
/// columns of `x` and `y` (`u64::MAX`: not sampled).
fn pair_sample(xp: &Vec<KCol>, yp: &Vec<KCol>, ki: usize, ix: &KIx) -> (f: u64)
    requires
        xp@.len() == yp@.len(),
        ki < xp@.len(),
        1 <= ix.starts@.len() <= u32::MAX,
        ix.ns == ix.starts@.len(),
{
    let nk = xp.len();
    let xl = kcol_len_exec(&xp[ki]);
    if xl == 0 {
        return u64::MAX;
    }
    let ns: u64 = if (xl as u64) < PF_SAMPLES { xl as u64 } else { PF_SAMPLES };
    let mut vals: Vec<i64> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant k <= nk, vals@.len() == k,
        decreases nk - k,
    {
        vals.push(0);
        k = k + 1;
    }
    let mut hits: u64 = 0;
    let mut seen: u64 = 0;
    let mut i: u64 = 0;
    while i < ns
        invariant
            xp@.len() == nk,
            yp@.len() == nk,
            ki < nk,
            vals@.len() == nk,
            ns <= PF_SAMPLES,
            i <= ns,
            seen <= i,
            xl > 0,
            hits <= 256 * i,
            1 <= ix.starts@.len() <= u32::MAX,
            ix.ns == ix.starts@.len(),
        decreases ns - i,
    {
        assert(i * 2654435761u64 <= 1024 * 2654435761u64) by (nonlinear_arith) requires i <= 1024;
        let q: usize = ((i * 2654435761u64) % (xl as u64)) as usize;
        // The sampled row's key values (`ok`: every key column has the row).
        let mut ok = true;
        let mut k: usize = 0;
        while k < nk
            invariant xp@.len() == nk, vals@.len() == nk, k <= nk,
            decreases nk - k,
        {
            if q < kcol_len_exec(&xp[k]) {
                let v = kcol_get(&xp[k], q);
                vals.set(k, v);
            } else {
                ok = false;
            }
            k = k + 1;
        }
        let mut h: u64 = 0;
        if ok {
            seen = seen + 1;
            let (b, e) = xrange(ix, vals[ki]);
            let e2 = if e > b && e - b > PF_SCAN { b + PF_SCAN } else { e };
            let mut p: usize = b;
            while p < e2
                invariant
                    yp@.len() == nk,
                    vals@.len() == nk,
                    h <= PF_SCAN as u64,
                decreases e2 - p,
            {
                if ix.sorted || p < ix.perm.len() {
                    let row = kix_row_exec(ix, p);
                    let mut all = true;
                    let mut k: usize = 0;
                    while k < nk
                        invariant yp@.len() == nk, vals@.len() == nk, k <= nk,
                        decreases nk - k,
                    {
                        if row < kcol_len_exec(&yp[k]) {
                            if kcol_get(&yp[k], row) != vals[k] {
                                all = false;
                            }
                        } else {
                            all = false;
                        }
                        k = k + 1;
                    }
                    if all && h < PF_SCAN as u64 {
                        h = h + 1;
                    }
                }
                p = p + 1;
            }
        }
        // A bucket scanned in part counts in proportion.
        hits = hits + h;
        i = i + 1;
    }
    if seen == 0 {
        return u64::MAX;
    }
    hits * 1024 / seen
}

/// Fills `cf_a`/`cf_b` of the planning estimates: for every equality between base inputs `x` and `y` that belongs
/// to a pair of inputs joined by equalities on at least two columns of the added side, the sampled joint fan-out
/// of all the pair's integer equalities (x1024 per probe tuple, scaled by the added input's candidate share
/// `mc / lens`).
pub fn pair_fanouts<'a, 'b>(env: &Env<'a, 'b>, eqs: &Vec<(usize, usize, usize, usize)>, ests: &mut Vec<EqEst>,
    mc: &Vec<u64>, lens: &Vec<u64>, Ghost(db): Ghost<Database>)
    requires
        env_ok(env, db),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
    ensures
        final(ests)@.len() == old(ests)@.len(),
{
    let n = env.inputs.len();
    let ne = eqs.len();
    let mut j: usize = 0;
    while j < ne
        invariant
            env_ok(env, db),
            n == env.inputs@.len(),
            mc@.len() == n,
            lens@.len() == n,
            ne == eqs@.len(),
            ests@.len() == old(ests)@.len(),
        decreases ne - j,
    {
        let e = eqs[j];
        if e.2 < n && e.3 < n && e.2 != e.3 && j < ests.len() {
            // Adding `e.3` probed from `e.2`, then adding `e.2` probed from `e.3`.
            let fb = pair_fanout(env, eqs, e.2, e.3, mc, lens, Ghost(db));
            let fa = pair_fanout(env, eqs, e.3, e.2, mc, lens, Ghost(db));
            let mut s = ests[j];
            s.cf_a = fa;
            s.cf_b = fb;
            ests.set(j, s);
        }
        j = j + 1;
    }
}

/// The sampled joint fan-out of adding `y` probed from `x` through all their integer equalities (`u64::MAX` when
/// they compare fewer than two distinct columns of `y`, or no column of `y` among them has a key index).
fn pair_fanout<'a, 'b>(env: &Env<'a, 'b>, eqs: &Vec<(usize, usize, usize, usize)>, x: usize, y: usize,
    mc: &Vec<u64>, lens: &Vec<u64>, Ghost(db): Ghost<Database>) -> (f: u64)
    requires
        env_ok(env, db),
        x < env.inputs@.len(),
        y < env.inputs@.len(),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
{
    let mut xp: Vec<KCol> = Vec::new();
    let mut yp: Vec<KCol> = Vec::new();
    let mut ypos: Vec<usize> = Vec::new();
    let mut best: Option<(usize, KIx, u64)> = None;
    let mut distinct: usize = 0;
    let mut j: usize = 0;
    while j < eqs.len()
        invariant
            env_ok(env, db),
            xp@.len() == yp@.len(),
            yp@.len() == ypos@.len(),
            xp@.len() <= PF_KEYS,
            distinct <= xp@.len(),
            best matches Some(o) ==> o.0 < xp@.len() && 1 <= o.1.starts@.len() <= u32::MAX && o.1.ns == o.1.starts@.len(),
        decreases eqs@.len() - j,
    {
        let e = eqs[j];
        let (px, py) = if e.2 == x && e.3 == y { (e.0, e.1) } else if e.2 == y && e.3 == x { (e.1, e.0) } else { (usize::MAX, usize::MAX) };
        if py != usize::MAX && xp.len() < PF_KEYS {
            match typed_pos(env, px, Ghost(db)) {
                Some((xc, xd)) => match typed_pos(env, py, Ghost(db)) {
                    Some((yc, yd)) => {
                        if xd == yd {
                            // A new column of `y`?
                            let mut fresh = true;
                            let mut i: usize = 0;
                            while i < ypos.len()
                                decreases ypos@.len() - i,
                            {
                                if ypos[i] == py { fresh = false; }
                                i = i + 1;
                            }
                            if fresh { distinct = distinct + 1; }
                            let kq = xp.len();
                            xp.push(xc);
                            yp.push(yc);
                            ypos.push(py);
                            if !yd {
                                match col_index(env, py, Ghost(db)) {
                                    Some(ix) => {
                                        proof { lemma_ix_col(db, env, py as int, yc, ix); }
                                        // The index with the smallest buckets (rows per key value).
                                        let mb = mean_bucket(&ix, kcol_len_exec(&yc) as u64);
                                        let better = match &best {
                                            Some(o) => mb < o.2,
                                            None => true,
                                        };
                                        if better { best = Some((kq, ix, mb)); }
                                    },
                                    None => {},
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
    if distinct < 2 {
        return u64::MAX;
    }
    match best {
        Some((ki, ix, _)) => {
            let f = pair_sample(&xp, &yp, ki, &ix);
            if f == u64::MAX {
                return u64::MAX;
            }
            let ly = lens[y];
            let my = if mc[y] > ly { ly } else { mc[y] };
            if ly == 0 { f } else { f.saturating_mul(my) / ly }
        },
        None => u64::MAX,
    }
}

} // verus!
