//! The join loop of a FROM block (`from_block::eval_block`): starting from the list of the first input, each step adds
//! the connected input of the cheapest estimated step. The joined tuples are a flat list (one id column per input,
//! `from_block::list_exact`) or, while the steps are index probes without residual conjuncts on at least `CHUNK_MIN`
//! tuples, chunked blocks (`chunked_tuple_lists::chunks_exact`) that worker tasks extend without any gather on the calling
//! thread; other steps (hash joins, residuals, borrowed values) run on the flat list (`from_block.rs`), the blocks being
//! flattened first.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    setup_ok, mview, all_true_at, eq_ok, subset_of, mask_within, JKey, KCol, keys_conj, tkeys_ok, xcol_ok, kcols_int,
    kcols_all_int, index_key, col_index, hash_conj, tkey_ok, kc_int, lemma_ix_col, input_cands_ok, cview, EqEst,
    step_est, build_weight, key_pos, kc_compat_exec, list_exact, cands_ok, nfalse, copy_bools, resid_list, ix_cost,
    hash_cost, materialize, lemma_nfalse_set, lemma_all_cands, lemma_cands_lt, cand_flags, cand_ok, lazy_ok, step_ok,
    index_step_lazy, hash_step, index_step
};
use crate::agent::joins::from_block::resid_true;
use crate::agent::joins::chunked_tuple_lists::{
    Blk, blk_cnt, pair_local, pair_tup, rt_facts, lemma_cell_lt, col_eq, skip_ok, chunks_exact, bsv, sl_ok, blk_wf,
    chunks_flat, chunks_from_list, build_cip, c_step, CP, build_cxp, cxmem, cx_link
};
use crate::agent::storage_access::key_indexes::{KIx, kix_unif, kix_unif_check};
use crate::agent::filters::scan_kernels::{Kern, kv, null_ids};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS};
use crate::agent::relations::tuple_lists::{bools, input_len_exec, lemma_input_len_bound, null_tuple};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};

verus! {

/// Steps on fewer listed tuples keep the flat list.
pub const CHUNK_MIN: usize = 16384;

pub open spec fn all_set(s: Seq<bool>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k]
}

/// The number of tuples of the blocks (saturating).
fn chunks_card(bs: &Vec<Arc<Blk>>) -> (c: usize) {
    let mut c: usize = 0;
    let mut b: usize = 0;
    while b < bs.len()
        decreases bs.len() - b,
    {
        let x = blk_cnt(&*bs[b]);
        c = if x > usize::MAX - c { usize::MAX } else { c + x };
        b = b + 1;
    }
    c
}

/// Most cells of a residual pair table (`build_rt`).
pub const RT_MAX_CELLS: usize = 65536;

/// The residual pair table of a step adding `y` with residual conjuncts `resid`: when every residual reads only `y`
/// and one joined input `rin` and the two inputs have at most `RT_MAX_CELLS` row pairs, the residuals' truth on
/// every pair of rows (row-major, `rin`'s row first); with `rin` and its row count. `None` otherwise, or when a
/// residual cannot be evaluated on some pair.
fn build_rt<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, jset: &Vec<bool>, y: usize, resid: &Vec<usize>)
    -> (r: Option<(usize, usize, Vec<bool>)>)
    requires
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        jset@.len() == env.inputs@.len(),
        y < env.inputs@.len(),
        forall|q: int| 0 <= q < resid@.len() ==> (#[trigger] resid@[q]) < conjs@.len(),
    ensures
        r matches Some(o) ==> {
            let n = env.inputs@.len();
            let ylen = input_len(db, &env.inputs@[y as int]);
            &&& o.0 < n
            &&& jset@[o.0 as int]
            &&& o.0 != y
            &&& o.1 == input_len(db, &env.inputs@[o.0 as int])
            &&& o.2@.len() == o.1 * ylen
            &&& forall|q: int| 0 <= q < resid@.len() ==> pair_local(#[trigger] ms[resid@[q] as int], o.0 as int, y as int)
            &&& forall|i: int, j: int| 0 <= i < o.1 && 0 <= j < ylen ==> #[trigger] o.2@[i * ylen + j]
                    == resid_true(db, env, conj_views(conjs@), resid@, pair_tup(n, o.0 as int, i, y as int, j))
            &&& rt_facts(db, env, conj_views(conjs@), ms, jset@, y as int, o.0, o.1, o.2@, resid@)
        },
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nr = resid.len();
    if nr == 0 {
        return None;
    }
    // The joined input read by the first residual.
    proof { assert(ms[resid@[0] as int] == masks@[resid@[0] as int]@); }
    let m0 = &masks[resid[0]];
    let mut rin: usize = n;
    let mut k: usize = 0;
    while k < n && k < m0.len()
        invariant rin == n || (rin < n && rin != y),
        decreases n - k,
    {
        if k != y && m0[k] {
            rin = k;
            break;
        }
        k = k + 1;
    }
    if rin == n || !jset[rin] {
        return None;
    }
    // Every residual reads only `rin` and `y`.
    let mut q: usize = 0;
    while q < nr
        invariant
            nr == resid@.len(),
            ms == mview(masks@),
            masks@.len() == conjs@.len(),
            forall|q: int| 0 <= q < resid@.len() ==> (#[trigger] resid@[q]) < conjs@.len(),
            q <= nr,
            forall|q2: int| 0 <= q2 < q ==> pair_local(#[trigger] ms[resid@[q2] as int], rin as int, y as int),
        decreases nr - q,
    {
        let m = &masks[resid[q]];
        proof { assert(ms[resid@[q as int] as int] == m@); }
        let mut k: usize = 0;
        while k < m.len()
            invariant k <= m@.len(), forall|k2: int| 0 <= k2 < k && #[trigger] m@[k2] ==> k2 == rin || k2 == y,
            decreases m@.len() - k,
        {
            if m[k] && k != rin && k != y {
                return None;
            }
            k = k + 1;
        }
        q = q + 1;
    }
    let rxlen = input_len_exec(env, rin, Ghost(db));
    let ylen = input_len_exec(env, y, Ghost(db));
    if ylen == 0 || rxlen > RT_MAX_CELLS / ylen {
        return None;
    }
    proof {
        assert(rxlen * ylen <= RT_MAX_CELLS) by (nonlinear_arith) requires rxlen <= RT_MAX_CELLS / ylen, ylen > 0;
    }
    let mut tup = null_ids(n);
    let mut tab: Vec<bool> = Vec::with_capacity(rxlen * ylen);
    let mut i: usize = 0;
    while i < rxlen
        invariant
            env_ok(env, db),
            subs_ok(db, env, conjs@, subs),
            pv == conj_views(conjs@),
            n == env.inputs@.len(),
            rin < n,
            y < n,
            rin != y,
            rxlen == input_len(db, &env.inputs@[rin as int]),
            ylen == input_len(db, &env.inputs@[y as int]),
            0 < ylen,
            rxlen * ylen <= RT_MAX_CELLS,
            forall|q: int| 0 <= q < resid@.len() ==> (#[trigger] resid@[q]) < conjs@.len(),
            i <= rxlen,
            tup@ == null_tuple(n as nat),
            tab@.len() == i * ylen,
            forall|i2: int, j2: int| 0 <= i2 < i && 0 <= j2 < ylen ==> #[trigger] tab@[i2 * ylen + j2]
                == resid_true(db, env, pv, resid@, pair_tup(n as nat, rin as int, i2, y as int, j2)),
        decreases rxlen - i,
    {
        let mut j: usize = 0;
        while j < ylen
            invariant
                env_ok(env, db),
                subs_ok(db, env, conjs@, subs),
                pv == conj_views(conjs@),
                n == env.inputs@.len(),
                rin < n,
                y < n,
                rin != y,
                rxlen == input_len(db, &env.inputs@[rin as int]),
                ylen == input_len(db, &env.inputs@[y as int]),
                0 < ylen,
                rxlen * ylen <= RT_MAX_CELLS,
                forall|q: int| 0 <= q < resid@.len() ==> (#[trigger] resid@[q]) < conjs@.len(),
                i < rxlen,
                j <= ylen,
                tup@ == null_tuple(n as nat),
                tab@.len() == i * ylen + j,
                forall|i2: int, j2: int| 0 <= i2 < i && 0 <= j2 < ylen ==> #[trigger] tab@[i2 * ylen + j2]
                    == resid_true(db, env, pv, resid@, pair_tup(n as nat, rin as int, i2, y as int, j2)),
                forall|j2: int| 0 <= j2 < j ==> #[trigger] tab@[i * ylen + j2]
                    == resid_true(db, env, pv, resid@, pair_tup(n as nat, rin as int, i as int, y as int, j2)),
            decreases ylen - j,
        {
            proof {
                lemma_cell_lt(i as int, j as int, rxlen as int, ylen as int);
            }
            tup.set(rin, i as u32);
            tup.set(y, j as u32);
            let ghost pt = pair_tup(n as nat, rin as int, i as int, y as int, j as int);
            proof {
                assert(tup@ =~= pt);
                assert(tuple_ok(db, env.inputs@, tup@)) by {
                    assert forall|k: int| 0 <= k < env.inputs@.len() implies (#[trigger] tup@[k] == NULL_ID
                        || tup@[k] < input_len(db, &env.inputs@[k])) by {}
                }
            }
            let res = all_true_at(env, conjs, subs, resid, &tup, Ghost(db));
            tup.set(rin, NULL_ID);
            tup.set(y, NULL_ID);
            proof { assert(tup@ =~= null_tuple(n as nat)); }
            let bv = match res {
                None => { return None; },
                Some(b) => b,
            };
            proof { assert(bv == resid_true(db, env, pv, resid@, pt)); }
            let ghost t0 = tab@;
            tab.push(bv);
            proof {
                assert forall|i2: int, j2: int| 0 <= i2 < i && 0 <= j2 < ylen implies #[trigger] tab@[i2 * ylen + j2]
                    == resid_true(db, env, pv, resid@, pair_tup(n as nat, rin as int, i2, y as int, j2)) by {
                    lemma_cell_lt(i2, j2, i as int, ylen as int);
                    assert(tab@[i2 * ylen + j2] == t0[i2 * ylen + j2]);
                }
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] tab@[i * ylen + j2]
                    == resid_true(db, env, pv, resid@, pair_tup(n as nat, rin as int, i as int, y as int, j2)) by {
                    if j2 < j {
                        assert(tab@[i * ylen + j2] == t0[i * ylen + j2]);
                    }
                }
            }
            j = j + 1;
        }
        proof {
            assert(i * ylen + ylen == (i + 1) * ylen) by (nonlinear_arith);
        }
        i = i + 1;
    }
    proof {
        assert forall|q: int| 0 <= q < resid@.len() implies (#[trigger] resid@[q]) < ms.len()
            && pair_local(ms[resid@[q] as int], rin as int, y as int) by {
            assert(ms.len() == conjs@.len());
        }
    }
    Some((rin, rxlen, tab))
}

fn applied_eq<'a, 'b>(env: &Env<'a, 'b>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>,
    eqs: &Vec<(usize, usize, usize, usize)>, jset: &Vec<bool>, a: usize, b: usize) -> (r: bool)
    requires
        ms == mview(masks@),
        masks@.len() == eqs@.len(),
        pv.len() == eqs@.len(),
        forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
        forall|j: int| 0 <= j < eqs@.len() && (#[trigger] eqs@[j]).2 < env.inputs@.len() ==> eq_ok(env, pv[j], eqs@[j]),
    ensures
        r ==> exists|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset@) && #[trigger] col_eq(pv[j], a as int, b as int),
{
    let n = env.inputs.len();
    let nc = eqs.len();
    let mut j: usize = 0;
    while j < nc
        invariant
            nc == eqs@.len(),
            j <= nc,
            n == env.inputs@.len(),
            ms == mview(masks@),
            masks@.len() == eqs@.len(),
            pv.len() == eqs@.len(),
            forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
            forall|j: int| 0 <= j < eqs@.len() && (#[trigger] eqs@[j]).2 < env.inputs@.len() ==> eq_ok(env, pv[j], eqs@[j]),
        decreases nc - j,
    {
        let e = eqs[j];
        if e.2 < n && ((e.0 == a && e.1 == b) || (e.0 == b && e.1 == a)) && mask_within(&masks[j], jset) {
            proof {
                assert(eq_ok(env, pv[j as int], e));
                assert(ms[j as int] == masks@[j as int]@);
                assert(col_eq(pv[j as int], a as int, b as int));
            }
            return true;
        }
        j = j + 1;
    }
    false
}

/// The keys of an index step that need no comparison (`skip`, with their partner keys `part`): a key other than the
/// index key `xk` whose build position is that of an earlier compared key (or of the index key) and whose probe
/// position an applied conjunct equates with that key's probe position (e.g. keys implied by equality chains).
fn key_skips<'a, 'b>(env: &Env<'a, 'b>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>,
    eqs: &Vec<(usize, usize, usize, usize)>, jset: &Vec<bool>, ks: &Vec<JKey>, xk: usize) -> (r: (Vec<bool>, Vec<usize>))
    requires
        ms == mview(masks@),
        masks@.len() == eqs@.len(),
        pv.len() == eqs@.len(),
        forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
        forall|j: int| 0 <= j < eqs@.len() && (#[trigger] eqs@[j]).2 < env.inputs@.len() ==> eq_ok(env, pv[j], eqs@[j]),
        xk < ks@.len(),
    ensures
        r.0@.len() == ks@.len(),
        r.1@.len() == ks@.len(),
        forall|k: int| 0 <= k < ks@.len() && r.0@[k] ==> (#[trigger] r.1@[k]) < ks@.len() && !r.0@[r.1@[k] as int]
            && skip_ok(pv, ms, jset@, ks@, k, r.1@[k] as int),
{
    let nk = ks.len();
    let mut skip: Vec<bool> = Vec::with_capacity(nk);
    let mut part: Vec<usize> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant i <= nk, skip@.len() == i, part@.len() == i, forall|k: int| 0 <= k < i ==> !(#[trigger] skip@[k]),
        decreases nk - i,
    {
        skip.push(false);
        part.push(i);
        i = i + 1;
    }
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            xk < nk,
            k <= nk,
            skip@.len() == nk,
            part@.len() == nk,
            !skip@[xk as int],
            ms == mview(masks@),
            masks@.len() == eqs@.len(),
            pv.len() == eqs@.len(),
            forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
            forall|j: int| 0 <= j < eqs@.len() && (#[trigger] eqs@[j]).2 < env.inputs@.len() ==> eq_ok(env, pv[j], eqs@[j]),
            forall|k2: int| 0 <= k2 < nk && #[trigger] skip@[k2] ==> k2 < k && k2 != xk
                && ((part@[k2] as int) < k2 || part@[k2] == xk) && !skip@[part@[k2] as int]
                && skip_ok(pv, ms, jset@, ks@, k2, part@[k2] as int),
        decreases nk - k,
    {
        if k != xk {
            let mut q: usize = 0;
            while q < nk
                invariant
                    nk == ks@.len(),
                    xk < nk,
                    k < nk,
                    k != xk,
                    q <= nk,
                    skip@.len() == nk,
                    part@.len() == nk,
                    !skip@[xk as int],
                    ms == mview(masks@),
                    masks@.len() == eqs@.len(),
                    pv.len() == eqs@.len(),
                    forall|j: int| 0 <= j < masks@.len() ==> (#[trigger] masks@[j])@.len() == jset@.len(),
                    forall|j: int| 0 <= j < eqs@.len() && (#[trigger] eqs@[j]).2 < env.inputs@.len() ==> eq_ok(env, pv[j], eqs@[j]),
                    forall|k2: int| 0 <= k2 < nk && #[trigger] skip@[k2] ==> k2 <= k && k2 != xk
                        && ((part@[k2] as int) < k2 || part@[k2] == xk) && !skip@[part@[k2] as int]
                        && skip_ok(pv, ms, jset@, ks@, k2, part@[k2] as int),
                decreases nk - q,
            {
                if !skip[k] && q != k && (q < k || q == xk) && !skip[q] && ks[q].bp == ks[k].bp
                    && applied_eq(env, Ghost(pv), Ghost(ms), masks, eqs, jset, ks[k].pp, ks[q].pp) {
                    let ghost s0 = skip@;
                    skip.set(k, true);
                    part.set(k, q);
                    proof {
                        assert(skip_ok(pv, ms, jset@, ks@, k as int, q as int));
                        assert forall|k2: int| 0 <= k2 < nk && #[trigger] skip@[k2] implies k2 <= k && k2 != xk
                            && ((part@[k2] as int) < k2 || part@[k2] == xk) && !skip@[part@[k2] as int]
                            && skip_ok(pv, ms, jset@, ks@, k2, part@[k2] as int) by {
                            if k2 != k {
                                assert(s0[k2]);
                            }
                        }
                    }
                }
                q = q + 1;
            }
        }
        k = k + 1;
    }
    (skip, part)
}

/// `from_block::index_key`, preferring among keys on the same build column the key whose probe values are read through
/// the input `x0` (the first joined input: its ids increase within every block, so its column reads are sequential).
fn index_key_pref<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, cy: &Vec<u32>, full: bool, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>,
    dts: &Vec<bool>, x0: usize) -> (r: Option<(usize, KIx, u64)>)
    requires
        env_ok(env, db),
        y < env.inputs@.len(),
        keys_conj(env, pv, ms, jset, y as int, ks@),
        tkeys_ok(env, ks@, pcs@, bcs@, dts@),
    ensures
        r matches Some(o) ==> o.0 < ks@.len() && !dts@[o.0 as int]
            && xcol_ok(o.1, bcs@[o.0 as int], input_len(db, &env.inputs@[y as int]) as int),
        r is Some ==> kcols_int(pcs@, bcs@),
{
    // index steps compare stored keys directly: integer key columns only
    if !kcols_all_int(pcs, bcs) {
        return None;
    }
    let best = index_key(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset), y, cy, full, ks, pcs, bcs, dts);
    let o = match best {
        Some(o) => o,
        None => { return None; },
    };
    if ks[o.0].x == x0 {
        return Some(o);
    }
    let nk = ks.len();
    let bp = ks[o.0].bp;
    let mut k: usize = 0;
    while k < nk
        invariant
            env_ok(env, db),
            y < env.inputs@.len(),
            nk == ks@.len(),
            keys_conj(env, pv, ms, jset, y as int, ks@),
            tkeys_ok(env, ks@, pcs@, bcs@, dts@),
            kcols_int(pcs@, bcs@),
            k <= nk,
        decreases nk - k,
    {
        if !dts[k] && ks[k].x == x0 && ks[k].bp == bp {
            let kq = ks[k];
            match col_index(env, kq.bp, Ghost(db)) {
                Some(ix) => {
                    proof {
                        assert(hash_conj(env, pv, ms, jset, y as int, ks@[k as int].h as int, ks@[k as int].pp as int,
                            ks@[k as int].bp as int, ks@[k as int].x as int));
                        assert(tkey_ok(env, ks@[k as int], pcs@[k as int], bcs@[k as int], dts@[k as int]));
                        assert(kc_int(pcs@[k as int]) && kc_int(bcs@[k as int]));
                        lemma_ix_col(db, env, kq.bp as int, bcs@[k as int], ix);
                    }
                    return Some((k, ix, o.2));
                },
                None => {},
            }
        }
        k = k + 1;
    }
    Some(o)
}

/// Estimated cost of an index step through a uniform index of width `w` (`kix_unif`): no bucket bounds are loaded,
/// `w` rows per bucket; plus the candidate flags when only `m` of the `len` rows are candidates.
fn ix_cost_unif(card: u64, w: u64, m: u64, len: u64) -> u64 {
    let flags: u64 = if m < len { (len / 4).saturating_add(m) } else { 0 };
    let rows: u64 = if w > 1 { card.saturating_mul(w - 1).saturating_mul(3) } else { 0 };
    card.saturating_mul(2).saturating_add(rows).saturating_add(flags)
}


/// Largest input whose deferred filter a join step lists once as candidates (its flags fit a core's cache; when the
/// step has at least 16 probes per row of it).
pub const LZF_MAX: usize = 0x4_0000;

/// The candidates of input `y` for its join step: a deferred filter of a small input probed many times (`card`
/// listed tuples, at least 16 per row) listed once, so the step tests flags instead of the kernel on every probed
/// row; otherwise as given (`None`: a failed worker join).
fn list_small<'a, 'b>(env: &Env<'a, 'b>, y: usize, cyv: Vec<u32>, lzy: Option<Kern>, fy: bool, ylen: usize, card: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>) -> (r: Option<(Vec<u32>, Option<Kern>, bool)>)
    requires
        env_ok(env, db),
        y < env.inputs@.len(),
        1 <= workers <= MAX_WORKERS,
        ylen == input_len(db, &env.inputs@[y as int]),
        input_cands_ok(db, env, pv, ms, y as int, cyv@, fy, lzy),
    ensures
        r matches Some((c2, l2, f2)) ==> input_cands_ok(db, env, pv, ms, y as int, c2@, f2, l2),
{
    match lzy {
        Some(kn) => {
            if ylen <= LZF_MAX && card / 16 >= ylen {
                let c = crate::agent::joins::deferred_filters::lazy_rows(env, y, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms))?;
                proof {
                    assert(cview(c@, false, input_len(db, &env.inputs@[y as int])) == c@);
                }
                Some((c, None, false))
            } else {
                Some((cyv, Some(kn), fy))
            }
        },
        None => Some((cyv, None, fy)),
    }
}

/// The joined inputs `js` are the first ones `j0` and some of `want`.
#[verifier::opaque]
pub open spec fn jw(js: Seq<bool>, j0: Seq<bool>, w: Seq<bool>) -> bool {
    &&& js.len() == j0.len()
    &&& w.len() == js.len()
    &&& forall|k: int| 0 <= k < js.len() ==> #[trigger] js[k] == (j0[k] || (w[k] && js[k]))
}

proof fn lemma_jw_init(j0: Seq<bool>, w: Seq<bool>)
    requires w.len() == j0.len(),
    ensures jw(j0, j0, w),
{
    reveal(jw);
}

proof fn lemma_jw_set(js: Seq<bool>, j0: Seq<bool>, w: Seq<bool>, y: int)
    requires jw(js, j0, w), 0 <= y < js.len(), w[y],
    ensures jw(js.update(y, true), j0, w),
{
    reveal(jw);
    let j2 = js.update(y, true);
    assert forall|k: int| 0 <= k < j2.len() implies #[trigger] j2[k] == (j0[k] || (w[k] && j2[k])) by {
        if k != y { assert(js[k] == (j0[k] || (w[k] && js[k]))); }
    }
}

proof fn lemma_jw_done(js: Seq<bool>, j0: Seq<bool>, w: Seq<bool>)
    requires jw(js, j0, w), forall|k: int| 0 <= k < js.len() && !js[k] ==> !#[trigger] w[k],
    ensures forall|k: int| 0 <= k < js.len() ==> #[trigger] js[k] == (j0[k] || w[k]),
{
    reveal(jw);
    assert forall|k: int| 0 <= k < js.len() implies #[trigger] js[k] == (j0[k] || w[k]) by {
        assert(js[k] == (j0[k] || (w[k] && js[k])));
        if !js[k] { assert(!w[k]); }
    }
}

/// The next input of `want` outside `jset` (`jset.len()` when none): connected by a column equality if possible,
/// the lowest estimated step cost (hash or index join, with its output), then the fewest candidates.
fn pick_next(card: usize, jset: &Vec<bool>, want: &Vec<bool>, ests: &Vec<EqEst>, mc: &Vec<u64>, lens: &Vec<u64>,
    scans: &Vec<u64>, workers: usize) -> (y: usize)
    requires
        jset@.len() == want@.len(),
        mc@.len() == jset@.len(),
        lens@.len() == jset@.len(),
        scans@.len() == jset@.len(),
    ensures
        y <= jset@.len(),
        y < jset@.len() ==> !jset@[y as int] && want@[y as int],
        y == jset@.len() ==> forall|k2: int| 0 <= k2 < jset@.len() && !jset@[k2] ==> !#[trigger] want@[k2],
{
    let n = jset.len();
    let mut y: usize = n;
    let mut ycost: u64 = u64::MAX;
    let mut yconn = false;
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            n == want@.len(),
            n == mc@.len(),
            n == lens@.len(),
            n == scans@.len(),
            k <= n,
            y < n ==> !jset@[y as int] && want@[y as int],
            y == n || y < n,
            forall|k2: int| 0 <= k2 < k && !jset@[k2] && want@[k2] ==> y < n,
        decreases n - k,
    {
        if !jset[k] && want[k] {
            let (cost, _, conn) = step_est(card as u64, k, jset, ests, mc, lens, scans, build_weight(workers));
            if y == n || (conn && !yconn) || (conn == yconn && (cost < ycost || (cost == ycost && mc[k] < mc[y]))) {
                y = k;
                yconn = conn;
                ycost = cost;
            }
        }
        k = k + 1;
    }
    proof {
        if y == n {
            assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies !#[trigger] want@[k2] by {
                if !jset@[k2] && want@[k2] { assert(y < n); }
            }
        }
    }
    y
}

/// The keys of the step joining `y` to `jset`: every column equality between `y` and a joined input whose
/// conjunct reads only `jplus` (= `jset` with `y`).
fn eq_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    masks: &Vec<Vec<bool>>, eqs: &Vec<(usize, usize, usize, usize)>, jset: &Vec<bool>, jplus: &Vec<bool>, y: usize)
    -> (cks: Vec<JKey>)
    requires
        setup_ok(db, env, pv, ms),
        ms == mview(masks@),
        masks@.len() == pv.len(),
        jset@.len() == env.inputs@.len(),
        y < env.inputs@.len(),
        !jset@[y as int],
        jplus@ == jset@.update(y as int, true),
        eqs@.len() == pv.len(),
        forall|j2: int| 0 <= j2 < pv.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, pv[j2], eqs@[j2]),
    ensures
        keys_conj(env, pv, ms, jset@, y as int, cks@),
{
    let n = env.inputs.len();
    let nc = eqs.len();
    let mut cks: Vec<JKey> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            n == env.inputs@.len(),
            nc == pv.len(),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            masks@.len() == nc,
            jset@.len() == n,
            y < n,
            !jset@[y as int],
            jplus@ == jset@.update(y as int, true),
            eqs@.len() == nc,
            forall|j2: int| 0 <= j2 < nc && (#[trigger] eqs@[j2]).2 < n ==> eq_ok(env, pv[j2], eqs@[j2]),
            j <= nc,
            keys_conj(env, pv, ms, jset@, y as int, cks@),
        decreases nc - j,
    {
        let e = eqs[j];
        proof { assert(ms[j as int] == masks@[j as int]@); }
        if e.2 < n && e.3 < n && ((e.2 == y && jset[e.3]) || (e.3 == y && jset[e.2])) && mask_within(&masks[j], jplus) {
            let kq = if e.2 == y { JKey { h: j, pp: e.1, bp: e.0, x: e.3 } } else { JKey { h: j, pp: e.0, bp: e.1, x: e.2 } };
            proof {
                assert(eq_ok(env, pv[j as int], e));
                assert(hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            }
            let ghost ks0 = cks@;
            cks.push(kq);
            proof {
                assert forall|k: int| 0 <= k < cks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                    cks@[k].h as int, cks@[k].pp as int, cks@[k].bp as int, cks@[k].x as int) by {
                    if k < ks0.len() { assert(cks@[k] == ks0[k]); }
                }
            }
        }
        j = j + 1;
    }
    cks
}

/// The keys of `cks` read as integers from base inputs on both sides, with their key columns.
fn typed_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, cks: &Vec<JKey>) -> (r: (Vec<JKey>, Vec<KCol>, Vec<KCol>, Vec<bool>))
    requires
        env_ok(env, db),
        keys_conj(env, pv, ms, jset, y as int, cks@),
    ensures
        keys_conj(env, pv, ms, jset, y as int, r.0@),
        tkeys_ok(env, r.0@, r.1@, r.2@, r.3@),
{
    let mut tks: Vec<JKey> = Vec::new();
    let mut pcs: Vec<KCol> = Vec::new();
    let mut bcs: Vec<KCol> = Vec::new();
    let mut dts: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < cks.len()
        invariant
            env_ok(env, db),
            k <= cks@.len(),
            keys_conj(env, pv, ms, jset, y as int, cks@),
            keys_conj(env, pv, ms, jset, y as int, tks@),
            tkeys_ok(env, tks@, pcs@, bcs@, dts@),
        decreases cks@.len() - k,
    {
        let kq = cks[k];
        proof {
            assert(hash_conj(env, pv, ms, jset, y as int, cks@[k as int].h as int, cks@[k as int].pp as int,
                cks@[k as int].bp as int, cks@[k as int].x as int));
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
                            assert forall|k2: int| 0 <= k2 < tks@.len() implies #[trigger] hash_conj(env, pv, ms, jset, y as int,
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
        k = k + 1;
    }
    (tks, pcs, bcs, dts)
}

/// Joins the inputs of `want` not in `jset` one by one to the exact list `ids` over `jset` (the others stay
/// unjoined); the final list over `jset` and `want`.
#[verifier::spinoff_prover]
pub fn join_loop_w<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, cands: Vec<Vec<u32>>, full: &Vec<bool>, lazy: Vec<Option<Kern>>,
    eqs: &Vec<(usize, usize, usize, usize)>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, ests: &Vec<EqEst>,
    ids: Vec<Vec<u32>>, cnt: usize, jset: Vec<bool>, bs0: Vec<Arc<Blk>>, sl0: Vec<usize>, ns0: usize, chunked0: bool,
    want: &Vec<bool>, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize, Vec<bool>, Vec<Vec<u32>>, Vec<Option<Kern>>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        jset@.len() == env.inputs@.len(),
        !chunked0 ==> list_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat),
        chunked0 ==> chunks_exact(db, env, conj_views(conjs@), ms, jset@, bsv(bs0@), sl0@, ns0 as int) && ns0 < 64,
        cands@.len() == env.inputs@.len(),
        full@.len() == env.inputs@.len(),
        lazy@.len() == env.inputs@.len(),
        forall|k2: int| 0 <= k2 < env.inputs@.len() && !jset@[k2] ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        eqs@.len() == conjs@.len(),
        forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, conj_views(conjs@)[j2], eqs@[j2]),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
        want@.len() == env.inputs@.len(),
    ensures
        res matches Some(o) ==> o.2@.len() == env.inputs@.len()
            && (forall|k: int| 0 <= k < env.inputs@.len() ==> #[trigger] o.2@[k] == (jset@[k] || want@[k]))
            && list_exact(db, env, conj_views(conjs@), ms, o.2@, o.0@, o.1 as nat)
            && o.3@.len() == env.inputs@.len() && o.4@.len() == env.inputs@.len()
            && (forall|k2: int| 0 <= k2 < env.inputs@.len() && !o.2@[k2] ==>
                input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] o.3@[k2])@, full@[k2], o.4@[k2])),
{
    // cands_ok's strict-order quantifier instantiates quadratically over the many candidate-list terms of this loop;
    // it is revealed only where a step needs its parts.
    hide(cands_ok);
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let nc = conjs.len();
    let mut cands = cands;
    let mut lazy = lazy;
    let mut ids = ids;
    let mut cnt = cnt;
    let ghost jset0 = jset@;
    let mut jset = jset;
    proof { lemma_jw_init(jset0, want@); }
    // The chunked state: blocks `bs` with slots `sl` (`ns` of them), used while `chunked`.
    let mut chunked = chunked0;
    let mut bs: Vec<Arc<Blk>> = bs0;
    let mut sl: Vec<usize> = sl0;
    let mut ns: usize = ns0;
    let mut card: usize = cnt;
    // The first joined input (its ids increase within every block): probe values read through it are sequential.
    let mut x0: usize = 0;
    while x0 < n && !jset[x0]
        invariant n == jset@.len(), x0 <= n,
        decreases n - x0,
    {
        x0 = x0 + 1;
    }
    loop
        invariant
            1 <= workers <= MAX_WORKERS,
            subs_ok(db, env, conjs@, subs),
            n == env.inputs@.len(),
            nc == conjs@.len(),
            pv == conj_views(conjs@),
            setup_ok(db, env, pv, ms),
            ms == mview(masks@),
            masks@.len() == nc,
            jset@.len() == n,
            !chunked ==> list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
            chunked ==> chunks_exact(db, env, pv, ms, jset@, bsv(bs@), sl@, ns as int) && ns < 64,
            cands@.len() == n,
            full@.len() == n,
            lazy@.len() == n,
            forall|k2: int| 0 <= k2 < n && !jset@[k2] ==>
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
            eqs@.len() == nc,
            forall|j2: int| 0 <= j2 < nc && (#[trigger] eqs@[j2]).2 < n ==> eq_ok(env, pv[j2], eqs@[j2]),
            mc@.len() == n,
            lens@.len() == n,
            scans@.len() == n,
            want@.len() == n,
            jw(jset@, jset0, want@),
        ensures
            setup_ok(db, env, pv, ms),
            jset@.len() == n,
            !chunked ==> list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
            chunked ==> chunks_exact(db, env, pv, ms, jset@, bsv(bs@), sl@, ns as int),
            forall|k2: int| 0 <= k2 < n ==> #[trigger] jset@[k2] == (jset0[k2] || want@[k2]),
            cands@.len() == n,
            lazy@.len() == n,
            forall|k2: int| 0 <= k2 < n && !jset@[k2] ==>
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        decreases nfalse(jset@),
    {
        let y = pick_next(card, &jset, want, ests, mc, lens, scans, workers);
        if y == n {
            proof {
                assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies !#[trigger] want@[k2] by {
                    if !jset@[k2] && want@[k2] { assert(y < n); }
                }
                lemma_jw_done(jset@, jset0, want@);
            }
            break;
        }
        let mut jplus = copy_bools(&jset);
        jplus.set(y, true);
        // The candidates of `y` (moved out: not needed once `y` is joined).
        let ghost cbefore = cands@;
        let ghost lbefore = lazy@;
        let mut cyv: Vec<u32> = Vec::new();
        cands.set_and_swap(y, &mut cyv);
        let mut lzy: Option<Kern> = None;
        lazy.set_and_swap(y, &mut lzy);
        let ylen0 = input_len_exec(env, y, Ghost(db));
        proof {
            assert(input_cands_ok(db, env, pv, ms, y as int, cyv@, full@[y as int], lzy)) by {
                assert(input_cands_ok(db, env, pv, ms, y as int, cbefore[y as int]@, full@[y as int], lbefore[y as int]));
                assert(lzy == lbefore[y as int]);
                assert(cyv@ == cbefore[y as int]@);
            }
        }
        let (cyv, lzy, fy) = list_small(env, y, cyv, lzy, full[y], ylen0, card, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms))?;
        let ghost cyg = match lzy {
            Some(_) => crate::agent::joins::deferred_filters::cands_upto(db, env, pv, ms, y as int, input_len(db, &env.inputs@[y as int])),
            None => cview(cyv@, fy, input_len(db, &env.inputs@[y as int])),
        };
        proof {
            lemma_input_len_bound(db, env, y as int);
            assert(input_cands_ok(db, env, pv, ms, y as int, cyv@, fy, lzy));
            match lzy {
                Some(_) => { crate::agent::joins::deferred_filters::lemma_lazy_cands(db, env, pv, ms, y as int); },
                None => {},
            }
            assert(cands_ok(db, env, pv, ms, y as int, cyg));
            assert forall|k2: int| 0 <= k2 < n && !jset@.update(y as int, true)[k2] implies
                input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                assert(k2 != y && !jset@[k2]);
                assert(cands@[k2] == cbefore[k2]);
                assert(lazy@[k2] == lbefore[k2]);
            }
        }
        let cks = eq_keys(env, Ghost(db), Ghost(pv), Ghost(ms), masks, eqs, &jset, &jplus, y);
        let (tks, pcs, bcs, dts) = typed_keys(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, &cks);
        proof {
            assert forall|j2: int| 0 <= j2 < masks@.len() implies (#[trigger] masks@[j2])@.len() == jset@.len() by {
                assert(ms[j2] == masks@[j2]@);
            }
            lemma_input_len_bound(db, env, y as int);
        }
        // Locality on one worker: the tuples sorted by the ids of a big probe input whose ids are spread over its
        // rows (`tuple_locality_sort`).
        let sx = crate::agent::joins::tuple_locality_sort::probe_input(&tks, lens, n);
        if workers == 1 && sx < n && n < 64 && jset[sx] {
            if chunked {
                proof {
                    assert(sl_ok(sl@, jset@, ns as int));
                    assert(forall|b: int| 0 <= b < bsv(bs@).len() ==> #[trigger] blk_wf(bsv(bs@)[b], ns as int));
                    assert forall|b: int| 0 <= b < bs@.len() implies #[trigger] blk_wf(*bs@[b], ns as int) by {
                        assert(bsv(bs@)[b] == *bs@[b]);
                    }
                }
                if card >= crate::agent::joins::tuple_locality_sort::SORT_MIN && crate::agent::joins::tuple_locality_sort::blocks_spread(&bs, sl[sx], Ghost(ns as int)) {
                    let mut bs0: Vec<Arc<Blk>> = Vec::new();
                    core::mem::swap(&mut bs, &mut bs0);
                    match chunks_flat(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, bs0, &sl, ns, workers, dispatch) {
                        Some((i2, c2)) => {
                            let (b2, s2, n2) = if c2 <= u32::MAX as usize && crate::agent::support::checked_arithmetic::mul_fits(n, c2) {
                                crate::agent::joins::tuple_locality_sort::sort_list(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, i2, c2, sx, crate::agent::joins::tuple_locality_sort::LOWB)
                            } else {
                                chunks_from_list(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, i2, c2)
                            };
                            bs = b2;
                            sl = s2;
                            ns = n2;
                        },
                        None => { return None; },
                    }
                }
            } else {
                proof { assert(ids@[sx as int]@.len() == cnt); }
                if cnt >= crate::agent::joins::tuple_locality_sort::SORT_MIN && cnt <= u32::MAX as usize && crate::agent::support::checked_arithmetic::mul_fits(n, cnt)
                    && crate::agent::joins::tuple_locality_sort::col_spread(&ids[sx], cnt) {
                    let mut ids0: Vec<Vec<u32>> = Vec::new();
                    core::mem::swap(&mut ids, &mut ids0);
                    let (b2, s2, n2) = crate::agent::joins::tuple_locality_sort::sort_list(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, ids0, cnt, sx, crate::agent::joins::tuple_locality_sort::LOWB);
                    bs = b2;
                    sl = s2;
                    ns = n2;
                    chunked = true;
                }
            }
        }
        // An index step without residuals on enough tuples runs over blocks.
        let resid = resid_list(masks, &jset, y, &tks);
        let ylen = input_len_exec(env, y, Ghost(db));
        let m: usize = match &lzy {
            Some(_) => if mc[y] > ylen as u64 { ylen } else { mc[y] as usize },
            None => if fy { ylen0 } else { cyv.len() },
        };
        let xsel = if tks.len() > 0 && ylen > 0 && card > 0 {
            index_key_pref(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, &cyv, fy || lzy.is_some(), &tks, &pcs, &bcs, &dts, x0)
        } else {
            None
        };
        // A uniform index (sorted, the same number of rows for every key of its range): checked when the probes
        // are many for its size.
        let uw: usize = match &xsel {
            Some(o) => if o.1.sorted && card >= CHUNK_MIN && (card as u64) >= (o.1.ns as u64) / 2 {
                kix_unif_check(&o.1, workers, dispatch)
            } else {
                0
            },
            None => 0,
        };
        let xuse = match xsel {
            Some(o) => if (if uw > 0 { ix_cost_unif(card as u64, uw as u64, m as u64, ylen as u64) } else { ix_cost(card as u64, o.2, m as u64, ylen as u64) })
                < hash_cost(card as u64, m as u64, build_weight(workers)).saturating_add(scans[y]) {
                Some(o)
            } else {
                None
            },
            None => None,
        };
        proof {
            assert(xuse matches Some(o) ==> xsel == Some(o));
            assert(uw > 0 ==> (xsel matches Some(o) && kix_unif(o.1, uw as int)));
        }
        let width: usize = if chunked { ns } else { n };
        let base_step = tks.len() > 0 && card >= CHUNK_MIN && width < 63;
        // Residuals over the new input and one small joined input: a table of their truth on every pair of rows.
        let rtp: Option<(usize, usize, Vec<bool>)> = if base_step && resid.len() > 0 && ylen > 0 {
            proof {
                assert forall|q: int| 0 <= q < resid@.len() implies (#[trigger] resid@[q]) < conjs@.len() by {
                    assert(resid@[q] < ms.len());
                }
            }
            build_rt(env, conjs, subs, Ghost(db), Ghost(ms), masks, &jset, y, &resid)
        } else {
            None
        };
        let (rx, rin, rxlen, rtab) = match rtp {
            Some((a, b, c)) => (true, a, b, c),
            None => (false, 0usize, 0usize, Vec::new()),
        };
        proof { if rx { assert(rt_facts(db, env, pv, ms, jset@, y as int, rin, rxlen, rtab@, resid@)); } }
        let chunk_step = base_step && (resid.len() == 0 || rx);
        proof { if chunk_step && !rx { assert(resid@ =~= Seq::<usize>::empty()); } }
        if chunk_step && xuse.is_none() {
            // A hash step over blocks: the table of the candidates of `y`.
            if !chunked {
                let mut ids0: Vec<Vec<u32>> = Vec::new();
                core::mem::swap(&mut ids, &mut ids0);
                let (b2, s2, n2) = chunks_from_list(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, ids0, cnt);
                bs = b2;
                sl = s2;
                ns = n2;
                chunked = true;
            }
            let hv = match lzy {
                Some(kn) => match crate::agent::joins::deferred_filters::lazy_rows(env, y, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
                    Some(c) => c,
                    None => { return None; },
                },
                None => materialize(cyv, fy, ylen0),
            };
            proof {
                assert(cands_ok(db, env, pv, ms, y as int, hv@));
            }
            let p = match build_cip(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, hv, &tks, &pcs, &bcs, Ghost(dts@), &sl, ns,
                rx, rin, rxlen, &rtab, Ghost(resid@), workers, dispatch) {
                Some(p) => p,
                None => { return None; },
            };
            let mut bs0: Vec<Arc<Blk>> = Vec::new();
            core::mem::swap(&mut bs, &mut bs0);
            match c_step(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), Ghost(tks@), Ghost(pcs@), Ghost(bcs@), Ghost(dts@), y,
                &bs0, &sl, ns, CP::I(p), workers, dispatch) {
                Some(nbs) => {
                    bs = nbs;
                },
                None => { return None; },
            }
            sl.set(y, ns);
            ns = ns + 1;
            card = chunks_card(&bs);
            proof {
                lemma_nfalse_set(jset@, y as int);
            }
            proof { lemma_jw_set(jset@, jset0, want@, y as int); }
            jset.set(y, true);
        } else if chunk_step {
            let (xk, ix, _bk) = match xuse {
                Some(o) => o,
                None => { return None; },
            };
            if !chunked {
                let mut ids0: Vec<Vec<u32>> = Vec::new();
                core::mem::swap(&mut ids, &mut ids0);
                let (b2, s2, n2) = chunks_from_list(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, ids0, cnt);
                bs = b2;
                sl = s2;
                ns = n2;
                chunked = true;
            }
            // The candidate test of `y`'s rows: every row, the listed candidates as flags, or the deferred kernel.
            let all = lzy.is_none() && (fy || cyv.len() == ylen);
            proof {
                if all {
                    lemma_all_cands(db, env, pv, ms, y as int, cyg);
                }
                assert forall|i: int| 0 <= i < cyg.len() implies (#[trigger] cyg[i] as int) < ylen by {
                    lemma_cands_lt(db, env, pv, ms, y as int, cyg);
                }
            }
            let flags: Vec<bool> = if all || lzy.is_some() { Vec::new() } else { cand_flags(&cyv, ylen) };
            let ghost fv = flags@;
            let kern = lzy;
            proof {
                assert forall|j2: int| 0 <= j2 < masks@.len() implies (#[trigger] masks@[j2])@.len() == jset@.len() by {
                    assert(ms[j2] == masks@[j2]@);
                }
            }
            let (skip, part) = key_skips(env, Ghost(pv), Ghost(ms), masks, eqs, &jset, &tks, xk);
            let rslot: usize = if rx { sl[rin] } else { 0 };
            proof { if !rx { assert(resid@ =~= Seq::<usize>::empty()); } }
            let p = build_cxp(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, &tks, &pcs, &bcs, Ghost(dts@), &sl, ns, xk, ix,
                ylen, all, flags, kern, skip, part, rx, rin, rslot, rxlen, rtab, Ghost(resid@), uw);
            proof {
                assert forall|i: int| 0 <= i < p.len implies #[trigger] cxmem(p, i) == cand_ok(db, env, pv, ms, y as int, i as u32) by {
                    match kern {
                        Some(kn) => {
                            assert(lazy_ok(db, env, pv, ms, y as int, kn));
                            assert((i as u32) as int == i);
                            assert((kv(kn, (i as u32) as int) == Truth::True) == cand_ok(db, env, pv, ms, y as int, i as u32));
                        },
                        None => {
                            if all {
                                assert(cand_ok(db, env, pv, ms, y as int, i as u32));
                            } else {
                                reveal(cands_ok);
                                assert(!fy && cyv@ == cyg);
                                if fv[i] {
                                    let i2 = choose|i2: int| 0 <= i2 < cyv@.len() && cyv@[i2] as int == i;
                                    assert(cand_ok(db, env, pv, ms, y as int, cyv@[i2]));
                                    assert(cyv@[i2] == i as u32);
                                }
                                if cand_ok(db, env, pv, ms, y as int, i as u32) {
                                    let i2 = choose|i2: int| 0 <= i2 < cyv@.len() && cyv@[i2] == i as u32;
                                    assert(fv[cyv@[i2] as int]);
                                }
                            }
                        },
                    }
                }
                assert(cx_link(db, env, pv, ms, jset@, y as int, tks@, pcs@, bcs@, p, sl@));
            }
            let mut bs0: Vec<Arc<Blk>> = Vec::new();
            core::mem::swap(&mut bs, &mut bs0);
            match c_step(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), Ghost(tks@), Ghost(pcs@), Ghost(bcs@), Ghost(dts@), y,
                &bs0, &sl, ns, CP::X(p), workers, dispatch) {
                Some(nbs) => {
                    bs = nbs;
                },
                None => { return None; },
            }
            sl.set(y, ns);
            ns = ns + 1;
            card = chunks_card(&bs);
            proof {
                lemma_nfalse_set(jset@, y as int);
            }
            proof { lemma_jw_set(jset@, jset0, want@, y as int); }
            jset.set(y, true);
        } else {
            if chunked {
                let mut bs0: Vec<Arc<Blk>> = Vec::new();
                core::mem::swap(&mut bs, &mut bs0);
                match chunks_flat(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, bs0, &sl, ns, workers, dispatch) {
                    Some((i2, c2)) => {
                        ids = i2;
                        cnt = c2;
                    },
                    None => { return None; },
                }
                chunked = false;
            }
            let ghost idg = ids@;
            let mut ids1: Vec<Vec<u32>> = Vec::new();
            core::mem::swap(&mut ids, &mut ids1);
            let ida: Arc<Vec<Vec<u32>>> = Arc::new(ids1);
            let idr: &Vec<Vec<u32>> = &*ida;
            proof { assert(idr@ == idg); }
            let res = if tks.len() > 0 && crate::agent::joins::typed_key_join::mx_gain(env, &cks, &tks, Ghost(db)) {
                // More keys typed on one side than integer keys on both: the translated typed hash join (typed_key_join).
                let sv = match lzy {
                    Some(kn) => match crate::agent::joins::deferred_filters::lazy_rows(env, y, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
                        Some(c) => c,
                        None => { return None; },
                    },
                    None => materialize(cyv, fy, ylen0),
                };
                proof {
                    assert(cands_ok(db, env, pv, ms, y as int, sv@));
                    assert(idr@ == idg);
                    assert(list_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat));
                    assert(keys_conj(env, pv, ms, jset@, y as int, cks@));
                }
                crate::agent::joins::few_probe_index_join::other_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, &jset, ida, cnt, y, sv, &cks,
                    workers, dispatch)
            } else if tks.len() > 0 && lzy.is_some() {
                // A deferred filter: an index join testing the rows it reaches by the kernel, else the candidates
                // are listed and hashed.
                proof {
                    assert(step_ok(db, env, pv, ms, jset@, idr@, cnt as nat, y as int, cyg, tks@, resid@));
                }
                let kn = match lzy {
                    Some(kn) => kn,
                    None => { return None; },
                };
                proof { assert(lazy_ok(db, env, pv, ms, y as int, kn)); }
                match xsel {
                    Some((xk, ix, bk)) => {
                        index_step_lazy(env, conjs, subs, Ghost(db), Ghost(ms), &jset, ida, cnt, y, kn, Ghost(cyg), mc[y], &resid,
                            &tks, &pcs, &bcs, Ghost(dts@), xk, ix, bk, workers, dispatch)
                    },
                    None => match crate::agent::joins::deferred_filters::lazy_rows(env, y, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
                        Some(hv) => {
                            proof {
                                assert(step_ok(db, env, pv, ms, jset@, idr@, cnt as nat, y as int, hv@, tks@, resid@));
                            }
                            hash_step(env, conjs, subs, Ghost(db), Ghost(ms), &jset, ida, cnt, y, hv, &resid, &tks, &pcs, &bcs,
                                Ghost(dts@), workers, dispatch)
                        },
                        None => None,
                    },
                }
            } else if tks.len() > 0 {
                // Integer keys: an index join or a hash join on the integer keys, then the residuals.
                proof { assert(m == cyg.len()); }
                let cy = &cyv;
                proof {
                    assert(step_ok(db, env, pv, ms, jset@, idr@, cnt as nat, y as int, cyg, tks@, resid@));
                }
                match xuse {
                    Some((xk, ix, bk)) => {
                        index_step(env, conjs, subs, Ghost(db), Ghost(ms), &jset, ida, cnt, y, cy, fy, &resid, &tks, &pcs, &bcs,
                            Ghost(dts@), xk, ix, bk, workers, dispatch)
                    },
                    None => {
                        let hv = materialize(cyv, fy, ylen0);
                        hash_step(env, conjs, subs, Ghost(db), Ghost(ms), &jset, ida, cnt, y, hv, &resid, &tks, &pcs, &bcs,
                            Ghost(dts@), workers, dispatch)
                    },
                }
            } else {
                // Other keys: hash the borrowed build values of every key column whose values are hashable.
                let sv = match lzy {
                    Some(kn) => match crate::agent::joins::deferred_filters::lazy_rows(env, y, kn, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
                        Some(c) => c,
                        None => { return None; },
                    },
                    None => materialize(cyv, fy, ylen0),
                };
                proof {
                    assert(cands_ok(db, env, pv, ms, y as int, sv@));
                    assert(idr@ == idg);
                    assert(list_exact(db, env, pv, ms, jset@, (*ida)@, cnt as nat));
                    assert(keys_conj(env, pv, ms, jset@, y as int, cks@));
                }
                crate::agent::joins::few_probe_index_join::other_step(env, conjs, subs, Ghost(db), Ghost(ms), masks, &jset, ida, cnt, y, sv, &cks,
                    workers, dispatch)
            };
            let (new_ids, ncnt) = match res {
                Some(o) => o,
                None => { return None; },
            };
            proof {
                lemma_nfalse_set(jset@, y as int);
            }
            ids = new_ids;
            cnt = ncnt;
            card = cnt;
            proof { lemma_jw_set(jset@, jset0, want@, y as int); }
            jset.set(y, true);
        }
    }
    if chunked {
        let mut bs0: Vec<Arc<Blk>> = Vec::new();
        core::mem::swap(&mut bs, &mut bs0);
        match chunks_flat(env, Ghost(db), Ghost(pv), Ghost(ms), &jset, bs0, &sl, ns, workers, dispatch) {
            Some((i2, c2)) => {
                ids = i2;
                cnt = c2;
            },
            None => { return None; },
        }
    }
    Some((ids, cnt, jset, cands, lazy))
}

/// Joins the remaining inputs one by one to the exact list `ids` over `jset`; the final list over every input.
pub fn join_loop<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, cands: Vec<Vec<u32>>, full: &Vec<bool>, lazy: Vec<Option<Kern>>,
    eqs: &Vec<(usize, usize, usize, usize)>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, ests: &Vec<EqEst>,
    ids: Vec<Vec<u32>>, cnt: usize, jset: Vec<bool>, bs0: Vec<Arc<Blk>>, sl0: Vec<usize>, ns0: usize, chunked0: bool,
    workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize, Vec<bool>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        jset@.len() == env.inputs@.len(),
        !chunked0 ==> list_exact(db, env, conj_views(conjs@), ms, jset@, ids@, cnt as nat),
        chunked0 ==> chunks_exact(db, env, conj_views(conjs@), ms, jset@, bsv(bs0@), sl0@, ns0 as int) && ns0 < 64,
        cands@.len() == env.inputs@.len(),
        full@.len() == env.inputs@.len(),
        lazy@.len() == env.inputs@.len(),
        forall|k2: int| 0 <= k2 < env.inputs@.len() && !jset@[k2] ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        eqs@.len() == conjs@.len(),
        forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, conj_views(conjs@)[j2], eqs@[j2]),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
    ensures
        res matches Some(o) ==> o.2@.len() == env.inputs@.len() && all_set(o.2@)
            && list_exact(db, env, conj_views(conjs@), ms, o.2@, o.0@, o.1 as nat),
{
    let want = bools(env.inputs.len(), true);
    match join_loop_w(env, conjs, subs, Ghost(db), Ghost(ms), masks, cands, full, lazy, eqs, mc, lens, scans, ests, ids, cnt,
        jset, bs0, sl0, ns0, chunked0, &want, workers, dispatch) {
        Some((i2, c2, j2, _, _)) => {
            proof {
                assert forall|k: int| 0 <= k < j2@.len() implies #[trigger] j2@[k] by {
                    assert(want@[k]);
                }
            }
            Some((i2, c2, j2))
        },
        None => None,
    }
}

} // verus!
