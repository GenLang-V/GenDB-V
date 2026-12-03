//! The first input of a join with a deferred filter (`deferred_filters`: one scan kernel) as blocks of its candidates, one
//! block per scan task: no serial concatenation of the candidate list (a list of 33M ids costs ~50 ms on one thread
//! plus its page faults), the join loop starts over blocks. Task `q` scans the rows `bnds[q] .. bnds[q + 1]` and its
//! output buffer (truncated to its count) becomes block `q`, holding `filt(kern, rng(bnds[q], bnds[q + 1]))`.
//! Proof: the blocks' ids are increasing inside a block and the ranges are disjoint (distinct tuples); a row is a
//! candidate exactly when the kernel is `True` on it (`lazy_ok`), so it is in the block of its range.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    unit_set, setup_ok, lazy_ok, good, cand_ok, lemma_good_shaped, lemma_cand_lt, EqEst, mview, input_cands_ok, eq_ok,
    list_exact, copy_bools, unit_vec
};
use crate::agent::joins::chunked_tuple_lists::{Blk, bsv, bpos, bval, btup, chunks_exact, sl_ok, blk_wf};
use crate::agent::filters::scan_kernels::{
    Kern, kv, kern_wf, ScanTask, filt, rng, incr, src_arc, ids_below, lemma_filt_props, lemma_rng_sub, lemma_rng_ids,
    range_plan, plan_ok
};
use crate::agent::joins::join_loop::join_loop;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::tuple_lists::{input_len_exec, lemma_input_len_bound, single_tuple};
use crate::agent::planning::subquery_conjunct_plans::{Subs, subs_ok};

verus! {

/// Fewest rows of a first input scanned into blocks.
pub const KSCAN_MIN: usize = 0x0010_0000;

/// Blocks of one slot: block `B` holds the kernel's rows among `bnds[B] .. bnds[B + 1]`, in order; the ranges cover
/// `0 .. n`.
pub open spec fn kblks(bs: Seq<Blk>, bnds: Seq<int>, kern: Kern, n: int) -> bool {
    &&& bnds.len() == bs.len() + 1
    &&& bnds[0] == 0
    &&& bnds[bs.len() as int] == n
    &&& forall|B: int| 0 <= B < bs.len() ==> #[trigger] bnds[B] <= bnds[B + 1]
    &&& forall|B: int| #![trigger bs[B]] 0 <= B < bs.len() ==> kb_ok(bs[B], filt(kern, rng(bnds[B], bnds[B + 1])))
}

pub open spec fn kb_ok(b: Blk, s: Seq<u32>) -> bool {
    b matches Blk::C { cols, cnt } && cols@.len() == 1 && cols@[0]@ == s && cnt as int == s.len()
}

pub proof fn lemma_bnds_mono(bnds: Seq<int>, m: int, B1: int, B2: int)
    requires
        bnds.len() == m + 1,
        forall|B: int| 0 <= B < m ==> #[trigger] bnds[B] <= bnds[B + 1],
        0 <= B1 <= B2 <= m,
    ensures
        bnds[B1] <= bnds[B2],
    decreases B2 - B1,
{
    if B1 < B2 {
        lemma_bnds_mono(bnds, m, B1, B2 - 1);
        assert(bnds[B2 - 1] <= bnds[B2]);
    }
}

pub proof fn lemma_bnds_find(bnds: Seq<int>, m: int, g: int, B0: int) -> (B: int)
    requires
        bnds.len() == m + 1,
        forall|B: int| 0 <= B < m ==> #[trigger] bnds[B] <= bnds[B + 1],
        0 <= B0 <= m,
        bnds[B0] <= g < bnds[m],
    ensures
        B0 <= B < m,
        bnds[B] <= g < bnds[B + 1],
    decreases m - B0,
{
    if B0 == m {
        assert(false);
        B0
    } else if g < bnds[B0 + 1] {
        B0
    } else {
        lemma_bnds_find(bnds, m, g, B0 + 1)
    }
}

/// The kernel's rows of `0 .. n` as about `workers` blocks filled by scan tasks (`None`: a failed worker join, or a
/// LIKE row outside the fast path).
pub fn kern_blocks(kern: Kern, n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<Arc<Blk>>, Ghost<Seq<int>>)>)
    requires
        kern_wf(kern, n as nat),
        2 <= workers <= MAX_WORKERS,
        1 <= n < NULL_ID,
    ensures
        r matches Some((bs, bnds)) ==> kblks(bsv(bs@), bnds@, kern, n as int),
{
    let ghost kg = kern;
    let ghost src = rng(0, n as int);
    proof {
        lemma_rng_ids(n as int);
        assert(src_arc(None, n as nat) == src);
        assert(ids_below(src, n as nat));
    }
    let plan = range_plan(&kern, Ghost(n as nat));
    let ghost pg = plan;
    let seg: usize = n / workers + 1;
    let ka = Arc::new(kern);
    let pa = Arc::new(plan);
    let mut tasks: Vec<ScanTask> = Vec::new();
    let ghost mut bnds: Seq<int> = seq![0int];
    let mut lo: usize = 0;
    while lo < n && tasks.len() < workers
        invariant
            2 <= workers <= MAX_WORKERS,
            n < NULL_ID,
            seg >= 1,
            lo <= n,
            *ka == kg,
            *pa == pg,
            kern_wf(kg, n as nat),
            plan_ok(pg, kg, n as nat),
            src == rng(0, n as int),
            ids_below(src, n as nat),
            tasks@.len() <= workers,
            bnds.len() == tasks@.len() + 1,
            bnds[0] == 0,
            bnds[tasks@.len() as int] == lo,
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& tasks@[t].n == n
                &&& tasks@[t].list.is_none()
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] < bnds[t + 1]
            },
        decreases n - lo,
    {
        let hi: usize = if n - lo < seg { n } else { lo + seg };
        let out: Vec<u32> = crate::agent::support::zeroed_buffers::zero_u32_fresh(hi - lo);
        let task = ScanTask { kern: ka.clone(), plan: pa.clone(), n, list: None, lo, hi, out };
        proof {
            assert(src_arc(task.list, n as nat) == src);
            assert(task.pre());
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            bnds = bnds.push(hi as int);
            assert forall|t: int| 0 <= t < tasks@.len() implies {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& tasks@[t].n == n
                &&& tasks@[t].list.is_none()
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] < bnds[t + 1]
            } by {
                if t < t0.len() { assert(tasks@[t] == t0[t]); }
            }
        }
        lo = hi;
    }
    if lo < n {
        return None;
    }
    let ghost ts = tasks@;
    let nt = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs@;
    let mut outs = outs;
    let mut bs: Vec<Arc<Blk>> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while outs.len() > 0
        invariant
            nt == ts.len(),
            ov.len() == nt,
            i + outs@.len() == nt,
            outs@ == ov.subrange(i as int, nt as int),
            bs@.len() == i,
            bnds.len() == nt + 1,
            src == rng(0, n as int),
            forall|t: int| 0 <= t < nt ==> (#[trigger] ts[t]).post(ov[t]) && *ts[t].kern == kg && ts[t].n == n
                && ts[t].list.is_none() && ts[t].lo as int == bnds[t] && ts[t].hi as int == bnds[t + 1]
                && bnds[t] < bnds[t + 1] && ts[t].hi <= n,
            forall|B: int| #![trigger bs@[B]] 0 <= B < i ==> kb_ok(*bs@[B], filt(kg, rng(bnds[B], bnds[B + 1]))),
        decreases outs@.len(),
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[i as int]);
            assert(outs@ =~= ov.subrange(i + 1, nt as int));
        }
        let (v, c, ok) = o;
        if !ok {
            return None;
        }
        let mut v = v;
        v.truncate(c);
        proof {
            let t = ts[i as int];
            assert(t.post(ov[i as int]));
            lemma_rng_sub(n as int, t.lo as int, t.hi as int);
            assert(v@ == filt(kg, rng(bnds[i as int], bnds[i + 1])));
        }
        let ghost vv = v;
        let cnt = v.len();
        let mut cols: Vec<Vec<u32>> = Vec::with_capacity(1);
        cols.push(v);
        let ghost b0 = bs@;
        let b = Blk::C { cols, cnt };
        proof { assert(kb_ok(b, filt(kg, rng(bnds[i as int], bnds[i + 1])))); }
        bs.push(Arc::new(b));
        proof {
            assert forall|B: int| #![trigger bs@[B]] 0 <= B < i + 1 implies kb_ok(*bs@[B], filt(kg, rng(bnds[B], bnds[B + 1]))) by {
                if B < i {
                    assert(bs@[B] == b0[B]);
                }
            }
        }
        i = i + 1;
    }
    proof {
        let bv = bsv(bs@);
        assert(bnds[nt as int] == n) by {
            if nt == 0 {
            } else {
                assert(ts[nt - 1].hi as int == bnds[nt as int]);
            }
        }
        assert forall|B: int| #![trigger bv[B]] 0 <= B < bv.len() implies kb_ok(bv[B], filt(kg, rng(bnds[B], bnds[B + 1]))) by {
            assert(bv[B] == *bs@[B]);
        }
        assert forall|B: int| 0 <= B < bv.len() implies #[trigger] bnds[B] <= bnds[B + 1] by {
            assert(ts[B].post(ov[B]));
        }
    }
    Some((bs, Ghost(bnds)))
}

pub proof fn lemma_rng_facts(lo: int, hi: int)
    requires 0 <= lo <= hi < 0x1_0000_0000,
    ensures
        incr(rng(lo, hi)),
        forall|x: u32| #[trigger] rng(lo, hi).contains(x) <==> lo <= (x as int) < hi,
        forall|i: int| 0 <= i < hi - lo ==> #[trigger] rng(lo, hi)[i] as int == lo + i,
{
    let s = rng(lo, hi);
    assert forall|i: int| 0 <= i < hi - lo implies #[trigger] s[i] as int == lo + i by {}
    assert forall|x: u32| #[trigger] s.contains(x) <==> lo <= (x as int) < hi by {
        if lo <= (x as int) < hi {
            assert(s[x - lo] == x);
        }
    }
}

proof fn lemma_kpos(kern: Kern, bs: Seq<Blk>, bnds: Seq<int>, len: int, n: nat, x0: int, sl: Seq<usize>, B: int, R: int)
    requires
        kblks(bs, bnds, kern, len),
        bpos(bs, B, R),
        sl.len() == n, 0 <= x0 < n, sl[x0] == 0,
        len < NULL_ID,
    ensures
        bnds[B] <= bval(bs[B], 0, R) < bnds[B + 1],
        kv(kern, bval(bs[B], 0, R) as int) == Truth::True,
        btup(bs[B], sl, unit_set(n, x0), R) == single_tuple(n, x0, bval(bs[B], 0, R)),
        (bval(bs[B], 0, R) as int) < len,
{
    let s = rng(bnds[B], bnds[B + 1]);
    let o = filt(kern, s);
    assert(kb_ok(bs[B], o));
    lemma_filt_props(kern, s);
    lemma_bnds_mono(bnds, bs.len() as int, 0, B);
    lemma_bnds_mono(bnds, bs.len() as int, B + 1, bs.len() as int);
    lemma_rng_facts(bnds[B], bnds[B + 1]);
    let id = o[R];
    assert(bval(bs[B], 0, R) == id);
    assert(o.contains(id));
    assert(s.contains(id));
    assert(btup(bs[B], sl, unit_set(n, x0), R) =~= single_tuple(n, x0, id));
    lemma_bnds_mono(bnds, bs.len() as int, B + 1, bs.len() as int);
}

proof fn lemma_kdist(kern: Kern, bs: Seq<Blk>, bnds: Seq<int>, len: int, n: nat, x0: int, sl: Seq<usize>,
    B1: int, R1: int, B2: int, R2: int)
    requires
        kblks(bs, bnds, kern, len),
        bpos(bs, B1, R1), bpos(bs, B2, R2), B1 != B2 || R1 != R2,
        sl.len() == n, 0 <= x0 < n, sl[x0] == 0,
        len < NULL_ID,
    ensures
        bval(bs[B1], 0, R1) != bval(bs[B2], 0, R2),
{
    let m = bs.len() as int;
    lemma_kpos(kern, bs, bnds, len, n, x0, sl, B1, R1);
    lemma_kpos(kern, bs, bnds, len, n, x0, sl, B2, R2);
    let g1 = bval(bs[B1], 0, R1);
    let g2 = bval(bs[B2], 0, R2);
    if B1 < B2 {
        lemma_bnds_mono(bnds, m, B1 + 1, B2);
    } else if B2 < B1 {
        lemma_bnds_mono(bnds, m, B2 + 1, B1);
    } else {
        let s = rng(bnds[B1], bnds[B1 + 1]);
        let o = filt(kern, s);
        assert(kb_ok(bs[B1], o));
        lemma_bnds_mono(bnds, m, 0, B1);
        lemma_bnds_mono(bnds, m, B1 + 1, m);
        lemma_rng_facts(bnds[B1], bnds[B1 + 1]);
        lemma_filt_props(kern, s);
        assert(g1 == o[R1] && g2 == o[R2]);
        if R1 < R2 { assert(g1 < g2); } else { assert(g2 < g1); }
    }
}

proof fn lemma_kfind(kern: Kern, bs: Seq<Blk>, bnds: Seq<int>, len: int, g: u32) -> (p: (int, int))
    requires
        kblks(bs, bnds, kern, len),
        (g as int) < len,
        kv(kern, g as int) == Truth::True,
        len < NULL_ID,
    ensures
        bpos(bs, p.0, p.1),
        bval(bs[p.0], 0, p.1) == g,
{
    let m = bs.len() as int;
    let B = lemma_bnds_find(bnds, m, g as int, 0);
    let s = rng(bnds[B], bnds[B + 1]);
    let o = filt(kern, s);
    assert(kb_ok(bs[B], o));
    lemma_filt_props(kern, s);
    lemma_bnds_mono(bnds, m, 0, B);
    lemma_bnds_mono(bnds, m, B + 1, m);
    lemma_rng_facts(bnds[B], bnds[B + 1]);
    assert(s.contains(g));
    assert(o.contains(g));
    let R = choose|R: int| 0 <= R < o.len() && o[R] == g;
    (B, R)
}

pub proof fn lemma_kblk_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int,
    kern: Kern, bs: Seq<Blk>, bnds: Seq<int>, len: int, sl: Seq<usize>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= x0 < env.inputs@.len(),
        len == input_len(db, &env.inputs@[x0]),
        lazy_ok(db, env, pv, ms, x0, kern),
        kblks(bs, bnds, kern, len),
        sl.len() == env.inputs@.len(),
        sl[x0] == 0,
        len < NULL_ID,
    ensures
        chunks_exact(db, env, pv, ms, unit_set(env.inputs@.len(), x0), bs, sl, 1),
{
    let n = env.inputs@.len();
    let u = unit_set(n, x0);
    let m = bs.len() as int;
    assert(sl_ok(sl, u, 1));
    assert forall|B: int| 0 <= B < m implies #[trigger] blk_wf(bs[B], 1) by {
        assert(kb_ok(bs[B], filt(kern, rng(bnds[B], bnds[B + 1]))));
    }
    assert forall|B: int, R: int| bpos(bs, B, R) implies good(db, env, pv, ms, u, #[trigger] btup(bs[B], sl, u, R)) by {
        lemma_kpos(kern, bs, bnds, len, n, x0, sl, B, R);
        let id = bval(bs[B], 0, R);
        assert(cand_ok(db, env, pv, ms, x0, id));
    }
    assert forall|B1: int, R1: int, B2: int, R2: int| bpos(bs, B1, R1) && bpos(bs, B2, R2) && (B1 != B2 || R1 != R2) implies
        #[trigger] btup(bs[B1], sl, u, R1) != #[trigger] btup(bs[B2], sl, u, R2) by {
        lemma_kpos(kern, bs, bnds, len, n, x0, sl, B1, R1);
        lemma_kpos(kern, bs, bnds, len, n, x0, sl, B2, R2);
        lemma_kdist(kern, bs, bnds, len, n, x0, sl, B1, R1, B2, R2);
        let g1 = bval(bs[B1], 0, R1);
        let g2 = bval(bs[B2], 0, R2);
        assert(single_tuple(n, x0, g1)[x0] == g1);
        assert(single_tuple(n, x0, g2)[x0] == g2);
    }
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, u, t) implies
        exists|B: int, R: int| bpos(bs, B, R) && btup(bs[B], sl, u, R) == t by {
        lemma_good_shaped(db, env, pv, ms, u, t);
        assert(t =~= single_tuple(n, x0, t[x0]));
        assert(cand_ok(db, env, pv, ms, x0, t[x0]));
        lemma_cand_lt(db, env, pv, ms, x0, t[x0]);
        let g = t[x0];
        assert(kv(kern, g as int) == Truth::True);
        let (B, R) = lemma_kfind(kern, bs, bnds, len, g);
        lemma_kpos(kern, bs, bnds, len, n, x0, sl, B, R);
    }
}

/// The join of a FROM block whose first input `x0` has the deferred filter `kn`: its candidates as scan blocks, then
/// the join loop over blocks (`None`: the scan or the join failed).
pub fn kscan_join<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, subs: &Subs<'a>, Ghost(db): Ghost<Database>,
    Ghost(ms): Ghost<Seq<Seq<bool>>>, masks: &Vec<Vec<bool>>, cands: Vec<Vec<u32>>, full: &Vec<bool>, lazy: Vec<Option<Kern>>,
    eqs: &Vec<(usize, usize, usize, usize)>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, ests: &Vec<EqEst>,
    x0: usize, kn: Kern, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize, Vec<bool>)>)
    requires
        2 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        subs_ok(db, env, conjs@, subs),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        x0 < env.inputs@.len(),
        lazy_ok(db, env, conj_views(conjs@), ms, x0 as int, kn),
        cands@.len() == env.inputs@.len(),
        full@.len() == env.inputs@.len(),
        lazy@.len() == env.inputs@.len(),
        forall|k2: int| 0 <= k2 < env.inputs@.len() && k2 != x0 ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]),
        eqs@.len() == conjs@.len(),
        forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, conj_views(conjs@)[j2], eqs@[j2]),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
    ensures
        res matches Some(o) ==> o.2@.len() == env.inputs@.len() && crate::agent::joins::join_loop::all_set(o.2@)
            && list_exact(db, env, conj_views(conjs@), ms, o.2@, o.0@, o.1 as nat),
{
    let ghost pv = conj_views(conjs@);
    let n = env.inputs.len();
    let len0 = input_len_exec(env, x0, Ghost(db));
    proof { lemma_input_len_bound(db, env, x0 as int); }
    if len0 == 0 {
        return None;
    }
    // The first step fused into the scan (`scan_fused_join`): only joined pairs are written.
    let mut cands = cands;
    let mut lazy = lazy;
    let mut full = copy_bools(full);
    let kn = match crate::agent::joins::scan_fused_join::kd_first(env, conjs, Ghost(db), Ghost(ms), masks, &mut cands, &mut full, &mut lazy,
        eqs, mc, lens, scans, ests, x0, kn, len0, workers, dispatch) {
        Ok((bs2, sl2, jset2, tot)) => {
            let mut ids2: Vec<Vec<u32>> = Vec::with_capacity(n);
            let mut k2: usize = 0;
            while k2 < n
                invariant k2 <= n, ids2@.len() == k2,
                decreases n - k2,
            {
                ids2.push(Vec::new());
                k2 = k2 + 1;
            }
            return join_loop(env, conjs, subs, Ghost(db), Ghost(ms), masks, cands, &full, lazy, eqs, mc, lens, scans, ests, ids2,
                tot, jset2, bs2, sl2, 2, true, workers, dispatch);
        },
        Err(Some(kb)) => kb,
        Err(None) => { return None; },
    };
    let ghost kg = kn;
    let (bs0, bndg) = kern_blocks(kn, len0, workers, dispatch)?;
    let mut sl0: Vec<usize> = Vec::with_capacity(n);
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant k <= n, ids@.len() == k, sl0@.len() == k, forall|k2: int| 0 <= k2 < k ==> sl0@[k2] == 0usize,
        decreases n - k,
    {
        ids.push(Vec::new());
        sl0.push(0);
        k = k + 1;
    }
    let jset = unit_vec(n, x0);
    proof {
        lemma_kblk_exact(db, env, pv, ms, x0 as int, kg, bsv(bs0@), bndg@, len0 as int, sl0@);
        assert(jset@ == unit_set(n as nat, x0 as int));
        assert forall|k2: int| 0 <= k2 < n && !jset@[k2] implies
            input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
            assert(k2 != x0);
        }
    }
    join_loop(env, conjs, subs, Ghost(db), Ghost(ms), masks, cands, &full, lazy, eqs, mc, lens, scans, ests, ids, len0,
        jset, bs0, sl0, 1, true, workers, dispatch)
}

} // verus!
