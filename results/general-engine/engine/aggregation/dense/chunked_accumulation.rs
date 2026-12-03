//! Rounds of chunk tasks for `dense_group_by` groupings with many dense groups. The tuple list is cut into chunks of `rr` rows
//! (any number of chunks, `cb`); a round runs one task per chunk for up to `workers` chunks: a run list when the
//! chunk's group indices do not decrease (`RunTask`: no window, one entry per group present), else a window over the
//! chunk's own group span (`SpanTask`, then `AggTask`) when that span is narrow (`WIN_CELLS`). The rounds' exact
//! lists are chained on the calling thread in chunk order (`chain_add`: a chunk's first group may continue the
//! previous chunk's last one), so the result is the exact list of the whole tuple list whenever the chunks' groups
//! follow each other, as for a list stored or produced in key order. The memory of a round is bounded by its chunks.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::aggregation::dense::dense_group_by::{
    Shape, idv, CList, shape_wf, ids_ok, cl_ok, stack_len, MAX_RUN_ROWS, run_bufs, SpanTask, AggTask, cells_per,
    MAX_RANGE_CELLS, window_bufs, trunc_list, empty_list, cmp_exact, chain_add, CHUNK_ROWS
};
use crate::agent::aggregation::dense::columnar_accumulation::RunTask;
use crate::agent::aggregation::dense::radix_sort_pass::row_gidx;
use crate::agent::support::zeroed_buffers::{zero_i128, zero_i64, zero_u32, zero_usize};
use crate::agent::expressions::bounded_block_evaluation::BLK;

verus! {

/// Largest number of cells of one chunk's window.
pub const WIN_CELLS: usize = 0x40_0000;

/// Chunk boundaries over `n` rows: from 0 to `n`, not decreasing (chunk `q` is rows `bs[q] .. bs[q + 1]`).
pub open spec fn bounds_ok(bs: Seq<usize>, n: int) -> bool {
    &&& bs.len() >= 2
    &&& bs[0] == 0
    &&& bs[bs.len() - 1] == n
    &&& forall|q: int| 0 <= q < bs.len() - 1 ==> #[trigger] bs[q] <= bs[q + 1]
}

pub proof fn lemma_bounds_le(bs: Seq<usize>, n: int, q: int)
    requires bounds_ok(bs, n), 0 <= q < bs.len(),
    ensures 0 <= bs[q] <= n,
    decreases bs.len() - q,
{
    if q < bs.len() - 1 {
        lemma_bounds_le(bs, n, q + 1);
        assert(bs[q] <= bs[q + 1]);
    }
}

/// Boundaries of chunks of `rr` rows (the last one shorter).
pub fn uniform_bounds(n: usize, rr: usize) -> (bs: Vec<usize>)
    requires 1 <= rr,
    ensures bounds_ok(bs@, n as int),
{
    let mut bs: Vec<usize> = Vec::new();
    bs.push(0);
    let mut b: usize = 0;
    while b < n
        invariant
            1 <= rr,
            b <= n,
            bs@.len() >= 1,
            bs@[0] == 0,
            bs@[bs@.len() - 1] == b,
            forall|q: int| 0 <= q < bs@.len() - 1 ==> #[trigger] bs@[q] <= bs@[q + 1],
        decreases n - b,
    {
        let e = if n - b > rr { b + rr } else { n };
        let ghost b0 = bs@;
        bs.push(e);
        proof {
            assert forall|q: int| 0 <= q < bs@.len() - 1 implies #[trigger] bs@[q] <= bs@[q + 1] by {
                if q < b0.len() - 1 {
                    assert(bs@[q] == b0[q] && bs@[q + 1] == b0[q + 1]);
                }
            }
        }
        b = e;
    }
    if bs.len() < 2 {
        bs.push(n);
    }
    bs
}

pub open spec fn runs_ok(ts: Seq<RunTask>, s: Shape, iv: Seq<Seq<u32>>, q0: int, bs: Seq<usize>, x: int) -> bool {
    &&& ts.len() == x
    &&& forall|y: int| 0 <= y < x ==> {
        &&& (#[trigger] ts[y]).pre()
        &&& *ts[y].sh == s
        &&& idv((*ts[y].ids)@) == iv
        &&& ts[y].lo == bs[q0 + y]
        &&& ts[y].hi == bs[q0 + y + 1]
    }
}

/// The exact lists of chunks `q0 .. q1` (rows `bs[q0] .. bs[q1]`), one task per chunk (`None`: a chunk whose groups
/// neither increase nor fit a window, a row that cannot be accumulated, or an overflow).
fn round_lists(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, q0: usize, q1: usize, bs: &Vec<usize>, dispatch: &mut Dispatch)
    -> (r: Option<Vec<CList>>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        q0 < q1 < bs@.len(),
        q1 - q0 <= MAX_WORKERS,
        bounds_ok(bs@, sha.n as int),
    ensures
        r matches Some(v) ==> v@.len() == q1 - q0 && forall|x: int| 0 <= x < q1 - q0 ==>
            #[trigger] cl_ok(**sha, idv((**shared)@), bs@[q0 + x] as int, bs@[q0 + x + 1] as int, v@[x]),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let ghost ni = n as int;
    let ghost q0i = q0 as int;
    let nin = shared.len();
    let sl = stack_len(sh);
    let k = q1 - q0;
    let mut tasks: Vec<RunTask> = Vec::new();
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q0,
            q1 - q0 <= MAX_WORKERS,
            q1 < bs@.len(),
            bounds_ok(bs@, ni),
            q0i == q0 as int,
            n == s.n,
            ni == n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            nin == (**shared)@.len(),
            runs_ok(tasks@, s, iv, q0i, bs@, x as int),
        decreases k - x,
    {
        proof {
            lemma_bounds_le(bs@, ni, (q0 + x + 1) as int);
        }
        let lo = bs[q0 + x];
        let hi = bs[q0 + x + 1];
        if hi - lo > MAX_RUN_ROWS {
            return None;
        }
        let (pos, cnt, acc, nn) = run_bufs(sh, hi - lo);
        let task = RunTask { sh: sha.clone(), ids: shared.clone(), lo, hi, tup: zero_u32(nin), gix: zero_usize(BLK),
            st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), pos, cnt, acc, nn };
        proof {
            assert(task.pre());
        }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies {
                &&& (#[trigger] tasks@[y]).pre()
                &&& *tasks@[y].sh == s
                &&& idv((*tasks@[y].ids)@) == iv
                &&& tasks@[y].lo == (bs@[q0i + y] as int)
                &&& tasks@[y].hi == (bs@[q0i + y + 1] as int)
            } by {
                if y < x {
                    assert(tasks@[y] == t0[y]);
                }
            }
        }
        x = x + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => {
            return None;
        },
    };
    let ghost o0 = outs@;
    // the chunks whose groups decrease: their group spans
    let mut fail: Vec<usize> = Vec::new();
    let mut stasks: Vec<SpanTask> = Vec::new();
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q0,
            q1 - q0 <= MAX_WORKERS,
            q1 < bs@.len(),
            bounds_ok(bs@, ni),
            q0i == q0 as int,
            n == s.n,
            ni == n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            outs@ == o0,
            o0.len() == k,
            fail@.len() == stasks@.len(),
            fail@.len() <= x,
            forall|i: int| 0 <= i < fail@.len() ==> (#[trigger] fail@[i]) < x && !o0[fail@[i] as int].5,
            forall|i: int, j: int| 0 <= i < j < fail@.len() ==> fail@[i] < fail@[j],
            forall|y: int| 0 <= y < x && !o0[y].5 ==> exists|i: int| 0 <= i < fail@.len() && #[trigger] fail@[i] == y,
            forall|i: int| 0 <= i < stasks@.len() ==> {
                &&& (#[trigger] stasks@[i]).pre()
                &&& *stasks@[i].sh == s
                &&& stasks@[i].lo == (bs@[q0i + fail@[i]] as int)
                &&& stasks@[i].hi == (bs@[q0i + fail@[i] + 1] as int)
            },
        decreases k - x,
    {
        if !outs[x].5 {
            proof {
                lemma_bounds_le(bs@, ni, (q0 + x + 1) as int);
            }
            let lo = bs[q0 + x];
            let hi = bs[q0 + x + 1];
            let ghost (f0, s0) = (fail@, stasks@);
            fail.push(x);
            stasks.push(SpanTask { sh: sha.clone(), ids: shared.clone(), lo, hi, gix: zero_usize(BLK) });
            proof {
                assert forall|i: int| 0 <= i < stasks@.len() implies {
                    &&& (#[trigger] stasks@[i]).pre()
                    &&& *stasks@[i].sh == s
                    &&& stasks@[i].lo == (bs@[q0i + fail@[i]] as int)
                    &&& stasks@[i].hi == (bs@[q0i + fail@[i] + 1] as int)
                } by {
                    if i < s0.len() {
                        assert(stasks@[i] == s0[i] && fail@[i] == f0[i]);
                    }
                }
                assert forall|y: int| 0 <= y < x + 1 && !o0[y].5 implies exists|i: int| 0 <= i < fail@.len() && #[trigger] fail@[i] == y by {
                    if y < x {
                        let i = choose|i: int| 0 <= i < f0.len() && #[trigger] f0[i] == y;
                        assert(fail@[i] == y);
                    } else {
                        assert(fail@[f0.len() as int] == y);
                    }
                }
            }
        }
        x = x + 1;
    }
    let nf = fail.len();
    let mut wouts: Vec<(Vec<usize>, Vec<i64>, Vec<i128>, Vec<i64>, usize, bool)> = Vec::new();
    let ghost mut wts: Seq<AggTask> = Seq::empty();
    if nf > 0 {
        let ghost sts = stasks@;
        let spans = match fork_join(dispatch, stasks) {
            Ok(o) => o,
            Err(_) => {
                return None;
            },
        };
        let cp = cells_per(sh);
        let wcap = WIN_CELLS / cp;
        let mut atasks: Vec<AggTask> = Vec::new();
        let mut i: usize = 0;
        while i < nf
            invariant
                i <= nf,
                nf == fail@.len(),
                nf <= k,
                k <= MAX_WORKERS,
                k == q1 - q0,
                q1 < bs@.len(),
                bounds_ok(bs@, ni),
                q0i == q0 as int,
                forall|j: int| 0 <= j < nf ==> (#[trigger] fail@[j]) < k,
                spans@.len() == nf,
                sts.len() == nf,
                forall|j: int| 0 <= j < nf ==> (#[trigger] sts[j]).post(spans@[j]) && *sts[j].sh == s
                    && sts[j].lo == (bs@[q0i + fail@[j]] as int) && sts[j].hi == (bs@[q0i + fail@[j] + 1] as int),
                cp as int == 1 + s.na + if s.vc { s.na as int } else { 0 },
                cp >= 1,
                wcap == WIN_CELLS / cp,
                n == s.n,
                ni == n as int,
                **sha == s,
                *sh == s,
                shape_wf(s),
                iv == idv((**shared)@),
                ids_ok(iv, ni),
                nin == (**shared)@.len(),
                atasks@.len() == i,
                forall|j: int| 0 <= j < i ==> {
                    &&& (#[trigger] atasks@[j]).pre()
                    &&& *atasks@[j].sh == s
                    &&& idv((*atasks@[j].ids)@) == iv
                    &&& atasks@[j].lo == (bs@[q0i + fail@[j]] as int)
                    &&& atasks@[j].hi == (bs@[q0i + fail@[j] + 1] as int)
                },
            decreases nf - i,
        {
            let (a, b, ok) = spans[i];
            proof {
                assert(sts[i as int].post(spans@[i as int]));
            }
            if !ok {
                return None;
            }
            let w = b - a + 1;
            if w > wcap {
                return None;
            }
            proof {
                assert(w * cp <= wcap * cp) by (nonlinear_arith) requires w <= wcap, cp >= 0;
                assert(wcap * cp <= WIN_CELLS) by (nonlinear_arith) requires wcap == WIN_CELLS as int / cp as int, cp >= 1;
                assert(w * cp <= MAX_RANGE_CELLS);
            }
            let (cnt, acc, nn, pos, ccnt, cacc, cnn) = window_bufs(sh, w);
            let fx = fail[i];
            proof {
                lemma_bounds_le(bs@, ni, (q0 + fx + 1) as int);
            }
            let lo = bs[q0 + fx];
            let hi = bs[q0 + fx + 1];
            let task = AggTask { sh: sha.clone(), ids: shared.clone(), lo, hi, gb: a, w, tup: zero_u32(nin),
                gix: zero_usize(BLK), st: zero_usize(BLK), stk: zero_i64(sl), vals: zero_i128(BLK), cnt, acc, nn, pos, ccnt,
                cacc, cnn };
            proof {
                assert(task.pre());
            }
            let ghost a0 = atasks@;
            atasks.push(task);
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies {
                    &&& (#[trigger] atasks@[j]).pre()
                    &&& *atasks@[j].sh == s
                    &&& idv((*atasks@[j].ids)@) == iv
                    &&& atasks@[j].lo == (bs@[q0i + fail@[j]] as int)
                    &&& atasks@[j].hi == (bs@[q0i + fail@[j] + 1] as int)
                } by {
                    if j < i {
                        assert(atasks@[j] == a0[j]);
                    }
                }
            }
            i = i + 1;
        }
        proof {
            wts = atasks@;
        }
        wouts = match fork_join(dispatch, atasks) {
            Ok(o) => o,
            Err(_) => {
                return None;
            },
        };
    }
    let ghost w0 = wouts@;
    let mut outs = outs;
    let mut res: Vec<CList> = Vec::new();
    let mut i: usize = 0;
    let mut x: usize = 0;
    while x < k
        invariant
            x <= k,
            k == q1 - q0,
            q1 < bs@.len(),
            bounds_ok(bs@, ni),
            q0i == q0 as int,
            n == s.n,
            ni == n as int,
            *sh == s,
            shape_wf(s),
            o0.len() == k,
            ts.len() == k,
            runs_ok(ts, s, iv, q0i, bs@, k as int),
            forall|y: int| 0 <= y < k ==> (#[trigger] ts[y]).post(o0[y]),
            outs@ == o0.subrange(x as int, k as int),
            nf == fail@.len(),
            forall|j: int| 0 <= j < nf ==> (#[trigger] fail@[j]) < k && !o0[fail@[j] as int].5,
            forall|j1: int, j2: int| 0 <= j1 < j2 < nf ==> fail@[j1] < fail@[j2],
            forall|y: int| 0 <= y < k && !o0[y].5 ==> exists|j: int| 0 <= j < nf && #[trigger] fail@[j] == y,
            nf > 0 ==> w0.len() == nf && wts.len() == nf,
            nf > 0 ==> forall|j: int| 0 <= j < nf ==> (#[trigger] wts[j]).post(w0[j]) && *wts[j].sh == s
                && idv((*wts[j].ids)@) == iv && wts[j].lo == (bs@[q0i + fail@[j]] as int) && wts[j].hi == (bs@[q0i + fail@[j] + 1] as int),
            i <= nf,
            nf > 0 ==> wouts@ == w0.subrange(i as int, nf as int),
            forall|j: int| 0 <= j < i ==> (#[trigger] fail@[j]) < x,
            forall|j: int| i <= j < nf ==> (#[trigger] fail@[j]) >= x,
            res@.len() == x,
            forall|y: int| 0 <= y < x ==> #[trigger] cl_ok(s, iv, (bs@[q0i + y] as int), (bs@[q0i + y + 1] as int), res@[y]),
        decreases k - x,
    {
        let o = outs.remove(0);
        proof {
            assert(o == o0[x as int]);
            assert(ts[x as int].post(o0[x as int]));
            lemma_bounds_le(bs@, ni, (q0 + x + 1) as int);
        }
        let ghost lo = (bs@[q0i + x] as int);
        let ghost hi = (bs@[q0i + x + 1] as int);
        let (p, c, a, v, m, ok) = o;
        let l = if ok {
            trunc_list(sh, p, c, a, v, m, Ghost(iv), Ghost(lo), Ghost(hi))
        } else {
            proof {
                let j = choose|j: int| 0 <= j < nf && #[trigger] fail@[j] == x;
                if j > i {
                    assert(fail@[i as int] < fail@[j]);
                }
                if j < i {
                    assert(fail@[j] < x);
                }
                assert(j == i);
                assert(nf > 0);
            }
            if wouts.len() == 0 {
                return None;
            }
            let wo = wouts.remove(0);
            proof {
                assert(wo == w0[i as int]);
                assert(wts[i as int].post(w0[i as int]));
                assert(fail@[i as int] == x);
            }
            let (p2, c2, a2, v2, m2, ok2) = wo;
            if !ok2 {
                return None;
            }
            let l2 = trunc_list(sh, p2, c2, a2, v2, m2, Ghost(iv), Ghost(lo), Ghost(hi));
            i = i + 1;
            l2
        };
        let ghost r0 = res@;
        res.push(l);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] cl_ok(s, iv, (bs@[q0i + y] as int), (bs@[q0i + y + 1] as int), res@[y]) by {
                if y < x {
                    assert(res@[y] == r0[y]);
                }
            }
            assert forall|j: int| i <= j < nf implies (#[trigger] fail@[j]) >= x + 1 by {
                if fail@[j] == x {
                    // the failed chunk x was consumed at index i - 1
                    assert(!o0[x as int].5);
                    assert(false);
                }
            }
        }
        x = x + 1;
    }
    Some(res)
}

/// Most groups reserved for up front by `chunk_groups_b`.
pub const GROUP_ROOM: usize = 0x0400_0000;

/// The exact list of all rows by rounds of chunk tasks over the chunks `bs` (`None`: chunks whose groups do not
/// follow each other, a chunk whose groups neither increase nor fit a window, a row that cannot be accumulated, or
/// an overflow).
#[verifier::spinoff_prover]
pub fn chunk_groups_b(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, bs: &Vec<usize>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Option<CList>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        bounds_ok(bs@, sha.n as int),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(l) ==> cl_ok(**sha, idv((**shared)@), 0, sha.n as int, l),
{
    let sh: &Shape = &**sha;
    let ghost s = *sh;
    let ghost iv = idv((**shared)@);
    let n = sh.n;
    let ghost ni = n as int;
    let nc = bs.len() - 1;
    let e = empty_list(sh, Ghost(iv), Ghost(0));
    let CList { pos: mut mp, cnt: mut mc, acc: mut ma, nn: mut mn } = e;
    // room for the groups up front (at most one per tuple): the rounds' lists append without regrowing
    let room: usize = if n < GROUP_ROOM { n } else { GROUP_ROOM };
    mp.reserve(room);
    mc.reserve(room);
    match room.checked_mul(sh.na) {
        Some(t) => {
            ma.reserve(t);
            if sh.vc {
                mn.reserve(t);
            }
        },
        None => {},
    }
    let mut q: usize = 0;
    while q < nc
        invariant
            q <= nc,
            nc == bs@.len() - 1,
            bounds_ok(bs@, ni),
            1 <= workers <= MAX_WORKERS,
            n == s.n,
            ni == n as int,
            **sha == s,
            *sh == s,
            shape_wf(s),
            iv == idv((**shared)@),
            ids_ok(iv, ni),
            cmp_exact(s, iv, 0, bs@[q as int] as int, mp@, mc@, ma@, mn@),
        decreases nc - q,
    {
        let q1 = if nc - q > workers { q + workers } else { nc };
        let lists = match round_lists(sha, shared, q, q1, bs, dispatch) {
            Some(v) => v,
            None => {
                return None;
            },
        };
        let mut lists = lists;
        let ghost l0 = lists@;
        let k = q1 - q;
        let mut x: usize = 0;
        while x < k
            invariant
                x <= k,
                k == q1 - q,
                q1 <= nc,
                nc == bs@.len() - 1,
                bounds_ok(bs@, ni),
                n == s.n,
                ni == n as int,
                *sh == s,
                shape_wf(s),
                l0.len() == k,
                lists@ == l0.subrange(x as int, k as int),
                forall|y: int| 0 <= y < k ==> #[trigger] cl_ok(s, iv, bs@[q + y] as int, bs@[q + y + 1] as int, l0[y]),
                cmp_exact(s, iv, 0, bs@[q + x] as int, mp@, mc@, ma@, mn@),
            decreases k - x,
        {
            let l = lists.remove(0);
            proof {
                assert(l == l0[x as int]);
                assert(cl_ok(s, iv, bs@[q + x] as int, bs@[q + x + 1] as int, l0[x as int]));
                assert(bs@[q + x] <= bs@[q + x + 1]);
            }
            if !chain_add(sh, &mut mp, &mut mc, &mut ma, &mut mn, l, Ghost(iv), Ghost(bs@[q + x] as int),
                Ghost(bs@[q + x + 1] as int)) {
                return None;
            }
            x = x + 1;
        }
        q = q1;
    }
    Some(CList { pos: mp, cnt: mc, acc: ma, nn: mn })
}

/// Rows per chunk: about four chunks per worker, at least `CHUNK_ROWS`.
pub fn chunk_rows(n: usize, workers: usize) -> (rr: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures rr >= 1,
{
    let rr = n / (4 * workers);
    if rr < CHUNK_ROWS { CHUNK_ROWS } else { rr }
}

/// `chunk_groups_b` over chunks of `chunk_rows` rows.
pub fn chunk_groups(sha: &Arc<Shape>, shared: &Arc<Vec<Vec<u32>>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<CList>)
    requires
        shape_wf(**sha),
        ids_ok(idv((**shared)@), sha.n as int),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(l) ==> cl_ok(**sha, idv((**shared)@), 0, sha.n as int, l),
{
    let rr = chunk_rows(sha.n, workers);
    let bs = uniform_bounds(sha.n, rr);
    chunk_groups_b(sha, shared, &bs, workers, dispatch)
}

/// A sampled test that `chunk_groups` must fail on the list (a performance hint only): the first rows of its chunks
/// with decreasing groups (the chunks' lists cannot be chained), or without a group.
pub fn runs_doomed(sh: &Shape, ids: &Vec<Vec<u32>>, workers: usize) -> (d: bool)
    requires shape_wf(*sh), ids_ok(idv(ids@), sh.n as int), 1 <= workers <= MAX_WORKERS,
{
    let n = sh.n;
    let rr = chunk_rows(n, workers);
    let mut prev: usize = 0;
    let mut r: usize = 0;
    while r < n
        invariant shape_wf(*sh), ids_ok(idv(ids@), sh.n as int), n == sh.n, rr >= 1,
        decreases n - r,
    {
        match row_gidx(sh, ids, r, Ghost(n as int)) {
            Some(g) => {
                if g < prev {
                    return true;
                }
                prev = g;
            },
            None => {
                return true;
            },
        }
        if n - r <= rr {
            break;
        }
        r = r + rr;
    }
    false
}

/// A sampled test that the windows of `nt` tasks of `size` rows over the list must exceed `MAX_RANGE_CELLS` cells
/// (`cp` per group; a performance hint only): the sampled group spans alone are too wide, or a sampled row has no
/// group.
pub fn spans_doomed(sh: &Shape, ids: &Vec<Vec<u32>>, nt: usize, size: usize, cp: usize) -> (d: bool)
    requires shape_wf(*sh), ids_ok(idv(ids@), sh.n as int), 1 <= cp,
{
    let n = sh.n;
    let step0 = size / 32;
    let step = if step0 == 0 { 1 } else { step0 };
    let mut total: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant shape_wf(*sh), ids_ok(idv(ids@), sh.n as int), n == sh.n, step >= 1, 1 <= cp,
        decreases nt - q,
    {
        let lo = match q.checked_mul(size) {
            Some(x) => x,
            None => {
                return false;
            },
        };
        if lo >= n {
            return false;
        }
        let hi0 = if q + 1 == nt { n } else { if size < n - lo { lo + size } else { n } };
        let hi = if hi0 > n { n } else { hi0 };
        let mut a: usize = usize::MAX;
        let mut b: usize = 0;
        let mut r: usize = lo;
        while r < hi
            invariant shape_wf(*sh), ids_ok(idv(ids@), sh.n as int), n == sh.n, hi <= n, step >= 1,
            decreases hi - r,
        {
            match row_gidx(sh, ids, r, Ghost(n as int)) {
                Some(g) => {
                    if g < a {
                        a = g;
                    }
                    if g > b {
                        b = g;
                    }
                },
                None => {
                    return true;
                },
            }
            if hi - r <= step {
                break;
            }
            r = r + step;
        }
        if a <= b {
            let w0 = b - a;
            if w0 >= MAX_RANGE_CELLS / cp {
                return true;
            }
            let w = w0 + 1;
            proof {
                assert(w * cp <= MAX_RANGE_CELLS) by (nonlinear_arith) requires w <= MAX_RANGE_CELLS as int / cp as int, cp >= 1;
            }
            let c = w * cp;
            if total > MAX_RANGE_CELLS - c {
                return true;
            }
            total = total + c;
        }
        q = q + 1;
    }
    false
}

} // verus!
