//! Whether the keys of sorted segments are grouped (no key in two segments), by a merge that runs in parallel.
//!
//! Task `t` of `nt` owns the keys of `[xs[t], xs[t + 1])` (no lower bound for the first task, no upper bound for the
//! last): it cuts each segment by bisection to the rows of those keys (`cut_at`) and merges these sub-segments
//! (`mg2`): the sub-segment of the smallest current key consumes, by a gallop from its current row, its rows below the
//! smallest current key of the others. A finished merge shows that no key of the interval lies in two segments
//! (`kdisj`). The intervals cover every key whatever the splitter keys `xs` are (`lemma_cover`), so when every task
//! finishes the keys are grouped (`lemma_tasks_grouped`). Each task stops after a bound on its key comparisons
//! (segments that interleave so finely that the general path is cheaper).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::stores::StoresView;
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::runs::*;

verus! {

/// Row `i` lies in segment `q` of the bounds `bs`.
pub open spec fn inseg(bs: Seq<usize>, q: int, i: int) -> bool { bs[q] <= i < bs[q + 1] }

/// The key `v` lies in the interval of the bounds (`hlo`, `xlo`) and (`hhi`, `xhi`).
pub open spec fn inkey(hlo: bool, xlo: i64, hhi: bool, xhi: i64, v: i64) -> bool { (hlo ==> xlo <= v) && (hhi ==> v < xhi) }

/// No key of the interval lies in two segments.
pub open spec fn kdisj(sv: StoresView, bs: Seq<usize>, hlo: bool, xlo: i64, hhi: bool, xhi: i64) -> bool {
    forall|q: int, r: int, i: int, j: int| 0 <= q < bs.len() - 1 && 0 <= r < bs.len() - 1 && q != r
        && #[trigger] inseg(bs, q, i) && #[trigger] inseg(bs, r, j) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
        ==> lk(sv)[i] != lk(sv)[j]
}

/// Task `t` of `nt` with the splitter keys `xs` (`xs[0]` and `xs[nt]` are not used).
pub open spec fn tkdisj(sv: StoresView, bs: Seq<usize>, xs: Seq<i64>, nt: int, t: int) -> bool {
    kdisj(sv, bs, t > 0, xs[t], t + 1 < nt, xs[t + 1])
}

/// The last task whose lower bound is at most `v`: its interval holds `v`.
pub proof fn lemma_cover(xs: Seq<i64>, nt: int, v: i64, t: int) -> (u: int)
    requires 0 <= t < nt, xs.len() == nt + 1, t + 1 < nt ==> v < xs[t + 1],
    ensures 0 <= u < nt, inkey(u > 0, xs[u], u + 1 < nt, xs[u + 1], v),
    decreases t,
{
    if t == 0 || xs[t] <= v { t } else { lemma_cover(xs, nt, v, t - 1) }
}

/// Every task finished on sorted segments: the keys are grouped.
pub proof fn lemma_tasks_grouped(sv: StoresView, bs: Seq<usize>, xs: Seq<i64>, nt: int)
    requires bounds_cover(sv, bs), 1 <= nt, xs.len() == nt + 1, forall|t: int| 0 <= t < nt ==> #[trigger] tkdisj(sv, bs, xs, nt, t),
    ensures grouped(sv),
{
    let h = bs.len() - 1;
    assert forall|i: int, j: int, k: int| 0 <= i < j < k < n_l(sv) implies #[trigger] mid_eq(sv, i, j, k) by {
        if lk(sv)[i] == lk(sv)[k] {
            let q1 = lemma_seg_of(bs, i, h);
            let q3 = lemma_seg_of(bs, k, h);
            if q1 == q3 {
                lemma_seg_pairs(sv, bs, q1);
                lemma_pairs_mono(sv, bs[q1] as int, bs[q1 + 1] as int, i, j);
                lemma_pairs_mono(sv, bs[q1] as int, bs[q1 + 1] as int, j, k);
            } else {
                let u = lemma_cover(xs, nt, lk(sv)[i], nt - 1);
                assert(tkdisj(sv, bs, xs, nt, u));
                assert(inseg(bs, q1, i) && inseg(bs, q3, k));
            }
        }
    }
}

/// Row `i` of sub-segment `q` is consumed (`pos[q]`: its first unconsumed row).
pub open spec fn cons2(bg: Seq<usize>, pos: Seq<usize>, q: int, i: int) -> bool { bg[q] <= i < pos[q] }

/// Row `j` of sub-segment `r` is not yet consumed.
pub open spec fn uncons2(en: Seq<usize>, pos: Seq<usize>, r: int, j: int) -> bool { pos[r] <= j < en[r] }

/// The sub-segments `[bg[q], en[q])` are sorted row ranges.
pub open spec fn subs_ok(sv: StoresView, bg: Seq<usize>, en: Seq<usize>) -> bool {
    &&& bg.len() == en.len()
    &&& forall|q: int| 0 <= q < bg.len() ==> #[trigger] bg[q] <= en[q] <= n_l(sv) && pairs_ok(sv, bg[q] as int, en[q] as int)
}

/// The state of a merge of the sub-segments: the consumed keys of a sub-segment lie below the unconsumed keys of
/// every other one, and consumed keys of different sub-segments differ.
pub open spec fn mg2(sv: StoresView, bg: Seq<usize>, en: Seq<usize>, pos: Seq<usize>) -> bool {
    &&& pos.len() == bg.len()
    &&& forall|q: int| 0 <= q < pos.len() ==> bg[q] <= #[trigger] pos[q] <= en[q]
    &&& forall|q: int, r: int, i: int, j: int| 0 <= q < pos.len() && 0 <= r < pos.len() && q != r
            && #[trigger] cons2(bg, pos, q, i) && #[trigger] uncons2(en, pos, r, j) ==> lk(sv)[i] < lk(sv)[j]
    &&& forall|q: int, r: int, i: int, j: int| 0 <= q < pos.len() && 0 <= r < pos.len() && q != r
            && #[trigger] cons2(bg, pos, q, i) && #[trigger] cons2(bg, pos, r, j) ==> lk(sv)[i] != lk(sv)[j]
}

/// One merge step: sub-segment `a`'s rows `[pos[a], e)` hold keys below `y`, and every unconsumed key of another
/// sub-segment is at least `y` (or every other one is consumed: `!hy`).
pub proof fn lemma_mg2_step(sv: StoresView, bg: Seq<usize>, en: Seq<usize>, pos: Seq<usize>, a: int, e: int, y: i64, hy: bool)
    requires
        subs_ok(sv, bg, en), mg2(sv, bg, en, pos), 0 <= a < pos.len(), pos[a] <= e <= en[a],
        forall|i: int| pos[a] <= i < e ==> (hy ==> #[trigger] lk(sv)[i] < y),
        forall|r: int, j: int| 0 <= r < pos.len() && r != a && #[trigger] uncons2(en, pos, r, j) ==> hy && y <= lk(sv)[j],
    ensures mg2(sv, bg, en, pos.update(a, e as usize)),
{
    let p2 = pos.update(a, e as usize);
    assert forall|q: int| 0 <= q < p2.len() implies bg[q] <= #[trigger] p2[q] <= en[q] by {
        assert(bg[q] <= pos[q] <= en[q]);
    }
    assert forall|q: int, r: int, i: int, j: int| 0 <= q < p2.len() && 0 <= r < p2.len() && q != r
        && #[trigger] cons2(bg, p2, q, i) && #[trigger] uncons2(en, p2, r, j) implies lk(sv)[i] < lk(sv)[j] by {
        if q == a {
            assert(uncons2(en, pos, r, j));
            if i < pos[a] {
                assert(cons2(bg, pos, q, i));
            }
        } else {
            assert(cons2(bg, pos, q, i));
            assert(uncons2(en, pos, r, j));
        }
    }
    assert forall|q: int, r: int, i: int, j: int| 0 <= q < p2.len() && 0 <= r < p2.len() && q != r
        && #[trigger] cons2(bg, p2, q, i) && #[trigger] cons2(bg, p2, r, j) implies lk(sv)[i] != lk(sv)[j] by {
        if q == a && i >= pos[a] {
            assert(cons2(bg, pos, r, j));
            assert(uncons2(en, pos, q, i));
        } else if r == a && j >= pos[a] {
            assert(cons2(bg, pos, q, i));
            assert(uncons2(en, pos, r, j));
        } else {
            assert(cons2(bg, pos, q, i));
            assert(cons2(bg, pos, r, j));
        }
    }
}

/// The first row of `[lo, hi)` (keys in order) whose key is at least `y`: the rows before it have smaller keys, the
/// rows from it on have keys at least `y`.
fn cut_at(c: &Cols, lo: usize, hi: usize, y: i64, Ghost(sv): Ghost<StoresView>) -> (e: usize)
    requires cols_ok(*c, sv), lo <= hi <= c.nl, pairs_ok(sv, lo as int, hi as int),
    ensures
        lo <= e <= hi, forall|i: int| lo <= i < e ==> #[trigger] lk(sv)[i] < y,
        forall|i: int| e <= i < hi ==> #[trigger] lk(sv)[i] >= y,
{
    let mut a: usize = lo;
    let mut b: usize = hi;
    while a < b
        invariant cols_ok(*c, sv), lo <= a <= b <= hi, hi <= c.nl, a == lo || lk(sv)[a - 1] < y, b == hi || lk(sv)[b as int] >= y,
        decreases b - a,
    {
        let mid = a + (b - a) / 2;
        if c.lk[mid] < y {
            a = mid + 1;
        } else {
            b = mid;
        }
    }
    proof {
        assert forall|i: int| lo <= i < a implies #[trigger] lk(sv)[i] < y by {
            lemma_pairs_mono(sv, lo as int, hi as int, i, a - 1);
        }
        assert forall|i: int| a <= i < hi implies #[trigger] lk(sv)[i] >= y by {
            lemma_pairs_mono(sv, lo as int, hi as int, a as int, i);
        }
    }
    a
}

/// `cut_at`'s first half from the start of `[lo, hi)`: probes at distances 1, 2, 4, ... from `lo` bound the
/// bisection, so the cost grows with the log of the rows consumed, and the probes stay near `lo`. Also returns about
/// the number of key comparisons (at least 1).
fn gallop_at_least(c: &Cols, lo: usize, hi: usize, y: i64, Ghost(sv): Ghost<StoresView>) -> (r: (usize, usize))
    requires cols_ok(*c, sv), lo <= hi <= c.nl, pairs_ok(sv, lo as int, hi as int),
    ensures lo <= r.0 <= hi, forall|i: int| lo <= i < r.0 ==> #[trigger] lk(sv)[i] < y, r.1 >= 1,
{
    let mut a: usize = lo;
    let mut b: usize = hi;
    let mut step: usize = 1;
    let mut cmp: usize = 1;
    while step < b - a
        invariant
            cols_ok(*c, sv), lo <= a <= b, b <= hi, hi <= c.nl, pairs_ok(sv, lo as int, hi as int), 1 <= step <= 0x4000_0000,
            1 <= cmp <= 0xFFFF_FFFF,
            forall|i: int| lo <= i < a ==> #[trigger] lk(sv)[i] < y,
        decreases b - a,
    {
        let t = a + step - 1;
        if cmp < 0xFFFF_FFFF { cmp = cmp + 1; }
        if c.lk[t] < y {
            proof {
                assert forall|i: int| lo <= i < t + 1 implies #[trigger] lk(sv)[i] < y by {
                    if i >= a { lemma_pairs_mono(sv, lo as int, hi as int, i, t as int); }
                }
            }
            a = t + 1;
            if step < 0x2000_0000 { step = step * 2; }
        } else {
            // the first key at least `y` lies in `[a, t]`
            b = t;
        }
    }
    proof { assert(pairs_ok(sv, a as int, b as int)); }
    let e0 = cut_at(c, a, b, y, Ghost(sv));
    proof {
        assert forall|i: int| lo <= i < e0 implies #[trigger] lk(sv)[i] < y by {
            if i >= a { assert(lk(sv)[i] < y); }
        }
    }
    // the bisection takes about as many comparisons as the probes
    let n = if cmp < 0x7FFF_FFFF { cmp * 2 } else { cmp };
    (e0, n)
}

/// The merge of the keys `[xlo, xhi)` (bounds when `hlo`, `hhi`) of the sorted segments `bs`, within `budget` key
/// comparisons: `true` when it finished (`kdisj`).
pub struct MergeTask {
    pub c: Cols,
    pub bs: Arc<Vec<usize>>,
    pub hlo: bool,
    pub xlo: i64,
    pub hhi: bool,
    pub xhi: i64,
    pub budget: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for MergeTask {
    type Output = bool;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& bounds_cover(self.sv@, self.bs@)
    }

    open spec fn post(&self, out: bool) -> bool {
        out ==> kdisj(self.sv@, self.bs@, self.hlo, self.xlo, self.hhi, self.xhi)
    }

    fn declared_rows(&self) -> (u64, u64) { (0, self.c.nl as u64) }

    fn run(self) -> (out: bool) {
        let ghost sv = self.sv@;
        let c = self.c;
        let (hlo, xlo, hhi, xhi, budget) = (self.hlo, self.xlo, self.hhi, self.xhi, self.budget);
        let bv: &Vec<usize> = &*self.bs;
        let k = bv.len() - 1;
        // the sub-segments: the rows of each segment whose keys lie in the interval (and, when the interval is empty,
        // an empty range)
        let mut bg: Vec<usize> = Vec::new();
        let mut en: Vec<usize> = Vec::new();
        let mut q: usize = 0;
        while q < k
            invariant
                cols_ok(c, sv), bounds_cover(sv, bv@), k == bv@.len() - 1, q <= k, bg@.len() == q, en@.len() == q, bv@ == self.bs@, sv == self.sv@, hlo == self.hlo, xlo == self.xlo, hhi == self.hhi, xhi == self.xhi,
                subs_ok(sv, bg@, en@),
                forall|r: int| 0 <= r < q ==> bv@[r] <= #[trigger] bg@[r] <= bv@[r + 1],
                forall|r: int, i: int| 0 <= r < q && #[trigger] inseg(bv@, r, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                    ==> bg@[r] <= i < en@[r],
            decreases k - q,
        {
            let lo = bv[q];
            let hi = bv[q + 1];
            proof {
                lemma_seg_pairs(sv, bv@, q as int);
                assert(bv@[q as int] < bv@[q + 1]);
                assert(hi <= c.nl) by { if q + 1 < k { assert(bv@[q + 1] < bv@[k as int]); } }
            }
            let b0 = if hlo { cut_at(&c, lo, hi, xlo, Ghost(sv)) } else { lo };
            let e1 = if hhi { cut_at(&c, lo, hi, xhi, Ghost(sv)) } else { hi };
            let e0 = if e1 < b0 { b0 } else { e1 };
            proof {
                assert(pairs_ok(sv, b0 as int, e0 as int));
                assert forall|i: int| #[trigger] inseg(bv@, q as int, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                    implies b0 <= i < e0 by {
                    if hlo && i < b0 { assert(lk(sv)[i] < xlo); }
                    if hhi && i >= e1 { assert(lk(sv)[i] >= xhi); }
                }
            }
            let ghost bg0 = bg@;
            bg.push(b0);
            en.push(e0);
            proof {
                assert forall|r: int, i: int| 0 <= r < q + 1 && #[trigger] inseg(bv@, r, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                    implies bg@[r] <= i < en@[r] by {
                    if r < q { assert(bg@[r] == bg0[r]); }
                }
            }
            q = q + 1;
        }
        let ghost (bgv, env) = (bg@, en@);
        // `pos[q]`: sub-segment `q`'s first unconsumed row; `cur[q]`: its key while it has one
        let mut pos: Vec<usize> = Vec::new();
        let mut cur: Vec<i64> = Vec::new();
        let mut q: usize = 0;
        while q < k
            invariant
                cols_ok(c, sv), subs_ok(sv, bgv, env), bg@ == bgv, en@ == env, bgv.len() == k, q <= k, pos@.len() == q, bv@ == self.bs@, sv == self.sv@, hlo == self.hlo, xlo == self.xlo, hhi == self.hhi, xhi == self.xhi,
                bounds_cover(sv, bv@), k == bv@.len() - 1,
                forall|r: int, i: int| 0 <= r < k && #[trigger] inseg(bv@, r, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                    ==> bgv[r] <= i < env[r],
                cur@.len() == q,
                forall|r: int| 0 <= r < q ==> #[trigger] pos@[r] == bgv[r],
                forall|r: int| 0 <= r < q && bgv[r] < env[r] ==> #[trigger] cur@[r] == lk(sv)[bgv[r] as int],
            decreases k - q,
        {
            let p0 = bg[q];
            pos.push(p0);
            if p0 < en[q] {
                cur.push(c.lk[p0]);
            } else {
                cur.push(0);
            }
            q = q + 1;
        }
        proof {
            assert forall|r: int| 0 <= r < pos@.len() implies bgv[r] <= #[trigger] pos@[r] <= env[r] by {
                assert(bgv[r] <= env[r]);
            }
        }
        let mut spent: usize = 0;
        while spent < budget
            invariant
                cols_ok(c, sv), subs_ok(sv, bgv, env), bg@ == bgv, en@ == env, bgv.len() == k, pos@.len() == k,
                cur@.len() == k, mg2(sv, bgv, env, pos@), spent <= budget,
                forall|r: int| 0 <= r < k && #[trigger] pos@[r] < env[r] ==> cur@[r] == lk(sv)[pos@[r] as int],
                forall|r: int, i: int| 0 <= r < k && #[trigger] inseg(bv@, r, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                    ==> bgv[r] <= i < env[r],
                bounds_cover(sv, bv@), k == bv@.len() - 1, bv@ == self.bs@, sv == self.sv@, hlo == self.hlo, xlo == self.xlo, hhi == self.hhi, xhi == self.xhi,
            decreases budget - spent,
        {
            // the sub-segment `a` of the smallest current key `xa`, and the smallest current key `y` of the others
            let mut ha = false;
            let mut a: usize = 0;
            let mut xa: i64 = 0;
            let mut hy = false;
            let mut y: i64 = 0;
            let mut q: usize = 0;
            while q < k
                invariant
                    cols_ok(c, sv), subs_ok(sv, bgv, env), en@ == env, pos@.len() == k, cur@.len() == k, q <= k, env.len() == k,
                    mg2(sv, bgv, env, pos@),
                    forall|r: int| 0 <= r < k && #[trigger] pos@[r] < env[r] ==> cur@[r] == lk(sv)[pos@[r] as int],
                    ha ==> a < q && pos@[a as int] < env[a as int] && xa == lk(sv)[pos@[a as int] as int],
                    !ha ==> forall|r: int| 0 <= r < q ==> #[trigger] pos@[r] == env[r],
                    hy ==> ha && xa <= y,
                    ha ==> forall|r: int| 0 <= r < q && r != a && #[trigger] pos@[r] < env[r] ==> hy && y <= lk(sv)[pos@[r] as int],
                    bgv.len() == k, k == bv@.len() - 1, bv@ == self.bs@, sv == self.sv@, hlo == self.hlo, xlo == self.xlo, hhi == self.hhi, xhi == self.xhi,
                    forall|r: int, i: int| 0 <= r < k && #[trigger] inseg(bv@, r, i) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                        ==> bgv[r] <= i < env[r],
                decreases k - q,
            {
                if pos[q] < en[q] {
                    let x = cur[q];
                    if !ha {
                        ha = true;
                        a = q;
                        xa = x;
                    } else if x < xa {
                        y = xa;
                        hy = true;
                        a = q;
                        xa = x;
                    } else if !hy || x < y {
                        y = x;
                        hy = true;
                    }
                } else {
                    proof { assert(pos@[q as int] <= env[q as int]); }
                }
                q = q + 1;
            }
            if !ha {
                // every sub-segment consumed: no key of the interval in two segments
                proof {
                    assert forall|r: int| 0 <= r < k implies #[trigger] pos@[r] == env[r] by {}
                    assert forall|q1: int, r: int, i: int, j: int| 0 <= q1 < bv@.len() - 1 && 0 <= r < bv@.len() - 1 && q1 != r
                        && #[trigger] inseg(bv@, q1, i) && #[trigger] inseg(bv@, r, j) && inkey(hlo, xlo, hhi, xhi, lk(sv)[i])
                        implies lk(sv)[i] != lk(sv)[j] by {
                        if lk(sv)[i] == lk(sv)[j] {
                            assert(inkey(hlo, xlo, hhi, xhi, lk(sv)[j]));
                            assert(cons2(bgv, pos@, q1, i));
                            assert(cons2(bgv, pos@, r, j));
                        }
                    }
                }
                return true;
            }
            if hy && xa >= y {
                // one key in two segments (or no progress)
                return false;
            }
            let pa = pos[a];
            let end = en[a];
            proof {
                assert(bgv[a as int] <= pa);
                assert(pairs_ok(sv, bgv[a as int] as int, end as int));
                assert(pairs_ok(sv, pa as int, end as int));
            }
            let (e, n) = if hy { gallop_at_least(&c, pa, end, y, Ghost(sv)) } else { (end, 1) };
            proof {
                assert forall|r: int, j: int| 0 <= r < pos@.len() && r != a && #[trigger] uncons2(env, pos@, r, j)
                    implies hy && y <= lk(sv)[j] by {
                    assert(pos@[r] < env[r]);
                    assert(bgv[r] <= pos@[r]);
                    lemma_pairs_mono(sv, bgv[r] as int, env[r] as int, pos@[r] as int, j);
                }
                lemma_mg2_step(sv, bgv, env, pos@, a as int, e as int, y, hy);
            }
            let ghost p0 = pos@;
            pos.set(a, e);
            if e < end {
                cur.set(a, c.lk[e]);
            }
            proof {
                assert forall|r: int| 0 <= r < k && #[trigger] pos@[r] < env[r] implies cur@[r] == lk(sv)[pos@[r] as int] by {
                    if r != a { assert(pos@[r] == p0[r]); }
                }
            }
            let room = budget - spent;
            spent = if k < room && n < room - k { spent + k + n } else { budget };
        }
        false
    }
}

/// Whether the keys of the sorted segments `bs` are grouped, by `nt` merge tasks over key intervals cut at keys of the
/// largest segment (one task for small tables). Each task may spend 2 key comparisons per row of the table over the
/// task count, plus 65536; `Ok(false)` when a key is in two segments or a task reached its bound.
pub fn merge_grouped(c: &Cols, bs: &Vec<usize>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<bool, WorkerFailure>)
    requires cols_ok(*c, sv), bounds_cover(sv, bs@), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(true) ==> grouped(sv),
{
    let k = bs.len() - 1;
    let nl = c.nl;
    let nt: usize = if nl < 1048576 { 1 } else { workers };
    // the largest segment
    let mut big: usize = 0;
    let mut q: usize = 1;
    while q < k
        invariant bounds_cover(sv, bs@), k == bs@.len() - 1, 1 <= q, big < q, big < k || k == 0,
        decreases k - q,
    {
        proof { assert(bs@[q as int] < bs@[q + 1]); assert(bs@[big as int] < bs@[big + 1]); }
        if bs[q + 1] - bs[q] > bs[big + 1] - bs[big] {
            big = q;
        }
        q = q + 1;
    }
    // the splitter keys: rows of the largest segment at equal distances (`xs[0]` and `xs[nt]` unused)
    let mut xs: Vec<i64> = Vec::new();
    xs.push(0);
    if k > 0 {
        proof { assert(bs@[big as int] < bs@[big + 1]); assert(bs@[big + 1] <= nl) by {
            if big + 1 < k { assert(bs@[big + 1] < bs@[k as int]); } } }
        let b0 = bs[big];
        let len = bs[big + 1] - b0;
        let d = len / nt;
        let mut t: usize = 1;
        while t < nt
            invariant
                cols_ok(*c, sv), 1 <= t <= nt, nt <= MAX_WORKERS, xs@.len() == t, b0 + len <= nl, d == len / nt, nl == c.nl,
            decreases nt - t,
        {
            proof {
                assert(d * t <= len) by (nonlinear_arith) requires d == len / nt, t < nt, nt >= 1;
                assert(d * t < len || len == 0) by (nonlinear_arith) requires d == len / nt, t < nt, nt >= 1;
            }
            let at = if d * t < len { b0 + d * t } else { b0 };
            if at < nl {
                xs.push(c.lk[at]);
            } else {
                xs.push(0);
            }
            t = t + 1;
        }
    } else {
        let mut t: usize = 1;
        while t < nt
            invariant 1 <= t <= nt, xs@.len() == t,
            decreases nt - t,
        {
            xs.push(0);
            t = t + 1;
        }
    }
    xs.push(0);
    let per = nl / nt;
    let budget: usize = if per < 0x3FFF_0000 { per * 2 + 65536 } else { 0xFFFF_FFFF };
    let barc = Arc::new(bs.clone());
    let ghost xv = xs@;
    let mut ts: Vec<MergeTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_ok(*c, sv), bounds_cover(sv, bs@), barc@ == bs@, xs@ == xv, xv.len() == nt + 1, t <= nt, ts@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] ts@[u]).pre() && ts@[u].bs@ == bs@ && ts@[u].sv@ == sv
                && ts@[u].hlo == (u > 0) && ts@[u].xlo == xv[u] && ts@[u].hhi == (u + 1 < nt) && ts@[u].xhi == xv[u + 1],
        decreases nt - t,
    {
        ts.push(MergeTask { c: *c, bs: barc.clone(), hlo: t > 0, xlo: xs[t], hhi: t + 1 < nt, xhi: xs[t + 1], budget,
            sv: Ghost(sv) });
        t = t + 1;
    }
    let ghost tv = ts@;
    let outs = match fork_join(dispatch, ts) { Ok(v) => v, Err(e) => return Err(e) };
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, outs@.len() == nt, tv.len() == nt, xv.len() == nt + 1,
            forall|u: int| 0 <= u < nt ==> (#[trigger] tv[u]).post(outs@[u]) && tv[u].bs@ == bs@ && tv[u].sv@ == sv
                && tv[u].hlo == (u > 0) && tv[u].xlo == xv[u] && tv[u].hhi == (u + 1 < nt) && tv[u].xhi == xv[u + 1],
            forall|u: int| 0 <= u < t ==> #[trigger] outs@[u],
        decreases nt - t,
    {
        if !outs[t] {
            return Ok(false);
        }
        t = t + 1;
    }
    proof {
        assert forall|u: int| 0 <= u < nt implies #[trigger] tkdisj(sv, bs@, xv, nt as int, u) by {
            assert(tv[u].post(outs@[u]));
            assert(outs@[u]);
        }
        lemma_tasks_grouped(sv, bs@, xv, nt as int);
    }
    Ok(true)
}

} // verus!
