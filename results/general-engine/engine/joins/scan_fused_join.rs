//! The first join step of a block whose big first input `x0` has a deferred filter (`filtered_first_input`), fused into the
//! scan: when the step's input `y` joins on one key typed on both sides (`from_block::tkey_ok`), with no other conjunct
//! over the pair, and the build keys of `y`'s candidates, translated into the probe column's key space
//! (`parallel_build_keys::cip_keys`), are distinct and span a small range, a direct table `slot[key - bmin]` (the build entry of
//! each key, `KD_NONE` for none) replaces the hash table. Each scan task tests the kernel on its rows piece by
//! piece and looks every passing row's key up in the table, writing only the joined pairs: the rows without a
//! partner are never written (a semi-join inside the scan), and the step needs no probe of its own.
//! Proof: a written pair is a kernel row (a candidate of `x0`) whose key is the translated key of a candidate of
//! `y` (`bkey_rel`: equal non-NULL values), so the key conjunct is `True` and, no other conjunct reading the pair,
//! the pair is good (`lemma_extend_good`); conversely a good pair restricts to a candidate row of `x0` and a
//! candidate of `y` with equal keys (`lemma_restrict_good`, `lemma_good_keys`), whose entry is in the table, so the
//! task of its row wrote it.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::exec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    KCol, kcol_at, kcol_len, kcol_get, kc_range, JKey, unit_set, resid_ok, lazy_ok, cands_ok, bkey_rel, kc_val,
    keys_true, shaped, hash_conj, tkey_ok, cand_ok, lemma_shaped_ok, lemma_tpos_val, lemma_build_id, probe_vals,
    build_vals, lemma_key_vals, lemma_keys_iff, setup_ok, good, lemma_extend_good, lemma_restrict_good,
    lemma_good_shaped, lemma_cand_lt, lemma_good_keys, EqEst, mview, input_cands_ok, eq_ok, unit_vec, step_est,
    build_weight, copy_bools, keys_conj, mask_within, key_pos, kc_compat_exec, resid_list, lemma_tpos_dict, tkeys_ok,
    materialize, mask_for, cview
};
use crate::agent::joins::chunked_tuple_lists::{cstep_ok, Blk, bpos, bval, btup, chunks_exact, sl_ok, blk_wf, bsv};
use crate::agent::filters::scan_kernels::{Kern, RPlan, kv, kern_wf, has_like, filt, rng, incr, plan_ok, range_plan, scan_rows,
    lemma_filt_props};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::joins::filtered_first_input::{lemma_bnds_mono, lemma_bnds_find};
use crate::agent::relations::tuple_lists::{input_len_exec, lemma_input_len_bound, single_tuple};

verus! {

/// No build entry.
pub const KD_NONE: u32 = 0xffff_ffff;

/// Rows per kernel piece of a scan task.
pub const KD_CH: usize = 4096;

/// Largest key range of the direct table (and largest input `y`).
pub const KD_RANGE: usize = 0x40_0000;

/// The direct table of a step: probe column `pc`, `slot[x - bmin]` the build entry of key `x`, `bid[e]` the row of
/// `y` of build entry `e`.
pub struct KDP {
    pub pc: KCol,
    pub bmin: i64,
    pub slot: Vec<u32>,
    pub bid: Vec<u32>,
}

pub open spec fn kd_ent(p: KDP, x: i64) -> u32 {
    if p.bmin <= x && x - p.bmin < p.slot@.len() { p.slot@[x - p.bmin] } else { KD_NONE }
}

pub open spec fn kd_row(p: KDP, r: int) -> u32 {
    kd_ent(p, kcol_at(p.pc, r))
}

pub open spec fn kdp_wf(p: KDP, n: int) -> bool {
    &&& kcol_len(p.pc) >= n
    &&& forall|c: int| 0 <= c < p.slot@.len() && #[trigger] p.slot@[c] != KD_NONE ==> (p.slot@[c] as int) < p.bid@.len()
}

/// `xs, ys` are exactly the kernel rows of `lo .. hi` with a build entry, increasing, each with the row of `y` of its
/// entry.
pub open spec fn kd_out(kern: Kern, p: KDP, lo: int, hi: int, xs: Seq<u32>, ys: Seq<u32>) -> bool {
    &&& xs.len() == ys.len()
    &&& forall|q: int| 0 <= q < xs.len() ==> lo <= #[trigger] xs[q] < hi && kv(kern, xs[q] as int) == Truth::True
            && kd_row(p, xs[q] as int) != KD_NONE && ys[q] == p.bid@[kd_row(p, xs[q] as int) as int]
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < xs.len() ==> #[trigger] xs[q1] < #[trigger] xs[q2]
    &&& forall|r: int| lo <= r < hi && kv(kern, r) == Truth::True && #[trigger] kd_row(p, r) != KD_NONE ==>
            exists|q: int| 0 <= q < xs.len() && xs[q] == r
}

#[inline(always)]
pub fn kd_look(p: &KDP, r: usize) -> (e: u32)
    requires r < kcol_len(p.pc),
    ensures e == kd_row(*p, r as int),
    no_unwind
{
    let x = kcol_get(&p.pc, r);
    if x >= p.bmin {
        let d: i128 = x as i128 - p.bmin as i128;
        if d < p.slot.len() as i128 {
            p.slot[d as usize]
        } else {
            KD_NONE
        }
    } else {
        KD_NONE
    }
}

/// The pairs of the kernel rows `f[0 .. q]` of a piece starting at `s` appended to the output of `lo .. s`: the
/// written pairs so far (`cnt` of them, below the next row to test).
pub open spec fn kd_part(kern: Kern, p: KDP, lo: int, s: int, f: Seq<u32>, q: int, ox: Seq<u32>, oy: Seq<u32>, cnt: int) -> bool {
    &&& 0 <= cnt <= ox.len()
    &&& cnt <= oy.len()
    &&& forall|q1: int| 0 <= q1 < cnt ==> lo <= #[trigger] ox[q1] && kv(kern, ox[q1] as int) == Truth::True
            && kd_row(p, ox[q1] as int) != KD_NONE && oy[q1] == p.bid@[kd_row(p, ox[q1] as int) as int]
            && (ox[q1] as int) < (if q == 0 { s } else { f[q - 1] + 1 })
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < cnt ==> #[trigger] ox[q1] < #[trigger] ox[q2]
    &&& forall|r: int| lo <= r < s && kv(kern, r) == Truth::True && #[trigger] kd_row(p, r) != KD_NONE ==>
            exists|q1: int| 0 <= q1 < cnt && ox[q1] == r
    &&& forall|q2: int| 0 <= q2 < q && #[trigger] kd_row(p, f[q2] as int) != KD_NONE ==>
            exists|q1: int| 0 <= q1 < cnt && ox[q1] == f[q2]
}

/// One scan task: the kernel rows of `lo .. hi` with a build entry, as pairs (row, row of `y`) in `ox, oy`.
pub struct KDTask {
    pub kern: Arc<Kern>,
    pub plan: Arc<RPlan>,
    pub p: Arc<KDP>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u32>,
    pub ox: Vec<u32>,
    pub oy: Vec<u32>,
}

impl WorkerTask for KDTask {
    type Output = (Vec<u32>, Vec<u32>, usize);

    open spec fn pre(&self) -> bool {
        &&& kern_wf(*self.kern, self.n as nat)
        &&& plan_ok(*self.plan, *self.kern, self.n as nat)
        &&& !has_like(*self.kern)
        &&& self.n < NULL_ID
        &&& kdp_wf(*self.p, self.n as int)
        &&& self.lo <= self.hi <= self.n
        &&& self.buf@.len() >= KD_CH
        &&& self.ox@.len() >= self.hi - self.lo
        &&& self.oy@.len() >= self.hi - self.lo
    }

    open spec fn post(&self, o: Self::Output) -> bool {
        &&& o.2 <= o.0@.len()
        &&& o.2 <= o.1@.len()
        &&& kd_out(*self.kern, *self.p, self.lo as int, self.hi as int, o.0@.take(o.2 as int), o.1@.take(o.2 as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Self::Output) {
        let KDTask { kern, plan, p, n, lo, hi, buf, ox, oy } = self;
        let mut buf = buf;
        let mut ox = ox;
        let mut oy = oy;
        let kr: &Kern = &*kern;
        let pr: &RPlan = &*plan;
        let pp: &KDP = &*p;
        let ghost kg = *kr;
        let ghost pg = *pp;
        let mut cnt: usize = 0;
        let mut s: usize = lo;
        proof {
            assert(kd_part(kg, pg, lo as int, s as int, Seq::empty(), 0, ox@, oy@, 0));
        }
        while s < hi
            invariant
                kg == *kr,
                pg == *pp,
                kern_wf(kg, n as nat),
                plan_ok(*pr, kg, n as nat),
                !has_like(kg),
                n < NULL_ID,
                kdp_wf(pg, n as int),
                lo <= s <= hi <= n,
                buf@.len() >= KD_CH,
                ox@.len() >= hi - lo,
                oy@.len() >= hi - lo,
                cnt <= s - lo,
                kd_part(kg, pg, lo as int, s as int, Seq::empty(), 0, ox@, oy@, cnt as int),
            decreases hi - s,
        {
            let e: usize = if hi - s > KD_CH { s + KD_CH } else { hi };
            let c = scan_rows(kr, pr, n, s, e, &mut buf);
            let ghost f = filt(kg, rng(s as int, e as int));
            proof {
                lemma_filt_props(kg, rng(s as int, e as int));
                crate::agent::joins::filtered_first_input::lemma_rng_facts(s as int, e as int);
                assert(buf@.subrange(0, c as int) == f);
                assert forall|q2: int| 0 <= q2 < c implies s <= #[trigger] f[q2] < e && kv(kg, f[q2] as int) == Truth::True by {
                    assert(f.contains(f[q2]));
                }
                assert(kd_part(kg, pg, lo as int, s as int, f, 0, ox@, oy@, cnt as int));
            }
            let mut q: usize = 0;
            while q < c
                invariant
                    kg == *kr,
                    pg == *pp,
                    kdp_wf(pg, n as int),
                    lo <= s < e <= hi <= n,
                    n < NULL_ID,
                    c <= e - s,
                    c <= buf@.len(),
                    buf@.subrange(0, c as int) == f,
                    f.len() == c,
                    incr(f),
                    forall|q2: int| 0 <= q2 < c ==> s <= #[trigger] f[q2] < e && kv(kg, f[q2] as int) == Truth::True,
                    ox@.len() >= hi - lo,
                    oy@.len() >= hi - lo,
                    q <= c,
                    cnt <= s - lo + q,
                    kd_part(kg, pg, lo as int, s as int, f, q as int, ox@, oy@, cnt as int),
                decreases c - q,
            {
                let r = buf[q];
                proof {
                    assert(buf@[q as int] == buf@.subrange(0, c as int)[q as int]);
                    assert(r == f[q as int]);
                    if q > 0 { assert(f[q - 1] < f[q as int]); }
                }
                let en = kd_look(pp, r as usize);
                let ghost ox0 = ox@;
                let ghost oy0 = oy@;
                if en != KD_NONE {
                    proof {
                        let x = kcol_at(pg.pc, r as int);
                        assert(pg.slot@[x - pg.bmin] == en);
                    }
                    let yid = pp.bid[en as usize];
                    ox[cnt] = r;
                    oy[cnt] = yid;
                    proof {
                        assert forall|q1: int| 0 <= q1 < cnt + 1 implies lo <= #[trigger] ox@[q1] && kv(kg, ox@[q1] as int) == Truth::True
                            && kd_row(pg, ox@[q1] as int) != KD_NONE && oy@[q1] == pg.bid@[kd_row(pg, ox@[q1] as int) as int]
                            && (ox@[q1] as int) < f[q as int] + 1 by {
                            if q1 < cnt {
                                assert(ox@[q1] == ox0[q1] && oy@[q1] == oy0[q1]);
                                if q > 0 { assert(f[q - 1] < f[q as int]); }
                            }
                        }
                        assert forall|q1: int, q2: int| 0 <= q1 < q2 < cnt + 1 implies #[trigger] ox@[q1] < #[trigger] ox@[q2] by {
                            assert(ox@[q1] == ox0[q1]);
                            if q2 < cnt {
                                assert(ox@[q2] == ox0[q2]);
                            } else {
                                if q > 0 { assert(f[q - 1] < f[q as int]); }
                            }
                        }
                        assert forall|r2: int| lo <= r2 < s && kv(kg, r2) == Truth::True && #[trigger] kd_row(pg, r2) != KD_NONE implies
                            exists|q1: int| 0 <= q1 < cnt + 1 && ox@[q1] == r2 by {
                            let q1 = choose|q1: int| 0 <= q1 < cnt && ox0[q1] == r2;
                            assert(ox@[q1] == ox0[q1]);
                        }
                        assert forall|q2: int| 0 <= q2 < q + 1 && #[trigger] kd_row(pg, f[q2] as int) != KD_NONE implies
                            exists|q1: int| 0 <= q1 < cnt + 1 && ox@[q1] == f[q2] by {
                            if q2 < q {
                                let q1 = choose|q1: int| 0 <= q1 < cnt && ox0[q1] == f[q2];
                                assert(ox@[q1] == ox0[q1]);
                            } else {
                                assert(ox@[cnt as int] == f[q2]);
                            }
                        }
                        assert(kd_part(kg, pg, lo as int, s as int, f, q + 1, ox@, oy@, cnt + 1));
                    }
                    cnt = cnt + 1;
                } else {
                    proof {
                        assert forall|q1: int| 0 <= q1 < cnt implies lo <= #[trigger] ox@[q1] && kv(kg, ox@[q1] as int) == Truth::True
                            && kd_row(pg, ox@[q1] as int) != KD_NONE && oy@[q1] == pg.bid@[kd_row(pg, ox@[q1] as int) as int]
                            && (ox@[q1] as int) < f[q as int] + 1 by {
                            if q > 0 { assert(f[q - 1] < f[q as int]); }
                        }
                        assert(kd_part(kg, pg, lo as int, s as int, f, q + 1, ox@, oy@, cnt as int));
                    }
                }
                q = q + 1;
            }
            proof {
                assert forall|q1: int| 0 <= q1 < cnt implies lo <= #[trigger] ox@[q1] && kv(kg, ox@[q1] as int) == Truth::True
                    && kd_row(pg, ox@[q1] as int) != KD_NONE && oy@[q1] == pg.bid@[kd_row(pg, ox@[q1] as int) as int]
                    && (ox@[q1] as int) < e by {
                    if c > 0 {
                        assert(f[c - 1] < e);
                    }
                }
                assert forall|r2: int| lo <= r2 < e && kv(kg, r2) == Truth::True && #[trigger] kd_row(pg, r2) != KD_NONE implies
                    exists|q1: int| 0 <= q1 < cnt && ox@[q1] == r2 by {
                    if r2 >= s {
                        let x = r2 as u32;
                        assert(rng(s as int, e as int).contains(x));
                        assert(f.contains(x));
                        let q2 = choose|q2: int| 0 <= q2 < f.len() && f[q2] == x;
                        assert(kd_row(pg, f[q2] as int) != KD_NONE);
                    }
                }
                assert(kd_part(kg, pg, lo as int, e as int, Seq::empty(), 0, ox@, oy@, cnt as int));
            }
            s = e;
        }
        proof {
            let xs = ox@.take(cnt as int);
            let ys = oy@.take(cnt as int);
            assert forall|q1: int| 0 <= q1 < xs.len() implies lo <= #[trigger] xs[q1] < hi && kv(kg, xs[q1] as int) == Truth::True
                && kd_row(pg, xs[q1] as int) != KD_NONE && ys[q1] == pg.bid@[kd_row(pg, xs[q1] as int) as int] by {
                assert(xs[q1] == ox@[q1] && ys[q1] == oy@[q1]);
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < xs.len() implies #[trigger] xs[q1] < #[trigger] xs[q2] by {
                assert(xs[q1] == ox@[q1] && xs[q2] == ox@[q2]);
            }
            assert forall|r2: int| lo <= r2 < hi && kv(kg, r2) == Truth::True && #[trigger] kd_row(pg, r2) != KD_NONE implies
                exists|q1: int| 0 <= q1 < xs.len() && xs[q1] == r2 by {
                let q1 = choose|q1: int| 0 <= q1 < cnt && ox@[q1] == r2;
                assert(xs[q1] == ox@[q1]);
            }
        }
        (ox, oy, cnt)
    }
}

fn kc_range_exec(c: &KCol, x: i64) -> (r: bool)
    ensures r == kc_range(*c, x),
{
    match c {
        KCol::I32(_) => i32::MIN as i64 <= x && x <= i32::MAX as i64,
        KCol::N32(..) => x == i64::MIN || (i32::MIN as i64 <= x && x <= i32::MAX as i64),
        KCol::I64(_) => true,
        KCol::D8(_, o, _) => 0 <= x && (x as u64) < (o.len() as u64),
        KCol::D16(_, o, _) => 0 <= x && (x as u64) < (o.len() as u64),
        KCol::D32(_, o, _) => 0 <= x && (x as u64) < (o.len() as u64),
    }
}

pub open spec fn tab_ok(pc: KCol, bk: Seq<i64>, bmin: i64, slot: Seq<u32>) -> bool {
    &&& forall|c: int| 0 <= c < slot.len() && #[trigger] slot[c] != KD_NONE ==>
            (slot[c] as int) < bk.len() && bk[slot[c] as int] as int == bmin as int + c
    &&& forall|e: int| 0 <= e < bk.len() && kc_range(pc, #[trigger] bk[e]) ==>
            bmin <= bk[e] && bk[e] - bmin < slot.len() && slot[bk[e] - bmin] as int == e
}

/// The direct table over the build keys `bk` (entries `e` of keys a probe row can hold, `kc_range`): `None` when two
/// entries have the same key, there is none, or the key range is `rmax` or wider.
pub fn kd_table(pc: &KCol, bk: &Vec<i64>, rmax: usize) -> (r: Option<(i64, Vec<u32>)>)
    ensures
        r matches Some((bmin, slot)) ==> tab_ok(*pc, bk@, bmin, slot@),
{
    let m = bk.len();
    if m >= KD_NONE as usize {
        return None;
    }
    let mut lo: i64 = i64::MAX;
    let mut hi: i64 = i64::MIN;
    let mut any = false;
    let mut e: usize = 0;
    while e < m
        invariant
            m == bk@.len(),
            e <= m,
            any ==> lo <= hi,
            forall|e2: int| 0 <= e2 < e && kc_range(*pc, #[trigger] bk@[e2]) ==> any && lo <= bk@[e2] <= hi,
        decreases m - e,
    {
        let b = bk[e];
        if kc_range_exec(pc, b) {
            any = true;
            if b < lo { lo = b; }
            if b > hi { hi = b; }
        }
        e = e + 1;
    }
    if !any || lo > hi {
        return None;
    }
    let w: i128 = hi as i128 - lo as i128;
    if w >= rmax as i128 {
        return None;
    }
    let len: usize = (w + 1) as usize;
    let mut slot: Vec<u32> = vec![KD_NONE; len];
    let mut e: usize = 0;
    while e < m
        invariant
            m == bk@.len(),
            e <= m,
            m < KD_NONE,
            lo <= hi,
            len as int == hi as int - lo as int + 1,
            slot@.len() == len,
            forall|e2: int| 0 <= e2 < m && kc_range(*pc, #[trigger] bk@[e2]) ==> lo <= bk@[e2] <= hi,
            forall|c: int| 0 <= c < len && #[trigger] slot@[c] != KD_NONE ==>
                (slot@[c] as int) < e && bk@[slot@[c] as int] as int == lo as int + c,
            forall|e2: int| 0 <= e2 < e && kc_range(*pc, #[trigger] bk@[e2]) ==> slot@[bk@[e2] - lo] as int == e2,
        decreases m - e,
    {
        let b = bk[e];
        if kc_range_exec(pc, b) {
            proof { assert(lo <= bk@[e as int] <= hi); }
            let d: usize = (b as i128 - lo as i128) as usize;
            if slot[d] != KD_NONE {
                return None;
            }
            let ghost s0 = slot@;
            slot.set(d, e as u32);
            proof {
                assert forall|c: int| 0 <= c < len && #[trigger] slot@[c] != KD_NONE implies
                    (slot@[c] as int) < e + 1 && bk@[slot@[c] as int] as int == lo as int + c by {
                    if c != d { assert(slot@[c] == s0[c]); }
                }
                assert forall|e2: int| 0 <= e2 < e + 1 && kc_range(*pc, #[trigger] bk@[e2]) implies slot@[bk@[e2] - lo] as int == e2 by {
                    if e2 < e {
                        assert(s0[bk@[e2] - lo] as int == e2);
                        if bk@[e2] - lo == d as int {
                            assert(s0[d as int] != KD_NONE);
                        }
                    }
                }
            }
        }
        e = e + 1;
    }
    proof {
        assert forall|e2: int| 0 <= e2 < bk@.len() && kc_range(*pc, #[trigger] bk@[e2]) implies
            lo <= bk@[e2] && bk@[e2] - lo < slot@.len() && slot@[bk@[e2] - lo] as int == e2 by {}
    }
    Some((lo, slot))
}

/// The facts of a fused step adding `y` to `x0` with key `kq` (probe column `pc`, build column `bc`), the kernel of
/// `x0` and the direct table over the translated build keys `bk` of `y`'s candidates `p.bid`.
pub open spec fn kd_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>) -> bool {
    let n = env.inputs@.len();
    &&& 0 <= x0 < n
    &&& kq.x as int == x0
    &&& cstep_ok(db, env, pv, ms, unit_set(n, x0), y, seq![kq], seq![pc], seq![bc], seq![d])
    &&& resid_ok(ms, n, unit_set(n, x0), y, seq![kq], Seq::<usize>::empty())
    &&& lazy_ok(db, env, pv, ms, x0, kern)
    &&& cands_ok(db, env, pv, ms, y, p.bid@)
    &&& p.pc == pc
    &&& bk.len() == p.bid@.len()
    &&& forall|e: int| 0 <= e < bk.len() ==> bkey_rel(pc, d, kc_val(bc, d, kcol_at(bc, p.bid@[e] as int)), #[trigger] bk[e])
    &&& tab_ok(pc, bk, p.bmin, p.slot@)
}

pub proof fn lemma_kd_key<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>, i: u32, e: int)
    requires
        kd_link(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk),
        (i as int) < input_len(db, &env.inputs@[x0]),
        0 <= e < p.bid@.len(),
    ensures
        keys_true(db, env, pv, seq![kq], single_tuple(env.inputs@.len(), x0, i).update(y, p.bid@[e]))
            == (kd_row(p, i as int) as int == e),
        shaped(db, env.inputs@, unit_set(env.inputs@.len(), x0).update(y, true),
            single_tuple(env.inputs@.len(), x0, i).update(y, p.bid@[e])),
        kc_range(pc, kcol_at(pc, i as int)),
{
    let n = env.inputs@.len();
    let j0 = unit_set(n, x0);
    let st = single_tuple(n, x0, i);
    let ks = seq![kq];
    let pcs = seq![pc];
    let bcs = seq![bc];
    let ds = seq![d];
    let id = p.bid@[e];
    assert(cstep_ok(db, env, pv, ms, j0, y, ks, pcs, bcs, ds));
    assert(ks[0] == kq);
    assert(hash_conj(env, pv, ms, j0, y, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
    assert(tkey_ok(env, ks[0], pcs[0], bcs[0], ds[0]));
    assert(cand_ok(db, env, pv, ms, y, id));
    assert(shaped(db, env.inputs@, j0, st));
    lemma_shaped_ok(db, env.inputs@, j0, st);
    assert(st[x0] == i);
    lemma_tpos_val(db, env, st, kq.pp as int, pc, d);
    lemma_build_id(db, env, pv, ms, j0, y, kq, bc, d, id);
    let pvs = probe_vals(db, env, st, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let a = seq![kcol_at(pc, i as int)];
    let b = seq![bk[e]];
    assert(bkey_rel(pc, d, kc_val(bc, d, kcol_at(bc, p.bid@[e] as int)), bk[e]));
    assert(pvs[0] == kc_val(pcs[0], ds[0], a[0]));
    assert(bvs[0] == kc_val(bc, d, kcol_at(bc, id as int)));
    lemma_key_vals(pvs, bvs, a, b, pcs, ds);
    lemma_keys_iff(db, env, pv, ms, j0, y, ks, st, id);
    // the table: key `a[0]` maps to `e` exactly when `bk[e] == a[0]`
    let x = kcol_at(pc, i as int);
    if kd_row(p, i as int) as int == e {
        let c = x - p.bmin;
        assert(p.slot@[c] != KD_NONE);
        assert(bk[p.slot@[c] as int] as int == p.bmin as int + c);
        assert(a =~= b);
    }
    if a == b {
        assert(a[0] == b[0]);
        assert(kc_range(pc, bk[e]));
    }
}

/// The blocks of a fused step: block `B` holds `kd_out` of the range `bnds[B] .. bnds[B + 1]` (slot 0: `x0`, slot 1:
/// `y`).
pub open spec fn kd_blks(bs: Seq<Blk>, bnds: Seq<int>, kern: Kern, p: KDP, n: int) -> bool {
    &&& bnds.len() == bs.len() + 1
    &&& bnds[0] == 0
    &&& bnds[bs.len() as int] == n
    &&& forall|B: int| 0 <= B < bs.len() ==> #[trigger] bnds[B] <= bnds[B + 1]
    &&& forall|B: int| #![trigger bs[B]] 0 <= B < bs.len() ==> kd_blk(bs[B], kern, p, bnds[B], bnds[B + 1])
}

pub open spec fn kd_blk(b: Blk, kern: Kern, p: KDP, lo: int, hi: int) -> bool {
    b matches Blk::C { cols, cnt } && cols@.len() == 2 && cols@[0]@.len() == cnt && cols@[1]@.len() == cnt
        && kd_out(kern, p, lo, hi, cols@[0]@, cols@[1]@)
}

proof fn lemma_kd_pos(bs: Seq<Blk>, bnds: Seq<int>, kern: Kern, p: KDP, len: int, n: nat, x0: int, y: int, sl: Seq<usize>,
    B: int, R: int)
    requires
        kd_blks(bs, bnds, kern, p, len),
        bpos(bs, B, R),
        sl.len() == n, 0 <= x0 < n, 0 <= y < n, x0 != y, sl[x0] == 0, sl[y] == 1,
    ensures
        bnds[B] <= bval(bs[B], 0, R) < bnds[B + 1],
        kv(kern, bval(bs[B], 0, R) as int) == Truth::True,
        kd_row(p, bval(bs[B], 0, R) as int) != KD_NONE,
        bval(bs[B], 1, R) == p.bid@[kd_row(p, bval(bs[B], 0, R) as int) as int],
        btup(bs[B], sl, unit_set(n, x0).update(y, true), R)
            == single_tuple(n, x0, bval(bs[B], 0, R)).update(y, bval(bs[B], 1, R)),
        0 <= bnds[B], bnds[B + 1] <= len,
{
    let m = bs.len() as int;
    assert(bs[B] matches Blk::C { cols, cnt } && cols@.len() == 2);
    lemma_bnds_mono(bnds, m, 0, B);
    lemma_bnds_mono(bnds, m, B + 1, m);
    let t = btup(bs[B], sl, unit_set(n, x0).update(y, true), R);
    let t2 = single_tuple(n, x0, bval(bs[B], 0, R)).update(y, bval(bs[B], 1, R));
    assert(t =~= t2);
}

pub open spec fn kd_pre<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>, bs: Seq<Blk>, bnds: Seq<int>, sl: Seq<usize>) -> bool {
    &&& kd_link(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk)
    &&& kd_blks(bs, bnds, kern, p, input_len(db, &env.inputs@[x0]) as int)
    &&& sl.len() == env.inputs@.len()
    &&& sl[x0] == 0
    &&& sl[y] == 1
}

pub proof fn lemma_kd_xy<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>)
    requires kd_link(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk),
    ensures 0 <= y < env.inputs@.len(), y != x0, !unit_set(env.inputs@.len(), x0)[y], setup_ok(db, env, pv, ms),
{
    let n = env.inputs@.len();
    assert(cstep_ok(db, env, pv, ms, unit_set(n, x0), y, seq![kq], seq![pc], seq![bc], seq![d]));
    assert(unit_set(n, x0)[x0]);
}

proof fn lemma_kd_good<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>, bs: Seq<Blk>, bnds: Seq<int>, sl: Seq<usize>,
    B: int, R: int)
    requires
        kd_pre(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, bs, bnds, sl),
        bpos(bs, B, R),
    ensures
        good(db, env, pv, ms, unit_set(env.inputs@.len(), x0).update(y, true), btup(bs[B], sl, unit_set(env.inputs@.len(), x0).update(y, true), R)),
{
    let n = env.inputs@.len();
    let j0 = unit_set(n, x0);
    let len = input_len(db, &env.inputs@[x0]) as int;
    lemma_kd_xy(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk);
    lemma_kd_pos(bs, bnds, kern, p, len, n, x0, y, sl, B, R);
    let i = bval(bs[B], 0, R);
    let e = kd_row(p, i as int) as int;
    assert(lazy_ok(db, env, pv, ms, x0, kern));
    assert(cand_ok(db, env, pv, ms, x0, i));
    let x = kcol_at(pc, i as int);
    assert(p.slot@[x - p.bmin] != KD_NONE);
    assert(tab_ok(pc, bk, p.bmin, p.slot@));
    assert(0 <= e < p.bid@.len());
    lemma_kd_key(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, i, e);
    assert(cand_ok(db, env, pv, ms, y, p.bid@[e]));
    lemma_extend_good(db, env, pv, ms, j0, y, single_tuple(n, x0, i), p.bid@[e], seq![kq], Seq::<usize>::empty());
}

proof fn lemma_kd_dist(kern: Kern, p: KDP, bs: Seq<Blk>, bnds: Seq<int>, len: int, n: nat, x0: int, y: int, sl: Seq<usize>,
    B1: int, R1: int, B2: int, R2: int)
    requires
        kd_blks(bs, bnds, kern, p, len),
        sl.len() == n, 0 <= x0 < n, 0 <= y < n, x0 != y, sl[x0] == 0, sl[y] == 1,
        bpos(bs, B1, R1), bpos(bs, B2, R2), B1 != B2 || R1 != R2,
    ensures
        btup(bs[B1], sl, unit_set(n, x0).update(y, true), R1) != btup(bs[B2], sl, unit_set(n, x0).update(y, true), R2),
{
    let m = bs.len() as int;
    let j2 = unit_set(n, x0).update(y, true);
    lemma_kd_pos(bs, bnds, kern, p, len, n, x0, y, sl, B1, R1);
    lemma_kd_pos(bs, bnds, kern, p, len, n, x0, y, sl, B2, R2);
    let g1 = bval(bs[B1], 0, R1);
    let g2 = bval(bs[B2], 0, R2);
    if B1 < B2 {
        lemma_bnds_mono(bnds, m, B1 + 1, B2);
    } else if B2 < B1 {
        lemma_bnds_mono(bnds, m, B2 + 1, B1);
    } else {
        assert(kd_blk(bs[B1], kern, p, bnds[B1], bnds[B1 + 1]));
        assert(bs[B1] matches Blk::C { cols, cnt } && cols@.len() == 2);
        if R1 < R2 { assert(g1 < g2); } else { assert(g2 < g1); }
    }
    assert(btup(bs[B1], sl, j2, R1)[x0] == g1);
    assert(btup(bs[B2], sl, j2, R2)[x0] == g2);
}

proof fn lemma_kd_find<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>, bs: Seq<Blk>, bnds: Seq<int>, sl: Seq<usize>,
    t: Seq<u32>) -> (pos: (int, int))
    requires
        kd_pre(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, bs, bnds, sl),
        good(db, env, pv, ms, unit_set(env.inputs@.len(), x0).update(y, true), t),
    ensures
        bpos(bs, pos.0, pos.1),
        btup(bs[pos.0], sl, unit_set(env.inputs@.len(), x0).update(y, true), pos.1) == t,
{
    let n = env.inputs@.len();
    let j0 = unit_set(n, x0);
    let len = input_len(db, &env.inputs@[x0]) as int;
    let m = bs.len() as int;
    lemma_kd_xy(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk);
    lemma_restrict_good(db, env, pv, ms, j0, y, t);
    let t0 = t.update(y, NULL_ID);
    lemma_good_shaped(db, env, pv, ms, j0, t0);
    let i = t0[x0];
    assert(t0 =~= single_tuple(n, x0, i));
    assert(cand_ok(db, env, pv, ms, x0, i));
    lemma_cand_lt(db, env, pv, ms, x0, i);
    assert(lazy_ok(db, env, pv, ms, x0, kern));
    assert(kv(kern, i as int) == Truth::True);
    let id = t[y];
    assert(cand_ok(db, env, pv, ms, y, id));
    assert(cands_ok(db, env, pv, ms, y, p.bid@));
    let e = choose|e: int| 0 <= e < p.bid@.len() && p.bid@[e] == id;
    assert(cstep_ok(db, env, pv, ms, j0, y, seq![kq], seq![pc], seq![bc], seq![d]));
    lemma_good_keys(db, env, pv, ms, j0, y, seq![kq], t);
    assert(t == single_tuple(n, x0, i).update(y, p.bid@[e]));
    lemma_kd_key(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, i, e);
    assert(kd_row(p, i as int) as int == e);
    let B = lemma_bnds_find(bnds, m, i as int, 0);
    assert(kd_blk(bs[B], kern, p, bnds[B], bnds[B + 1]));
    assert(bs[B] matches Blk::C { cols, cnt } && cols@.len() == 2);
    let xs = bs[B]->C_cols@[0]@;
    assert(kd_out(kern, p, bnds[B], bnds[B + 1], xs, bs[B]->C_cols@[1]@));
    assert(kd_row(p, i as int) != KD_NONE);
    let R = choose|R: int| 0 <= R < xs.len() && xs[R] == i;
    lemma_kd_pos(bs, bnds, kern, p, len, n, x0, y, sl, B, R);
    (B, R)
}

proof fn lemma_kd_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int, y: int,
    kq: JKey, pc: KCol, bc: KCol, d: bool, kern: Kern, p: KDP, bk: Seq<i64>, bs: Seq<Blk>, bnds: Seq<int>, sl: Seq<usize>)
    requires
        kd_pre(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, bs, bnds, sl),
    ensures
        chunks_exact(db, env, pv, ms, unit_set(env.inputs@.len(), x0).update(y, true), bs, sl, 2),
{
    let n = env.inputs@.len();
    let j0 = unit_set(n, x0);
    let j2 = j0.update(y, true);
    let len = input_len(db, &env.inputs@[x0]) as int;
    let m = bs.len() as int;
    lemma_kd_xy(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk);
    assert(sl_ok(sl, j2, 2)) by {
        assert forall|k: int| 0 <= k < j2.len() && #[trigger] j2[k] implies (sl[k] as int) < 2 by {
            if k != y { assert(k == x0); }
        }
    }
    assert forall|B: int| 0 <= B < m implies #[trigger] blk_wf(bs[B], 2) by {
        assert(kd_blk(bs[B], kern, p, bnds[B], bnds[B + 1]));
        assert(bs[B] matches Blk::C { cols, cnt } && cols@.len() == 2);
    }
    assert forall|B: int, R: int| bpos(bs, B, R) implies good(db, env, pv, ms, j2, #[trigger] btup(bs[B], sl, j2, R)) by {
        lemma_kd_good(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, bs, bnds, sl, B, R);
    }
    assert forall|B1: int, R1: int, B2: int, R2: int| bpos(bs, B1, R1) && bpos(bs, B2, R2) && (B1 != B2 || R1 != R2) implies
        #[trigger] btup(bs[B1], sl, j2, R1) != #[trigger] btup(bs[B2], sl, j2, R2) by {
        lemma_kd_dist(kern, p, bs, bnds, len, n, x0, y, sl, B1, R1, B2, R2);
    }
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t) implies
        exists|B: int, R: int| bpos(bs, B, R) && btup(bs[B], sl, j2, R) == t by {
        let (B, R) = lemma_kd_find(db, env, pv, ms, x0, y, kq, pc, bc, d, kern, p, bk, bs, bnds, sl, t);
    }
}

/// Outcome of `kd_first`: the blocks over `x0` and `y` with their slots, joined set and tuple count; `Err(Some(kn))`:
/// the fused step does not apply (the state is as before, the kernel back); `Err(None)`: a failed worker join.
#[verifier::spinoff_prover]
pub fn kd_first<'a, 'b>(env: &Env<'a, 'b>, conjs: &Vec<&'a EPred>, Ghost(db): Ghost<Database>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    masks: &Vec<Vec<bool>>, cands: &mut Vec<Vec<u32>>, full: &mut Vec<bool>, lazy: &mut Vec<Option<Kern>>,
    eqs: &Vec<(usize, usize, usize, usize)>, mc: &Vec<u64>, lens: &Vec<u64>, scans: &Vec<u64>, ests: &Vec<EqEst>,
    x0: usize, kn: Kern, len0: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<(Vec<Arc<Blk>>, Vec<usize>, Vec<bool>, usize), Option<Kern>>)
    requires
        1 <= workers <= MAX_WORKERS,
        env_ok(env, db),
        setup_ok(db, env, conj_views(conjs@), ms),
        ms == mview(masks@),
        masks@.len() == conjs@.len(),
        x0 < env.inputs@.len(),
        len0 == input_len(db, &env.inputs@[x0 as int]),
        lazy_ok(db, env, conj_views(conjs@), ms, x0 as int, kn),
        old(cands)@.len() == env.inputs@.len(),
        old(full)@.len() == env.inputs@.len(),
        old(lazy)@.len() == env.inputs@.len(),
        forall|k2: int| 0 <= k2 < env.inputs@.len() && k2 != x0 ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] old(cands)@[k2])@, old(full)@[k2], old(lazy)@[k2]),
        eqs@.len() == conjs@.len(),
        forall|j2: int| 0 <= j2 < conjs@.len() && (#[trigger] eqs@[j2]).2 < env.inputs@.len() ==> eq_ok(env, conj_views(conjs@)[j2], eqs@[j2]),
        mc@.len() == env.inputs@.len(),
        lens@.len() == env.inputs@.len(),
        scans@.len() == env.inputs@.len(),
    ensures
        final(cands)@.len() == env.inputs@.len(),
        final(full)@.len() == env.inputs@.len(),
        final(lazy)@.len() == env.inputs@.len(),
        final(cands)@[x0 as int] == old(cands)@[x0 as int],
        final(full)@[x0 as int] == old(full)@[x0 as int],
        final(lazy)@[x0 as int] == old(lazy)@[x0 as int],
        r matches Err(Some(k)) ==> k == kn && forall|k2: int| 0 <= k2 < env.inputs@.len() && k2 != x0 ==>
            input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] final(cands)@[k2])@, final(full)@[k2], final(lazy)@[k2]),
        r matches Ok((bs, sl, js, _)) ==> js@.len() == env.inputs@.len()
            && chunks_exact(db, env, conj_views(conjs@), ms, js@, bsv(bs@), sl@, 2)
            && forall|k2: int| 0 <= k2 < env.inputs@.len() && !js@[k2] ==>
                input_cands_ok(db, env, conj_views(conjs@), ms, k2, (#[trigger] final(cands)@[k2])@, final(full)@[k2], final(lazy)@[k2]),
{
    let ghost pv = conj_views(conjs@);
    let ghost c0 = cands@;
    let ghost f0 = full@;
    let ghost l0 = lazy@;
    let n = env.inputs.len();
    let nc = conjs.len();
    let jset = unit_vec(n, x0);
    // The input the join loop adds first (as `join_loop::join_loop` picks it over `len0` tuples).
    let mut y: usize = n;
    let mut ycost: u64 = u64::MAX;
    let mut yconn = false;
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            n == mc@.len(),
            n == lens@.len(),
            n == scans@.len(),
            jset@ == unit_set(n as nat, x0 as int),
            k <= n,
            y == n || (y < n && y != x0),
        decreases n - k,
    {
        if !jset[k] {
            let (cost, _, conn) = step_est(len0 as u64, k, &jset, ests, mc, lens, scans, build_weight(workers));
            if y == n || (conn && !yconn) || (conn == yconn && (cost < ycost || (cost == ycost && mc[k] < mc[y]))) {
                y = k;
                yconn = conn;
                ycost = cost;
            }
        }
        k = k + 1;
    }
    if y == n || !yconn {
        return Err(Some(kn));
    }
    let ylen = input_len_exec(env, y, Ghost(db));
    if ylen >= KD_RANGE || ylen == 0 {
        return Err(Some(kn));
    }
    proof {
        assert forall|j: int| 0 <= j < masks@.len() implies (#[trigger] masks@[j])@.len() == jset@.len() by {
            assert(ms[j] == masks@[j]@);
        }
    }
    // The step's keys: exactly one column equality with `x0`, typed on both sides, and no residual.
    let mut jplus = copy_bools(&jset);
    jplus.set(y, true);
    let mut cks: Vec<JKey> = Vec::new();
    let mut j: usize = 0;
    while j < nc
        invariant
            n == env.inputs@.len(),
            nc == conjs@.len(),
            pv == conj_views(conjs@),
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
        if e.2 < n && e.3 < n && ((e.2 == y && jset[e.3]) || (e.3 == y && jset[e.2])) && mask_within(&masks[j], &jplus) {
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
    if cks.len() != 1 {
        return Err(Some(kn));
    }
    let kq = cks[0];
    proof {
        assert(hash_conj(env, pv, ms, jset@, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
        assert(kq.x == x0);
    }
    let (pc, pd) = match key_pos(env, kq.pp, Ghost(db)) {
        Some(o) => o,
        None => { return Err(Some(kn)); },
    };
    let (bc, bd) = match key_pos(env, kq.bp, Ghost(db)) {
        Some(o) => o,
        None => { return Err(Some(kn)); },
    };
    if pd != bd || !kc_compat_exec(&pc, &bc) {
        return Err(Some(kn));
    }
    let mut tks: Vec<JKey> = Vec::new();
    tks.push(kq);
    let mut pcs: Vec<KCol> = Vec::new();
    pcs.push(pc);
    let mut bcs: Vec<KCol> = Vec::new();
    bcs.push(bc);
    let mut dts: Vec<bool> = Vec::new();
    dts.push(pd);
    let resid = resid_list(masks, &jset, y, &tks);
    if resid.len() > 0 {
        return Err(Some(kn));
    }
    proof {
        lemma_tpos_dict(db, env, kq.pp as int, pc, pd);
        assert(tks@ =~= seq![kq]);
        assert(pcs@ =~= seq![pc]);
        assert(bcs@ =~= seq![bc]);
        assert(dts@ =~= seq![pd]);
        assert(resid@ =~= Seq::<usize>::empty());
        assert(tkey_ok(env, tks@[0], pcs@[0], bcs@[0], dts@[0]));
        assert(tkeys_ok(env, tks@, pcs@, bcs@, dts@));
        assert(keys_conj(env, pv, ms, jset@, y as int, tks@)) by {
            assert forall|k: int| 0 <= k < tks@.len() implies #[trigger] hash_conj(env, pv, ms, jset@, y as int,
                tks@[k].h as int, tks@[k].pp as int, tks@[k].bp as int, tks@[k].x as int) by {
                assert(tks@[k] == cks@[0]);
            }
        }
        assert(cstep_ok(db, env, pv, ms, jset@, y as int, tks@, pcs@, bcs@, dts@));
        assert(kcol_len(pc) == len0);
    }
    let mut cyv: Vec<u32> = Vec::new();
    cands.set_and_swap(y, &mut cyv);
    let mut lzy: Option<Kern> = None;
    lazy.set_and_swap(y, &mut lzy);
    let fy = full[y];
    proof {
        assert(cands@[x0 as int] == c0[x0 as int]);
        assert(lazy@[x0 as int] == l0[x0 as int]);
        assert(full@ == f0);
        assert(input_cands_ok(db, env, pv, ms, y as int, cyv@, fy, lzy)) by {
            assert(input_cands_ok(db, env, pv, ms, y as int, c0[y as int]@, f0[y as int], l0[y as int]));
        }
        lemma_input_len_bound(db, env, y as int);
    }
    let cy: Vec<u32> = match lzy {
        Some(ky) => match crate::agent::joins::deferred_filters::lazy_rows(env, y, ky, workers, dispatch, Ghost(db), Ghost(pv), Ghost(ms)) {
            Some(c) => c,
            None => { return Err(None); },
        },
        None => materialize(cyv, fy, ylen),
    };
    proof {
        assert(cands_ok(db, env, pv, ms, y as int, cy@));
    }
    let m = cy.len();
    // The build keys in the probe column's key space, then the direct table.
    let bmask = mask_for(m);
    let (bkeys, _bk) = crate::agent::joins::parallel_build_keys::cip_keys(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset@), y, &cy, &tks, &pcs, &bcs,
        Ghost(dts@), bmask, workers, dispatch);
    let rmax: usize = if len0 < KD_RANGE { len0 } else { KD_RANGE };
    let tab = if bkeys.len() == 1 { kd_table(&pc, &bkeys[0], rmax) } else { None };
    let (bmin, slot) = match tab {
        Some(t) => t,
        None => {
            // Back to the state before, `y`'s candidates listed.
            let ghost cy0 = cy@;
            cands.set(y, cy);
            full.set(y, false);
            proof {
                assert forall|k2: int| 0 <= k2 < env.inputs@.len() && k2 != x0 implies
                    input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
                    if k2 == y {
                        assert(cands@[k2]@ == cy0);
                        assert(cview(cy0, false, input_len(db, &env.inputs@[k2])) == cy0);
                    } else {
                        assert(cands@[k2] == c0[k2] && full@[k2] == f0[k2] && lazy@[k2] == l0[k2]);
                    }
                }
            }
            return Err(Some(kn));
        },
    };
    let ghost bkg = bkeys@[0]@;
    let p = KDP { pc, bmin, slot, bid: cy };
    let ghost pg = p;
    proof {
        assert forall|e: int| 0 <= e < bkg.len() implies bkey_rel(pc, pd, kc_val(bc, pd, kcol_at(bc, pg.bid@[e] as int)),
            #[trigger] bkg[e]) by {
            assert(bkey_rel(pcs@[0], dts@[0], kc_val(bcs@[0], dts@[0], kcol_at(bcs@[0], cy@[e] as int)), bkeys@[0]@[e]));
        }
        assert(kd_link(db, env, pv, ms, x0 as int, y as int, kq, pc, bc, pd, kn, pg, bkg));
        assert(kdp_wf(pg, len0 as int));
    }
    proof {
        assert(cands@[x0 as int] == c0[x0 as int]);
        assert(lazy@[x0 as int] == l0[x0 as int]);
        assert(full@ == f0);
    }
    let pa = Arc::new(p);
    let plan = range_plan(&kn, Ghost(len0 as nat));
    let ghost plg = plan;
    let ghost kg = kn;
    let ka = Arc::new(kn);
    let pl = Arc::new(plan);
    proof { lemma_input_len_bound(db, env, x0 as int); }
    let seg: usize = len0 / workers + 1;
    let mut tasks: Vec<KDTask> = Vec::new();
    let ghost mut bnds: Seq<int> = seq![0int];
    let mut lo: usize = 0;
    while lo < len0 && tasks.len() < workers
        invariant
            n == env.inputs@.len(),
            x0 < n,
            cands@.len() == n,
            full@.len() == n,
            lazy@.len() == n,
            c0.len() == n,
            f0.len() == n,
            l0.len() == n,
            cands@[x0 as int] == c0[x0 as int],
            full@[x0 as int] == f0[x0 as int],
            lazy@[x0 as int] == l0[x0 as int],
            c0 == old(cands)@,
            f0 == old(full)@,
            l0 == old(lazy)@,
            lo <= len0,
            len0 < NULL_ID,
            seg >= 1,
            tasks@.len() <= workers,
            workers <= MAX_WORKERS,
            *ka == kg,
            *pl == plg,
            *pa == pg,
            kern_wf(kg, len0 as nat),
            !has_like(kg),
            plan_ok(plg, kg, len0 as nat),
            kdp_wf(pg, len0 as int),
            bnds.len() == tasks@.len() + 1,
            bnds[0] == 0,
            bnds[tasks@.len() as int] == lo,
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& *tasks@[t].p == pg
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] <= bnds[t + 1]
            },
        decreases len0 - lo,
    {
        let hi: usize = if len0 - lo < seg { len0 } else { lo + seg };
        let buf: Vec<u32> = crate::agent::support::zeroed_buffers::zero_u32_fresh(KD_CH);
        let ox: Vec<u32> = crate::agent::support::zeroed_buffers::zero_u32_fresh(hi - lo);
        let oy: Vec<u32> = crate::agent::support::zeroed_buffers::zero_u32_fresh(hi - lo);
        let task = KDTask { kern: ka.clone(), plan: pl.clone(), p: pa.clone(), n: len0, lo, hi, buf, ox, oy };
        proof { assert(task.pre()); }
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            bnds = bnds.push(hi as int);
            assert forall|t: int| 0 <= t < tasks@.len() implies {
                &&& (#[trigger] tasks@[t]).pre()
                &&& *tasks@[t].kern == kg
                &&& *tasks@[t].p == pg
                &&& tasks@[t].lo as int == bnds[t]
                &&& tasks@[t].hi as int == bnds[t + 1]
                &&& bnds[t] <= bnds[t + 1]
            } by {
                if t < t0.len() { assert(tasks@[t] == t0[t]); }
            }
        }
        lo = hi;
    }
    if lo < len0 {
        return Err(None);
    }
    let ghost ts = tasks@;
    let nt = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return Err(None); },
    };
    let ghost ov = outs@;
    let mut outs = outs;
    let mut bs: Vec<Arc<Blk>> = Vec::with_capacity(nt);
    let mut total: usize = 0;
    let mut i: usize = 0;
    while outs.len() > 0
        invariant
            n == env.inputs@.len(),
            x0 < n,
            cands@.len() == n,
            full@.len() == n,
            lazy@.len() == n,
            c0.len() == n,
            f0.len() == n,
            l0.len() == n,
            cands@[x0 as int] == c0[x0 as int],
            full@[x0 as int] == f0[x0 as int],
            lazy@[x0 as int] == l0[x0 as int],
            c0 == old(cands)@,
            f0 == old(full)@,
            l0 == old(lazy)@,
            nt == ts.len(),
            ov.len() == nt,
            i + outs@.len() == nt,
            outs@ == ov.subrange(i as int, nt as int),
            bs@.len() == i,
            bnds.len() == nt + 1,
            forall|t: int| 0 <= t < nt ==> (#[trigger] ts[t]).post(ov[t]) && *ts[t].kern == kg && *ts[t].p == pg
                && ts[t].lo as int == bnds[t] && ts[t].hi as int == bnds[t + 1],
            forall|B: int| #![trigger bs@[B]] 0 <= B < i ==> kd_blk(*bs@[B], kg, pg, bnds[B], bnds[B + 1]),
        decreases outs@.len(),
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[i as int]);
            assert(outs@ =~= ov.subrange(i + 1, nt as int));
        }
        let (ox, oy, c) = o;
        let mut ox = ox;
        let mut oy = oy;
        proof {
            assert(ts[i as int].post(ov[i as int]));
        }
        ox.truncate(c);
        oy.truncate(c);
        proof {
            assert(ox@ =~= ov[i as int].0@.take(c as int));
            assert(oy@ =~= ov[i as int].1@.take(c as int));
        }
        let mut cols: Vec<Vec<u32>> = Vec::with_capacity(2);
        cols.push(ox);
        cols.push(oy);
        let ghost b0 = bs@;
        let b = Blk::C { cols, cnt: c };
        bs.push(Arc::new(b));
        proof {
            assert forall|B: int| #![trigger bs@[B]] 0 <= B < i + 1 implies kd_blk(*bs@[B], kg, pg, bnds[B], bnds[B + 1]) by {
                if B < i {
                    assert(bs@[B] == b0[B]);
                }
            }
        }
        if total > usize::MAX - c {
            return Err(None);
        }
        total = total + c;
        i = i + 1;
    }
    let mut sl: Vec<usize> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant k <= n, sl@.len() == k, y < n, forall|k2: int| 0 <= k2 < k ==> #[trigger] sl@[k2] == if k2 == y { 1usize } else { 0usize },
        decreases n - k,
    {
        sl.push(if k == y { 1 } else { 0 });
        k = k + 1;
    }
    proof {
        let bv = bsv(bs@);
        assert(bnds[nt as int] == len0 as int) by {
            if nt == 0 {
                assert(len0 == 0);
            } else {
                assert(ts[nt - 1].hi as int == bnds[nt as int]);
            }
        }
        assert forall|B: int| 0 <= B < bv.len() implies #[trigger] bnds[B] <= bnds[B + 1] by {
            assert(ts[B].post(ov[B]));
        }
        assert forall|B: int| #![trigger bv[B]] 0 <= B < bv.len() implies kd_blk(bv[B], kg, pg, bnds[B], bnds[B + 1]) by {
            assert(bv[B] == *bs@[B]);
        }
        assert(kd_blks(bv, bnds, kg, pg, len0 as int));
        assert(sl@[x0 as int] == 0usize);
        assert(sl@[y as int] == 1usize);
        assert(kd_pre(db, env, pv, ms, x0 as int, y as int, kq, pc, bc, pd, kg, pg, bkg, bv, bnds, sl@));
        lemma_kd_exact(db, env, pv, ms, x0 as int, y as int, kq, pc, bc, pd, kg, pg, bkg, bv, bnds, sl@);
        assert(jplus@ == unit_set(n as nat, x0 as int).update(y as int, true));
        assert forall|k2: int| 0 <= k2 < env.inputs@.len() && !jplus@[k2] implies
            input_cands_ok(db, env, pv, ms, k2, (#[trigger] cands@[k2])@, full@[k2], lazy@[k2]) by {
            assert(k2 != x0 && k2 != y);
            assert(cands@[k2] == c0[k2] && full@[k2] == f0[k2] && lazy@[k2] == l0[k2]);
        }
    }
    Ok((bs, sl, jplus, total))
}

} // verus!
