//! Build keys and buckets of a hash step on worker tasks: per range of the build candidates, every key column's
//! probe-space key (`hash_join_keys::bkey_col`'s translation: integer keys are their own values, a NULL 32-bit key becomes
//! `i64::MIN + 1`, dictionary codes go through the dictionary map computed once per key) and the bucket of the
//! composite key, in one pass per range instead of one serial pass per key column plus one for the buckets.
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    KCol, kc_int, kc_n32, kc_dk, kc_count, bkey_rel, kc_val, kcol_len, kc_range, kcol_at, kcol_get, lemma_bkey_int,
    hbucket, ihash, HSEED, mix_exec, bucket_of, kc_compat, kc_dict, kc_is_int, kc_is_dk, ikey_buckets, JKey, cands_ok,
    tkey_ok, lemma_tpos_dict, hash_conj, cand_ok, lemma_build_id
};
use crate::agent::joins::chunked_tuple_lists::cstep_ok;
use crate::agent::joins::hash_join_keys::{dk_map, lemma_bkey_n32};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};

verus! {

/// How key `k` is translated: 0 its own integer value, 1 a 32-bit integer with NULL mapped to `i64::MIN + 1`,
/// 2 dictionary codes through `map` (the translation of every build code, `dk_map`).
pub open spec fn bk_mode_ok(pc: KCol, bc: KCol, date: bool, mode: u8, map: Seq<i64>) -> bool {
    &&& mode <= 2
    &&& mode == 0 ==> kc_int(pc) && kc_int(bc)
    &&& mode == 1 ==> kc_n32(pc) && kc_n32(bc)
    &&& mode == 2 ==> kc_dk(pc) && kc_dk(bc) && !date && map.len() == kc_count(bc) + 1
            && forall|v: int| 0 <= v <= kc_count(bc) ==> #[trigger] bkey_rel(pc, false, kc_val(bc, false, v as i64), map[v])
}

pub open spec fn bk_modes_ok(pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, modes: Seq<u8>, maps: Seq<Vec<i64>>) -> bool {
    &&& pcs.len() == bcs.len()
    &&& dates.len() == pcs.len()
    &&& modes.len() == pcs.len()
    &&& maps.len() == pcs.len()
    &&& forall|k: int| 0 <= k < pcs.len() ==> #[trigger] bk_mode_ok(pcs[k], bcs[k], dates[k], modes[k], maps[k]@)
}

pub open spec fn bk_rows_ok(bcs: Seq<KCol>, cy: Seq<u32>) -> bool {
    forall|k: int, i: int| 0 <= k < bcs.len() && 0 <= i < cy.len() ==>
        (#[trigger] cy[i] as int) < kcol_len(#[trigger] bcs[k]) && kc_range(bcs[k], kcol_at(bcs[k], cy[i] as int))
}

/// The probe-space key of build row `id` for one key column (`no_unwind`).
#[inline(always)]
pub fn bkey_one(pc: &KCol, bc: &KCol, Ghost(date): Ghost<bool>, mode: u8, map: &Vec<i64>, id: usize) -> (r: i64)
    requires
        bk_mode_ok(*pc, *bc, date, mode, map@),
        id < kcol_len(*bc),
        kc_range(*bc, kcol_at(*bc, id as int)),
    ensures bkey_rel(*pc, date, kc_val(*bc, date, kcol_at(*bc, id as int)), r),
    no_unwind
{
    let v = kcol_get(bc, id);
    if mode == 0 {
        proof { lemma_bkey_int(*pc, *bc, date, v); }
        v
    } else if mode == 1 {
        proof { lemma_bkey_n32(*pc, *bc, date, v); }
        if v == i64::MIN { i64::MIN + 1 } else { v }
    } else {
        proof {
            assert(0 <= v <= kc_count(*bc));
            assert(bkey_rel(*pc, false, kc_val(*bc, false, (v as int) as i64), map@[v as int]));
            assert((v as int) as i64 == v);
        }
        map[v as usize]
    }
}

pub open spec fn kv_at(keys: Seq<Vec<i64>>, i: int) -> Seq<i64> {
    Seq::new(keys.len(), |k: int| keys[k]@[i])
}

/// Key `k` of entry `i` of a key-major buffer of `m` entries per key.
pub open spec fn kf(keys: Seq<i64>, m: int, k: int, i: int) -> i64 {
    keys[k * m + i]
}

pub open spec fn kf_at(keys: Seq<i64>, m: int, nk: int, i: int) -> Seq<i64> {
    Seq::new(nk as nat, |k: int| kf(keys, m, k, i))
}

pub proof fn lemma_kcell(k: int, i: int, nk: int, m: int)
    requires 0 <= k < nk, 0 <= i < m,
    ensures 0 <= k * m + i < nk * m, k * m + m <= nk * m, 0 <= k * m,
{
    assert(0 <= k * m) by (nonlinear_arith) requires 0 <= k, 0 <= m;
    assert(k * m + m <= nk * m) by (nonlinear_arith) requires k + 1 <= nk, 0 <= m;
}

pub proof fn lemma_krow(k: int, nk: int, m: int)
    requires 0 <= k < nk, 0 <= m,
    ensures 0 <= k * m, k * m + m <= nk * m,
{
    assert(0 <= k * m) by (nonlinear_arith) requires 0 <= k, 0 <= m;
    assert(k * m + m <= nk * m) by (nonlinear_arith) requires k + 1 <= nk, 0 <= m;
}

/// One range of build candidates (`cy`: their ids): keys (key-major) and buckets into the preallocated `keys`, `bk`.
pub struct BkTask {
    pub pcs: Vec<KCol>,
    pub bcs: Vec<KCol>,
    pub modes: Vec<u8>,
    pub maps: Arc<Vec<Vec<i64>>>,
    pub dates: Ghost<Seq<bool>>,
    pub cy: Vec<u32>,
    pub bmask: u64,
    pub keys: Vec<i64>,
    pub bk: Vec<u32>,
}

/// Task output: keys per key column (key-major) and the buckets of the range.
pub open spec fn bk_outf(pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, cy: Seq<u32>, bmask: u64, keys: Seq<i64>, bk: Seq<u32>) -> bool {
    let m = cy.len() as int;
    let nk = pcs.len() as int;
    &&& keys.len() == nk * m
    &&& forall|k: int, i: int| 0 <= k < nk && 0 <= i < m ==>
            bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], cy[i] as int)), #[trigger] kf(keys, m, k, i))
    &&& bk.len() == m
    &&& forall|i: int| 0 <= i < m ==> #[trigger] bk[i] == hbucket(ihash(kf_at(keys, m, nk, i)), bmask)
    &&& forall|i: int| 0 <= i < m ==> (#[trigger] bk[i]) as int <= bmask
}

pub open spec fn bk_out(pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, cy: Seq<u32>, bmask: u64, keys: Seq<Vec<i64>>, bk: Seq<u32>) -> bool {
    &&& keys.len() == pcs.len()
    &&& forall|k: int| 0 <= k < keys.len() ==> (#[trigger] keys[k])@.len() == cy.len()
    &&& forall|k: int, i: int| 0 <= k < keys.len() && 0 <= i < cy.len() ==>
            bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], cy[i] as int)), #[trigger] keys[k]@[i])
    &&& bk.len() == cy.len()
    &&& forall|i: int| 0 <= i < cy.len() ==> #[trigger] bk[i] == hbucket(ihash(kv_at(keys, i)), bmask)
    &&& forall|i: int| 0 <= i < cy.len() ==> (#[trigger] bk[i]) as int <= bmask
}

impl WorkerTask for BkTask {
    type Output = (Vec<i64>, Vec<u32>);

    open spec fn pre(&self) -> bool {
        &&& bk_modes_ok(self.pcs@, self.bcs@, self.dates@, self.modes@, (*self.maps)@)
        &&& bk_rows_ok(self.bcs@, self.cy@)
        &&& self.bmask < 0x4000_0000
        &&& self.keys@.len() == self.pcs@.len() * self.cy@.len()
        &&& self.bk@.len() == self.cy@.len()
    }

    open spec fn post(&self, o: (Vec<i64>, Vec<u32>)) -> bool {
        bk_outf(self.pcs@, self.bcs@, self.dates@, self.cy@, self.bmask, o.0@, o.1@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.cy.len() as u64)
    }

    fn run(self) -> (o: (Vec<i64>, Vec<u32>)) {
        let BkTask { pcs, bcs, modes, maps, dates, cy, bmask, keys, bk } = self;
        let mut keys = keys;
        let mut bk = bk;
        let mr: &Vec<Vec<i64>> = &*maps;
        bk_fill(&pcs, &bcs, &modes, mr, dates, &cy, bmask, &mut keys, &mut bk);
        (keys, bk)
    }
}

/// The keys of every key column, then the buckets (`no_unwind`).
fn bk_fill(pcs: &Vec<KCol>, bcs: &Vec<KCol>, modes: &Vec<u8>, maps: &Vec<Vec<i64>>, Ghost(dates): Ghost<Seq<bool>>,
    cy: &Vec<u32>, bmask: u64, keys: &mut Vec<i64>, bk: &mut Vec<u32>)
    requires
        bk_modes_ok(pcs@, bcs@, dates, modes@, maps@),
        bk_rows_ok(bcs@, cy@),
        bmask < 0x4000_0000,
        old(keys)@.len() == pcs@.len() * cy@.len(),
        old(bk)@.len() == cy@.len(),
    ensures
        bk_outf(pcs@, bcs@, dates, cy@, bmask, final(keys)@, final(bk)@),
    no_unwind
{
    let nk = pcs.len();
    let m = cy.len();
    let kl = keys.len();
    let ghost mi = m as int;
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == pcs@.len(),
            nk == bcs@.len(),
            m == cy@.len(),
            mi == m as int,
            bk_modes_ok(pcs@, bcs@, dates, modes@, maps@),
            bk_rows_ok(bcs@, cy@),
            keys@.len() == nk * m,
            kl == keys@.len(),
            k <= nk,
            forall|k2: int, i: int| 0 <= k2 < k && 0 <= i < m ==>
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] kf(keys@, mi, k2, i)),
        decreases nk - k,
    {
        let pc = &pcs[k];
        let bc = &bcs[k];
        let mode = modes[k];
        let map = &maps[k];
        proof {
            assert(bk_mode_ok(pcs@[k as int], bcs@[k as int], dates[k as int], modes@[k as int], maps@[k as int]@));
            lemma_krow(k as int, nk as int, m as int);
        }
        let base = k * m;
        let ghost k0 = keys@;
        let mut i: usize = 0;
        while i < m
            invariant
                nk == pcs@.len(),
                nk == bcs@.len(),
                m == cy@.len(),
                mi == m as int,
                k < nk,
                base == k * m,
                base + m <= nk * m,
                kl == keys@.len(),
                bk_mode_ok(*pc, *bc, dates[k as int], mode, map@),
                *pc == pcs@[k as int],
                *bc == bcs@[k as int],
                bk_rows_ok(bcs@, cy@),
                keys@.len() == nk * m,
                i <= m,
                forall|j: int| 0 <= j < keys@.len() && !(base <= j < base + i) ==> keys@[j] == k0[j],
                forall|i2: int| 0 <= i2 < i ==>
                    bkey_rel(pcs@[k as int], dates[k as int], kc_val(bcs@[k as int], dates[k as int], kcol_at(bcs@[k as int], cy@[i2] as int)), #[trigger] keys@[base + i2]),
            decreases m - i,
        {
            let id = cy[i];
            proof { assert((cy@[i as int] as int) < kcol_len(bcs@[k as int]) && kc_range(bcs@[k as int], kcol_at(bcs@[k as int], cy@[i as int] as int))); }
            let v = bkey_one(pc, bc, Ghost(dates[k as int]), mode, map, id as usize);
            keys[base + i] = v;
            i = i + 1;
        }
        proof {
            assert forall|k2: int, i2: int| 0 <= k2 < k + 1 && 0 <= i2 < m implies
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i2] as int)), #[trigger] kf(keys@, mi, k2, i2)) by {
                lemma_kcell(k2, i2, nk as int, m as int);
                if k2 < k {
                    assert(k2 * mi + mi <= k * mi) by (nonlinear_arith) requires k2 + 1 <= k, 0 <= mi;
                    assert(keys@[k2 * mi + i2] == k0[k2 * mi + i2]);
                    assert(kf(k0, mi, k2, i2) == k0[k2 * mi + i2]);
                    assert(bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i2] as int)), kf(k0, mi, k2, i2)));
                } else {
                    assert(k2 == k);
                    assert(base as int == k2 * mi);
                    assert(kf(keys@, mi, k2, i2) == keys@[base + i2]);
                    assert(bkey_rel(pcs@[k as int], dates[k as int], kc_val(bcs@[k as int], dates[k as int], kcol_at(bcs@[k as int], cy@[i2] as int)), keys@[base + i2]));
                }
            }
        }
        k = k + 1;
    }
    let mut i: usize = 0;
    while i < m
        invariant
            nk == pcs@.len(),
            m == cy@.len(),
            mi == m as int,
            bmask < 0x4000_0000,
            keys@.len() == nk * m,
            kl == keys@.len(),
            bk@.len() == m,
            i <= m,
            forall|i2: int| 0 <= i2 < i ==> #[trigger] bk@[i2] == hbucket(ihash(kf_at(keys@, mi, nk as int, i2)), bmask),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] bk@[i2]) as int <= bmask,
        decreases m - i,
    {
        let ghost s = kf_at(keys@, mi, nk as int, i as int);
        let mut h: u64 = HSEED;
        let mut k: usize = 0;
        proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
        while k < nk
            invariant
                nk == pcs@.len(),
                m == cy@.len(),
                mi == m as int,
                keys@.len() == nk * m,
                kl == keys@.len(),
                i < m,
                k <= nk,
                s == kf_at(keys@, mi, nk as int, i as int),
                h == ihash(s.subrange(0, k as int)),
            decreases nk - k,
        {
            proof { lemma_kcell(k as int, i as int, nk as int, m as int); }
            let v = keys[k * m + i];
            proof {
                assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
                assert(s.subrange(0, k + 1).last() == v);
            }
            h = mix_exec(h, v as u64);
            k = k + 1;
        }
        proof { assert(s.subrange(0, nk as int) =~= s); }
        let b = bucket_of(h, bmask);
        bk[i] = b;
        i = i + 1;
    }
}

/// Candidates per task below which the keys stay on the calling thread.
pub const BK_PAR: usize = 0x0001_0000;

/// The keys and buckets of every candidate on worker tasks (`None`: too few candidates, one worker, or a failed
/// worker join).
pub fn bkeys_par(pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, cy: &Vec<u32>, bmask: u64,
    workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<Vec<i64>>, Vec<u32>)>)
    requires
        1 <= workers <= MAX_WORKERS,
        pcs@.len() == bcs@.len(),
        dates.len() == pcs@.len(),
        bmask < 0x4000_0000,
        forall|k: int| 0 <= k < pcs@.len() ==> kc_compat(#[trigger] pcs@[k], bcs@[k]) && kc_dict(pcs@[k]) && kc_dict(bcs@[k])
            && (kc_dk(pcs@[k]) ==> !dates[k]),
        bk_rows_ok(bcs@, cy@),
    ensures
        r matches Some(o) ==> bk_out(pcs@, bcs@, dates, cy@, bmask, o.0@, o.1@),
{
    let nk = pcs.len();
    let m = cy.len();
    if workers < 2 || m < 2 * BK_PAR || nk > 64 || !crate::agent::support::checked_arithmetic::mul_fits(nk, m) {
        return None;
    }
    // Per key: its mode and (codes) its dictionary map.
    let mut modes: Vec<u8> = Vec::with_capacity(nk);
    let mut maps: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == pcs@.len(),
            nk == bcs@.len(),
            dates.len() == nk,
            1 <= workers <= MAX_WORKERS,
            forall|k: int| 0 <= k < pcs@.len() ==> kc_compat(#[trigger] pcs@[k], bcs@[k]) && kc_dict(pcs@[k]) && kc_dict(bcs@[k])
                && (kc_dk(pcs@[k]) ==> !dates[k]),
            k <= nk,
            modes@.len() == k,
            maps@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] bk_mode_ok(pcs@[k2], bcs@[k2], dates[k2], modes@[k2], maps@[k2]@),
        decreases nk - k,
    {
        let pc = &pcs[k];
        let bc = &bcs[k];
        proof { assert(kc_compat(pcs@[k as int], bcs@[k as int])); }
        if kc_is_int(pc) && kc_is_int(bc) {
            modes.push(0);
            maps.push(Vec::new());
        } else if !kc_is_dk(bc) {
            modes.push(1);
            maps.push(Vec::new());
        } else {
            let map = dk_map(pc, bc, workers, dispatch);
            modes.push(2);
            maps.push(map);
        }
        proof {
            assert(bk_mode_ok(pcs@[k as int], bcs@[k as int], dates[k as int], modes@[k as int], maps@[k as int]@));
        }
        k = k + 1;
    }
    let ghost mv = maps@;
    let maps = Arc::new(maps);
    let mut nt: usize = m / BK_PAR;
    if nt > workers {
        nt = workers;
    }
    proof { assert(nt >= 2); }
    let seg0: usize = m / nt;
    proof { assert(m / nt < m) by (nonlinear_arith) requires nt >= 2, m >= 1; }
    let seg: usize = seg0 + 1;
    let mut tasks: Vec<BkTask> = Vec::with_capacity(nt);
    let mut lo: usize = 0;
    while lo < m && tasks.len() < nt
        invariant
            nk == pcs@.len(),
            nk <= 64,
            m == cy@.len(),
            nk * m <= usize::MAX,
            nt <= workers <= MAX_WORKERS,
            seg >= 1,
            lo <= m,
            bmask < 0x4000_0000,
            bk_modes_ok(pcs@, bcs@, dates, modes@, mv),
            (*maps)@ == mv,
            bk_rows_ok(bcs@, cy@),
            tasks@.len() <= nt,
            forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre() && tasks@[t].pcs@ == pcs@ && tasks@[t].bcs@ == bcs@
                && tasks@[t].dates@ == dates && tasks@[t].bmask == bmask,
            cat_cy(tasks@) == cy@.subrange(0, lo as int),
        decreases m - lo,
    {
        let hi: usize = if m - lo < seg { m } else { lo + seg };
        let part = slice_to_vec(slice_subrange(cy.as_slice(), lo, hi));
        proof {
            assert(nk * (hi - lo) <= nk * m) by (nonlinear_arith) requires hi - lo <= m, nk >= 0;
        }
        let keys: Vec<i64> = crate::agent::support::zeroed_buffers::zv_i64(nk * (hi - lo));
        let bk: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(hi - lo);
        let ghost t0 = tasks@;
        let tk = BkTask { pcs: slice_to_vec(pcs.as_slice()), bcs: slice_to_vec(bcs.as_slice()), modes: slice_to_vec(modes.as_slice()),
            maps: maps.clone(), dates: Ghost(dates), cy: part, bmask, keys, bk };
        proof {
            assert(tk.cy@ =~= cy@.subrange(lo as int, hi as int));
            assert forall|k: int, i: int| 0 <= k < bcs@.len() && 0 <= i < tk.cy@.len() implies
                (#[trigger] tk.cy@[i] as int) < kcol_len(#[trigger] bcs@[k]) && kc_range(bcs@[k], kcol_at(bcs@[k], tk.cy@[i] as int)) by {
                assert(tk.cy@[i] == cy@[lo + i]);
            }
            assert(tk.pre());
        }
        tasks.push(tk);
        proof {
            assert(tasks@.drop_last() =~= t0);
            assert(cat_cy(tasks@) == cat_cy(t0) + tk.cy@);
            assert(cy@.subrange(0, hi as int) =~= cy@.subrange(0, lo as int) + cy@.subrange(lo as int, hi as int));
            assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() && tasks@[t].pcs@ == pcs@ && tasks@[t].bcs@ == bcs@
                && tasks@[t].dates@ == dates && tasks@[t].bmask == bmask by {
                if t < t0.len() { assert(tasks@[t] == t0[t]); }
            }
        }
        lo = hi;
    }
    if lo < m {
        return None;
    }
    proof { assert(cy@.subrange(0, m as int) =~= cy@); }
    let ghost ts = tasks@;
    let nt2 = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut keys: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            k <= nk,
            keys@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] keys@[k2])@.len() == 0,
        decreases nk - k,
    {
        keys.push(Vec::with_capacity(m));
        k = k + 1;
    }
    let mut bk: Vec<u32> = Vec::with_capacity(m);
    let mut outs = outs;
    let ghost ov = outs@;
    let mut t: usize = 0;
    proof {
        assert(ts.subrange(0, 0) =~= Seq::<BkTask>::empty());
        assert(cat_cy(ts.subrange(0, 0)) == Seq::<u32>::empty());
    }
    while t < nt2
        invariant
            nk == pcs@.len(),
            m == cy@.len(),
            nt2 == ts.len(),
            ov.len() == nt2,
            outs@.len() == nt2,
            t <= nt2,
            forall|t2: int| t <= t2 < nt2 ==> outs@[t2] == ov[t2],
            forall|t2: int| 0 <= t2 < nt2 ==> (#[trigger] ts[t2]).post(ov[t2]) && ts[t2].pcs@ == pcs@ && ts[t2].bcs@ == bcs@
                && ts[t2].dates@ == dates && ts[t2].bmask == bmask,
            cat_cy(ts) == cy@,
            bk_out(pcs@, bcs@, dates, cat_cy(ts.subrange(0, t as int)), bmask, keys@, bk@),
        decreases nt2 - t,
    {
        let mut o: (Vec<i64>, Vec<u32>) = (Vec::new(), Vec::new());
        outs.set_and_swap(t, &mut o);
        let (okf, mut ob) = o;
        let ghost tk = ts[t as int];
        let ghost pre_cy = cat_cy(ts.subrange(0, t as int));
        let ghost keys0 = keys@;
        let ghost bk0 = bk@;
        let ghost obv = ob@;
        let len = ob.len();
        let ol = okf.len();
        proof {
            assert(okf@ == ov[t as int].0@ && ob@ == ov[t as int].1@);
            assert(tk.post(ov[t as int]));
            assert(ts.subrange(0, t + 1).drop_last() =~= ts.subrange(0, t as int));
            assert(cat_cy(ts.subrange(0, t + 1)) == pre_cy + tk.cy@);
            assert(len == tk.cy@.len());
            assert(okf@.len() == nk * len);
        }
        let mut k: usize = 0;
        while k < nk
            invariant
                nk == pcs@.len(),
                k <= nk,
                len == tk.cy@.len(),
                okf@.len() == nk * len,
                ol == okf@.len(),
                keys@.len() == nk,
                keys0.len() == nk,
                forall|k2: int| 0 <= k2 < k ==> (#[trigger] keys@[k2])@ == keys0[k2]@ + okf@.subrange(k2 * len, k2 * len + len),
                forall|k2: int| k <= k2 < nk ==> (#[trigger] keys@[k2])@ == keys0[k2]@,
            decreases nk - k,
        {
            proof { lemma_krow(k as int, nk as int, len as int); }
            let mut a: Vec<i64> = Vec::new();
            keys.set_and_swap(k, &mut a);
            let ghost a0 = a@;
            let chunk = slice_subrange(okf.as_slice(), k * len, k * len + len);
            a.extend_from_slice(chunk);
            proof {
                assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] a@[a0.len() + j] == chunk@[j] by {
                    assert(vstd::pervasive::cloned::<i64>(chunk@[j], a@[a0.len() + j]));
                }
                assert(a@ =~= a0 + okf@.subrange(k * len, k * len + len));
            }
            let ghost kk = keys@;
            keys.set_and_swap(k, &mut a);
            proof {
                assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] keys@[k2])@ == keys0[k2]@ + okf@.subrange(k2 * len, k2 * len + len) by {
                    if k2 < k { assert(keys@[k2] == kk[k2]); }
                }
                assert forall|k2: int| k + 1 <= k2 < nk implies (#[trigger] keys@[k2])@ == keys0[k2]@ by {
                    assert(keys@[k2] == kk[k2]);
                }
            }
            k = k + 1;
        }
        bk.append(&mut ob);
        proof {
            let c1 = cat_cy(ts.subrange(0, t + 1));
            let n0 = pre_cy.len() as int;
            let li = len as int;
            assert(c1.len() == n0 + li);
            assert(bk@ == bk0 + obv);
            assert forall|k2: int| 0 <= k2 < keys@.len() implies (#[trigger] keys@[k2])@.len() == c1.len() by {
                lemma_krow(k2, nk as int, li);
                assert(keys@[k2]@ == keys0[k2]@ + okf@.subrange(k2 * li, k2 * li + li));
            }
            assert forall|k2: int, i: int| 0 <= k2 < keys@.len() && 0 <= i < c1.len() implies
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], c1[i] as int)), #[trigger] keys@[k2]@[i]) by {
                lemma_krow(k2, nk as int, li);
                assert(keys@[k2]@ == keys0[k2]@ + okf@.subrange(k2 * li, k2 * li + li));
                if i < n0 {
                    assert(c1[i] == pre_cy[i]);
                    assert(keys@[k2]@[i] == keys0[k2]@[i]);
                } else {
                    assert(c1[i] == tk.cy@[i - n0]);
                    assert(keys@[k2]@[i] == okf@[k2 * li + (i - n0)]);
                    assert(kf(okf@, li, k2, i - n0) == okf@[k2 * li + (i - n0)]);
                }
            }
            assert forall|i: int| 0 <= i < c1.len() implies #[trigger] bk@[i] == hbucket(ihash(kv_at(keys@, i)), bmask)
                && (bk@[i] as int) <= bmask by {
                if i < n0 {
                    assert(kv_at(keys@, i) =~= kv_at(keys0, i)) by {
                        assert forall|k2: int| 0 <= k2 < nk implies keys@[k2]@[i] == keys0[k2]@[i] by {
                            lemma_krow(k2, nk as int, li);
                            assert(keys@[k2]@ == keys0[k2]@ + okf@.subrange(k2 * li, k2 * li + li));
                        }
                    }
                    assert(bk@[i] == bk0[i]);
                } else {
                    assert(kv_at(keys@, i) =~= kf_at(okf@, li, nk as int, i - n0)) by {
                        assert forall|k2: int| 0 <= k2 < nk implies keys@[k2]@[i] == kf(okf@, li, k2, i - n0) by {
                            lemma_krow(k2, nk as int, li);
                            assert(keys@[k2]@ == keys0[k2]@ + okf@.subrange(k2 * li, k2 * li + li));
                            assert(keys@[k2]@[i] == okf@[k2 * li + (i - n0)]);
                        }
                    }
                    assert(bk@[i] == obv[i - n0]);
                }
            }
            assert forall|t2: int| t + 1 <= t2 < nt2 implies outs@[t2] == ov[t2] by {}
        }
        t = t + 1;
    }
    proof {
        assert(ts.subrange(0, nt2 as int) =~= ts);
    }
    Some((keys, bk))
}

/// The keys and buckets of every candidate on the calling thread (`hash_join_keys::bkey_col` per key column).
pub fn bkeys_seq(pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>, cy: &Vec<u32>, bmask: u64,
    workers: usize, dispatch: &mut Dispatch) -> (r: (Vec<Vec<i64>>, Vec<u32>))
    requires
        1 <= workers <= MAX_WORKERS,
        pcs@.len() == bcs@.len(),
        dates.len() == pcs@.len(),
        bmask < 0x4000_0000,
        forall|k: int| 0 <= k < pcs@.len() ==> kc_compat(#[trigger] pcs@[k], bcs@[k]) && kc_dict(pcs@[k]) && kc_dict(bcs@[k])
            && (kc_dk(pcs@[k]) ==> !dates[k]),
        bk_rows_ok(bcs@, cy@),
    ensures
        bk_out(pcs@, bcs@, dates, cy@, bmask, r.0@, r.1@),
{
    let nk = pcs.len();
    let m = cy.len();
    let mut bkeys: Vec<Vec<i64>> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == pcs@.len(),
            nk == bcs@.len(),
            dates.len() == nk,
            m == cy@.len(),
            1 <= workers <= MAX_WORKERS,
            forall|k: int| 0 <= k < pcs@.len() ==> kc_compat(#[trigger] pcs@[k], bcs@[k]) && kc_dict(pcs@[k]) && kc_dict(bcs@[k])
                && (kc_dk(pcs@[k]) ==> !dates[k]),
            bk_rows_ok(bcs@, cy@),
            k <= nk,
            bkeys@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] bkeys@[k2])@.len() == m,
            forall|k2: int, i: int| 0 <= k2 < k && 0 <= i < m ==>
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] bkeys@[k2]@[i]),
        decreases nk - k,
    {
        let bc = bcs[k];
        let pc = pcs[k];
        proof {
            assert(kc_compat(pcs@[k as int], bcs@[k as int]));
            assert forall|i: int| 0 <= i < cy@.len() implies (#[trigger] cy@[i] as int) < kcol_len(bc) && kc_range(bc, kcol_at(bc, cy@[i] as int)) by {
                assert((cy@[i] as int) < kcol_len(bcs@[k as int]));
            }
        }
        let col = crate::agent::joins::hash_join_keys::bkey_col(&pc, &bc, Ghost(dates[k as int]), cy, workers, dispatch);
        let ghost b0 = bkeys@;
        bkeys.push(col);
        proof {
            assert forall|k2: int, i: int| 0 <= k2 < k + 1 && 0 <= i < m implies
                bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] bkeys@[k2]@[i]) by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
            assert forall|k2: int| 0 <= k2 < k + 1 implies (#[trigger] bkeys@[k2])@.len() == m by {
                if k2 < k { assert(bkeys@[k2] == b0[k2]); }
            }
        }
        k = k + 1;
    }
    let bk = ikey_buckets(&bkeys, m, bmask);
    proof {
        assert forall|i: int| 0 <= i < m implies #[trigger] bk@[i] == hbucket(ihash(kv_at(bkeys@, i)), bmask) by {
            assert(kv_at(bkeys@, i) =~= Seq::new(bkeys@.len() as nat, |k: int| bkeys@[k]@[i]));
        }
    }
    (bkeys, bk)
}

/// The build keys (`bkey_rel` per key and candidate) and buckets of a hash step over blocks adding `y` with keys
/// `ks`: on worker tasks when there are many candidates, else on the calling thread.
pub fn cip_keys<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, cy: &Vec<u32>, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>,
    Ghost(dates): Ghost<Seq<bool>>, bmask: u64, workers: usize, dispatch: &mut Dispatch) -> (r: (Vec<Vec<i64>>, Vec<u32>))
    requires
        1 <= workers <= MAX_WORKERS,
        bmask < 0x4000_0000,
        cstep_ok(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates),
        cands_ok(db, env, pv, ms, y as int, cy@),
    ensures
        r.0@.len() == ks@.len(),
        forall|k2: int| 0 <= k2 < ks@.len() ==> (#[trigger] r.0@[k2])@.len() == cy@.len(),
        forall|k2: int, i: int| 0 <= k2 < ks@.len() && 0 <= i < cy@.len() ==>
            bkey_rel(pcs@[k2], dates[k2], kc_val(bcs@[k2], dates[k2], kcol_at(bcs@[k2], cy@[i] as int)), #[trigger] r.0@[k2]@[i]),
        r.1@.len() == cy@.len(),
        forall|i: int| 0 <= i < cy@.len() ==> #[trigger] r.1@[i] == hbucket(ihash(Seq::new(r.0@.len() as nat, |k: int| r.0@[k]@[i])), bmask),
        forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] r.1@[i]) as int <= bmask,
{
    proof {
        assert forall|k: int| 0 <= k < pcs@.len() implies kc_compat(#[trigger] pcs@[k], bcs@[k]) && kc_dict(pcs@[k]) && kc_dict(bcs@[k])
            && (kc_dk(pcs@[k]) ==> !dates[k]) by {
            let kq = ks@[k];
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_tpos_dict(db, env, kq.pp as int, pcs@[k], dates[k]);
            lemma_tpos_dict(db, env, kq.bp as int, bcs@[k], dates[k]);
        }
        assert forall|k: int, i: int| 0 <= k < bcs@.len() && 0 <= i < cy@.len() implies
            (#[trigger] cy@[i] as int) < kcol_len(#[trigger] bcs@[k]) && kc_range(bcs@[k], kcol_at(bcs@[k], cy@[i] as int)) by {
            let kq = ks@[k];
            assert(hash_conj(env, pv, ms, jset, y as int, kq.h as int, kq.pp as int, kq.bp as int, kq.x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            assert(cand_ok(db, env, pv, ms, y as int, cy@[i]));
            lemma_build_id(db, env, pv, ms, jset, y as int, kq, bcs@[k], dates[k], cy@[i]);
        }
    }
    let r = match bkeys_par(pcs, bcs, Ghost(dates), cy, bmask, workers, dispatch) {
        Some(o) => o,
        None => bkeys_seq(pcs, bcs, Ghost(dates), cy, bmask, workers, dispatch),
    };
    proof {
        assert forall|i: int| 0 <= i < cy@.len() implies #[trigger] r.1@[i] == hbucket(ihash(Seq::new(r.0@.len() as nat, |k: int| r.0@[k]@[i])), bmask) by {
            assert(kv_at(r.0@, i) =~= Seq::new(r.0@.len() as nat, |k: int| r.0@[k]@[i]));
        }
    }
    r
}

pub open spec fn cat_cy(ts: Seq<BkTask>) -> Seq<u32>
    decreases ts.len(),
{
    if ts.len() == 0 { Seq::empty() } else { cat_cy(ts.drop_last()) + ts.last().cy@ }
}

} // verus!
