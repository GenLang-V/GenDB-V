//! The lineitem scan into sparse group tables, for (nation group x year) spaces too large for the dense tables of
//! `scan2`: the same stages (`scan2::stage_*`), but each task adds its qualifying rows into a hash table of the
//! slots it meets (`STab`: slot `k = g * w + i` is nation group `greps[g]`, year `ylo + i`; `stab_ok`, with count,
//! amount and absolute amount per slot). The tables merge in parallel by slot residue: merge task `p` of `np` adds
//! the slots `k % np == p` of every range's table, in range order (`MergeTask`); the residue tables are then
//! concatenated (`CTab`, `comb_ok`) and the entries come out in output order (`stab_entries`: the slots ordered by the
//! name rank of their group, then year descending, by two counting passes, checked as a permutation). Memory and work
//! grow with the slots that occur, never with the size of the slot space.
use vstd::prelude::*;
use vstd::hash_map::HashMapWithView;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::entries::*;
use crate::agent::olook::*;
use crate::agent::psent::*;
use crate::agent::scan2::*;
use crate::agent::itab::*;
use crate::agent::sorting::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::hindex::*;

verus! {

// ------------------------------------------------------------------------------------------------ the table

/// The sum `wv` (0 count, 1 amount, 2 absolute amount) of rows `lo..x` of slot `k`.
pub open spec fn ssum(sv: StoresView, ps: Seq<Literal>, greps: Seq<usize>, ylo: int, w: int, k: int, wv: int, lo: int, x: int) -> int {
    tsum(sv, ps, greps[k / w] as int, ylo + k % w, wv, lo, x)
}

/// A sparse group table: the slots met so far (`keys`, each once, `idx` their positions), their amounts, counts and
/// absolute amounts.
pub struct STab {
    pub idx: HashMapWithView<u64, usize>,
    pub keys: Vec<u64>,
    pub acc: Vec<i128>,
    pub cnt: Vec<u64>,
    pub mas: Vec<u128>,
}

/// The positions of the keys: `idx` maps each key to its position and nothing else.
pub open spec fn sidx_ok(keys: Seq<u64>, idx: Map<u64, usize>, nk: int) -> bool {
    &&& forall|i: int| 0 <= i < keys.len() ==> (#[trigger] keys[i]) < nk && idx.contains_key(keys[i]) && idx[keys[i]] == i
    &&& forall|k: u64| #[trigger] idx.contains_key(k) ==> idx[k] < keys.len() && keys[idx[k] as int] == k
}

/// The keys are all of residue `p` modulo `np`.
pub open spec fn kres(keys: Seq<u64>, np: int, p: int) -> bool {
    forall|i: int| 0 <= i < keys.len() ==> (#[trigger] keys[i]) as int % np == p
}

/// Each key's amount, count and absolute amount over rows `lo..x` (the absolute amount within `i128`).
pub open spec fn svals_ok(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, mas: Seq<u128>, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, lo: int, x: int) -> bool
{
    forall|i: int| 0 <= i < keys.len() ==> #[trigger] acc[i] as int == ssum(sv, ps, greps, ylo, w, keys[i] as int, 1, lo, x)
        && cnt[i] as int == ssum(sv, ps, greps, ylo, w, keys[i] as int, 0, lo, x)
        && mas[i] as int == ssum(sv, ps, greps, ylo, w, keys[i] as int, 2, lo, x) && mas[i] as int <= i128_max()
}

/// Every qualifying row of `lo..x` lies in a slot.
pub open spec fn slots_cover(greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int) -> bool {
    forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x) > 0 ==>
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w
}

/// The table holds the slots of residue `p` modulo `np` of rows `lo..x`: each key its sums; a slot of the residue
/// without a key has no qualifying row; every qualifying row lies in a slot.
pub open spec fn stab_ok(t: STab, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int) -> bool {
    &&& w >= 1 && np >= 1 && 0 <= p < np
    &&& t.acc@.len() == t.keys@.len() && t.cnt@.len() == t.keys@.len() && t.mas@.len() == t.keys@.len()
    &&& sidx_ok(t.keys@, t.idx@, greps.len() * w) && kres(t.keys@, np, p)
    &&& svals_ok(t.keys@, t.acc@, t.cnt@, t.mas@, greps, ylo, w, sv, ps, lo, x)
    &&& forall|k: int| 0 <= k < greps.len() * w && k % np == p && !t.idx@.contains_key(k as u64) ==>
        #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, x) == 0
    &&& slots_cover(greps, ylo, w, sv, ps, lo, x)
}

/// The empty table of residue `p` modulo `np`.
pub fn stab_new(np: u64, p: u64, Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>) -> (t: STab)
    requires w >= 1, 1 <= np, p < np,
    ensures stab_ok(t, np as int, p as int, greps, ylo, w, sv, ps, lo, lo),
{
    proof { broadcast use vstd::std_specs::hash::axiom_u64_obeys_hash_table_key_model; }
    let t = STab { idx: HashMapWithView::new(), keys: Vec::new(), acc: Vec::new(), cnt: Vec::new(), mas: Vec::new() };
    proof {
        assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, lo) > 0 implies
            exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {}
    }
    t
}

/// Row `x` (qualifying, group slot `g`, year offset `yi`) adds to slot `g * w + yi` only.
pub proof fn lemma_skey_next(greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int,
    g: int, yi: int, k: int, wv: int)
    requires
        lo <= x, w >= 1, greps_distinct(greps), 0 <= k < greps.len() * w,
        line_qual(sv, ps, x), 0 <= g < greps.len(), grp(sv, x) == greps[g] as int, yr(sv, x) == ylo + yi, 0 <= yi < w,
    ensures
        ssum(sv, ps, greps, ylo, w, k, wv, lo, x + 1) == ssum(sv, ps, greps, ylo, w, k, wv, lo, x)
            + (if k == g * w + yi { wval(wv, line_val(sv, x)) } else { 0 }),
{
    lemma_gslot(g, yi, w, greps.len() as int);
    let gi = k / w;
    let yj = k % w;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, w);
    assert(0 <= yj < w);
    assert(0 <= gi < greps.len()) by (nonlinear_arith) requires 0 <= k < greps.len() * w, w >= 1, gi == k / w;
    lemma_tsum_next(sv, ps, greps[gi] as int, ylo + yj, wv, lo, x);
    if k == g * w + yi {
        assert(gi == g && yj == yi);
    } else {
        if greps[gi] as int == greps[g] as int && yj == yi {
            assert(gi == g);
            assert(gi * w == w * gi) by (nonlinear_arith);
            assert(k == gi * w + yj);
        }
        assert(tterm(sv, ps, greps[gi] as int, ylo + yj, wv, x) == 0);
    }
}

/// A row that does not qualify leaves the table as it is.
pub proof fn lemma_stab_skip(t: STab, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int)
    requires stab_ok(t, 1, 0, greps, ylo, w, sv, ps, lo, x), lo <= x, !line_qual(sv, ps, x),
    ensures stab_ok(t, 1, 0, greps, ylo, w, sv, ps, lo, x + 1),
{
    assert forall|i: int| 0 <= i < t.keys@.len() implies #[trigger] t.acc@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 1, lo, x + 1)
        && t.cnt@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 0, lo, x + 1)
        && t.mas@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 2, lo, x + 1) && t.mas@[i] as int <= i128_max() by {
        let k = t.keys@[i] as int;
        assert(t.acc@[i] as int == ssum(sv, ps, greps, ylo, w, k, 1, lo, x));
        lemma_tsum_next(sv, ps, greps[k / w] as int, ylo + k % w, 1, lo, x);
        lemma_tsum_next(sv, ps, greps[k / w] as int, ylo + k % w, 0, lo, x);
        lemma_tsum_next(sv, ps, greps[k / w] as int, ylo + k % w, 2, lo, x);
        assert(tterm(sv, ps, greps[k / w] as int, ylo + k % w, 1, x) == 0);
        assert(tterm(sv, ps, greps[k / w] as int, ylo + k % w, 0, x) == 0);
        assert(tterm(sv, ps, greps[k / w] as int, ylo + k % w, 2, x) == 0);
    }
    assert forall|k: int| 0 <= k < greps.len() * w && k % 1 == 0 && !t.idx@.contains_key(k as u64) implies #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, x + 1) == 0 by {
        assert(ssum(sv, ps, greps, ylo, w, k, 0, lo, x) == 0);
        lemma_tsum_next(sv, ps, greps[k / w] as int, ylo + k % w, 0, lo, x);
    }
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x + 1) > 0 implies
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {
        lemma_tsum_next(sv, ps, a, y, 0, lo, x);
    }
}

/// Adds qualifying row `x` (group slot `g`, year offset `yi`, amount `v`) to the table (`false` on overflow).
pub fn stab_add(t: &mut STab, g: usize, yi: usize, w: usize, v: i128,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(lo): Ghost<int>, Ghost(x): Ghost<int>) -> (ok: bool)
    requires
        stab_ok(*old(t), 1, 0, greps, ylo, w as int, sv, ps, lo, x), lo <= x, greps_distinct(greps),
        line_qual(sv, ps, x), g < greps.len(), grp(sv, x) == greps[g as int] as int, yr(sv, x) == ylo + yi, line_val(sv, x) == v,
        yi < w, greps.len() * w <= 0x1_0000_0000_0000, -0x20_0000_0000_0000_0000_0000_0000 < v < 0x20_0000_0000_0000_0000_0000_0000,
    ensures ok ==> stab_ok(*final(t), 1, 0, greps, ylo, w as int, sv, ps, lo, x + 1),
{
    let av: u128 = if v < 0 { (0 - v) as u128 } else { v as u128 };
    proof {
        lemma_gslot(g as int, yi as int, w as int, greps.len() as int);
        assert((g as int) * (w as int) >= 0) by (nonlinear_arith) requires g >= 0, w >= 0;
        assert(av as int == abs(v as int));
        assert(wval(2, v as int) == av as int);
    }
    let k: u64 = (g as u64) * (w as u64) + (yi as u64);
    let ghost ks = k as int;
    let ghost k0 = t.keys@;
    let ghost a0 = t.acc@;
    let ghost c0 = t.cnt@;
    let ghost m0 = t.mas@;
    let ghost i0 = t.idx@;
    let ghost nk = greps.len() * w;
    let ghost wi = w as int;
    match t.idx.get(&k) {
        Some(ip) => {
            let i = *ip;
            if i >= t.acc.len() || i >= t.cnt.len() || i >= t.mas.len() {
                return false;
            }
            let a = t.acc[i];
            let c = t.cnt[i];
            let m = t.mas[i];
            if c == u64::MAX || (v > 0 && a > i128::MAX - v) || (v < 0 && a < i128::MIN - v) || m > i128::MAX as u128
                || av > i128::MAX as u128 - m {
                return false;
            }
            t.acc.set(i, a + v);
            t.cnt.set(i, c + 1);
            t.mas.set(i, m + av);
            proof {
                assert(k0[i as int] == k);
                assert forall|j: int| 0 <= j < k0.len() implies #[trigger] t.acc@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 1, lo, x + 1)
                    && t.cnt@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 0, lo, x + 1)
                    && t.mas@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 2, lo, x + 1) && t.mas@[j] as int <= i128_max() by {
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, k0[j] as int, 1);
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, k0[j] as int, 0);
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, k0[j] as int, 2);
                    assert(a0[j] as int == ssum(sv, ps, greps, ylo, wi, k0[j] as int, 1, lo, x));
                    if j != i as int { assert(k0[j] != k); }
                }
            }
        },
        None => {
            let i = t.keys.len();
            t.keys.push(k);
            t.acc.push(v);
            t.cnt.push(1);
            t.mas.push(av);
            t.idx.insert(k, i);
            proof {
                assert(ssum(sv, ps, greps, ylo, wi, k as int, 0, lo, x) == 0);
                lemma_tsum_bounds(sv, ps, greps[(k as int) / wi] as int, ylo + (k as int) % wi, lo, x);
                assert forall|j: int| 0 <= j < t.keys@.len() implies (#[trigger] t.keys@[j]) < nk && t.idx@.contains_key(t.keys@[j])
                    && t.idx@[t.keys@[j]] == j by {
                    if j < k0.len() { assert(t.keys@[j] == k0[j]); assert(k0[j] != k); }
                }
                assert forall|kk: u64| #[trigger] t.idx@.contains_key(kk) implies t.idx@[kk] < t.keys@.len() && t.keys@[t.idx@[kk] as int] == kk by {
                    if kk != k { assert(i0.contains_key(kk)); }
                }
                assert forall|j: int| 0 <= j < t.keys@.len() implies #[trigger] t.acc@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 1, lo, x + 1)
                    && t.cnt@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 0, lo, x + 1)
                    && t.mas@[j] as int == ssum(sv, ps, greps, ylo, wi, t.keys@[j] as int, 2, lo, x + 1) && t.mas@[j] as int <= i128_max() by {
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, t.keys@[j] as int, 1);
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, t.keys@[j] as int, 0);
                    lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, t.keys@[j] as int, 2);
                    if j < k0.len() {
                        assert(t.keys@[j] == k0[j]); assert(k0[j] != k);
                        assert(a0[j] as int == ssum(sv, ps, greps, ylo, wi, k0[j] as int, 1, lo, x));
                    }
                }
                assert forall|j: int| 0 <= j < t.keys@.len() implies (#[trigger] t.keys@[j]) as int % 1 == 0 by {}
            }
        },
    }
    proof {
        assert forall|kk: int| 0 <= kk < nk && kk % 1 == 0 && !t.idx@.contains_key(kk as u64) implies #[trigger] ssum(sv, ps, greps, ylo, wi, kk, 0, lo, x + 1) == 0 by {
            assert(kk != ks as int);
            assert(!i0.contains_key(kk as u64));
            lemma_skey_next(greps, ylo, wi, sv, ps, lo, x, g as int, yi as int, kk, 0);
        }
        assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x + 1) > 0 implies
            exists|g2: int| 0 <= g2 < greps.len() && greps[g2] == a && ylo <= y < ylo + wi by {
            lemma_tsum_next(sv, ps, a, y, 0, lo, x);
            if !(a == greps[g as int] as int && y == ylo + yi) {
                assert(tterm(sv, ps, a, y, 0, x) == 0);
            }
        }
    }
    true
}

// ------------------------------------------------------------------------------------------------ the stage

/// The rows of gap `i` (no record of their keys) leave the table as it is.
pub proof fn lemma_gap_skip_s(t: STab, greps: Seq<usize>, ylo: int, w: int, c: Cols, ks: KeySrc,
    sv: StoresView, ps: Seq<Literal>, lo: int, cand: Seq<u32>, n: int, b0: int, b1: int, i: int, x: int)
    requires
        cols_ok(c, sv), recs_ok(ks, greps, sv, ps), cands_ok(cand, n, b0, b1, ks, sv), 0 <= i <= n, b1 <= n_l(sv), lo <= b0, 0 <= b0,
        gap_lo(cand, b0, i) <= x <= gap_hi(cand, n, b0, b1, i),
        stab_ok(t, 1, 0, greps, ylo, w, sv, ps, lo, gap_lo(cand, b0, i)),
    ensures stab_ok(t, 1, 0, greps, ylo, w, sv, ps, lo, x),
    decreases x - gap_lo(cand, b0, i),
{
    if x > gap_lo(cand, b0, i) {
        lemma_gap_skip_s(t, greps, ylo, w, c, ks, sv, ps, lo, cand, n, b0, b1, i, x - 1);
        let l = x - 1;
        assert(in_gap(cand, n, b0, b1, i, l));
        assert(no_rec(ks, sv, l));
        if line_qual(sv, ps, l) { lemma_qual_needs(ks, greps, c, sv, ps, l); }
        lemma_stab_skip(t, greps, ylo, w, sv, ps, lo, l);
    }
}

/// Candidate row `l` (record id `id`, orders row `o`, both found) into the table.
fn acc_row_s(c: &Cols, recs: &Vec<Vec<i64>>, yt: &YTab, l: usize, id: u64, o: u64, t: &mut STab, ng: usize,
    Ghost(ks): Ghost<KeySrc>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>)
    -> (ok: bool)
    requires
        cols_ok(*c, sv), ytab2_ok(*yt), greps_distinct(greps), ng == greps.len(),
        greps.len() * yt.w <= 0x1_0000_0000_0000, lo <= l < c.nl,
        irec(recs@, id as int, greps, sv, ps, lpk(sv)[l as int], lsk(sv)[l as int]),
        o < n_o(sv), ok(sv)[o as int] == lok(sv)[l as int],
        stab_ok(*old(t), 1, 0, greps, yt.ylo as int, yt.w as int, sv, ps, lo, l as int),
    ensures ok ==> stab_ok(*final(t), 1, 0, greps, yt.ylo as int, yt.w as int, sv, ps, lo, l + 1),
{
    proof { lemma_qual_from(recs@[id as int / (HI as int)]@, id as int % (HI as int), greps, *c, sv, ps, l as int, o as int); }
    let ci = (id / HI) as usize;
    let rec: &Vec<i64> = &recs[ci];
    let rl = rec.len();
    let i4 = 4 * (id % HI);
    proof { assert(4 * (id as int % (HI as int)) + 4 <= rec@.len()); }
    let ri = i4 as usize;
    let cost = rec[ri + 2];
    let slot = rec[ri + 3];
    proof {
        assert(ci as int == id as int / (HI as int));
        assert(rec@ == recs@[ci as int]@);
        assert(r4(rec@, id as int % (HI as int), 3) == slot && r4(rec@, id as int % (HI as int), 2) == cost);
        assert(0 <= slot);
    }
    let yi = match year_off(yt, c.odate[o as usize]) { Some(yi) => yi, None => { return false; } };
    let v = match amount_exec(c.lprice[l], c.ldisc[l], cost, c.lqty[l]) { Some(v) => v, None => { return false; } };
    if slot < 0 || slot as u64 >= ng as u64 {
        return false;
    }
    let g = slot as usize;
    proof {
        let vv = recs@[id as int / (HI as int)]@;
        assert(vv == rec@);
        assert(r4(vv, id as int % (HI as int), 3) == slot);
        assert(grp(sv, l as int) == greps[g as int] as int);
    }
    stab_add(t, g, yi, yt.w, v, Ghost(greps), Ghost(yt.ylo as int), Ghost(sv), Ghost(ps), Ghost(lo), Ghost(l as int))
}

/// Stage 4 into a sparse table: the rows of `b0..b1` (`false`: a year outside the table or a bound exceeded).
pub fn stage_acc_s(c: &Cols, recs: &Vec<Vec<i64>>, yt: &YTab, b0: usize, b1: usize, cand: &Vec<u32>, rid: &Vec<u64>, orow: &Vec<u64>,
    n: usize, t: &mut STab, ng: usize,
    Ghost(ks): Ghost<KeySrc>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>)
    -> (ok: bool)
    requires
        cols_ok(*c, sv), recs_ok(ks, greps, sv, ps), ytab2_ok(*yt), greps_distinct(greps), ng == greps.len(),
        greps.len() * yt.w <= 0x1_0000_0000_0000, b1 <= c.nl, lo <= b0,
        cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv), irids_ok(rid@, cand@, n as int, b0 as int, recs@, ks, greps, sv, ps),
        orows_ok(orow@, rid@, cand@, n as int, b0 as int, sv),
        stab_ok(*old(t), 1, 0, greps, yt.ylo as int, yt.w as int, sv, ps, lo, b0 as int),
    ensures ok ==> stab_ok(*final(t), 1, 0, greps, yt.ylo as int, yt.w as int, sv, ps, lo, b1 as int),
{
    let ghost ylo = yt.ylo as int;
    let ghost w = yt.w as int;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, cols_ok(*c, sv), recs_ok(ks, greps, sv, ps), ytab2_ok(*yt), ylo == yt.ylo, w == yt.w,
            greps_distinct(greps), ng == greps.len(), greps.len() * yt.w <= 0x1_0000_0000_0000, b1 <= c.nl, lo <= b0,
            cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv), irids_ok(rid@, cand@, n as int, b0 as int, recs@, ks, greps, sv, ps),
            orows_ok(orow@, rid@, cand@, n as int, b0 as int, sv),
            stab_ok(*t, 1, 0, greps, ylo, w, sv, ps, lo, gap_lo(cand@, b0 as int, i as int)),
        decreases n - i,
    {
        let l = b0 + cand[i] as usize;
        proof {
            lemma_gap_order(cand@, n as int, b0 as int, b1 as int, ks, sv, i as int);
            lemma_gap_skip_s(*t, greps, ylo, w, *c, ks, sv, ps, lo, cand@, n as int, b0 as int, b1 as int, i as int, l as int);
        }
        let id = rid[i];
        let o = orow[i];
        if id != u64::MAX && o != u64::MAX {
            if !acc_row_s(c, recs, yt, l, id, o, t, ng, Ghost(ks), Ghost(greps), Ghost(sv), Ghost(ps), Ghost(lo)) {
                return false;
            }
        } else {
            proof {
                if line_qual(sv, ps, l as int) {
                    lemma_qual_needs(ks, greps, *c, sv, ps, l as int);
                }
                lemma_stab_skip(*t, greps, ylo, w, sv, ps, lo, l as int);
            }
        }
        proof { assert(gap_lo(cand@, b0 as int, i + 1) == l + 1); }
        i = i + 1;
    }
    proof {
        lemma_gap_order(cand@, n as int, b0 as int, b1 as int, ks, sv, n as int);
        lemma_gap_skip_s(*t, greps, ylo, w, *c, ks, sv, ps, lo, cand@, n as int, b0 as int, b1 as int, n as int, b1 as int);
    }
    true
}

// ------------------------------------------------------------------------------------------------ the task

/// The sparse table of lineitem rows `lo..hi`; the task allocates its block buffers and its table in `run`.
pub struct LineTaskS {
    pub c: Cols,
    pub bits: Arc<Vec<u64>>,
    pub ppos: bool,
    pub pbase: i64,
    pub kf: Arc<KFilter>,
    pub hps: Arc<HIndex>,
    pub recs: Arc<Vec<Vec<i64>>>,
    pub nch: usize,
    pub it: Arc<Vec<Vec<i64>>>,
    pub use_it: bool,
    pub ol: Arc<OLook>,
    pub yt: Arc<YTab>,
    pub ng: usize,
    pub greps: Ghost<Seq<usize>>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

pub struct LineOutS {
    pub t: STab,
    pub ok: bool,
}

impl WorkerTask for LineTaskS {
    type Output = LineOutS;

    open spec fn pre(&self) -> bool {
        &&& scan_ctx(self.c, self.bits@, self.ppos, self.pbase, *self.kf, *self.hps, rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.use_it ==> itab_ok(self.it@, *self.hps, rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.c.nl && olook_ok(*self.ol, self.c) && ol_full(*self.ol) && ytab2_ok(*self.yt) && greps_distinct(self.greps@)
        &&& self.ng == self.greps@.len() && self.ng * self.yt.w <= 0x1_0000_0000_0000
    }

    open spec fn post(&self, out: LineOutS) -> bool {
        out.ok ==> stab_ok(out.t, 1, 0, self.greps@, self.yt.ylo as int, self.yt.w as int, self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: LineOutS) {
        let LineTaskS { c, bits, ppos, pbase, kf, hps, recs, nch, it, use_it, ol, yt, ng, greps, lo, hi, sv, ps } = self;
        let ghost svv = sv@;
        let ghost psv = ps@;
        let ghost gr = greps@;
        let bits: &Vec<u64> = &*bits;
        let kf: &KFilter = &*kf;
        let hps: &HIndex = &*hps;
        let ol: &OLook = &*ol;
        let yt: &YTab = &*yt;
        let ks = KeySrc::Chunks { ch: recs.clone(), nch };
        let it: &Vec<Vec<i64>> = &*it;
        let rv: &Vec<Vec<i64>> = &*recs;
        let SBufs { mut cand, mut rid, mut orow } = new_sbufs();
        let mut t = stab_new(1, 0, Ghost(gr), Ghost(yt.ylo as int), Ghost(yt.w as int), Ghost(svv), Ghost(psv), Ghost(lo as int));
        // one loop per lookup layout: no layout test inside the block loop
        if use_it {
            let mut b0 = lo;
            while b0 < hi
                invariant
                    lo <= b0 <= hi <= c.nl, scan_ctx(c, bits@, ppos, pbase, *kf, *hps, ks, gr, svv, psv), itab_ok(it@, *hps, ks, gr, svv, psv),
                    olook_ok(*ol, c), ol_full(*ol), ytab2_ok(*yt), greps_distinct(gr), ng == gr.len(), gr.len() * yt.w <= 0x1_0000_0000_0000,
                    cand@.len() == SBLK, rid@.len() == SBLK, orow@.len() == SBLK,
                    stab_ok(t, 1, 0, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int, b0 as int),
                decreases hi - b0,
            {
                let b1 = if hi - b0 > SBLK { b0 + SBLK } else { hi };
                let n = stage_filter2(&c, bits, ppos, pbase, kf, &ks, b0, b1, &mut cand, Ghost(*hps), Ghost(gr), Ghost(svv), Ghost(psv));
                stage_find_it(&c, hps, it, b0, b1, &cand, n, &mut rid, Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv));
                stage_find_o(&c, ol, b0, b1, &cand, &rid, n, &mut orow, Ghost(ks), Ghost(svv));
                if !stage_acc_s(&c, it, yt, b0, b1, &cand, &rid, &orow, n, &mut t, ng,
                    Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int)) {
                    return LineOutS { t, ok: false };
                }
                b0 = b1;
            }
        } else {
            let mut b0 = lo;
            while b0 < hi
                invariant
                    lo <= b0 <= hi <= c.nl, scan_ctx(c, bits@, ppos, pbase, *kf, *hps, ks, gr, svv, psv), ks->ch@ == rv@,
                    olook_ok(*ol, c), ol_full(*ol), ytab2_ok(*yt), greps_distinct(gr), ng == gr.len(), gr.len() * yt.w <= 0x1_0000_0000_0000,
                    cand@.len() == SBLK, rid@.len() == SBLK, orow@.len() == SBLK,
                    stab_ok(t, 1, 0, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int, b0 as int),
                decreases hi - b0,
            {
                let b1 = if hi - b0 > SBLK { b0 + SBLK } else { hi };
                let n = stage_filter2(&c, bits, ppos, pbase, kf, &ks, b0, b1, &mut cand, Ghost(*hps), Ghost(gr), Ghost(svv), Ghost(psv));
                stage_find_ps(&c, hps, &ks, b0, b1, &cand, n, &mut rid, Ghost(svv));
                proof { lemma_irids(rid@, cand@, n as int, b0 as int, ks, gr, svv, psv); }
                stage_find_o(&c, ol, b0, b1, &cand, &rid, n, &mut orow, Ghost(ks), Ghost(svv));
                if !stage_acc_s(&c, rv, yt, b0, b1, &cand, &rid, &orow, n, &mut t, ng,
                    Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int)) {
                    return LineOutS { t, ok: false };
                }
                b0 = b1;
            }
        }
        LineOutS { t, ok: true }
    }
}

// ------------------------------------------------------------------------------------------------ the merge

/// Slot `k` is among the first `i` keys of table `o`.
pub open spec fn in_pre(o: STab, i: int, k: int) -> bool {
    o.idx@.contains_key(k as u64) && o.idx@[k as u64] < i
}

/// Sum `wv` of slot `k` in a table under merge: rows `lo..mid`, plus rows `mid..hi` when the slot is among the first
/// `i` keys of `o`.
pub open spec fn msum_k(o: STab, i: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, k: int, wv: int,
    lo: int, mid: int, hi: int) -> int
{
    ssum(sv, ps, greps, ylo, w, k, wv, lo, mid) + (if in_pre(o, i, k) { ssum(sv, ps, greps, ylo, w, k, wv, mid, hi) } else { 0 })
}

/// A residue table (keys, sums, positions) under merge with the first `i` keys of `o`.
pub open spec fn smerge_v(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, mas: Seq<u128>, idx: Map<u64, usize>, o: STab, i: int,
    np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int) -> bool
{
    &&& w >= 1 && np >= 1 && 0 <= p < np && acc.len() == keys.len() && cnt.len() == keys.len() && mas.len() == keys.len()
    &&& sidx_ok(keys, idx, greps.len() * w) && kres(keys, np, p)
    &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] acc[j] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[j] as int, 1, lo, mid, hi)
        && cnt[j] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[j] as int, 0, lo, mid, hi)
        && mas[j] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[j] as int, 2, lo, mid, hi) && mas[j] as int <= i128_max()
    &&& forall|k: int| 0 <= k < greps.len() * w && k % np == p && !idx.contains_key(k as u64) ==>
        #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, mid) == 0 && !in_pre(o, i, k)
}

/// The first `i + 1` keys of `o` are the first `i` and key `i`.
proof fn lemma_in_pre_next(o: STab, i: int, kk: int, nk: int)
    requires sidx_ok(o.keys@, o.idx@, nk), 0 <= i < o.keys@.len(), 0 <= kk < nk, nk <= 0x1_0000_0000_0000,
    ensures
        in_pre(o, i + 1, kk) == (in_pre(o, i, kk) || kk == o.keys@[i] as int),
        !in_pre(o, i, o.keys@[i] as int), o.keys@[i] < nk,
{
    let k = o.keys@[i];
    assert(o.idx@.contains_key(k) && o.idx@[k] == i);
    if o.idx@.contains_key(kk as u64) && o.idx@[kk as u64] == i {
        assert(o.keys@[o.idx@[kk as u64] as int] == kk as u64);
    }
}

/// Merging starts from the residue table of rows `lo..mid`.
proof fn lemma_smerge_init(t: STab, o: STab, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>,
    lo: int, mid: int, hi: int)
    requires stab_ok(t, np, p, greps, ylo, w, sv, ps, lo, mid),
    ensures smerge_v(t.keys@, t.acc@, t.cnt@, t.mas@, t.idx@, o, 0, np, p, greps, ylo, w, sv, ps, lo, mid, hi),
{
    assert forall|j: int| 0 <= j < t.keys@.len() implies #[trigger] t.acc@[j] as int == msum_k(o, 0, greps, ylo, w, sv, ps, t.keys@[j] as int, 1, lo, mid, hi)
        && t.cnt@[j] as int == msum_k(o, 0, greps, ylo, w, sv, ps, t.keys@[j] as int, 0, lo, mid, hi)
        && t.mas@[j] as int == msum_k(o, 0, greps, ylo, w, sv, ps, t.keys@[j] as int, 2, lo, mid, hi) && t.mas@[j] as int <= i128_max() by {
        let k = t.keys@[j] as int;
        assert(t.acc@[j] as int == ssum(sv, ps, greps, ylo, w, k, 1, lo, mid));
        assert(!in_pre(o, 0, k));
    }
    assert forall|k: int| 0 <= k < greps.len() * w && k % np == p && !t.idx@.contains_key(k as u64) implies
        #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, mid) == 0 && !in_pre(o, 0, k) by {
        assert(!in_pre(o, 0, k));
    }
}

/// Key `i` of `o` is of another residue: the table is as it was, now with the first `i + 1` keys of `o`.
proof fn lemma_smerge_skip(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, mas: Seq<u128>, idx: Map<u64, usize>,
    o: STab, i: int, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int)
    requires
        smerge_v(keys, acc, cnt, mas, idx, o, i, np, p, greps, ylo, w, sv, ps, lo, mid, hi), stab_ok(o, 1, 0, greps, ylo, w, sv, ps, mid, hi),
        greps.len() * w <= 0x1_0000_0000_0000, 0 <= i < o.keys@.len(), o.keys@[i] as int % np != p,
    ensures smerge_v(keys, acc, cnt, mas, idx, o, i + 1, np, p, greps, ylo, w, sv, ps, lo, mid, hi),
{
    let nk = greps.len() * w;
    assert forall|j: int| 0 <= j < keys.len() implies #[trigger] acc[j] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[j] as int, 1, lo, mid, hi)
        && cnt[j] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[j] as int, 0, lo, mid, hi)
        && mas[j] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[j] as int, 2, lo, mid, hi) && mas[j] as int <= i128_max() by {
        lemma_in_pre_next(o, i, keys[j] as int, nk);
        assert(acc[j] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[j] as int, 1, lo, mid, hi));
        assert(keys[j] as int % np == p);
    }
    assert forall|kk: int| 0 <= kk < nk && kk % np == p && !idx.contains_key(kk as u64) implies
        #[trigger] ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i + 1, kk) by {
        lemma_in_pre_next(o, i, kk, nk);
        assert(ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i, kk));
    }
}

/// Key `i` of `o` (of the residue) is at position `j` of the table: its sums of `mid..hi` added there.
proof fn lemma_smerge_hit(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, mas: Seq<u128>, idx: Map<u64, usize>,
    acc2: Seq<i128>, cnt2: Seq<u64>, mas2: Seq<u128>,
    o: STab, i: int, j: int, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int)
    requires
        smerge_v(keys, acc, cnt, mas, idx, o, i, np, p, greps, ylo, w, sv, ps, lo, mid, hi), stab_ok(o, 1, 0, greps, ylo, w, sv, ps, mid, hi),
        greps.len() * w <= 0x1_0000_0000_0000, 0 <= i < o.keys@.len(), 0 <= j < keys.len(), keys[j] == o.keys@[i],
        acc2 == acc.update(j, (acc[j] + o.acc@[i]) as i128), cnt2 == cnt.update(j, (cnt[j] + o.cnt@[i]) as u64),
        mas2 == mas.update(j, (mas[j] + o.mas@[i]) as u128),
        i128::MIN <= acc[j] + o.acc@[i] <= i128::MAX, cnt[j] + o.cnt@[i] <= u64::MAX, mas[j] + o.mas@[i] <= i128::MAX,
    ensures smerge_v(keys, acc2, cnt2, mas2, idx, o, i + 1, np, p, greps, ylo, w, sv, ps, lo, mid, hi),
{
    let nk = greps.len() * w;
    let k = o.keys@[i];
    lemma_in_pre_next(o, i, k as int, nk);
    assert(o.acc@[i] as int == ssum(sv, ps, greps, ylo, w, k as int, 1, mid, hi));
    assert(acc[j] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[j] as int, 1, lo, mid, hi));
    assert forall|q: int| 0 <= q < keys.len() implies #[trigger] acc2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[q] as int, 1, lo, mid, hi)
        && cnt2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[q] as int, 0, lo, mid, hi)
        && mas2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, keys[q] as int, 2, lo, mid, hi) && mas2[q] as int <= i128_max() by {
        lemma_in_pre_next(o, i, keys[q] as int, nk);
        assert(acc[q] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[q] as int, 1, lo, mid, hi));
        if q != j {
            assert(idx[keys[q]] == q && idx[keys[j]] == j);
        }
    }
    assert forall|kk: int| 0 <= kk < nk && kk % np == p && !idx.contains_key(kk as u64) implies
        #[trigger] ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i + 1, kk) by {
        lemma_in_pre_next(o, i, kk, nk);
        assert(idx.contains_key(keys[j]));
        assert(ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i, kk));
        if kk == o.keys@[i] as int { assert(kk as u64 == o.keys@[i]); }
    }
}

/// Key `i` of `o` (of the residue) is not in the table: it is added with its sums of `mid..hi` (none of `lo..mid`).
proof fn lemma_smerge_new(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, mas: Seq<u128>, idx: Map<u64, usize>, jn: usize,
    o: STab, i: int, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int)
    requires
        smerge_v(keys, acc, cnt, mas, idx, o, i, np, p, greps, ylo, w, sv, ps, lo, mid, hi), stab_ok(o, 1, 0, greps, ylo, w, sv, ps, mid, hi),
        greps.len() * w <= 0x1_0000_0000_0000, 0 <= i < o.keys@.len(), !idx.contains_key(o.keys@[i]), jn as int == keys.len(),
        o.keys@[i] as int % np == p,
    ensures smerge_v(keys.push(o.keys@[i]), acc.push(o.acc@[i]), cnt.push(o.cnt@[i]), mas.push(o.mas@[i]), idx.insert(o.keys@[i], jn),
        o, i + 1, np, p, greps, ylo, w, sv, ps, lo, mid, hi),
{
    let nk = greps.len() * w;
    let k = o.keys@[i];
    let (k2, a2, c2, m2, i2) = (keys.push(k), acc.push(o.acc@[i]), cnt.push(o.cnt@[i]), mas.push(o.mas@[i]), idx.insert(k, jn));
    lemma_in_pre_next(o, i, k as int, nk);
    assert(o.acc@[i] as int == ssum(sv, ps, greps, ylo, w, k as int, 1, mid, hi));
    assert(ssum(sv, ps, greps, ylo, w, k as int, 0, lo, mid) == 0);
    lemma_tsum_bounds(sv, ps, greps[(k as int) / w] as int, ylo + (k as int) % w, lo, mid);
    assert forall|q: int| 0 <= q < k2.len() implies (#[trigger] k2[q]) < nk && i2.contains_key(k2[q]) && i2[k2[q]] == q by {
        if q < keys.len() { assert(k2[q] == keys[q]); assert(idx.contains_key(keys[q])); assert(keys[q] != k); } else { assert(k2[q] == k); }
    }
    assert forall|kk: u64| #[trigger] i2.contains_key(kk) implies i2[kk] < k2.len() && k2[i2[kk] as int] == kk by {
        if kk != k { assert(idx.contains_key(kk)); }
    }
    assert forall|q: int| 0 <= q < k2.len() implies (#[trigger] k2[q]) as int % np == p by {
        if q < keys.len() { assert(k2[q] == keys[q]); }
    }
    assert forall|q: int| 0 <= q < k2.len() implies #[trigger] a2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, k2[q] as int, 1, lo, mid, hi)
        && c2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, k2[q] as int, 0, lo, mid, hi)
        && m2[q] as int == msum_k(o, i + 1, greps, ylo, w, sv, ps, k2[q] as int, 2, lo, mid, hi) && m2[q] as int <= i128_max() by {
        lemma_in_pre_next(o, i, k2[q] as int, nk);
        if q < keys.len() {
            assert(k2[q] == keys[q] && a2[q] == acc[q] && c2[q] == cnt[q] && m2[q] == mas[q]);
            assert(acc[q] as int == msum_k(o, i, greps, ylo, w, sv, ps, keys[q] as int, 1, lo, mid, hi));
            assert(idx.contains_key(keys[q]));
        }
    }
    assert forall|kk: int| 0 <= kk < nk && kk % np == p && !i2.contains_key(kk as u64) implies
        #[trigger] ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i + 1, kk) by {
        lemma_in_pre_next(o, i, kk, nk);
        assert(!idx.contains_key(kk as u64));
        assert(ssum(sv, ps, greps, ylo, w, kk, 0, lo, mid) == 0 && !in_pre(o, i, kk));
        if kk == k as int { assert(kk as u64 == k); }
    }
}

/// Every key of `o` merged: the residue table holds rows `lo..hi` (sums, empty slots).
proof fn lemma_smerge_done(t: STab, o: STab, np: int, p: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>,
    lo: int, mid: int, hi: int)
    requires
        smerge_v(t.keys@, t.acc@, t.cnt@, t.mas@, t.idx@, o, o.keys@.len() as int, np, p, greps, ylo, w, sv, ps, lo, mid, hi),
        stab_ok(o, 1, 0, greps, ylo, w, sv, ps, mid, hi), lo <= mid <= hi,
    ensures
        svals_ok(t.keys@, t.acc@, t.cnt@, t.mas@, greps, ylo, w, sv, ps, lo, hi),
        forall|k: int| 0 <= k < greps.len() * w && k % np == p && !t.idx@.contains_key(k as u64) ==>
            #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, hi) == 0,
{
    let n = o.keys@.len() as int;
    assert forall|i: int| 0 <= i < t.keys@.len() implies #[trigger] t.acc@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 1, lo, hi)
        && t.cnt@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 0, lo, hi)
        && t.mas@[i] as int == ssum(sv, ps, greps, ylo, w, t.keys@[i] as int, 2, lo, hi) && t.mas@[i] as int <= i128_max() by {
        let k = t.keys@[i] as int;
        assert(k as u64 == t.keys@[i]);
        let (a, y) = (greps[k / w] as int, ylo + k % w);
        assert(t.acc@[i] as int == msum_k(o, n, greps, ylo, w, sv, ps, k, 1, lo, mid, hi));
        lemma_tsum_split(sv, ps, a, y, 1, lo, mid, hi);
        lemma_tsum_split(sv, ps, a, y, 0, lo, mid, hi);
        lemma_tsum_split(sv, ps, a, y, 2, lo, mid, hi);
        if !in_pre(o, n, k) {
            if o.idx@.contains_key(k as u64) { assert(o.idx@[k as u64] < n); }
            assert(k < greps.len() * w);
            assert(ssum(sv, ps, greps, ylo, w, k, 0, mid, hi) == 0);
            lemma_tsum_bounds(sv, ps, a, y, mid, hi);
        }
    }
    assert forall|k: int| 0 <= k < greps.len() * w && k % np == p && !t.idx@.contains_key(k as u64) implies
        #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, lo, hi) == 0 by {
        lemma_tsum_split(sv, ps, greps[k / w] as int, ylo + k % w, 0, lo, mid, hi);
        assert(ssum(sv, ps, greps, ylo, w, k, 0, lo, mid) == 0);
        assert(!in_pre(o, n, k));
        if o.idx@.contains_key(k as u64) { assert(o.idx@[k as u64] < n); }
        assert(k % 1 == 0);
        assert(ssum(sv, ps, greps, ylo, w, k, 0, mid, hi) == 0);
    }
}

/// Adds the keys of residue `p` modulo `np` of `o` (rows `mid..hi`) to the residue table `t` (rows `lo..mid`): `t`
/// then holds rows `lo..hi` (`false` on overflow).
fn merge_part(t: &mut STab, o: &STab, np: u64, p: u64, Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (ok: bool)
    requires
        stab_ok(*old(t), np as int, p as int, greps, ylo, w, sv, ps, lo, mid), stab_ok(*o, 1, 0, greps, ylo, w, sv, ps, mid, hi),
        lo <= mid <= hi, greps.len() * w <= 0x1_0000_0000_0000,
    ensures ok ==> stab_ok(*final(t), np as int, p as int, greps, ylo, w, sv, ps, lo, hi),
{
    proof { lemma_smerge_init(*t, *o, np as int, p as int, greps, ylo, w, sv, ps, lo, mid, hi); }
    let n = o.keys.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == o.keys@.len(), stab_ok(*o, 1, 0, greps, ylo, w, sv, ps, mid, hi), lo <= mid <= hi,
            greps.len() * w <= 0x1_0000_0000_0000, 1 <= np, p < np,
            smerge_v(t.keys@, t.acc@, t.cnt@, t.mas@, t.idx@, *o, i as int, np as int, p as int, greps, ylo, w, sv, ps, lo, mid, hi),
        decreases n - i,
    {
        let k = o.keys[i];
        let ghost k0 = t.keys@;
        let ghost a0 = t.acc@;
        let ghost c0 = t.cnt@;
        let ghost m0 = t.mas@;
        let ghost i0 = t.idx@;
        if k % np != p {
            proof { lemma_smerge_skip(k0, a0, c0, m0, i0, *o, i as int, np as int, p as int, greps, ylo, w, sv, ps, lo, mid, hi); }
        } else {
            let a = o.acc[i];
            let c = o.cnt[i];
            let m = o.mas[i];
            match t.idx.get(&k) {
                Some(jp) => {
                    let j = *jp;
                    if j >= t.acc.len() || j >= t.cnt.len() || j >= t.mas.len() {
                        return false;
                    }
                    let a1 = t.acc[j];
                    let c1 = t.cnt[j];
                    let m1 = t.mas[j];
                    if (a > 0 && a1 > i128::MAX - a) || (a < 0 && a1 < i128::MIN - a) || c1 > u64::MAX - c
                        || m1 > i128::MAX as u128 || m > i128::MAX as u128 - m1 {
                        return false;
                    }
                    t.acc.set(j, a1 + a);
                    t.cnt.set(j, c1 + c);
                    t.mas.set(j, m1 + m);
                    proof {
                        assert(k0[j as int] == k);
                        lemma_smerge_hit(k0, a0, c0, m0, i0, t.acc@, t.cnt@, t.mas@, *o, i as int, j as int, np as int, p as int,
                            greps, ylo, w, sv, ps, lo, mid, hi);
                    }
                },
                None => {
                    let j = t.keys.len();
                    t.keys.push(k);
                    t.acc.push(a);
                    t.cnt.push(c);
                    t.mas.push(m);
                    t.idx.insert(k, j);
                    proof { lemma_smerge_new(k0, a0, c0, m0, i0, j, *o, i as int, np as int, p as int, greps, ylo, w, sv, ps, lo, mid, hi); }
                },
            }
        }
        i = i + 1;
    }
    proof {
        lemma_smerge_done(*t, *o, np as int, p as int, greps, ylo, w, sv, ps, lo, mid, hi);
        assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, hi) > 0 implies
            exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {
            lemma_tsum_split(sv, ps, a, y, 0, lo, mid, hi);
            lemma_tsum_bounds(sv, ps, a, y, lo, mid);
            lemma_tsum_bounds(sv, ps, a, y, mid, hi);
            if tsum(sv, ps, a, y, 0, lo, mid) > 0 {} else { assert(tsum(sv, ps, a, y, 0, mid, hi) > 0); }
        }
    }
    true
}

/// The residue table `p` of `np` of all rows: the keys of that residue of every range's table, merged in range order;
/// the task allocates its table in `run`.
pub struct MergeTask {
    pub outs: Arc<Vec<LineOutS>>,
    pub k: usize,
    pub nl: usize,
    pub np: u64,
    pub p: u64,
    pub greps: Ghost<Seq<usize>>,
    pub ylo: Ghost<int>,
    pub w: Ghost<int>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for MergeTask {
    type Output = (STab, bool);

    open spec fn pre(&self) -> bool {
        &&& self.outs@.len() == self.k && self.k >= 1 && 1 <= self.np && self.p < self.np && self.w@ >= 1
        &&& self.greps@.len() * self.w@ <= 0x1_0000_0000_0000
        &&& forall|j: int| 0 <= j < self.k ==> (#[trigger] self.outs@[j]).ok && stab_ok(self.outs@[j].t, 1, 0, self.greps@, self.ylo@,
            self.w@, self.sv@, self.ps@, split(self.nl as int, self.k as int, j), split(self.nl as int, self.k as int, j + 1))
    }

    open spec fn post(&self, out: (STab, bool)) -> bool {
        out.1 ==> stab_ok(out.0, self.np as int, self.p as int, self.greps@, self.ylo@, self.w@, self.sv@, self.ps@, 0, self.nl as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p, self.p)
    }

    fn run(self) -> (out: (STab, bool)) {
        let (k, nl, np, p) = (self.k, self.nl, self.np, self.p);
        let ghost greps = self.greps@;
        let ghost ylo = self.ylo@;
        let ghost w = self.w@;
        let ghost sv = self.sv@;
        let ghost ps = self.ps@;
        let outs: &Vec<LineOutS> = &*self.outs;
        let mut t = stab_new(np, p, Ghost(greps), Ghost(ylo), Ghost(w), Ghost(sv), Ghost(ps), Ghost(0));
        proof { lemma_split(nl as int, k as int, 0, 0); }
        let mut j: usize = 0;
        while j < k
            invariant
                j <= k, k >= 1, outs@.len() == k, 1 <= np, p < np, w >= 1, greps.len() * w <= 0x1_0000_0000_0000,
                greps == self.greps@, ylo == self.ylo@, w == self.w@, sv == self.sv@, ps == self.ps@, k == self.k, nl == self.nl,
                np == self.np, p == self.p, outs@ == self.outs@,
                forall|q: int| 0 <= q < k ==> (#[trigger] outs@[q]).ok && stab_ok(outs@[q].t, 1, 0, greps, ylo, w, sv, ps,
                    split(nl as int, k as int, q), split(nl as int, k as int, q + 1)),
                stab_ok(t, np as int, p as int, greps, ylo, w, sv, ps, 0, split(nl as int, k as int, j as int)),
            decreases k - j,
        {
            proof { lemma_split(nl as int, k as int, j as int, j + 1); lemma_split(nl as int, k as int, 0, j as int); }
            let o = &outs[j];
            if !merge_part(&mut t, &o.t, np, p, Ghost(greps), Ghost(ylo), Ghost(w), Ghost(sv), Ghost(ps), Ghost(0),
                Ghost(split(nl as int, k as int, j as int)), Ghost(split(nl as int, k as int, j + 1))) {
                return (t, false);
            }
            j = j + 1;
        }
        proof { lemma_split(nl as int, k as int, k as int, k as int); }
        (t, true)
    }
}

/// The tables of consecutive row ranges (`split(nl, k, j) .. split(nl, k, j + 1)`) merged by slot residue modulo
/// `np`, one task per residue (`None` when a task failed or a sum leaves its bounds).
pub fn merge_sparse(outs: Vec<LineOutS>, nl: usize, np: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(k): Ghost<int>)
    -> (r: Result<Option<Vec<STab>>, WorkerFailure>)
    requires
        outs@.len() == k, k >= 1, greps.len() * w <= 0x1_0000_0000_0000, w >= 1, 1 <= np <= MAX_WORKERS,
        1 <= workers <= MAX_WORKERS,
        forall|j: int| 0 <= j < k && (#[trigger] outs@[j]).ok ==> stab_ok(outs@[j].t, 1, 0, greps, ylo, w, sv, ps, split(nl as int, k, j), split(nl as int, k, j + 1)),
    ensures r matches Ok(Some(ts)) ==> ts@.len() == np && forall|p: int| 0 <= p < np ==>
        #[trigger] stab_ok(ts@[p], np as int, p, greps, ylo, w, sv, ps, 0, nl as int),
{
    let mut j: usize = 0;
    while j < outs.len()
        invariant j <= outs@.len(), forall|q: int| 0 <= q < j ==> (#[trigger] outs@[q]).ok,
        decreases outs@.len() - j,
    {
        if !outs[j].ok {
            return Ok(None);
        }
        j = j + 1;
    }
    let kk = outs.len();
    let oa = Arc::new(outs);
    let mut tasks: Vec<MergeTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np <= MAX_WORKERS, tasks@.len() == p, kk == k, oa@.len() == k, k >= 1, w >= 1,
            greps.len() * w <= 0x1_0000_0000_0000,
            forall|q: int| 0 <= q < k ==> (#[trigger] oa@[q]).ok && stab_ok(oa@[q].t, 1, 0, greps, ylo, w, sv, ps,
                split(nl as int, k, q), split(nl as int, k, q + 1)),
            forall|q: int| 0 <= q < p ==> (#[trigger] tasks@[q]).pre() && tasks@[q].p == q && tasks@[q].np == np
                && tasks@[q].greps@ == greps && tasks@[q].ylo@ == ylo && tasks@[q].w@ == w && tasks@[q].sv@ == sv && tasks@[q].ps@ == ps
                && tasks@[q].nl == nl,
        decreases np - p,
    {
        tasks.push(MergeTask { outs: oa.clone(), k: kk, nl, np: np as u64, p: p as u64, greps: Ghost(greps), ylo: Ghost(ylo),
            w: Ghost(w), sv: Ghost(sv), ps: Ghost(ps) });
        p = p + 1;
    }
    let ghost tv = tasks@;
    let mut outs2 = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost full = outs2@;
    let mut ts: Vec<STab> = Vec::new();
    let mut q: usize = 0;
    proof { assert(outs2@ =~= full.subrange(0, np as int)); }
    while q < np
        invariant
            q <= np, full.len() == np, outs2@ == full.subrange(q as int, np as int), ts@.len() == q, tv.len() == np,
            forall|x: int| 0 <= x < np ==> #[trigger] tv[x].post(full[x]),
            forall|x: int| 0 <= x < np ==> (#[trigger] tv[x]).p == x && tv[x].np == np && tv[x].greps@ == greps && tv[x].ylo@ == ylo
                && tv[x].w@ == w && tv[x].sv@ == sv && tv[x].ps@ == ps && tv[x].nl == nl,
            forall|x: int| 0 <= x < q ==> #[trigger] stab_ok(ts@[x], np as int, x, greps, ylo, w, sv, ps, 0, nl as int),
        decreases np - q,
    {
        let ghost o2 = outs2@;
        let (t, ok) = outs2.remove(0);
        proof {
            assert(o2[0] == full[q as int]);
            assert(tv[q as int].post(full[q as int]));
            assert(outs2@ =~= full.subrange(q + 1, np as int));
        }
        if !ok {
            return Ok(None);
        }
        ts.push(t);
        q = q + 1;
    }
    Ok(Some(ts))
}

// ------------------------------------------------------------------------------------------------ the scan

/// The scan of all lineitem rows into residue tables of `np` residues (`None` when a task could not place a row or
/// a sum left its bounds).
pub fn scan_sparse(c: &Cols, bits: Arc<Vec<u64>>, ppos: bool, pbase: i64, kf: Arc<KFilter>, hps: Arc<HIndex>, recs: Arc<Vec<Vec<i64>>>,
    nch: usize, ol: Arc<OLook>, yt: Arc<YTab>, ng: usize, greps: &Vec<usize>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<Vec<STab>>, WorkerFailure>)
    requires
        scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps), olook_ok(*ol, *c), ol_full(*ol), ytab2_ok(*yt),
        greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= 0x1_0000_0000_0000, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(ts)) ==> ts@.len() == workers && forall|p: int| 0 <= p < workers ==>
        #[trigger] stab_ok(ts@[p], workers as int, p, greps@, yt.ylo as int, yt.w as int, sv, ps, 0, n_l(sv)),
{
    let (it, use_it) = if inline_pays(&*hps, &*recs, workers) {
        match ibuild(hps.clone(), &KeySrc::Chunks { ch: recs.clone(), nch }, workers, dispatch, Ghost(greps@), Ghost(sv), Ghost(ps)) {
            Ok(Some(x)) => (Arc::new(x), true),
            Ok(None) => (Arc::new(Vec::new()), false),
            Err(e) => { return Err(e); },
        }
    } else {
        (Arc::new(Vec::new()), false)
    };
    let nl = c.nl;
    let k = task_count(nl, 0, workers);
    let mut tasks: Vec<LineTaskS> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, tasks@.len() == t, nl == c.nl,
            scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps), olook_ok(*ol, *c), ol_full(*ol), ytab2_ok(*yt),
            use_it ==> itab_ok(it@, *hps, rec_src(recs, nch), greps@, sv, ps),
            greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= 0x1_0000_0000_0000,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].greps@ == greps@ && tasks@[j].yt == yt
                && tasks@[j].lo == split(nl as int, k as int, j) && tasks@[j].hi == split(nl as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(nl as int, k as int, t as int, t + 1); lemma_split(nl as int, k as int, t + 1, k as int); }
        let lo = split_exec(nl, k, t);
        let hi = split_exec(nl, k, t + 1);
        let task = LineTaskS { c: *c, bits: bits.clone(), ppos, pbase, kf: kf.clone(), hps: hps.clone(), recs: recs.clone(), nch, it: it.clone(),
            use_it, ol: ol.clone(), yt: yt.clone(), ng, greps: Ghost(greps@), lo, hi, sv: Ghost(sv), ps: Ghost(ps) };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    proof {
        assert forall|j: int| 0 <= j < k && (#[trigger] outs@[j]).ok implies stab_ok(outs@[j].t, 1, 0, greps@, yt.ylo as int, yt.w as int,
            sv, ps, split(nl as int, k as int, j), split(nl as int, k as int, j + 1)) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    merge_sparse(outs, nl, workers, workers, dispatch, Ghost(greps@), Ghost(yt.ylo as int), Ghost(yt.w as int), Ghost(sv), Ghost(ps),
        Ghost(k as int))
}

// ------------------------------------------------------------------------------------------------ the concatenation

/// The slots of all residue tables: keys (each once), their sums.
pub struct CTab {
    pub keys: Vec<u64>,
    pub acc: Vec<i128>,
    pub cnt: Vec<u64>,
}

/// Slot `k` is a key of `keys`.
pub open spec fn in_keys(keys: Seq<u64>, k: int) -> bool {
    exists|q: int| 0 <= q < keys.len() && #[trigger] keys[q] as int == k
}

/// The concatenated table of rows `0..n`: distinct keys of slots, their counts and amounts; a slot of a residue below
/// `pd` without a key has no qualifying row.
pub open spec fn comb_ok(keys: Seq<u64>, acc: Seq<i128>, cnt: Seq<u64>, pd: int, np: int, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, n: int) -> bool
{
    &&& acc.len() == keys.len() && cnt.len() == keys.len()
    &&& forall|q: int| 0 <= q < keys.len() ==> (#[trigger] keys[q]) < greps.len() * w
        && acc[q] as int == ssum(sv, ps, greps, ylo, w, keys[q] as int, 1, 0, n)
        && cnt[q] as int == ssum(sv, ps, greps, ylo, w, keys[q] as int, 0, 0, n)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < keys.len() ==> keys[q1] != keys[q2]
    &&& forall|k: int| 0 <= k < greps.len() * w && k % np < pd && !in_keys(keys, k) ==> #[trigger] ssum(sv, ps, greps, ylo, w, k, 0, 0, n) == 0
}

/// The residue tables concatenated in residue order.
pub fn combine(ts: &Vec<STab>, np: usize, Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(n): Ghost<int>) -> (ct: CTab)
    requires
        ts@.len() == np, np >= 1, greps.len() * w <= 0x1_0000_0000_0000, w >= 1,
        forall|p: int| 0 <= p < np ==> #[trigger] stab_ok(ts@[p], np as int, p, greps, ylo, w, sv, ps, 0, n),
    ensures comb_ok(ct.keys@, ct.acc@, ct.cnt@, np as int, np as int, greps, ylo, w, sv, ps, n),
{
    let ghost nk = greps.len() * w;
    let mut keys: Vec<u64> = Vec::new();
    let mut acc: Vec<i128> = Vec::new();
    let mut cnt: Vec<u64> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, ts@.len() == np, nk == greps.len() * w, nk <= 0x1_0000_0000_0000, w >= 1,
            forall|x: int| 0 <= x < np ==> #[trigger] stab_ok(ts@[x], np as int, x, greps, ylo, w, sv, ps, 0, n),
            comb_ok(keys@, acc@, cnt@, p as int, np as int, greps, ylo, w, sv, ps, n),
            forall|q: int| 0 <= q < keys@.len() ==> (#[trigger] keys@[q]) as int % (np as int) < p,
        decreases np - p,
    {
        let t: &STab = &ts[p];
        proof { assert(stab_ok(*t, np as int, p as int, greps, ylo, w, sv, ps, 0, n)); }
        let base = keys.len();
        let nt = t.keys.len();
        let mut i: usize = 0;
        while i < nt
            invariant
                i <= nt, nt == t.keys@.len(), p < np, keys@.len() == base + i, nk == greps.len() * w, nk <= 0x1_0000_0000_0000, w >= 1,
                stab_ok(*t, np as int, p as int, greps, ylo, w, sv, ps, 0, n),
                comb_ok(keys@, acc@, cnt@, p as int, np as int, greps, ylo, w, sv, ps, n),
                forall|q: int| 0 <= q < base ==> (#[trigger] keys@[q]) as int % (np as int) < p,
                forall|q: int| 0 <= q < i ==> keys@[base + q] == #[trigger] t.keys@[q],
            decreases nt - i,
        {
            let k = t.keys[i];
            let ghost k0 = keys@;
            let ghost a0 = acc@;
            let ghost c0 = cnt@;
            proof {
                assert(t.acc@[i as int] as int == ssum(sv, ps, greps, ylo, w, k as int, 1, 0, n));
                assert(k as int % (np as int) == p);
                assert forall|q: int| 0 <= q < k0.len() implies k0[q] != k by {
                    if q < base { assert(k0[q] as int % (np as int) < p); } else {
                        let q2 = q - base;
                        assert(k0[base + q2] == t.keys@[q2]);
                        assert(t.idx@[t.keys@[q2]] == q2 && t.idx@[t.keys@[i as int]] == i);
                    }
                }
            }
            keys.push(k);
            acc.push(t.acc[i]);
            cnt.push(t.cnt[i]);
            proof {
                assert forall|q: int| 0 <= q < keys@.len() implies (#[trigger] keys@[q]) < greps.len() * w
                    && acc@[q] as int == ssum(sv, ps, greps, ylo, w, keys@[q] as int, 1, 0, n)
                    && cnt@[q] as int == ssum(sv, ps, greps, ylo, w, keys@[q] as int, 0, 0, n) by {
                    if q < k0.len() { assert(keys@[q] == k0[q] && acc@[q] == a0[q] && cnt@[q] == c0[q]); }
                }
                assert forall|q1: int, q2: int| 0 <= q1 < q2 < keys@.len() implies keys@[q1] != keys@[q2] by {
                    if q2 < k0.len() { assert(keys@[q1] == k0[q1] && keys@[q2] == k0[q2]); } else { assert(keys@[q1] == k0[q1]); }
                }
                assert forall|kk: int| 0 <= kk < greps.len() * w && kk % (np as int) < p && !in_keys(keys@, kk) implies
                    #[trigger] ssum(sv, ps, greps, ylo, w, kk, 0, 0, n) == 0 by {
                    if in_keys(k0, kk) {
                        let q = choose|q: int| 0 <= q < k0.len() && #[trigger] k0[q] as int == kk;
                        assert(keys@[q] == k0[q]);
                    }
                }
                assert forall|q: int| 0 <= q < i + 1 implies keys@[base + q] == #[trigger] t.keys@[q] by {
                    if q < i { assert(keys@[base + q] == k0[base + q]); }
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|kk: int| 0 <= kk < greps.len() * w && kk % (np as int) < p + 1 && !in_keys(keys@, kk) implies
                #[trigger] ssum(sv, ps, greps, ylo, w, kk, 0, 0, n) == 0 by {
                if kk % (np as int) == p {
                    if t.idx@.contains_key(kk as u64) {
                        let q = t.idx@[kk as u64] as int;
                        assert(t.keys@[q] == kk as u64);
                        assert(keys@[base + q] == t.keys@[q]);
                        assert(in_keys(keys@, kk));
                    }
                }
            }
            assert forall|q: int| 0 <= q < keys@.len() implies (#[trigger] keys@[q]) as int % (np as int) < p + 1 by {
                if q >= base { assert(keys@[base + (q - base)] == t.keys@[q - base]); }
            }
        }
        p = p + 1;
    }
    CTab { keys, acc, cnt }
}

// ------------------------------------------------------------------------------------------------ the entries

/// The emitted entries (each a key with a non-zero count, every such key once) are the output groups.
proof fn lemma_stab_elist(es: Seq<Entry>, ixs: Seq<int>, ct: CTab, np: int, ord: Seq<usize>, greps: Seq<usize>, ylo: int, w: int, c: Cols,
    sv: StoresView, ps: Seq<Literal>)
    requires
        cols_ok(c, sv), comb_ok(ct.keys@, ct.acc@, ct.cnt@, np, np, greps, ylo, w, sv, ps, n_l(sv)), np >= 1,
        slots_cover(greps, ylo, w, sv, ps, 0, n_l(sv)), greps_distinct(greps), w >= 1,
        greps.len() * w <= 0x1_0000_0000_0000,
        forall|g: int| 0 <= g < greps.len() ==> #[trigger] greps[g] < c.nn && nrep(sv, greps[g] as int) == greps[g],
        perm_of(ord, ct.keys@.len() as int), es.len() == ixs.len(),
        forall|e: int| 0 <= e < es.len() ==> 0 <= #[trigger] ixs[e] < ct.keys@.len() && ct.cnt@[ixs[e]] > 0
            && es[e].a as int == greps[(ct.keys@[ixs[e]] as int) / w] as int && es[e].y as int == ylo + (ct.keys@[ixs[e]] as int) % w
            && es[e].sum == ct.acc@[ixs[e]],
        forall|e: int, f: int| 0 <= e < f < es.len() ==> #[trigger] ixs[e] != #[trigger] ixs[f],
        forall|x: int| 0 <= x < ct.keys@.len() && #[trigger] ct.cnt@[ord[x] as int] > 0 ==> in_ixs(ixs, es.len() as int, ord[x] as int),
        forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 2, 0, n_l(sv)) <= i128_max(),
    ensures elist_ok(es, sv, ps, n_l(sv)),
{
    let n = n_l(sv);
    let ng = greps.len() as int;
    let nk = ct.keys@.len() as int;
    assert forall|e: int| 0 <= e < es.len() implies 0 <= (#[trigger] es[e]).a < n_n(sv) && nrep(sv, es[e].a as int) == es[e].a
        && tsum(sv, ps, es[e].a as int, es[e].y as int, 0, 0, n) > 0
        && es[e].sum as int == tsum(sv, ps, es[e].a as int, es[e].y as int, 1, 0, n) by {
        let kk = ct.keys@[ixs[e]] as int;
        assert(0 <= kk / w < ng) by (nonlinear_arith) requires 0 <= kk < ng * w, w >= 1;
    }
    assert forall|e: int, f: int| 0 <= e < es.len() && 0 <= f < es.len() && e != f implies ekey(#[trigger] es[e]) != ekey(#[trigger] es[f]) by {
        let (x1, x2) = (ixs[e], ixs[f]);
        if e < f { assert(x1 != x2); } else { assert(x2 != x1); }
        let (k1, k2) = (ct.keys@[x1] as int, ct.keys@[x2] as int);
        assert(k1 != k2) by { if x1 < x2 { assert(ct.keys@[x1] != ct.keys@[x2]); } else { assert(ct.keys@[x2] != ct.keys@[x1]); } }
        let (g1, g2) = (k1 / w, k2 / w);
        assert(0 <= g1 < ng && 0 <= g2 < ng) by (nonlinear_arith) requires 0 <= k1 < ng * w, 0 <= k2 < ng * w, w >= 1, g1 == k1 / w, g2 == k2 / w;
        if es[e].a == es[f].a && es[e].y == es[f].y {
            assert(g1 == g2);
            assert(k1 == g1 * w + k1 % w) by (nonlinear_arith) requires w >= 1, g1 == k1 / w, 0 <= k1;
            assert(k2 == g2 * w + k2 % w) by (nonlinear_arith) requires w >= 1, g2 == k2 / w, 0 <= k2;
        }
    }
    assert forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
        implies exists|e: int| 0 <= e < es.len() && ekey(es[e]) == (a, y) by {
        let g = choose|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w;
        let yi = y - ylo;
        lemma_gslot(g, yi, w, ng);
        let kk = g * w + yi;
        assert(ssum(sv, ps, greps, ylo, w, kk, 0, 0, n) == tsum(sv, ps, a, y, 0, 0, n));
        assert(0 <= kk % np < np);
        assert(in_keys(ct.keys@, kk));
        let i = choose|q: int| 0 <= q < ct.keys@.len() && #[trigger] ct.keys@[q] as int == kk;
        assert(ct.cnt@[i] as int == tsum(sv, ps, a, y, 0, 0, n));
        assert(holds(ord, nk, i));
        let x = choose|x: int| 0 <= x < nk && #[trigger] ord[x] == i;
        assert(ct.cnt@[ord[x] as int] > 0);
        assert(in_ixs(ixs, es.len() as int, ord[x] as int));
        let e = choose|e: int| 0 <= e < es.len() && #[trigger] ixs[e] == ord[x] as int;
        assert(ekey(es[e]) == (a, y));
    }
}

/// No group's absolute amount leaves `i128`: a slot's is its residue table's checked sum; other groups have no row.
pub proof fn lemma_abs_bounded(ts: Seq<STab>, np: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, n: int)
    requires
        ts.len() == np, np >= 1, greps.len() * w <= 0x1_0000_0000_0000, w >= 1,
        forall|p: int| 0 <= p < np ==> #[trigger] stab_ok(ts[p], np, p, greps, ylo, w, sv, ps, 0, n),
    ensures
        slots_cover(greps, ylo, w, sv, ps, 0, n),
        forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 2, 0, n) <= i128_max(),
{
    assert(stab_ok(ts[0], np, 0, greps, ylo, w, sv, ps, 0, n));
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 2, 0, n) <= i128_max() by {
        lemma_tsum_bounds(sv, ps, a, y, 0, n);
        if tsum(sv, ps, a, y, 0, 0, n) > 0 {
            let g = choose|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w;
            let yi = y - ylo;
            lemma_gslot(g, yi, w, greps.len() as int);
            let kk = g * w + yi;
            let p = kk % np;
            assert(0 <= p < np);
            assert(stab_ok(ts[p], np, p, greps, ylo, w, sv, ps, 0, n));
            let t = ts[p];
            assert(ssum(sv, ps, greps, ylo, w, kk, 0, 0, n) == tsum(sv, ps, a, y, 0, 0, n));
            assert(t.idx@.contains_key(kk as u64));
            let q = t.idx@[kk as u64] as int;
            assert(t.keys@[q] == kk as u64);
            assert(t.keys@[q] as int == kk);
            assert(t.acc@[q] as int == ssum(sv, ps, greps, ylo, w, t.keys@[q] as int, 1, 0, n));
            assert(t.mas@[q] as int == ssum(sv, ps, greps, ylo, w, kk, 2, 0, n));
            assert(ssum(sv, ps, greps, ylo, w, kk, 2, 0, n) == tsum(sv, ps, a, y, 2, 0, n));
        }
    }
}

/// The positions of `keys` ordered by the name rank of their group slot, then by year descending (two counting
/// passes; the identity when the result is not a permutation, which correct passes never give).
fn entry_order(c: &Cols, keys: &Vec<u64>, greps: &Vec<usize>, rord: &Vec<usize>, w: usize, Ghost(sv): Ghost<StoresView>) -> (ord: Vec<usize>)
    requires cols_ok(*c, sv), 1 <= w <= 0x100_0000, greps@.len() <= 0x1000_0000,
    ensures perm_of(ord@, keys@.len() as int),
{
    let ng = greps.len();
    let nk = keys.len();
    // the rank of each group slot by name, then the keys by (rank, years descending)
    let gord = group_order(c, greps, rord, Ghost(sv));
    let mut rank: Vec<usize> = zeros_usize(ng);
    let mut q: usize = 0;
    while q < ng
        invariant q <= ng, rank@.len() == ng, gord@.len() == ng,
        decreases ng - q,
    {
        let g = gord[q];
        if g < ng { rank.set(g, q); }
        q = q + 1;
    }
    let mut k1: Vec<usize> = Vec::with_capacity(nk);
    let mut k2: Vec<usize> = Vec::with_capacity(nk);
    let mut i: usize = 0;
    while i < nk
        invariant i <= nk, nk == keys@.len(), rank@.len() == ng, k1@.len() == i, k2@.len() == i, w >= 1,
        decreases nk - i,
    {
        let kk = keys[i];
        let g = kk / (w as u64);
        let yi = kk % (w as u64);
        k1.push(if g < ng as u64 { rank[g as usize] } else { 0 });
        k2.push(if yi < w as u64 { w - 1 - yi as usize } else { 0 });
        i = i + 1;
    }
    let ord0 = radix2(&k1, ng, &k2, w, nk);
    if is_perm(&ord0, nk) { ord0 } else { ident(nk) }
}

/// The entries of the residue tables of all rows, in output order when the counting passes check out (groups by name
/// rank, years descending; `entries::sort_entries` checks the order).
pub fn stab_entries(c: &Cols, ts: &Vec<STab>, np: usize, greps: &Vec<usize>, rord: &Vec<usize>, ylo: i64, w: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (es: Vec<Entry>)
    requires
        cols_ok(*c, sv), ts@.len() == np, np >= 1, greps_distinct(greps@),
        forall|p: int| 0 <= p < np ==> #[trigger] stab_ok(ts@[p], np as int, p, greps@, ylo as int, w as int, sv, ps, 0, n_l(sv)),
        forall|g: int| 0 <= g < greps@.len() ==> #[trigger] greps@[g] < c.nn && nrep(sv, greps@[g] as int) == greps@[g],
        -0x1_0000_0000 < ylo < 0x1_0000_0000, 1 <= w <= 0x100_0000, greps@.len() <= 0x1000_0000,
        greps@.len() * w <= 0x1_0000_0000_0000,
    ensures elist_ok(es@, sv, ps, n_l(sv)),
{
    let ghost n = n_l(sv);
    let ghost wi = w as int;
    proof { lemma_abs_bounded(ts@, np as int, greps@, ylo as int, wi, sv, ps, n); }
    let ct = combine(ts, np, Ghost(greps@), Ghost(ylo as int), Ghost(wi), Ghost(sv), Ghost(ps), Ghost(n));
    let ng = greps.len();
    let nk = ct.keys.len();
    let ord = entry_order(c, &ct.keys, greps, rord, w, Ghost(sv));
    let mut es: Vec<Entry> = Vec::with_capacity(nk);
    let ghost mut ixs: Seq<int> = Seq::empty();
    let mut p: usize = 0;
    while p < nk
        invariant
            p <= nk, nk == ct.keys@.len(), perm_of(ord@, nk as int), ng == greps@.len(), wi == w, 1 <= w <= 0x100_0000,
            -0x1_0000_0000 < ylo < 0x1_0000_0000, n == n_l(sv),
            comb_ok(ct.keys@, ct.acc@, ct.cnt@, np as int, np as int, greps@, ylo as int, wi, sv, ps, n), greps_distinct(greps@),
            es@.len() == ixs.len(),
            forall|e: int| 0 <= e < es@.len() ==> 0 <= #[trigger] ixs[e] < nk && ct.cnt@[ixs[e]] > 0
                && es@[e].a as int == greps@[(ct.keys@[ixs[e]] as int) / wi] as int && es@[e].y as int == ylo + (ct.keys@[ixs[e]] as int) % wi
                && es@[e].sum == ct.acc@[ixs[e]],
            forall|e: int, f: int| 0 <= e < f < es@.len() ==> #[trigger] ixs[e] != #[trigger] ixs[f],
            forall|e: int| 0 <= e < es@.len() ==> #[trigger] in_ord(ord@, p as int, ixs[e]),
            forall|x: int| 0 <= x < p && #[trigger] ct.cnt@[ord@[x] as int] > 0 ==> in_ixs(ixs, es@.len() as int, ord@[x] as int),
        decreases nk - p,
    {
        let i = ord[p];
        let kk = ct.keys[i];
        proof {
            assert(kk < ng * w);
            assert(0 <= (kk as int) / wi < ng) by (nonlinear_arith) requires 0 <= kk < ng * wi, wi >= 1;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(kk as int, wi);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(kk as int, wi);
        }
        let g = (kk / w as u64) as usize;
        let yi = (kk % w as u64) as usize;
        proof { assert(g < ng && yi < w); }
        let ghost ixs_b = ixs;
        let ghost len_b = es@.len() as int;
        if ct.cnt[i] > 0 {
            let ghost es0 = es@;
            let ghost ixs0 = ixs;
            es.push(Entry { a: greps[g], y: ylo + yi as i64, sum: ct.acc[i] });
            proof {
                ixs = ixs0.push(i as int);
                assert forall|e: int, f: int| 0 <= e < f < es@.len() implies #[trigger] ixs[e] != #[trigger] ixs[f] by {
                    if f == es0.len() {
                        assert(in_ord(ord@, p as int, ixs0[e]));
                        let x = choose|x: int| 0 <= x < p && #[trigger] ord@[x] as int == ixs0[e];
                        assert(ord@[x] != ord@[p as int]);
                    }
                }
            }
        }
        proof {
            assert forall|e: int| 0 <= e < es@.len() implies #[trigger] in_ord(ord@, p + 1, ixs[e]) by {
                if e < len_b {
                    assert(in_ord(ord@, p as int, ixs_b[e]));
                    let x = choose|x: int| 0 <= x < p && #[trigger] ord@[x] as int == ixs_b[e];
                    assert(ixs[e] == ixs_b[e]);
                } else {
                    assert(ord@[p as int] as int == ixs[e]);
                }
            }
            assert forall|x: int| 0 <= x < p + 1 && #[trigger] ct.cnt@[ord@[x] as int] > 0 implies in_ixs(ixs, es@.len() as int, ord@[x] as int) by {
                if x == p { assert(ixs[es@.len() - 1] == ord@[x] as int); } else {
                    assert(in_ixs(ixs_b, len_b, ord@[x] as int));
                    let e = choose|e: int| 0 <= e < len_b && #[trigger] ixs_b[e] == ord@[x] as int;
                    assert(ixs[e] == ixs_b[e]);
                }
            }
        }
        p = p + 1;
    }
    proof { lemma_stab_elist(es@, ixs, ct, np as int, ord@, greps@, ylo as int, wi, *c, sv, ps); }
    es
}

/// Value `v` is among the first `p` of `ord`.
pub open spec fn in_ord(ord: Seq<usize>, p: int, v: int) -> bool {
    exists|x: int| 0 <= x < p && #[trigger] ord[x] as int == v
}

/// Value `v` is among the first `n` of `ixs`.
pub open spec fn in_ixs(ixs: Seq<int>, n: int, v: int) -> bool {
    exists|e: int| 0 <= e < n && #[trigger] ixs[e] == v
}

/// The identity order of `0..n`.
pub fn ident(n: usize) -> (r: Vec<usize>)
    ensures perm_of(r@, n as int),
{
    let mut r: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|x: int| 0 <= x < i ==> #[trigger] r@[x] == x,
        decreases n - i,
    {
        r.push(i);
        i = i + 1;
    }
    proof {
        assert forall|h: int| 0 <= h < n implies #[trigger] holds(r@, n as int, h) by { assert(r@[h] == h); }
    }
    r
}

} // verus!
