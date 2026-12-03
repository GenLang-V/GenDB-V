//! The second stage after a successful run scan: the subquery's keys with their sums (at most `PROBE_MAX_HITS`) are
//! split by hash into `ng` groups, the orders rows into `nr` ranges, and one task per range and group (`tile_probe`)
//! builds a key directory (`common::keydir`) of its group's keys, probes it with the orders rows of its range whose
//! key falls in its group, and keeps the qualifying rows as candidates in a top-100 selection (`topk::TopBuf`).
//! The tile shape (`tile_ranges`) weighs the keys the calling thread copies (`nr` copies) against the rows each task
//! reads (`no / nr`); a group count whose hash crowds the keys into one group is replaced (`balanced_groups`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::runscan::{Hit, hits_all, has_hit};
use crate::agent::split::*;
use crate::agent::aggjoin::ranges_cover;
use crate::agent::common::hashing::*;
use crate::agent::common::scatter::grp_of;
use crate::agent::tables::*;
use crate::agent::subquery::*;
use crate::agent::groups::*;
use crate::agent::common::keysum::*;
use crate::agent::common::keydir::*;
use crate::agent::topk::*;
use crate::agent::cands::*;

verus! {

/// Fewest orders rows per probe task.
pub const PROBE_TASK_ROWS: usize = 65536;

/// The subquery's result as `nh` entries: each entry is a key of the result with its quantity sum, and every key
/// of the result is an entry.
pub open spec fn hits_dir(hk: Seq<i64>, hs: Seq<i128>, nh: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& 0 <= nh <= hk.len() && nh <= hs.len()
    &&& forall|e: int| 0 <= e < nh ==> in_sub(sv, ps, #[trigger] hk[e] as int)
            && hs[e] as int == ksum(lk(sv), lq(sv), hk[e], 0, n_l(sv))
    &&& forall|v: i64| #[trigger] in_sub(sv, ps, v as int) ==> exists|e: int| 0 <= e < nh && hk[e] == v
}

/// The orders columns a second-stage task reads.
pub open spec fn ocols_ok(okey: &'static [i64], oprice: &'static [i128], odate: &'static [i32], sv: StoresView) -> bool {
    &&& okey@ == ok(sv) && oprice@ == otp(sv) && odate@ == od(sv)
    &&& cols_facts(sv)
}

/// A second-stage task's result: the top-100 selection of its candidates `seen`.
pub struct StageOut {
    pub top: TopBuf,
    pub seen: Ghost<Seq<Cand>>,
}

/// What a second-stage task guarantees: its block of candidates, with a selection of it.
pub open spec fn stage_post(o: StageOut, sv: StoresView, ps: Seq<Literal>, owner: spec_fn(int) -> int, t: int) -> bool {
    &&& tb_wf(o.top)
    &&& topk_of(o.seen@, tb_view(o.top))
    &&& block_ok(o.seen@, sv, ps, owner, t)
}

/// The subquery's result as vectors of keys and sums, with its key directory.
pub fn hits_vectors(hits: &Vec<Hit>) -> (r: (Vec<i64>, Vec<i128>))
    ensures
        r.0@.len() == hits@.len(), r.1@.len() == hits@.len(),
        forall|e: int| 0 <= e < hits@.len() ==> #[trigger] r.0@[e] == hits@[e].key && r.1@[e] == hits@[e].sum,
{
    let n = hits.len();
    let mut ks: Vec<i64> = Vec::with_capacity(n);
    let mut ss: Vec<i128> = Vec::with_capacity(n);
    let mut e: usize = 0;
    while e < n
        invariant
            n == hits@.len(), e <= n, ks@.len() == e, ss@.len() == e,
            forall|f: int| 0 <= f < e ==> #[trigger] ks@[f] == hits@[f].key && ss@[f] == hits@[f].sum,
        decreases n - e,
    {
        let h = hits[e];
        let ghost (k0, s0) = (ks@, ss@);
        ks.push(h.key);
        ss.push(h.sum);
        proof {
            assert forall|f: int| 0 <= f < e + 1 implies #[trigger] ks@[f] == hits@[f].key && ss@[f] == hits@[f].sum by {
                if f < e { assert(ks@[f] == k0[f] && ss@[f] == s0[f]); }
            }
        }
        e = e + 1;
    }
    (ks, ss)
}

/// A key directory over the first `n` entries of `keys`.
pub fn build_dir(keys: &Vec<i64>, n: usize) -> (d: KeyDir)
    requires n <= keys@.len(),
    ensures dir_ok(d, keys@, n as int), d.next@.len() == n,
{
    let mut d = KeyDir::new(n);
    d.build(keys, n);
    d
}

/// The selections of the tasks' outputs, in task order, with their blocks.
pub fn collect_tops(outs: Vec<StageOut>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(owner): Ghost<spec_fn(int) -> int>) -> (r: StageRes)
    requires
        forall|t: int| 0 <= t < outs@.len() ==> stage_post(#[trigger] outs@[t], sv, ps, owner, t),
        forall|j: int| 0 <= j < n_o(sv) ==> 0 <= #[trigger] owner(j) < outs@.len(),
    ensures stage_res_ok(r, sv, ps), r.tops@.len() == outs@.len(),
{
    let nt = outs.len();
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut tops: Vec<Vec<Cand>> = Vec::new();
    let ghost mut seens: Seq<Seq<Cand>> = Seq::empty();
    while outs.len() > 0
        invariant
            outs@.len() + tops@.len() == nt, tops@.len() == seens.len(), outs0.len() == nt,
            outs@ == outs0.subrange(0, outs@.len() as int),
            forall|j: int| 0 <= j < tops@.len() ==> (#[trigger] tops@[j])@ == tb_view(outs0[outs@.len() + j].top)
                && seens[j] == outs0[outs@.len() + j].seen@,
            forall|t: int| 0 <= t < outs0.len() ==> stage_post(#[trigger] outs0[t], sv, ps, owner, t),
        decreases outs.len(),
    {
        let ghost tb = tops@;
        let ghost sb = seens;
        let o = outs.pop().unwrap();
        proof { assert(o == outs0[outs@.len() as int]); }
        let v = o.top.to_vec();
        tops.insert(0, v);
        proof {
            seens = seq![o.seen@] + sb;
            assert forall|j: int| 0 <= j < tops@.len() implies (#[trigger] tops@[j])@ == tb_view(outs0[outs@.len() + j].top)
                && seens[j] == outs0[outs@.len() + j].seen@ by {
                if j > 0 { assert(tops@[j] == tb[j - 1] && seens[j] == sb[j - 1]); }
            }
        }
    }
    proof {
        assert(outs@.len() == 0);
        assert forall|t: int| 0 <= t < nt implies topk_of(#[trigger] seens[t], tops@[t]@) && block_ok(seens[t], sv, ps, owner, t) by {
            assert(tops@.len() == nt);
            assert(tops@[t]@ == tb_view(outs0[outs@.len() + t].top));
            assert(seens[t] == outs0[outs@.len() + t].seen@);
            assert(stage_post(outs0[t], sv, ps, owner, t));
        }
    }
    StageRes { tops, seens: Ghost(seens), owner: Ghost(owner) }
}

/// The second stage after a successful run scan (see the module header): `hits` is the subquery's result, probed by
/// tiles of orders row ranges and key groups (`tile_probe`) whose shape weighs the calling thread's copies of the
/// keys against the rows each task reads (`tile_ranges`).
pub fn fast_stage(hits: &Vec<Hit>, okey: &'static [i64], oprice: &'static [i128], odate: &'static [i32], workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<StageRes, WorkerFailure>)
    requires
        ocols_ok(okey, oprice, odate, sv), 1 <= workers <= MAX_WORKERS,
        hits_all(lk(sv), lq(sv), thr_of(ps), 0, n_l(sv), hits@),
    ensures r matches Ok(s) ==> stage_res_ok(s, sv, ps),
{
    let (hk, hs) = hits_vectors(hits);
    let nh = hk.len();
    proof {
        assert forall|e: int| 0 <= e < nh implies in_sub(sv, ps, #[trigger] hk@[e] as int)
            && hs@[e] as int == ksum(lk(sv), lq(sv), hk@[e], 0, n_l(sv)) by {
            assert(hk@[e] == hits@[e].key);
        }
        assert forall|v: i64| #[trigger] in_sub(sv, ps, v as int) implies exists|e: int| 0 <= e < nh && hk@[e] == v by {
            assert(kcount(lk(sv), v, 0, n_l(sv)) > 0 && ksum(lk(sv), lq(sv), v, 0, n_l(sv)) > thr_of(ps));
            assert(has_hit(hits@, v));
            let e = choose|e: int| 0 <= e < hits@.len() && #[trigger] hits@[e].key == v;
            assert(hk@[e] == v);
        }
    }
    let no = okey.len();
    let nt = task_count(no, workers, PROBE_TASK_ROWS);
    let nr = tile_ranges(no, nh, nt);
    let q = nt / nr;
    proof {
        // nt == nr * q + nt % nr with 0 <= nt % nr < nr <= nt: so 1 <= q and nr * q <= nt
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nt as int, nr as int);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(nt as int, nr as int);
        assert(nr * q <= nt);
        if q == 0 { assert(nr * q == 0) by (nonlinear_arith) requires q == 0; }
    }
    let ng = balanced_groups(&hk, q);
    // as many ranges as the groups leave tasks for
    let nr2 = nt / ng;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nt as int, ng as int);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(nt as int, ng as int);
        assert(ng * nr2 <= nt);
        assert(nr * ng <= nt) by (nonlinear_arith) requires 1 <= nr, ng <= q, nr * q <= nt;
        // nr * ng <= nt == ng * nr2 + nt % ng < ng * (nr2 + 1), so nr <= nr2
        assert(nr <= nr2) by (nonlinear_arith) requires nr * ng <= nt, nt == ng * nr2 + nt % ng, nt % ng < ng, ng >= 1;
        assert(nr2 * ng <= nt) by (nonlinear_arith) requires ng * nr2 <= nt;
    }
    tile_probe(hk, hs, okey, oprice, odate, nr2, ng, dispatch, Ghost(sv), Ghost(ps))
}

/// Rows a probe task reads in the time the calling thread spends on copying one key into one task (the key, its
/// sum, and the zeroed directory and filter slots the task builds them into): about 2 on this host (measured: 9 x 3
/// tiles took 34 ms where 32 x 1 took 22 ms, for 7.7K keys over 7.5M rows).
pub const TILE_COPY_ROWS: u128 = 2;

/// The row ranges of the tiles for `nh` keys over `no` orders rows and `nt` tasks: the most `nr <= nt` with
/// `TILE_COPY_ROWS * nr^2 * nh <= no` (at least 1). The calling thread's copies grow as `nr * nh` and each task's
/// reads as `no / nr`; their sum is least near `nr = sqrt(no / (TILE_COPY_ROWS * nh))`.
fn tile_ranges(no: usize, nh: usize, nt: usize) -> (nr: usize)
    requires 1 <= nt <= MAX_WORKERS,
    ensures 1 <= nr <= nt,
{
    let mut nr: usize = 1;
    while nr < nt
        invariant 1 <= nr <= nt, nt <= MAX_WORKERS,
        decreases nt - nr,
    {
        let r = (nr + 1) as u128;
        assert(TILE_COPY_ROWS * r * r <= 2 * 65 * 65) by (nonlinear_arith) requires r <= 65, TILE_COPY_ROWS == 2;
        assert(TILE_COPY_ROWS * r * r * (nh as u128) <= 2 * 65 * 65 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires TILE_COPY_ROWS * r * r <= 2 * 65 * 65, nh <= 0xFFFF_FFFF_FFFF_FFFF;
        if TILE_COPY_ROWS * r * r * (nh as u128) > no as u128 {
            return nr;
        }
        nr = nr + 1;
    }
    nr
}

/// The first group count of `ng, ng - 1, ng - 2, ng - 3` (at least 1) under whose hash (`part_mul`) no group holds
/// more than twice its share of the keys plus 1024, else the last one tried: a key set crowded into one group under
/// one hash is spread by another, so no group task carries most of the probes.
fn balanced_groups(hk: &Vec<i64>, ng: usize) -> (r: usize)
    requires 1 <= ng <= MAX_WORKERS,
    ensures 1 <= r <= ng,
{
    let n = hk.len();
    let mut g = ng;
    let mut tries: usize = 0;
    while tries < 3 && g > 1
        invariant 1 <= g <= ng, ng <= MAX_WORKERS, n == hk@.len(),
        decreases 3 - tries,
    {
        let mut cnt: Vec<usize> = vec![0usize; g];
        let mut most: usize = 0;
        let mut e: usize = 0;
        while e < n
            invariant cnt@.len() == g, e <= n, n == hk@.len(), 1 <= g <= MAX_WORKERS,
            decreases n - e,
        {
            let t = part_exec(hk[e], g as u64);
            if cnt[t] < usize::MAX {
                cnt[t] = cnt[t] + 1;
            }
            if cnt[t] > most {
                most = cnt[t];
            }
            e = e + 1;
        }
        let share = n / g;
        let bound = if share <= (usize::MAX - 1024) / 2 { 2 * share + 1024 } else { usize::MAX };
        if most <= bound {
            return g;
        }
        g = g - 1;
        tries = tries + 1;
    }
    g
}

/// The keys and sums of group `t` (of `ng`): entries of the subquery's result in the group, and all of them.
pub open spec fn group_hits(gk: Seq<i64>, gs: Seq<i128>, sv: StoresView, ps: Seq<Literal>, ng: u64, t: int) -> bool {
    &&& gk.len() == gs.len()
    &&& forall|f: int| 0 <= f < gk.len() ==> in_sub(sv, ps, #[trigger] gk[f] as int)
            && gs[f] as int == ksum(lk(sv), lq(sv), gk[f], 0, n_l(sv)) && grp_of(gk[f], ng) == t
    &&& forall|v: i64| #[trigger] in_sub(sv, ps, v as int) && grp_of(v, ng) == t ==> exists|f: int| 0 <= f < gk.len() && gk[f] == v
}

/// Probe the orders rows `lo..hi` of group `t` against the subquery's keys of the group (task `id` of the tiles).
pub struct GroupProbeTask {
    pub okey: &'static [i64],
    pub oprice: &'static [i128],
    pub odate: &'static [i32],
    pub no: usize,
    pub lo: usize,
    pub hi: usize,
    pub id: usize,
    pub ng: u64,
    pub t: usize,
    pub hkeys: Vec<i64>,
    pub hsums: Vec<i128>,
    pub dir: KeyDir,
    pub bits: Vec<u64>,
    pub nf: u64,
    pub top: TopBuf,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
    pub owner: Ghost<spec_fn(int) -> int>,
}

pub open spec fn gprobe_pre(p: GroupProbeTask) -> bool {
    let (sv, ps) = (p.sv@, p.ps@);
    &&& ocols_ok(p.okey, p.oprice, p.odate, sv)
    &&& p.no as int == n_o(sv) && p.lo <= p.hi <= p.no
    &&& 1 <= p.ng <= FOLD_MAX && (p.t as int) < p.ng
    &&& group_hits(p.hkeys@, p.hsums@, sv, ps, p.ng, p.t as int)
    &&& dir_shape(p.dir, p.hkeys@.len() as int)
    &&& 1 <= p.nf <= 0x100_0000 && p.bits@.len() * 64 == p.nf
    &&& tb_wf(p.top) && tb_view(p.top) == Seq::<Cand>::empty()
    &&& forall|j: int| 0 <= j < n_o(sv) ==> (#[trigger] (p.owner@)(j) == p.id as int)
            == (p.lo <= j < p.hi && grp_of(ok(sv)[j], p.ng) == p.t as int)
}

impl WorkerTask for GroupProbeTask {
    type Output = StageOut;

    open spec fn pre(&self) -> bool { gprobe_pre(*self) }

    open spec fn post(&self, o: StageOut) -> bool { stage_post(o, self.sv@, self.ps@, self.owner@, self.id as int) }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    #[verifier::loop_isolation(false)]
    fn run(self) -> (o: StageOut) {
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let (okey, oprice, odate, ng, t) = (self.okey, self.oprice, self.odate, self.ng, self.t);
        let (lo, hi) = (self.lo, self.hi);
        let hkeys = self.hkeys;
        let hsums = self.hsums;
        let mut dir = self.dir;
        let mut bits = self.bits;
        let nf = self.nf;
        let mut top = self.top;
        let nh = hkeys.len();
        // the group's directory and filter
        dir.build(&hkeys, nh);
        fill_filter(&mut bits, nf, &hkeys, nh);
        let filter = KeyFilter { bits, nf };
        // every orders row of the range in the group
        let ghost mut seen: Seq<Cand> = Seq::empty();
        proof { lemma_topk_empty(); }
        let mut j: usize = lo;
        while j < hi
            invariant
                lo <= j <= hi, hi <= self.no, self.no as int == n_o(sv),
                dir_ok(dir, hkeys@, nh as int), filter_ok(filter, hkeys@, nh as int),
                tb_wf(top), topk_of(seen, tb_view(top)),
                forall|u: int| 0 <= u < seen.len() ==> cand_ok(#[trigger] seen[u], sv, ps) && lo <= seen[u].o < j
                    && grp_of(ok(sv)[seen[u].o as int], ng) == t as int,
                forall|u: int, w: int| 0 <= u < w < seen.len() ==> #[trigger] seen[u].o < #[trigger] seen[w].o,
                forall|j2: int| lo <= j2 < j && #[trigger] ord_ok(sv, ps, j2) && grp_of(ok(sv)[j2], ng) == t as int ==>
                    exists|u: int| 0 <= u < seen.len() && seen[u].o == j2,
            decreases hi - j,
        {
            let k = okey[j];
            // (one group: every key is in it, no hash needed)
            let in_group = ng == 1 || part_exec(k, ng) == t;
            proof { lemma_part_range(k, ng); }
            let e = if in_group && filter.may_hold(Ghost(hkeys@), Ghost(nh as int), k) { dir.lookup(&hkeys, nh, k) } else { nh };
            proof { lemma_last_key(hkeys@, k, nh as int); }
            if e < nh {
                let x = Cand { o: j, sum: hsums[e], price: oprice[j], date: odate[j] };
                proof {
                    assert(hkeys@[e as int] == ok(sv)[j as int]);
                    assert(in_sub(sv, ps, hkeys@[e as int] as int));
                    assert(has_key(ck(sv), oc(sv)[j as int]));
                    assert(cand_ok(x, sv, ps));
                    assert(!seen.contains(x)) by {
                        if seen.contains(x) {
                            let u = choose|u: int| 0 <= u < seen.len() && seen[u] == x;
                        }
                    }
                }
                top.insert(x, Ghost(seen));
                proof {
                    let s2 = seen.push(x);
                    assert forall|u: int| 0 <= u < s2.len() implies cand_ok(#[trigger] s2[u], sv, ps) && lo <= s2[u].o < j + 1
                        && grp_of(ok(sv)[s2[u].o as int], ng) == t as int by {
                        if u < seen.len() { assert(s2[u] == seen[u]); }
                    }
                    assert forall|u: int, w: int| 0 <= u < w < s2.len() implies #[trigger] s2[u].o < #[trigger] s2[w].o by {
                        if w < seen.len() { assert(s2[u] == seen[u] && s2[w] == seen[w]); } else { assert(s2[u] == seen[u]); }
                    }
                    assert forall|j2: int| lo <= j2 < j + 1 && #[trigger] ord_ok(sv, ps, j2) && grp_of(ok(sv)[j2], ng) == t as int implies
                        exists|u: int| 0 <= u < s2.len() && s2[u].o == j2 by {
                        if j2 < j {
                            let u = choose|u: int| 0 <= u < seen.len() && seen[u].o == j2;
                            assert(s2[u] == seen[u]);
                        } else {
                            assert(s2[seen.len() as int].o == j2);
                        }
                    }
                    seen = s2;
                }
            } else {
                proof {
                    if grp_of(k, ng) == t as int {
                        assert(!in_sub(sv, ps, k as int)) by {
                            if in_sub(sv, ps, k as int) {
                                let f = choose|f: int| 0 <= f < nh && hkeys@[f] == k;
                                assert(last_key(hkeys@, k, nh as int) >= f);
                            }
                        }
                        assert(!ord_ok(sv, ps, j as int));
                    }
                }
            }
            j = j + 1;
        }
        proof {
            let owner = self.owner@;
            assert forall|u: int, w: int| 0 <= u < w < seen.len() implies #[trigger] seen[u].o != #[trigger] seen[w].o by {
                assert(seen[u].o < seen[w].o);
            }
            assert forall|u: int| 0 <= u < seen.len() implies cand_ok(#[trigger] seen[u], sv, ps) && owner(seen[u].o as int) == self.id as int by {}
            assert forall|j2: int| 0 <= j2 < n_o(sv) && #[trigger] ord_ok(sv, ps, j2) && owner(j2) == self.id as int implies
                exists|u: int| 0 <= u < seen.len() && seen[u].o == j2 by {}
        }
        StageOut { top, seen: Ghost(seen) }
    }
}

/// Task `r * ng + g` of the tiles is range `r` and group `g` (`g < ng`), and conversely.
proof fn lemma_tile(r: int, g: int, ng: int, id: int)
    requires ng >= 1, 0 <= g < ng, r >= 0, id >= 0,
    ensures (r * ng + g == id) == (r == id / ng && g == id % ng),
{
    if r * ng + g == id {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_div(id, ng, r, g);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse_mod(id, ng, r, g);
    }
    if r == id / ng && g == id % ng {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(id, ng);
        assert(ng * (id / ng) == r * ng) by (nonlinear_arith) requires r == id / ng;
    }
}

/// The probe by tiles: the orders rows split into `nr` ranges and the keys by hash into `ng` groups, one task per
/// range and group (`nr * ng` tasks). A task reads its range's keys and probes those of its group against a
/// directory it builds from the group's keys, so the calling thread copies every key `nr` times and every orders
/// key is read `ng` times: `nr = 1` is a pure split of the keys, `ng = 1` a pure split of the rows.
fn tile_probe(hk: Vec<i64>, hs: Vec<i128>, okey: &'static [i64], oprice: &'static [i128], odate: &'static [i32], nr: usize,
    ngu: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<StageRes, WorkerFailure>)
    requires
        ocols_ok(okey, oprice, odate, sv), 1 <= nr, 1 <= ngu, nr * ngu <= MAX_WORKERS,
        hits_dir(hk@, hs@, hk@.len() as int, sv, ps), hs@.len() == hk@.len(),
    ensures r matches Ok(s) ==> stage_res_ok(s, sv, ps),
{
    assert(ngu <= MAX_WORKERS) by (nonlinear_arith) requires 1 <= nr, nr * ngu <= MAX_WORKERS;
    assert(nr <= MAX_WORKERS) by (nonlinear_arith) requires 1 <= ngu, nr * ngu <= MAX_WORKERS;
    let nh = hk.len();
    let ng = ngu as u64;
    // split the keys into the groups
    let mut gk: Vec<Vec<i64>> = Vec::new();
    let mut gs: Vec<Vec<i128>> = Vec::new();
    let mut t: usize = 0;
    while t < ngu
        invariant t <= ngu, gk@.len() == t, gs@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] gk@[u])@.len() == 0 && gs@[u]@.len() == 0,
        decreases ngu - t,
    {
        gk.push(Vec::new());
        gs.push(Vec::new());
        t = t + 1;
    }
    let mut e: usize = 0;
    let ghost mut pos: Seq<int> = Seq::empty();
    while e < nh
        invariant
            e <= nh, nh == hk@.len(), hs@.len() == nh, ngu as int == ng as int, 1 <= ng <= MAX_WORKERS,
            pos.len() == e,
            hits_dir(hk@, hs@, nh as int, sv, ps),
            gk@.len() == ngu, gs@.len() == ngu,
            forall|u: int| 0 <= u < ngu ==> (#[trigger] gk@[u])@.len() == gs@[u]@.len(),
            forall|u: int, f: int| 0 <= u < ngu && 0 <= f < gk@[u]@.len() ==> in_sub(sv, ps, #[trigger] gk@[u]@[f] as int)
                && gs@[u]@[f] as int == ksum(lk(sv), lq(sv), gk@[u]@[f], 0, n_l(sv)) && grp_of(gk@[u]@[f], ng) == u,
            forall|x: int| 0 <= x < e ==> 0 <= #[trigger] pos[x] < gk@[grp_of(hk@[x], ng)]@.len()
                && gk@[grp_of(hk@[x], ng)]@[pos[x]] == hk@[x] && 0 <= grp_of(hk@[x], ng) < ngu,
        decreases nh - e,
    {
        let k = hk[e];
        let g = part_exec(k, ng);
        let ghost (k0, s0) = (gk@, gs@);
        gk[g].push(k);
        gs[g].push(hs[e]);
        proof {
            assert forall|u: int| 0 <= u < ngu implies (#[trigger] gk@[u])@.len() == gs@[u]@.len() by {
                if u != g as int { assert(gk@[u] == k0[u] && gs@[u] == s0[u]); }
            }
            assert forall|u: int, f: int| 0 <= u < ngu && 0 <= f < gk@[u]@.len() implies in_sub(sv, ps, #[trigger] gk@[u]@[f] as int)
                && gs@[u]@[f] as int == ksum(lk(sv), lq(sv), gk@[u]@[f], 0, n_l(sv)) && grp_of(gk@[u]@[f], ng) == u by {
                if u != g as int {
                    assert(gk@[u] == k0[u] && gs@[u] == s0[u]);
                } else if f < k0[u]@.len() {
                    assert(gk@[u]@[f] == k0[u]@[f] && gs@[u]@[f] == s0[u]@[f]);
                } else {
                    assert(gk@[u]@[f] == k && gs@[u]@[f] == hs@[e as int]);
                }
            }
            let p2 = pos.push(k0[g as int]@.len() as int);
            assert forall|x: int| 0 <= x < e + 1 implies 0 <= #[trigger] p2[x] < gk@[grp_of(hk@[x], ng)]@.len()
                && gk@[grp_of(hk@[x], ng)]@[p2[x]] == hk@[x] && 0 <= grp_of(hk@[x], ng) < ngu by {
                let u = grp_of(hk@[x], ng);
                lemma_part_range(hk@[x], ng);
                if x < e {
                    assert(p2[x] == pos[x]);
                    if u == g as int { assert(gk@[u]@[pos[x]] == k0[u]@[pos[x]]); } else { assert(gk@[u] == k0[u]); }
                } else {
                    assert(u == g as int);
                    assert(gk@[u]@[k0[u]@.len() as int] == k);
                }
            }
            pos = p2;
        }
        e = e + 1;
    }
    let no = okey.len();
    let ranges = split_ranges(no, nr);
    let ghost rs = ranges_view(ranges@);
    let ghost owner = |j: int| range_owner(rs, j) * ng + grp_of(ok(sv)[j], ng);
    proof { assert forall|j: int| #[trigger] owner(j) == range_owner(rs, j) * ng + grp_of(ok(sv)[j], ng) by {} }
    let ntasks = nr * ngu;
    let mut tasks: Vec<GroupProbeTask> = Vec::new();
    let mut id: usize = 0;
    let ghost (gk0, gs0) = (gk@, gs@);
    while id < ntasks
        invariant
            id <= ntasks, ntasks == nr * ngu, ntasks <= MAX_WORKERS, 1 <= nr, ngu as int == ng as int, 1 <= ng <= MAX_WORKERS,
            ocols_ok(okey, oprice, odate, sv), no as int == n_o(sv),
            hits_dir(hk@, hs@, nh as int, sv, ps), nh == hk@.len(),
            ranges@.len() == nr, rs == ranges_view(ranges@), ranges_cover(rs, no as int),
            gk@ == gk0, gs@ == gs0, gk0.len() == ngu, gs0.len() == ngu,
            forall|u: int| 0 <= u < ngu ==> (#[trigger] gk0[u])@.len() == gs0[u]@.len(),
            forall|u: int, f: int| 0 <= u < ngu && 0 <= f < gk0[u]@.len() ==> in_sub(sv, ps, #[trigger] gk0[u]@[f] as int)
                && gs0[u]@[f] as int == ksum(lk(sv), lq(sv), gk0[u]@[f], 0, n_l(sv)) && grp_of(gk0[u]@[f], ng) == u,
            pos.len() == nh,
            forall|x: int| 0 <= x < nh ==> 0 <= #[trigger] pos[x] < gk0[grp_of(hk@[x], ng)]@.len()
                && gk0[grp_of(hk@[x], ng)]@[pos[x]] == hk@[x] && 0 <= grp_of(hk@[x], ng) < ngu,
            forall|j: int| #[trigger] owner(j) == range_owner(rs, j) * ng + grp_of(ok(sv)[j], ng),
            tasks@.len() == id,
            forall|u: int| 0 <= u < id ==> gprobe_pre(#[trigger] tasks@[u]) && tasks@[u].id == u && tasks@[u].sv@ == sv
                && tasks@[u].ps@ == ps && tasks@[u].owner@ == owner,
        decreases ntasks - id,
    {
        let rr = id / ngu;
        let t = id % ngu;
        proof {
            assert(rr < nr) by (nonlinear_arith) requires rr == id / ngu, id < nr * ngu, ngu >= 1;
        }
        let (lo, hi) = ranges[rr];
        proof { lemma_range_bounds(rs, no as int, rr as int); }
        let keys = copy_i64s(&gk[t]);
        let sums = copy_i128s(&gs[t]);
        let n = keys.len();
        let dir = KeyDir::new(n);
        let nf = filter_count(n);
        let bits = filter_words(nf);
        let task = GroupProbeTask { okey, oprice, odate, no, lo, hi, id, ng, t, hkeys: keys, hsums: sums, dir, bits, nf,
            top: TopBuf::new(), sv: Ghost(sv), ps: Ghost(ps), owner: Ghost(owner) };
        proof {
            assert(keys@ == gk0[t as int]@ && sums@ == gs0[t as int]@);
            assert forall|v: i64| #[trigger] in_sub(sv, ps, v as int) && grp_of(v, ng) == t as int implies
                exists|f: int| 0 <= f < keys@.len() && keys@[f] == v by {
                let x = choose|x: int| 0 <= x < nh && hk@[x] == v;
                assert(0 <= pos[x] < gk0[grp_of(hk@[x], ng)]@.len() && gk0[grp_of(hk@[x], ng)]@[pos[x]] == hk@[x]);
                assert(keys@[pos[x]] == v);
            }
            assert(group_hits(keys@, sums@, sv, ps, ng, t as int));
            assert(bits@.len() * 64 == nf);
            assert forall|j: int| 0 <= j < n_o(sv) implies (#[trigger] owner(j) == id as int)
                == (lo <= j < hi && grp_of(ok(sv)[j], ng) == t as int) by {
                lemma_range_owner(rs, no as int, j);
                lemma_part_range(ok(sv)[j], ng);
                lemma_tile(range_owner(rs, j), grp_of(ok(sv)[j], ng), ng as int, id as int);
                assert(rs[rr as int] == (lo as int, hi as int));
            }
        }
        let ghost before = tasks@;
        tasks.push(task);
        proof {
            assert forall|u: int| 0 <= u < id + 1 implies gprobe_pre(#[trigger] tasks@[u]) && tasks@[u].id == u && tasks@[u].sv@ == sv
                && tasks@[u].ps@ == ps && tasks@[u].owner@ == owner by {
                if u < id { assert(tasks@[u] == before[u]); }
            }
        }
        id = id + 1;
    }
    let ghost specs = tasks@;
    assert(ntasks >= 1) by (nonlinear_arith) requires ntasks == nr * ngu, nr >= 1, ngu >= 1;
    let outs = run_tasks(tasks, dispatch)?;
    proof {
        assert forall|u: int| 0 <= u < ntasks implies stage_post(#[trigger] outs@[u], sv, ps, owner, u) by {
            assert(specs[u].post(outs@[u]));
            assert(specs[u].id == u);
        }
        assert forall|j: int| 0 <= j < n_o(sv) implies 0 <= #[trigger] owner(j) < ntasks by {
            lemma_range_owner(rs, no as int, j);
            lemma_part_range(ok(sv)[j], ng);
            let (ro, gj) = (range_owner(rs, j), grp_of(ok(sv)[j], ng));
            assert(ro * ng + gj < nr * ng) by (nonlinear_arith) requires 0 <= ro < nr, 0 <= gj < ng;
            assert(ro * ng + gj >= 0) by (nonlinear_arith) requires 0 <= ro, 0 <= gj;
        }
    }
    Ok(collect_tops(outs, Ghost(sv), Ghost(ps), Ghost(owner)))
}

} // verus!
