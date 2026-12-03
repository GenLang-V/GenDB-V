//! The partition path: the answer from the partsupp hits held in lanes (`pipeline::HitVecs`, one per scan range,
//! `head::lanes_ok`) for any number of hits and any distribution of their values, in time linear in the hits and
//! in parallel:
//! 1. one `SplitTask` per lane: the lane's entry positions by partition (`part_of`: a hash of the part key modulo
//!    the partition count), each list in lane order;
//! 2. one `PartTask` per partition: its entries gathered from every lane in row order (`gather`), the least supply
//!    cost per part key among them (every hit of a part key falls in one partition, so these are exactly the
//!    partition's candidates), and the first 100 of its candidates in ORDER BY order (`top_k`);
//! 3. on the calling thread: the first 100 of the union of the partitions' first 100s. A candidate left out by its
//!    partition follows that partition's 100th row, which (checked) does not precede the last answer row, so the
//!    answer is an allowed `LIMIT 100` output of all candidates (`lemma_part_answer`). The check cannot fail (the
//!    100 rows of such a partition are in the union); if it did, the caller would take another path.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::order::*;
use crate::exec::value::*;
use crate::link::query::view_rows;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::bridge::order::{all_keys_ok, keys_ok as row_keys_ok, lemma_keys_cmp_trans};
use crate::agent::model::*;
use crate::agent::sem_ast::order_keys;
use crate::agent::sem_plan::*;
use crate::agent::columns::*;
use crate::agent::pipeline::{HitVecs, hv_wf, row_from, row_in};
use crate::agent::common::rounds::run_rounds;
use crate::agent::common::key_index::{mix, mix_exec};
use crate::agent::common::least_per_key::{least_per_key, least_list, least_at};
use crate::agent::common::key_index::KeyMap as KMap;
use crate::agent::answer::{answer_ok, cand_out};
use crate::agent::topk::*;
use crate::agent::head::{lanes_ok, lane_entry, entry_ok, ent_ok, ents_ok, names_of, lemma_keys_of, emit_rows};
use crate::agent::head_tasks::lane_inc;

verus! {

/// The partition of part key `k` among `np` partitions.
pub open spec fn part_of(k: i64, np: usize) -> int {
    (mix(k as u64) % (np as u64)) as int
}

#[inline(always)]
fn part_exec(k: i64, np: usize) -> (r: usize)
    requires np >= 1,
    ensures r as int == part_of(k, np), r < np,
    no_unwind
{
    let x = mix_exec(k as u64);
    (x % (np as u64)) as usize
}

// ------------------------------------------------------------------------------------------ 1. split

/// `s` lists, increasing, exactly the positions below `end` of lane `l` whose part key falls in partition `p`.
pub open spec fn split_upto(l: HitVecs, np: usize, p: int, s: Seq<usize>, end: int) -> bool {
    &&& forall|x: int| 0 <= x < s.len() ==> (#[trigger] s[x]) < end && end <= l.c@.len() && part_of(l.pk@[s[x] as int], np) == p
    &&& forall|x: int, y: int| 0 <= x < y < s.len() ==> s[x] < s[y]
    &&& forall|i: int| 0 <= i < end && part_of(#[trigger] l.pk@[i], np) == p ==> exists|x: int| 0 <= x < s.len() && s[x] == i
}

pub open spec fn split_ok(l: HitVecs, np: usize, p: int, s: Seq<usize>) -> bool {
    split_upto(l, np, p, s, l.c@.len() as int)
}

pub struct SplitTask {
    pub lanes: Arc<Vec<HitVecs>>,
    pub j: usize,
    pub np: usize,
}

impl SplitTask {
    pub open spec fn lane(&self) -> HitVecs {
        self.lanes@[self.j as int]
    }
}

impl WorkerTask for SplitTask {
    type Output = Vec<Vec<usize>>;

    open spec fn pre(&self) -> bool {
        &&& self.j < self.lanes@.len()
        &&& hv_wf(self.lane())
        &&& 1 <= self.np
    }

    open spec fn post(&self, r: Vec<Vec<usize>>) -> bool {
        &&& r@.len() == self.np
        &&& forall|p: int| 0 <= p < self.np ==> #[trigger] split_ok(self.lane(), self.np, p, r@[p]@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (r: Vec<Vec<usize>>) {
        let ghost l = self.lane();
        let lanes: &Vec<HitVecs> = &*self.lanes;
        let lane: &HitVecs = &lanes[self.j];
        assert(*lane == l);
        let n = lane.c.len();
        let np = self.np;
        let mut out: Vec<Vec<usize>> = Vec::with_capacity(np);
        let mut p: usize = 0;
        while p < np
            invariant p <= np, out@.len() == p, forall|q: int| 0 <= q < p ==> (#[trigger] out@[q])@.len() == 0,
            decreases np - p,
        {
            out.push(Vec::new());
            p = p + 1;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                *lane == l, hv_wf(l), n == l.c@.len(), 1 <= np, np == self.np,
                i <= n,
                out@.len() == np,
                forall|q: int| 0 <= q < np ==> #[trigger] split_upto(l, np, q, out@[q]@, i as int),
            decreases n - i,
        {
            let q = part_exec(lane.pk[i], np);
            let ghost o0 = out@;
            let mut tmp: Vec<usize> = Vec::new();
            out.set_and_swap(q, &mut tmp);
            let ghost s0 = tmp@;
            tmp.push(i);
            let mut back = tmp;
            out.set_and_swap(q, &mut back);
            proof {
                assert(s0 == o0[q as int]@);
                assert(out@[q as int]@ == s0.push(i));
                assert forall|q2: int| 0 <= q2 < np implies #[trigger] split_upto(l, np, q2, out@[q2]@, i + 1) by {
                    assert(split_upto(l, np, q2, o0[q2]@, i as int));
                    if q2 == q as int {
                        let s1 = s0.push(i);
                        assert forall|i2: int| 0 <= i2 < i + 1 && part_of(#[trigger] l.pk@[i2], np) == q2
                            implies exists|x: int| 0 <= x < s1.len() && s1[x] == i2 by {
                            if i2 < i {
                                let x = choose|x: int| 0 <= x < s0.len() && s0[x] == i2;
                                assert(s1[x] == i2);
                            } else {
                                assert(s1[s0.len() as int] == i2);
                            }
                        }
                    } else {
                        assert(out@[q2] == o0[q2]);
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

// ------------------------------------------------------------------------------------------ 2. one partition

/// `h` holds, in increasing row order, exactly the hits of partition `p` with their values.
pub open spec fn part_hits_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, p: int, h: HitVecs) -> bool {
    &&& hv_wf(h)
    &&& forall|i: int| 0 <= i < h.c@.len() ==> #[trigger] lane_entry(sv, v, pat, rp, h, i) && part_of(h.pk@[i], np) == p
    &&& forall|i: int, j: int| 0 <= i < j < h.c@.len() ==> h.c@[i] < h.c@[j]
    &&& forall|c: int| 0 <= c < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c) && part_of(ps_pkeys(sv)[c], np) == p ==> row_at(h.c@, c)
}

/// Row `c` is listed in `hc`.
pub open spec fn row_at(hc: Seq<usize>, c: int) -> bool {
    exists|k: int| 0 <= k < hc.len() && #[trigger] hc[k] as int == c
}

/// `cs` lists, increasing, exactly the candidates of partition `p`.
pub open spec fn part_cands(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, p: int, cs: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < ps_n(sv) && cand(sv, v, pat, rp, cs[i]) && part_of(ps_pkeys(sv)[cs[i]], np) == p
    &&& forall|i: int, j: int| 0 <= i < j < cs.len() ==> cs[i] < cs[j]
    &&& forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) && part_of(ps_pkeys(sv)[c], np) == p
        ==> exists|i: int| 0 <= i < cs.len() && cs[i] == c
}

/// The first rows of one partition: the candidates `cs` (with their balances, part keys and supplier rows) are the
/// first `min(100, |all|)` of the partition's candidates `all` in ORDER BY order, and every other candidate's row
/// (`rest`) follows each of them; `ncand` is the number of the partition's candidates.
pub struct PartTop {
    pub acct: Vec<i128>,
    pub pk: Vec<i64>,
    pub bb: Vec<usize>,
    pub ncand: usize,
    pub cs: Ghost<Seq<int>>,
    pub all: Ghost<Seq<int>>,
    pub rest: Ghost<Seq<Row>>,
}

pub open spec fn part_top_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, p: int, r: PartTop) -> bool {
    let rows = cand_out(sv, v, pat, rp, r.cs@);
    &&& ents_ok(sv, v, pat, rp, r.cs@, r.acct@, r.pk@, r.bb@)
    &&& part_cands(sv, v, pat, rp, np, p, r.all@)
    &&& r.ncand == r.all@.len()
    &&& sorted_by(order_keys(), rows)
    &&& (rows + r.rest@).to_multiset() == cand_out(sv, v, pat, rp, r.all@).to_multiset()
    &&& forall|x: int, y: int| 0 <= x < rows.len() && 0 <= y < r.rest@.len() ==> keys_cmp(order_keys(), #[trigger] rows[x], #[trigger] r.rest@[y]) <= 0
    &&& all_keys_ok(order_keys(), order_fams(), r.rest@)
    &&& r.cs@.len() == if r.all@.len() < 100 { r.all@.len() } else { 100 }
}

/// The splits of every lane.
pub open spec fn splits_ok(ls: Seq<HitVecs>, sp: Seq<Vec<Vec<usize>>>, np: usize) -> bool {
    &&& sp.len() == ls.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> (#[trigger] sp[j])@.len() == np
    &&& forall|j: int, p: int| 0 <= j < ls.len() && 0 <= p < np ==> #[trigger] split_ok(ls[j], np, p, sp[j]@[p]@)
}

/// Entry `o` of `h` is entry `si[o]` of lane `sj[o]`, and the sources come in lane order.
pub open spec fn gathered(ls: Seq<HitVecs>, h: HitVecs, sj: Seq<int>, si: Seq<int>, j: int, nexti: int) -> bool {
    &&& sj.len() == h.c@.len() && si.len() == h.c@.len()
    &&& forall|o: int| 0 <= o < h.c@.len() ==> {
        let (a, b) = (#[trigger] sj[o], si[o]);
        &&& 0 <= a < ls.len() && 0 <= b < ls[a].c@.len()
        &&& h.c@[o] == ls[a].c@[b] && h.b@[o] == ls[a].b@[b] && h.pk@[o] == ls[a].pk@[b]
        &&& h.cost@[o] == ls[a].cost@[b] && h.acct@[o] == ls[a].acct@[b]
        &&& (a < j || (a == j && b < nexti))
    }
}

/// The hits of partition `p`, gathered from every lane in row order.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn gather(lanes: &Vec<HitVecs>, splits: &Vec<Vec<Vec<usize>>>, p: usize, np: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(v): Ghost<int>, Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>) -> (h: HitVecs)
    requires
        lanes_ok(sv, v, pat, rp, lanes@),
        splits_ok(lanes@, splits@, np),
        p < np,
    ensures part_hits_ok(sv, v, pat, rp, np, p as int, h),
{
    let ghost ls = lanes@;
    let nl = lanes.len();
    let mut tot: usize = 0;
    let mut j: usize = 0;
    while j < nl
        invariant nl == ls.len(), splits_ok(ls, splits@, np), p < np, j <= nl,
        decreases nl - j,
    {
        let u = splits[j][p].len();
        tot = if tot > usize::MAX - u { usize::MAX } else { tot + u };
        j = j + 1;
    }
    let mut h = HitVecs { c: Vec::with_capacity(tot), b: Vec::with_capacity(tot), pk: Vec::with_capacity(tot),
        cost: Vec::with_capacity(tot), acct: Vec::with_capacity(tot) };
    let ghost mut sj: Seq<int> = Seq::empty();
    let ghost mut si: Seq<int> = Seq::empty();
    let mut j: usize = 0;
    while j < nl
        invariant
            nl == ls.len(), ls == lanes@, lanes_ok(sv, v, pat, rp, ls), splits_ok(ls, splits@, np), p < np, j <= nl,
            hv_wf(h),
            gathered(ls, h, sj, si, j as int, 0),
            forall|o: int| 0 <= o < h.c@.len() ==> part_of(#[trigger] h.pk@[o], np) == p,
            forall|o1: int, o2: int| 0 <= o1 < o2 < h.c@.len() ==> h.c@[o1] < h.c@[o2],
            forall|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && part_of(ls[j1].pk@[i1], np) == p
                ==> #[trigger] row_in(h.c@, ls[j1].c@[i1]),
        decreases nl - j,
    {
        let lane: &HitVecs = &lanes[j];
        let s: &Vec<usize> = &splits[j][p];
        let ghost sq = s@;
        proof {
            assert(hv_wf(ls[j as int]) && lane_inc(ls[j as int]));
            assert(split_ok(ls[j as int], np, p as int, splits@[j as int]@[p as int]@));
        }
        let ns = s.len();
        let mut x: usize = 0;
        while x < ns
            invariant
                nl == ls.len(), ls == lanes@, lanes_ok(sv, v, pat, rp, ls), p < np, j < nl,
                *lane == ls[j as int], sq == s@, ns == sq.len(),
                hv_wf(*lane), lane_inc(*lane),
                split_ok(*lane, np, p as int, sq),
                x <= ns,
                hv_wf(h),
                gathered(ls, h, sj, si, j as int, if x < ns { sq[x as int] as int } else { lane.c@.len() as int }),
                forall|o: int| 0 <= o < h.c@.len() ==> part_of(#[trigger] h.pk@[o], np) == p,
                forall|o1: int, o2: int| 0 <= o1 < o2 < h.c@.len() ==> h.c@[o1] < h.c@[o2],
                forall|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && part_of(ls[j1].pk@[i1], np) == p
                    ==> #[trigger] row_in(h.c@, ls[j1].c@[i1]),
                forall|x1: int| 0 <= x1 < x ==> #[trigger] row_in(h.c@, lane.c@[sq[x1] as int]),
            decreases ns - x,
        {
            let i = s[x];
            let ghost h0 = h;
            proof {
                assert(i < lane.c@.len());
                assert forall|o: int| 0 <= o < h.c@.len() implies h.c@[o] < lane.c@[i as int] by {
                    let (a, b) = (sj[o], si[o]);
                    if a < j {
                        assert(ls[a].c@[b] < ls[j as int].c@[i as int]);
                    } else {
                        assert(b < i);
                    }
                }
            }
            h.c.push(lane.c[i]);
            h.b.push(lane.b[i]);
            h.pk.push(lane.pk[i]);
            h.cost.push(lane.cost[i]);
            h.acct.push(lane.acct[i]);
            proof {
                sj = sj.push(j as int);
                si = si.push(i as int);
                let nxt = if x + 1 < ns { sq[x + 1] as int } else { lane.c@.len() as int };
                assert(i < nxt) by { if x + 1 < ns { assert(sq[x as int] < sq[x + 1]); } }
                assert forall|o: int| 0 <= o < h.c@.len() implies {
                    let (a, b) = (#[trigger] sj[o], si[o]);
                    &&& 0 <= a < ls.len() && 0 <= b < ls[a].c@.len()
                    &&& h.c@[o] == ls[a].c@[b] && h.b@[o] == ls[a].b@[b] && h.pk@[o] == ls[a].pk@[b]
                    &&& h.cost@[o] == ls[a].cost@[b] && h.acct@[o] == ls[a].acct@[b]
                    &&& (a < j || (a == j && b < nxt))
                } by {
                    if o < h0.c@.len() {
                        assert(h.c@[o] == h0.c@[o] && h.pk@[o] == h0.pk@[o] && h.b@[o] == h0.b@[o]);
                    }
                }
                assert forall|o: int| 0 <= o < h.c@.len() implies part_of(#[trigger] h.pk@[o], np) == p by {
                    if o < h0.c@.len() { assert(h.pk@[o] == h0.pk@[o]); }
                }
                assert forall|o1: int, o2: int| 0 <= o1 < o2 < h.c@.len() implies h.c@[o1] < h.c@[o2] by {
                    if o2 < h0.c@.len() { assert(h.c@[o1] == h0.c@[o1] && h.c@[o2] == h0.c@[o2]); }
                    else { assert(h.c@[o1] == h0.c@[o1]); }
                }
                assert forall|j1: int, i1: int| 0 <= j1 < j && 0 <= i1 < ls[j1].c@.len() && part_of(ls[j1].pk@[i1], np) == p
                    implies #[trigger] row_in(h.c@, ls[j1].c@[i1]) by {
                    assert(row_in(h0.c@, ls[j1].c@[i1]));
                    let k = choose|k: int| 0 <= k < h0.c@.len() && #[trigger] h0.c@[k] == ls[j1].c@[i1];
                    assert(h.c@[k] == h0.c@[k]);
                }
                assert forall|x1: int| 0 <= x1 < x + 1 implies #[trigger] row_in(h.c@, lane.c@[sq[x1] as int]) by {
                    if x1 < x {
                        assert(row_in(h0.c@, lane.c@[sq[x1] as int]));
                        let k = choose|k: int| 0 <= k < h0.c@.len() && #[trigger] h0.c@[k] == lane.c@[sq[x1] as int];
                        assert(h.c@[k] == h0.c@[k]);
                    } else {
                        assert(h.c@[h0.c@.len() as int] == lane.c@[i as int]);
                    }
                }
            }
            x = x + 1;
        }
        proof {
            assert forall|j1: int, i1: int| 0 <= j1 < j + 1 && 0 <= i1 < ls[j1].c@.len() && part_of(ls[j1].pk@[i1], np) == p
                implies #[trigger] row_in(h.c@, ls[j1].c@[i1]) by {
                if j1 == j as int {
                    assert(part_of(lane.pk@[i1], np) == p);
                    let x1 = choose|x1: int| 0 <= x1 < sq.len() && sq[x1] == i1;
                    assert(row_in(h.c@, lane.c@[sq[x1] as int]));
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|o: int| 0 <= o < h.c@.len() implies #[trigger] lane_entry(sv, v, pat, rp, h, o) && part_of(h.pk@[o], np) == p by {
            let (a, b) = (sj[o], si[o]);
            assert(lane_entry(sv, v, pat, rp, ls[a], b));
        }
        assert forall|c: int| 0 <= c < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c) && part_of(ps_pkeys(sv)[c], np) == p
            implies row_at(h.c@, c) by {
            assert(row_from(ls, ls.len() as int, c));
            let (j1, i1) = choose|j1: int, i1: int| 0 <= j1 < ls.len() && 0 <= i1 < ls[j1].c@.len() && #[trigger] ls[j1].c@[i1] as int == c;
            assert(lane_entry(sv, v, pat, rp, ls[j1], i1));
            assert(row_in(h.c@, ls[j1].c@[i1]));
            let k = choose|k: int| 0 <= k < h.c@.len() && #[trigger] h.c@[k] == ls[j1].c@[i1];
            assert(h.c@[k] as int == c);
        }
    }
    h
}

/// Entry `i` of the partition's hits is least-cost for its key exactly when its row is a candidate.
proof fn lemma_least_iff(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, p: int, h: HitVecs, i: int)
    requires
        stores_wf(sv),
        part_hits_ok(sv, v, pat, rp, np, p, h),
        0 <= i < h.c@.len(),
    ensures least_at(h.pk@, h.cost@, i) == cand(sv, v, pat, rp, h.c@[i] as int),
{
    let c = h.c@[i] as int;
    assert(lane_entry(sv, v, pat, rp, h, i));
    lemma_cand_iff(sv, v, pat, rp, c);
    if least_at(h.pk@, h.cost@, i) {
        assert forall|c2: int| 0 <= c2 < ps_n(sv) && #[trigger] hit(sv, v, pat, rp, c2) && ps_pkeys(sv)[c2] == ps_pkeys(sv)[c]
            implies ps_costs(sv)[c] <= ps_costs(sv)[c2] by {
            assert(part_of(ps_pkeys(sv)[c2], np) == p);
            assert(row_at(h.c@, c2));
            let i2 = choose|i2: int| 0 <= i2 < h.c@.len() && #[trigger] h.c@[i2] as int == c2;
            assert(lane_entry(sv, v, pat, rp, h, i2));
            assert(h.pk@[i2] == ps_pkeys(sv)[c2]);
            assert(h.pk@[i2] == h.pk@[i]);
        }
    }
    if cand(sv, v, pat, rp, c) {
        assert forall|j: int| 0 <= j < h.pk@.len() && #[trigger] h.pk@[j] == h.pk@[i] implies h.cost@[i] <= h.cost@[j] by {
            assert(lane_entry(sv, v, pat, rp, h, j));
            let c2 = h.c@[j] as int;
            assert(hit(sv, v, pat, rp, c2));
        }
    }
}

/// The partition's least-cost positions are exactly its candidates.
proof fn lemma_part_cands(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, p: int, h: HitVecs, f: Seq<usize>)
    requires
        stores_wf(sv),
        part_hits_ok(sv, v, pat, rp, np, p, h),
        least_list(h.pk@, h.cost@, f),
    ensures part_cands(sv, v, pat, rp, np, p, f.map_values(|i: usize| h.c@[i as int] as int)),
{
    let cs = f.map_values(|i: usize| h.c@[i as int] as int);
    assert forall|q: int| 0 <= q < cs.len() implies 0 <= #[trigger] cs[q] < ps_n(sv) && cand(sv, v, pat, rp, cs[q])
        && part_of(ps_pkeys(sv)[cs[q]], np) == p by {
        assert(least_at(h.pk@, h.cost@, f[q] as int));
        lemma_least_iff(sv, v, pat, rp, np, p, h, f[q] as int);
        assert(lane_entry(sv, v, pat, rp, h, f[q] as int));
    }
    assert forall|q: int, r: int| 0 <= q < r < cs.len() implies cs[q] < cs[r] by {
        assert(f[q] < f[r]);
    }
    assert forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) && part_of(ps_pkeys(sv)[c], np) == p
        implies exists|q: int| 0 <= q < cs.len() && cs[q] == c by {
        lemma_cand_iff(sv, v, pat, rp, c);
        assert(row_at(h.c@, c));
        let i = choose|i: int| 0 <= i < h.c@.len() && #[trigger] h.c@[i] as int == c;
        lemma_least_iff(sv, v, pat, rp, np, p, h, i);
        assert(least_at(h.pk@, h.cost@, i));
        let q = choose|q: int| 0 <= q < f.len() && f[q] == i;
        assert(cs[q] == c);
    }
}

/// The first 100 candidates of the partition hits `h` (see `PartTop`).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn local_top(c: Ghost<Cols>, nc: &NameCols, h: &HitVecs, np: usize, p: usize, Ghost(sv): Ghost<StoresView>, Ghost(v): Ghost<int>,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>) -> (r: PartTop)
    requires
        cols_ok(c@, sv), stores_wf(sv), keys_ok(sv), names_of(*nc, c@),
        part_hits_ok(sv, v, pat, rp, np, p as int, *h),
    ensures part_top_ok(sv, v, pat, rp, np, p as int, r),
{
    let f = least_per_key(&h.pk, &h.cost);
    let ghost cs = f@.map_values(|i: usize| h.c@[i as int] as int);
    proof { lemma_part_cands(sv, v, pat, rp, np, p as int, *h, f@); }
    let n = f.len();
    let mut acct: Vec<i128> = Vec::with_capacity(n);
    let mut pk: Vec<i64> = Vec::with_capacity(n);
    let mut bb: Vec<usize> = Vec::with_capacity(n);
    let mut q: usize = 0;
    while q < n
        invariant
            part_hits_ok(sv, v, pat, rp, np, p as int, *h),
            least_list(h.pk@, h.cost@, f@),
            part_cands(sv, v, pat, rp, np, p as int, cs),
            cs == f@.map_values(|i: usize| h.c@[i as int] as int),
            n == f@.len(), q <= n,
            acct@.len() == q, pk@.len() == q, bb@.len() == q,
            forall|x: int| 0 <= x < q ==> #[trigger] acct@[x] == h.acct@[f@[x] as int] && pk@[x] == h.pk@[f@[x] as int]
                && bb@[x] == h.b@[f@[x] as int],
        decreases n - q,
    {
        let i = f[q];
        proof { assert(lane_entry(sv, v, pat, rp, *h, i as int)); }
        acct.push(h.acct[i]);
        pk.push(h.pk[i]);
        bb.push(h.b[i]);
        q = q + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < n implies #[trigger] ent_ok(sv, v, pat, rp, cs, acct@, pk@, bb@, x) by {
            assert(lane_entry(sv, v, pat, rp, *h, f@[x] as int));
            assert(cs[x] == h.c@[f@[x] as int] as int);
            assert(acct@[x] == h.acct@[f@[x] as int]);
        }
    }
    proof { lemma_keys_of(c@, sv, v, pat, rp, *nc, cs, acct@, pk@, bb@); }
    let ghost rows = cand_out(sv, v, pat, rp, cs);
    let (top, Ghost(rest)) = top_k(nc, &acct, &pk, &bb, Ghost(rows), 100);
    // The kept candidates' data.
    let nt = top.len();
    let mut tacct: Vec<i128> = Vec::with_capacity(nt);
    let mut tpk: Vec<i64> = Vec::with_capacity(nt);
    let mut tbb: Vec<usize> = Vec::with_capacity(nt);
    let ghost mut tcs: Seq<int> = Seq::empty();
    let mut y: usize = 0;
    while y < nt
        invariant
            ents_ok(sv, v, pat, rp, cs, acct@, pk@, bb@),
            rows == cand_out(sv, v, pat, rp, cs),
            topk_inv(rows, top@, rest, rows.len() as int, 100),
            nt == top@.len(), y <= nt,
            tcs.len() == y, tacct@.len() == y, tpk@.len() == y, tbb@.len() == y,
            forall|z: int| 0 <= z < y ==> #[trigger] tcs[z] == cs[top@[z] as int] && tacct@[z] == acct@[top@[z] as int]
                && tpk@[z] == pk@[top@[z] as int] && tbb@[z] == bb@[top@[z] as int],
        decreases nt - y,
    {
        let t = top[y];
        proof { assert(t < rows.len()); }
        tacct.push(acct[t]);
        tpk.push(pk[t]);
        tbb.push(bb[t]);
        proof { tcs = tcs.push(cs[t as int]); }
        y = y + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < tcs.len() implies #[trigger] ent_ok(sv, v, pat, rp, tcs, tacct@, tpk@, tbb@, x) by {
            let t = top@[x] as int;
            assert(ent_ok(sv, v, pat, rp, cs, acct@, pk@, bb@, t));
        }
        let trows = cand_out(sv, v, pat, rp, tcs);
        assert(trows =~= rows_of(rows, top@));
        assert(rows.subrange(0, rows.len() as int) =~= rows);
        assert forall|x: int, yy: int| 0 <= x < trows.len() && 0 <= yy < rest.len()
            implies keys_cmp(order_keys(), #[trigger] trows[x], #[trigger] rest[yy]) <= 0 by {
            assert(trows[x] == rows[top@[x] as int]);
        }
    }
    PartTop { acct: tacct, pk: tpk, bb: tbb, ncand: n, cs: Ghost(tcs), all: Ghost(cs), rest: Ghost(rest) }
}

pub struct PartTask {
    pub lanes: Arc<Vec<HitVecs>>,
    pub splits: Arc<Vec<Vec<Vec<usize>>>>,
    pub p: usize,
    pub np: usize,
    pub nc: NameCols,
    pub c: Ghost<Cols>,
    pub sv: Ghost<StoresView>,
    pub v: Ghost<int>,
    pub pat: Ghost<Seq<u8>>,
    pub rp: Ghost<Seq<u8>>,
}

/// What a partition task needs (opaque: the trait impl's specification stays out of other proofs' contexts).
#[verifier::opaque]
pub open spec fn part_task_pre(t: PartTask) -> bool {
    &&& cols_ok(t.c@, t.sv@) && stores_wf(t.sv@) && keys_ok(t.sv@)
    &&& names_of(t.nc, t.c@)
    &&& lanes_ok(t.sv@, t.v@, t.pat@, t.rp@, t.lanes@)
    &&& splits_ok(t.lanes@, t.splits@, t.np)
    &&& t.p < t.np
}

/// What a partition task gives (opaque, as `part_task_pre`).
#[verifier::opaque]
pub open spec fn part_task_post(t: PartTask, r: PartTop) -> bool {
    part_top_ok(t.sv@, t.v@, t.pat@, t.rp@, t.np, t.p as int, r)
}

/// Verification order only: the call edges below visit the ORDER BY lemmas in their declaration order before the
/// partition task reaches them through `top_k` (never called: it requires `false`).
proof fn lemma_order_first(k: crate::spec::ast::OrderKey, ks: Seq<crate::spec::ast::OrderKey>, f: Seq<int>, r: Row, rs: Seq<Row>, e: Seq<u8>)
    requires false,
{
    crate::bridge::order::lemma_pow10_add(0, 0);
    crate::bridge::order::lemma_lex_cmp_antisym(e, e);
    crate::bridge::order::lemma_compare_range(Val::Null, Val::Null);
    crate::bridge::order::lemma_keys_in_range(ks, 0, 0);
    crate::bridge::order::lemma_keys_ok_tail(ks, f, r);
    crate::bridge::order::lemma_compare_num(Val::Null, Val::Null);
    crate::bridge::order::lemma_sign_scale(0, 0);
    crate::bridge::order::lemma_num_cmp_at(0, 0, 0, 0, 0);
    crate::bridge::order::lemma_compare_dt(Val::Null, Val::Null);
    crate::bridge::order::lemma_compare_antisym(Val::Null, Val::Null);
    crate::bridge::order::lemma_key_cmp_antisym(k, 0, r, r);
    crate::bridge::order::lemma_lex_cmp_trans(e, e, e);
    crate::bridge::order::lemma_compare_trans(Val::Null, Val::Null, Val::Null);
    crate::bridge::order::lemma_key_cmp_trans(k, 0, r, r, r);
    crate::bridge::order::lemma_keys_cmp_trans(ks, f, r, r, r);
    crate::bridge::order::lemma_sorted_push(ks, rs, r);
    crate::bridge::order::lemma_sorted_prefix(ks, f, rs);
    crate::bridge::order::lemma_keys_cmp_antisym(ks, f, r, r);
    crate::bridge::order::lemma_insert_sorted(ks, f, rs, r);
    crate::bridge::order::lemma_sort_rows(ks, f, rs);
}

/// The task's work: gather the partition's hits, then its first candidates.
fn part_top(t: PartTask) -> (r: PartTop)
    requires part_task_pre(t),
    ensures part_task_post(t, r),
{
    if false {
        proof { lemma_order_first(arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary()); }
    }
    proof { reveal(part_task_pre); reveal(part_task_post); }
    let h = gather(&*t.lanes, &*t.splits, t.p, t.np, t.sv, t.v, t.pat, t.rp);
    local_top(t.c, &t.nc, &h, t.np, t.p, t.sv, t.v, t.pat, t.rp)
}

impl WorkerTask for PartTask {
    type Output = PartTop;

    open spec fn pre(&self) -> bool {
        part_task_pre(*self)
    }

    open spec fn post(&self, r: PartTop) -> bool {
        part_task_post(*self, r)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (r: PartTop) {
        part_top(self)
    }
}

// ------------------------------------------------------------------------------------------ 3. the union

/// The partitions' first candidates, all candidates and remainders, of the first `i` partitions in order.
pub open spec fn ucs_of(o: Seq<PartTop>, i: int) -> Seq<int>
    decreases i,
{
    if i <= 0 || i > o.len() { Seq::empty() } else { ucs_of(o, i - 1) + o[i - 1].cs@ }
}

pub open spec fn all_of(o: Seq<PartTop>, i: int) -> Seq<int>
    decreases i,
{
    if i <= 0 || i > o.len() { Seq::empty() } else { all_of(o, i - 1) + o[i - 1].all@ }
}

pub open spec fn rest_of(o: Seq<PartTop>, i: int) -> Seq<Row>
    decreases i,
{
    if i <= 0 || i > o.len() { Seq::empty() } else { rest_of(o, i - 1) + o[i - 1].rest@ }
}

/// The outputs of every partition.
pub open spec fn tops_ok(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, o: Seq<PartTop>) -> bool {
    &&& o.len() == np
    &&& forall|k: int| 0 <= k < np ==> #[trigger] part_top_ok(sv, v, pat, rp, np, k, o[k])
}

/// `cand_out` of a concatenation.
proof fn lemma_cand_out_add(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, a: Seq<int>, b: Seq<int>)
    ensures cand_out(sv, v, pat, rp, a + b) == cand_out(sv, v, pat, rp, a) + cand_out(sv, v, pat, rp, b),
{
    assert(cand_out(sv, v, pat, rp, a + b) =~= cand_out(sv, v, pat, rp, a) + cand_out(sv, v, pat, rp, b));
}

/// The first `i` partitions: their candidates are distinct candidates of partitions below `i`, every candidate of
/// such a partition is listed, the first rows and the remainders are their rows, and few first rows leave no
/// remainder.
proof fn lemma_union(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, o: Seq<PartTop>, i: int)
    requires tops_ok(sv, v, pat, rp, np, o), 0 <= i <= np,
    ensures
        forall|x: int| 0 <= x < all_of(o, i).len() ==> 0 <= #[trigger] all_of(o, i)[x] < ps_n(sv)
            && cand(sv, v, pat, rp, all_of(o, i)[x]) && 0 <= part_of(ps_pkeys(sv)[all_of(o, i)[x]], np) < i,
        forall|x: int, y: int| 0 <= x < all_of(o, i).len() && 0 <= y < all_of(o, i).len() && x != y
            ==> all_of(o, i)[x] != all_of(o, i)[y],
        forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) && 0 <= part_of(ps_pkeys(sv)[c], np) < i
            ==> exists|x: int| 0 <= x < all_of(o, i).len() && all_of(o, i)[x] == c,
        (cand_out(sv, v, pat, rp, ucs_of(o, i)) + rest_of(o, i)).to_multiset() == cand_out(sv, v, pat, rp, all_of(o, i)).to_multiset(),
        ucs_of(o, i).len() < 100 ==> rest_of(o, i).len() == 0,
        ucs_of(o, i).len() <= all_of(o, i).len(),
    decreases i,
{
    if i > 0 {
        lemma_union(sv, v, pat, rp, np, o, i - 1);
        let k = i - 1;
        let t = o[k];
        assert(part_top_ok(sv, v, pat, rp, np, k, t));
        let a0 = all_of(o, k);
        let a1 = all_of(o, i);
        assert(a1 == a0 + t.all@);
        assert(ucs_of(o, i) == ucs_of(o, k) + t.cs@);
        assert(rest_of(o, i) == rest_of(o, k) + t.rest@);
        assert forall|x: int| 0 <= x < a1.len() implies 0 <= #[trigger] a1[x] < ps_n(sv)
            && cand(sv, v, pat, rp, a1[x]) && 0 <= part_of(ps_pkeys(sv)[a1[x]], np) < i by {
            if x < a0.len() { assert(a1[x] == a0[x]); } else { assert(a1[x] == t.all@[x - a0.len()]); }
        }
        assert forall|x: int, y: int| 0 <= x < a1.len() && 0 <= y < a1.len() && x != y implies a1[x] != a1[y] by {
            let m = a0.len() as int;
            if x < m && y < m {
                assert(a1[x] == a0[x] && a1[y] == a0[y]);
            } else if x >= m && y >= m {
                assert(a1[x] == t.all@[x - m] && a1[y] == t.all@[y - m]);
                if x < y { assert(t.all@[x - m] < t.all@[y - m]); } else { assert(t.all@[y - m] < t.all@[x - m]); }
            } else if x < m {
                assert(a1[x] == a0[x] && a1[y] == t.all@[y - m]);
                assert(part_of(ps_pkeys(sv)[a0[x]], np) < k);
            } else {
                assert(a1[y] == a0[y] && a1[x] == t.all@[x - m]);
                assert(part_of(ps_pkeys(sv)[a0[y]], np) < k);
            }
        }
        assert forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) && 0 <= part_of(ps_pkeys(sv)[c], np) < i
            implies exists|x: int| 0 <= x < a1.len() && a1[x] == c by {
            if part_of(ps_pkeys(sv)[c], np) < k {
                let x = choose|x: int| 0 <= x < a0.len() && a0[x] == c;
                assert(a1[x] == c);
            } else {
                let y = choose|y: int| 0 <= y < t.all@.len() && t.all@[y] == c;
                assert(a1[a0.len() + y] == c);
            }
        }
        // The bags.
        let u0 = cand_out(sv, v, pat, rp, ucs_of(o, k));
        let ut = cand_out(sv, v, pat, rp, t.cs@);
        lemma_cand_out_add(sv, v, pat, rp, ucs_of(o, k), t.cs@);
        lemma_cand_out_add(sv, v, pat, rp, a0, t.all@);
        let r0 = rest_of(o, k);
        vstd::seq_lib::lemma_multiset_commutative(u0 + ut, r0 + t.rest@);
        vstd::seq_lib::lemma_multiset_commutative(u0, ut);
        vstd::seq_lib::lemma_multiset_commutative(r0, t.rest@);
        vstd::seq_lib::lemma_multiset_commutative(u0, r0);
        vstd::seq_lib::lemma_multiset_commutative(ut, t.rest@);
        vstd::seq_lib::lemma_multiset_commutative(cand_out(sv, v, pat, rp, a0), cand_out(sv, v, pat, rp, t.all@));
        assert((u0 + ut + (r0 + t.rest@)).to_multiset() =~= (u0 + r0).to_multiset().add((ut + t.rest@).to_multiset()));
        // Lengths.
        (ut + t.rest@).to_multiset_ensures();
        cand_out(sv, v, pat, rp, t.all@).to_multiset_ensures();
        assert(ut.len() + t.rest@.len() == t.all@.len());
        if ucs_of(o, i).len() < 100 {
            assert(t.cs@.len() < 100);
            assert(t.rest@.len() == 0);
            assert(rest_of(o, i) =~= r0);
        }
    }
}

/// An element of the remainders is an element of one partition's remainder.
proof fn lemma_rest_elem(o: Seq<PartTop>, i: int, y: int)
    requires 0 <= i <= o.len(), 0 <= y < rest_of(o, i).len(),
    ensures exists|k: int, y2: int| 0 <= k < i && 0 <= y2 < o[k].rest@.len() && #[trigger] o[k].rest@[y2] == rest_of(o, i)[y],
    decreases i,
{
    let r0 = rest_of(o, i - 1);
    assert(rest_of(o, i) == r0 + o[i - 1].rest@);
    if y < r0.len() {
        lemma_rest_elem(o, i - 1, y);
        let (k, y2) = choose|k: int, y2: int| 0 <= k < i - 1 && 0 <= y2 < o[k].rest@.len() && #[trigger] o[k].rest@[y2] == r0[y];
    } else {
        assert(o[i - 1].rest@[y - r0.len()] == rest_of(o, i)[y]);
    }
}

/// `ucs_of(o, i)` is a prefix of `ucs_of(o, n)`.
proof fn lemma_ucs_prefix(o: Seq<PartTop>, i: int, n: int)
    requires 0 <= i <= n <= o.len(),
    ensures
        ucs_of(o, i).len() <= ucs_of(o, n).len(),
        ucs_of(o, n).subrange(0, ucs_of(o, i).len() as int) == ucs_of(o, i),
    decreases n - i,
{
    if i < n {
        lemma_ucs_prefix(o, i, n - 1);
        assert(ucs_of(o, n) == ucs_of(o, n - 1) + o[n - 1].cs@);
        assert(ucs_of(o, n) == ucs_of(o, n - 1) + o[n - 1].cs@);
        assert(ucs_of(o, n).subrange(0, ucs_of(o, i).len() as int) =~= ucs_of(o, n - 1).subrange(0, ucs_of(o, i).len() as int));
    } else {
        assert(ucs_of(o, n).subrange(0, ucs_of(o, i).len() as int) =~= ucs_of(o, i));
    }
}

/// The first 100 of the union's rows are an allowed output of all candidates when every partition's remainder
/// follows each of them.
proof fn lemma_part_answer(sv: StoresView, v: int, pat: Seq<u8>, rp: Seq<u8>, np: usize, o: Seq<PartTop>, nc: NameCols,
    acct: Seq<i128>, pk: Seq<i64>, bb: Seq<usize>, top: Seq<usize>, rest_u: Seq<Row>)
    requires
        stores_wf(sv), keys_ok(sv), 1 <= np,
        tops_ok(sv, v, pat, rp, np, o),
        cand_keys_ok(nc, acct, pk, bb, cand_out(sv, v, pat, rp, ucs_of(o, np as int))),
        topk_inv(cand_out(sv, v, pat, rp, ucs_of(o, np as int)), top, rest_u, ucs_of(o, np as int).len() as int, 100),
        forall|k: int, y: int, x: int| 0 <= k < np && 0 <= y < o[k].rest@.len() && 0 <= x < top.len()
            ==> keys_cmp(order_keys(), #[trigger] rows_of(cand_out(sv, v, pat, rp, ucs_of(o, np as int)), top)[x], #[trigger] o[k].rest@[y]) <= 0,
    ensures answer_ok(sv, v, pat, rp, rows_of(cand_out(sv, v, pat, rp, ucs_of(o, np as int)), top)),
{
    let n = np as int;
    let urows = cand_out(sv, v, pat, rp, ucs_of(o, n));
    let cs = all_of(o, n);
    let rows_all = cand_out(sv, v, pat, rp, cs);
    let rr = rest_of(o, n);
    let t = rows_of(urows, top);
    lemma_union(sv, v, pat, rp, np, o, n);
    assert(lists_cands_any(sv, v, pat, rp, cs)) by {
        assert forall|c: int| 0 <= c < ps_n(sv) && #[trigger] cand(sv, v, pat, rp, c) implies exists|x: int| 0 <= x < cs.len() && cs[x] == c by {
            let k = ps_pkeys(sv)[c];
            assert(0 <= part_of(k, np) < n) by {
                assert(mix(k as u64) % (np as u64) < np as u64);
            }
        }
    }
    let rest2 = rest_u + rr;
    lemma_rows_keys_ok(nc, acct, pk, bb, urows);
    lemma_kept_keys_ok(urows, top, urows.len() as int);
    assert(urows.subrange(0, urows.len() as int) =~= urows);
    assert forall|i: int| 0 <= i < rest2.len() implies row_keys_ok(order_keys(), order_fams(), #[trigger] rest2[i]) by {
        if i < rest_u.len() {
            assert(rest2[i] == rest_u[i]);
        } else {
            assert(rest2[i] == rr[i - rest_u.len()]);
            lemma_rest_elem(o, n, i - rest_u.len());
            let (k, y2) = choose|k: int, y2: int| 0 <= k < n && 0 <= y2 < o[k].rest@.len() && #[trigger] o[k].rest@[y2] == rr[i - rest_u.len()];
            assert(part_top_ok(sv, v, pat, rp, np, k, o[k]));
        }
    }
    assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < rest2.len() implies keys_cmp(order_keys(), #[trigger] t[x], #[trigger] rest2[y]) <= 0 by {
        if y < rest_u.len() {
            assert(rest2[y] == rest_u[y]);
            assert(t[x] == urows[top[x] as int]);
        } else {
            assert(rest2[y] == rr[y - rest_u.len()]);
            lemma_rest_elem(o, n, y - rest_u.len());
            let (k, y2) = choose|k: int, y2: int| 0 <= k < n && 0 <= y2 < o[k].rest@.len() && #[trigger] o[k].rest@[y2] == rr[y - rest_u.len()];
        }
    }
    // As bags: the kept rows and the remainders are all candidates' rows.
    vstd::seq_lib::lemma_multiset_commutative(t, rest2);
    vstd::seq_lib::lemma_multiset_commutative(t, rest_u);
    vstd::seq_lib::lemma_multiset_commutative(rest_u, rr);
    vstd::seq_lib::lemma_multiset_commutative(urows, rr);
    assert((t + rest2).to_multiset() == rows_all.to_multiset()) by {
        assert((t + rest_u).to_multiset() == urows.to_multiset());
        assert(t.to_multiset().add(rest_u.to_multiset().add(rr.to_multiset())) =~= t.to_multiset().add(rest_u.to_multiset()).add(rr.to_multiset()));
    }
    (urows + rr).to_multiset_ensures();
    rows_all.to_multiset_ensures();
    assert(t.len() == if rows_all.len() < 100 { rows_all.len() } else { 100 });
    lemma_topk_perm(rows_all, t, rest2, 100);
    let p = t + sort_rows(order_keys(), rest2);
    assert(lists_cands_any(sv, v, pat, rp, cs) && sorted_by(order_keys(), p));
}

/// The answer by the partition path (see the module comment), or `None` when the final check fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub fn part_answer(c: &Cols, Ghost(sv): Ghost<StoresView>, lanes: &Arc<Vec<HitVecs>>, Ghost(v): Ghost<int>, vx: i64,
    Ghost(pat): Ghost<Seq<u8>>, Ghost(rp): Ghost<Seq<u8>>, nc: &NameCols, nmap: &KMap, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<Vec<Vec<EVal>>>, WorkerFailure>)
    requires
        vx as int == v,
        cols_ok(*c, sv), stores_wf(sv), keys_ok(sv),
        lanes_ok(sv, v, pat, rp, lanes@),
        names_of(*nc, *c),
        nmap.wf(n_keys(sv)),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(rows)) ==> answer_ok(sv, v, pat, rp, view_rows(rows@)),
{
    // Four partitions per worker balance uneven partitions; one worker needs one.
    let np: usize = if workers == 1 { 1 } else { workers * 4 };
    let ghost ls = lanes@;
    let nl = lanes.len();
    // 1. split every lane by partition.
    let mut st: Vec<SplitTask> = Vec::with_capacity(nl);
    let mut j: usize = 0;
    while j < nl
        invariant
            nl == ls.len(), ls == lanes@, lanes_ok(sv, v, pat, rp, ls), 1 <= np,
            j <= nl, st@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] st@[q]).pre() && st@[q].j == q && st@[q].lanes@ == ls && st@[q].np == np,
        decreases nl - j,
    {
        let t = SplitTask { lanes: lanes.clone(), j, np };
        proof { assert(hv_wf(ls[j as int])); }
        st.push(t);
        j = j + 1;
    }
    let ghost stg = st@;
    let splits = match run_rounds(st, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        assert(splits_ok(ls, splits@, np)) by {
            assert forall|q: int| 0 <= q < ls.len() implies (#[trigger] splits@[q])@.len() == np by {
                assert(stg[q].post(splits@[q]));
            }
            assert forall|q: int, p: int| 0 <= q < ls.len() && 0 <= p < np implies #[trigger] split_ok(ls[q], np, p, splits@[q]@[p]@) by {
                assert(stg[q].post(splits@[q]));
            }
        }
    }
    let sp = Arc::new(splits);
    // 2. the first candidates of every partition.
    let mut pt: Vec<PartTask> = Vec::with_capacity(np);
    let mut p: usize = 0;
    while p < np
        invariant
            ls == lanes@, lanes_ok(sv, v, pat, rp, ls), splits_ok(ls, sp@, np),
            cols_ok(*c, sv), stores_wf(sv), keys_ok(sv), names_of(*nc, *c),
            p <= np, pt@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] pt@[q]).pre() && pt@[q].p == q && pt@[q].np == np
                && pt@[q].sv@ == sv && pt@[q].v@ == v && pt@[q].pat@ == pat && pt@[q].rp@ == rp,
        decreases np - p,
    {
        let nct = NameCols { soff: nc.soff, sbytes: nc.sbytes, ns: nc.ns, sblen: nc.sblen, noff: nc.noff, nbytes: nc.nbytes,
            nn: nc.nn, nblen: nc.nblen, supp_nk: nc.supp_nk, nat_keys: nc.nat_keys, nmap: nc.nmap.clone() };
        let t = PartTask { lanes: lanes.clone(), splits: sp.clone(), p, np, nc: nct, c: Ghost(*c), sv: Ghost(sv), v: Ghost(v),
            pat: Ghost(pat), rp: Ghost(rp) };
        proof { reveal(part_task_pre); }
        pt.push(t);
        p = p + 1;
    }
    let ghost ptg = pt@;
    let outs = match run_rounds(pt, workers, dispatch) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let ghost o = outs@;
    proof {
        reveal(part_task_post);
        assert forall|k: int| 0 <= k < np implies #[trigger] part_top_ok(sv, v, pat, rp, np, k, o[k]) by {
            assert(ptg[k].post(o[k]));
        }
        assert(tops_ok(sv, v, pat, rp, np, o));
    }
    // 3. the union of the first candidates; `offs[k]` is where partition `k`'s start.
    let mut acct: Vec<i128> = Vec::new();
    let mut pk: Vec<i64> = Vec::new();
    let mut bb: Vec<usize> = Vec::new();
    let mut offs: Vec<usize> = Vec::with_capacity(np);
    let mut k: usize = 0;
    while k < np
        invariant
            o == outs@, tops_ok(sv, v, pat, rp, np, o),
            k <= np, offs@.len() == k,
            ents_ok(sv, v, pat, rp, ucs_of(o, k as int), acct@, pk@, bb@),
            forall|k1: int| 0 <= k1 < k ==> #[trigger] offs@[k1] == ucs_of(o, k1).len(),
        decreases np - k,
    {
        let ghost u0 = ucs_of(o, k as int);
        let ghost (a0, p0, b0) = (acct@, pk@, bb@);
        let t = &outs[k];
        proof { assert(part_top_ok(sv, v, pat, rp, np, k as int, o[k as int])); }
        offs.push(acct.len());
        let nt = t.acct.len();
        let mut y: usize = 0;
        while y < nt
            invariant
                *t == o[k as int], part_top_ok(sv, v, pat, rp, np, k as int, *t),
                nt == t.acct@.len(), y <= nt,
                acct@ == a0 + t.acct@.subrange(0, y as int),
                pk@ == p0 + t.pk@.subrange(0, y as int),
                bb@ == b0 + t.bb@.subrange(0, y as int),
            decreases nt - y,
        {
            acct.push(t.acct[y]);
            pk.push(t.pk[y]);
            bb.push(t.bb[y]);
            proof {
                assert(t.acct@.subrange(0, y + 1) =~= t.acct@.subrange(0, y as int).push(t.acct@[y as int]));
                assert(t.pk@.subrange(0, y + 1) =~= t.pk@.subrange(0, y as int).push(t.pk@[y as int]));
                assert(t.bb@.subrange(0, y + 1) =~= t.bb@.subrange(0, y as int).push(t.bb@[y as int]));
            }
            y = y + 1;
        }
        proof {
            let u1 = ucs_of(o, k + 1);
            assert(u1 == u0 + t.cs@);
            assert(t.acct@.subrange(0, nt as int) =~= t.acct@);
            assert(t.pk@.subrange(0, nt as int) =~= t.pk@);
            assert(t.bb@.subrange(0, nt as int) =~= t.bb@);
            assert forall|x: int| 0 <= x < u1.len() implies #[trigger] ent_ok(sv, v, pat, rp, u1, acct@, pk@, bb@, x) by {
                if x < u0.len() {
                    assert(ent_ok(sv, v, pat, rp, u0, a0, p0, b0, x));
                } else {
                    assert(ent_ok(sv, v, pat, rp, t.cs@, t.acct@, t.pk@, t.bb@, x - u0.len()));
                }
            }
        }
        k = k + 1;
    }
    let ghost ucs = ucs_of(o, np as int);
    let ghost urows = cand_out(sv, v, pat, rp, ucs);
    proof { lemma_keys_of(*c, sv, v, pat, rp, *nc, ucs, acct@, pk@, bb@); }
    let (top, Ghost(rest_u)) = top_k(nc, &acct, &pk, &bb, Ghost(urows), 100);
    let ghost t = rows_of(urows, top@);
    proof { lemma_rows_keys_ok(*nc, acct@, pk@, bb@, urows); }
    // 4. every partition that left candidates out: its last first row does not precede the last answer row.
    let nt = top.len();
    let ulen = acct.len();
    let mut k: usize = 0;
    while k < np
        invariant
            ulen == acct@.len(),
            o == outs@, tops_ok(sv, v, pat, rp, np, o),
            ucs == ucs_of(o, np as int), urows == cand_out(sv, v, pat, rp, ucs), t == rows_of(urows, top@),
            nc.wf(), cand_keys_ok(*nc, acct@, pk@, bb@, urows),
            acct@.len() == ucs.len(),
            all_keys_ok(order_keys(), order_fams(), urows),
            topk_inv(urows, top@, rest_u, ucs.len() as int, 100),
            nt == top@.len(),
            offs@.len() == np,
            forall|k1: int| 0 <= k1 < np ==> #[trigger] offs@[k1] == ucs_of(o, k1).len(),
            k <= np,
            forall|k1: int, y: int, x: int| 0 <= k1 < k && 0 <= y < o[k1].rest@.len() && 0 <= x < t.len()
                ==> keys_cmp(order_keys(), #[trigger] t[x], #[trigger] o[k1].rest@[y]) <= 0,
        decreases np - k,
    {
        let tk = &outs[k];
        let ghost pt_k = o[k as int];
        proof { assert(part_top_ok(sv, v, pat, rp, np, k as int, pt_k)); }
        let len = tk.acct.len();
        if tk.ncand > len {
            // The partition holds 100 first rows; the union holds them all.
            proof {
                let rows_k = cand_out(sv, v, pat, rp, pt_k.cs@);
                (rows_k + pt_k.rest@).to_multiset_ensures();
                cand_out(sv, v, pat, rp, pt_k.all@).to_multiset_ensures();
                assert(len == 100);
                lemma_ucs_prefix(o, k as int + 1, np as int);
                assert(ucs_of(o, k as int + 1) == ucs_of(o, k as int) + pt_k.cs@);
                assert(ucs_of(o, k as int + 1).len() <= ucs.len());
                assert(ucs.len() >= 100);
                assert(len == pt_k.cs@.len());
                assert(offs@[k as int] + len <= ulen);
            }
            let q1 = top[nt - 1];
            let q2 = offs[k] + len - 1;
            proof {
                assert(q1 < urows.len());
                lemma_ucs_prefix(o, k as int + 1, np as int);
                let u1 = ucs_of(o, k as int + 1);
                assert(ucs.subrange(0, u1.len() as int) == u1);
                assert(u1 == ucs_of(o, k as int) + pt_k.cs@);
                assert(ucs[q2 as int] == u1[q2 as int]);
                assert(u1[q2 as int] == pt_k.cs@[len - 1]);
            }
            let cmp = cand_cmp(nc, &acct, &pk, &bb, Ghost(urows), q1, q2);
            if cmp > 0 {
                return Ok(None);
            }
            proof {
                let rows_k = cand_out(sv, v, pat, rp, pt_k.cs@);
                let last = urows[q2 as int];
                assert(last == rows_k[len - 1]);
                let tl = t[nt - 1];
                assert(tl == urows[q1 as int]);
                assert forall|y: int, x: int| 0 <= y < pt_k.rest@.len() && 0 <= x < t.len()
                    implies keys_cmp(order_keys(), #[trigger] t[x], #[trigger] pt_k.rest@[y]) <= 0 by {
                    let r = pt_k.rest@[y];
                    assert(keys_cmp(order_keys(), rows_k[len - 1], r) <= 0);
                    assert(row_keys_ok(order_keys(), order_fams(), r));
                    assert(row_keys_ok(order_keys(), order_fams(), last));
                    assert(row_keys_ok(order_keys(), order_fams(), tl)) by { assert(urows[q1 as int] == tl); }
                    lemma_keys_cmp_trans(order_keys(), order_fams(), tl, last, r);
                    if x < nt - 1 {
                        assert(t[x] == urows[top@[x] as int]);
                        assert(row_keys_ok(order_keys(), order_fams(), t[x]));
                        assert(keys_cmp(order_keys(), t[x], tl) <= 0);
                        lemma_keys_cmp_trans(order_keys(), order_fams(), t[x], tl, r);
                    }
                }
            }
        } else {
            proof {
                let rows_k = cand_out(sv, v, pat, rp, pt_k.cs@);
                (rows_k + pt_k.rest@).to_multiset_ensures();
                cand_out(sv, v, pat, rp, pt_k.all@).to_multiset_ensures();
                assert(pt_k.rest@.len() == 0);
            }
        }
        k = k + 1;
    }
    proof {
        reveal(topk_inv);
        assert(forall|y: int| 0 <= y < top@.len() ==> (#[trigger] top@[y]) < ucs.len());
    }
    let rows = match emit_rows(c, Ghost(sv), &acct, &pk, &bb, Ghost(ucs), Ghost(v), vx, Ghost(pat), Ghost(rp), &top, nmap, workers, dispatch) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    proof {
        lemma_part_answer(sv, v, pat, rp, np, o, *nc, acct@, pk@, bb@, top@, rest_u);
    }
    Ok(Some(rows))
}

} // verus!
