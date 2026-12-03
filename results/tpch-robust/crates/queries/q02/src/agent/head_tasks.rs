//! Worker tasks of the head path (`head`), each over one lane of partsupp hits (`pipeline::HitVecs`, shared through
//! an `Arc`):
//! - `HeadTask`: the lane's entries whose account balance is at least a threshold, in lane order;
//! - `MinTask`: for each key of a key list (the head's part keys, found through a `KeyIndex`; repeated keys count at
//!   their last position), the least supply cost among the lane's entries with that key, as a list of
//!   (position, cost) pairs with one pair per key seen (a position table maps a key position to its pair).
//! Each task allocates its output and its position table.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::key_index::KeyIndex;
use crate::agent::scan_partsupp::HitSeqs;
use crate::agent::pipeline::{HitVecs, hv_wf, hv_seqs, row_in};

verus! {

/// The lane's rows increase.
pub open spec fn lane_inc(l: HitVecs) -> bool {
    forall|i1: int, i2: int| 0 <= i1 < i2 < l.c@.len() ==> #[trigger] l.c@[i1] < #[trigger] l.c@[i2]
}

/// Entry `o` of `hs` is an entry of `l` below `upto` (every field) with balance at least `tau`.
pub open spec fn picks(l: HitVecs, tau: i128, hs: HitSeqs, o: int, upto: int) -> bool {
    exists|i: int| 0 <= i < upto && #[trigger] l.c@[i] == hs.c[o] && l.b@[i] == hs.b[o] && l.pk@[i] == hs.pk[o]
        && l.cost@[i] == hs.cost[o] && l.acct@[i] == hs.acct[o] && l.acct@[i] >= tau
}

/// `hs` lists, in lane order, exactly the entries of `l` below `upto` with balance at least `tau`.
pub open spec fn sel_ok(l: HitVecs, tau: i128, hs: HitSeqs, upto: int) -> bool {
    &&& hs.wf()
    &&& forall|o: int| 0 <= o < hs.c.len() ==> #[trigger] picks(l, tau, hs, o, upto)
    &&& forall|o1: int, o2: int| 0 <= o1 < o2 < hs.c.len() ==> hs.c[o1] < hs.c[o2]
    &&& forall|i: int| 0 <= i < upto && l.acct@[i] >= tau ==> #[trigger] row_in(hs.c, l.c@[i])
}

pub struct HeadTask {
    pub lanes: Arc<Vec<HitVecs>>,
    pub j: usize,
    pub tau: i128,
}

impl HeadTask {
    pub open spec fn lane(&self) -> HitVecs {
        self.lanes@[self.j as int]
    }
}

impl WorkerTask for HeadTask {
    type Output = HitVecs;

    open spec fn pre(&self) -> bool {
        &&& self.j < self.lanes@.len()
        &&& hv_wf(self.lane())
        &&& lane_inc(self.lane())
    }

    open spec fn post(&self, r: HitVecs) -> bool {
        &&& hv_wf(r)
        &&& sel_ok(self.lane(), self.tau, hv_seqs(r), self.lane().c@.len() as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (r: HitVecs) {
        let ghost l = self.lane();
        let lanes: &Vec<HitVecs> = &*self.lanes;
        let lane: &HitVecs = &lanes[self.j];
        assert(*lane == l);
        let n = lane.c.len();
        let tau = self.tau;
        let mut out = HitVecs { c: Vec::with_capacity(n), b: Vec::with_capacity(n), pk: Vec::with_capacity(n),
            cost: Vec::with_capacity(n), acct: Vec::with_capacity(n) };
        let mut i: usize = 0;
        proof {
            assert(hv_seqs(out).c =~= Seq::<usize>::empty());
        }
        while i < n
            invariant
                *lane == l, hv_wf(l), lane_inc(l), n == l.c@.len(),
                i <= n,
                hv_wf(out),
                sel_ok(l, tau, hv_seqs(out), i as int),
            decreases n - i,
        {
            let a = lane.acct[i];
            let ghost h0 = hv_seqs(out);
            if a >= tau {
                out.c.push(lane.c[i]);
                out.b.push(lane.b[i]);
                out.pk.push(lane.pk[i]);
                out.cost.push(lane.cost[i]);
                out.acct.push(a);
                proof {
                    let h1 = hv_seqs(out);
                    let m = h0.c.len() as int;
                    assert forall|o: int| 0 <= o < h1.c.len() implies #[trigger] picks(l, tau, h1, o, i + 1) by {
                        if o < m {
                            assert(picks(l, tau, h0, o, i as int));
                            let i1 = choose|i1: int| 0 <= i1 < i && #[trigger] l.c@[i1] == h0.c[o] && l.b@[i1] == h0.b[o] && l.pk@[i1] == h0.pk[o]
                                && l.cost@[i1] == h0.cost[o] && l.acct@[i1] == h0.acct[o] && l.acct@[i1] >= tau;
                            assert(h1.c[o] == h0.c[o] && h1.b[o] == h0.b[o] && h1.pk[o] == h0.pk[o] && h1.cost[o] == h0.cost[o] && h1.acct[o] == h0.acct[o]);
                        } else {
                            assert(l.c@[i as int] == h1.c[o]);
                        }
                    }
                    assert forall|o1: int, o2: int| 0 <= o1 < o2 < h1.c.len() implies h1.c[o1] < h1.c[o2] by {
                        if o2 < m {
                            assert(h1.c[o1] == h0.c[o1] && h1.c[o2] == h0.c[o2]);
                        } else {
                            assert(picks(l, tau, h0, o1, i as int));
                            let i1 = choose|i1: int| 0 <= i1 < i && #[trigger] l.c@[i1] == h0.c[o1] && l.b@[i1] == h0.b[o1] && l.pk@[i1] == h0.pk[o1]
                                && l.cost@[i1] == h0.cost[o1] && l.acct@[i1] == h0.acct[o1] && l.acct@[i1] >= tau;
                            assert(l.c@[i1] < l.c@[i as int]);
                            assert(h1.c[o1] == h0.c[o1]);
                        }
                    }
                    assert forall|i1: int| 0 <= i1 < i + 1 && l.acct@[i1] >= tau implies #[trigger] row_in(h1.c, l.c@[i1]) by {
                        if i1 < i {
                            assert(row_in(h0.c, l.c@[i1]));
                            let o = choose|o: int| 0 <= o < h0.c.len() && #[trigger] h0.c[o] == l.c@[i1];
                            assert(h1.c[o] == h0.c[o]);
                        } else {
                            assert(h1.c[m] == l.c@[i1]);
                        }
                    }
                }
            } else {
                proof {
                    assert forall|o: int| 0 <= o < h0.c.len() implies #[trigger] picks(l, tau, h0, o, i + 1) by {
                        assert(picks(l, tau, h0, o, i as int));
                        let i1 = choose|i1: int| 0 <= i1 < i && #[trigger] l.c@[i1] == h0.c[o] && l.b@[i1] == h0.b[o] && l.pk@[i1] == h0.pk[o]
                            && l.cost@[i1] == h0.cost[o] && l.acct@[i1] == h0.acct[o] && l.acct@[i1] >= tau;
                    }
                }
            }
            i = i + 1;
        }
        out
    }
}

/// `t` is the last position of key `k` in `keys`.
pub open spec fn is_last(keys: Seq<i64>, t: int, k: i64) -> bool {
    &&& 0 <= t < keys.len()
    &&& keys[t] == k
    &&& forall|x: int| t < x < keys.len() ==> keys[x] != k
}

/// The last position of a key is unique.
pub proof fn lemma_last_unique(keys: Seq<i64>, t1: int, t2: int, k: i64)
    requires is_last(keys, t1, k), is_last(keys, t2, k),
    ensures t1 == t2,
{
    if t1 < t2 { assert(keys[t2] == k); } else if t2 < t1 { assert(keys[t1] == k); }
}

/// Some entry of `l` has part key `k` and supply cost `w`.
pub open spec fn min_src(l: HitVecs, k: i64, w: i128) -> bool {
    exists|i: int| 0 <= i < l.c@.len() && #[trigger] l.pk@[i] == k && l.cost@[i] == w
}

/// Some pair of the first `n` has position `t` and a cost at most `w`.
pub open spec fn has_min(ts: Seq<usize>, ws: Seq<i128>, n: int, t: int, w: i128) -> bool {
    exists|q: int| 0 <= q < n && #[trigger] ts[q] == t && ws[q] <= w
}

/// The pairs `(ts[q], ws[q])`, `q < n`, give for each key position seen in lane `l` a cost of the lane at that key,
/// at most the cost of every entry of `l` whose key is last at that position.
pub open spec fn mins_ok(l: HitVecs, keys: Seq<i64>, ts: Seq<usize>, ws: Seq<i128>, n: int) -> bool {
    &&& 0 <= n <= ts.len() && ts.len() == ws.len()
    &&& forall|q: int| 0 <= q < n ==> #[trigger] ts[q] < keys.len() && min_src(l, keys[ts[q] as int], ws[q])
    &&& forall|i: int, t: int| #![trigger is_last(keys, t, l.pk@[i])] 0 <= i < l.c@.len() && is_last(keys, t, l.pk@[i])
        ==> has_min(ts, ws, n, t, l.cost@[i])
}

pub struct MinTask {
    pub lanes: Arc<Vec<HitVecs>>,
    pub j: usize,
    pub keys: Arc<Vec<i64>>,
    pub idx: Arc<KeyIndex>,
}

impl MinTask {
    pub open spec fn lane(&self) -> HitVecs {
        self.lanes@[self.j as int]
    }
}

impl WorkerTask for MinTask {
    type Output = (Vec<usize>, Vec<i128>, usize);

    open spec fn pre(&self) -> bool {
        &&& self.j < self.lanes@.len()
        &&& hv_wf(self.lane())
        &&& self.idx.wf(self.keys@)
    }

    open spec fn post(&self, r: (Vec<usize>, Vec<i128>, usize)) -> bool {
        mins_ok(self.lane(), self.keys@, r.0@, r.1@, r.2 as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (r: (Vec<usize>, Vec<i128>, usize)) {
        let ghost l = self.lane();
        let ghost kv = self.keys@;
        let lanes: &Vec<HitVecs> = &*self.lanes;
        let lane: &HitVecs = &lanes[self.j];
        let keys: &Vec<i64> = &*self.keys;
        let idx: &KeyIndex = &*self.idx;
        assert(*lane == l);
        let n = lane.c.len();
        let nk = keys.len();
        // The position table (zero: no pair yet) and the pairs, at most one per lane entry.
        let mut pos: Vec<usize> = vec![0usize; nk];
        proof {
            assert forall|t: int| 0 <= t < pos@.len() implies #[trigger] pos@[t] == 0 by {
                assert(cloned(0usize, pos@[t]));
            }
        }
        let mut ts: Vec<usize> = Vec::with_capacity(n);
        let mut ws: Vec<i128> = Vec::with_capacity(n);
        let mut cnt: usize = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                *lane == l, hv_wf(l), n == l.c@.len(),
                keys@ == kv, nk == kv.len(), idx.wf(kv),
                i <= n, cnt <= i,
                pos@.len() == nk, ts@.len() == cnt, ws@.len() == cnt,
                forall|q: int| 0 <= q < cnt ==> #[trigger] ts@[q] < nk && pos@[ts@[q] as int] == q + 1 && min_src(l, kv[ts@[q] as int], ws@[q]),
                forall|t: int| 0 <= t < nk && #[trigger] pos@[t] != 0 ==> pos@[t] <= cnt && ts@[pos@[t] - 1] == t,
                forall|i1: int, t: int| #![trigger is_last(kv, t, l.pk@[i1])] 0 <= i1 < i && is_last(kv, t, l.pk@[i1])
                    ==> pos@[t] != 0 && ws@[pos@[t] - 1] <= l.cost@[i1],
            decreases n - i,
        {
            let k = lane.pk[i];
            let w = lane.cost[i];
            match idx.find_vec(keys, k) {
                None => {
                    proof {
                        assert forall|i1: int, t: int| #![trigger is_last(kv, t, l.pk@[i1])] 0 <= i1 < i + 1 && is_last(kv, t, l.pk@[i1])
                            implies pos@[t] != 0 && ws@[pos@[t] - 1] <= l.cost@[i1] by {
                            if i1 == i { assert(kv[t] == k); }
                        }
                    }
                },
                Some(t) => {
                    proof { assert(is_last(kv, t as int, k)); }
                    let p = pos[t];
                    let ghost pos0 = pos@;
                    let ghost ts0 = ts@;
                    let ghost ws0 = ws@;
                    if p == 0 {
                        ts.push(t);
                        ws.push(w);
                        pos[t] = cnt + 1;
                        proof {
                            assert forall|q: int| 0 <= q < cnt + 1 implies #[trigger] ts@[q] < nk && pos@[ts@[q] as int] == q + 1 && min_src(l, kv[ts@[q] as int], ws@[q]) by {
                                if q < cnt {
                                    assert(ts@[q] == ts0[q] && ws@[q] == ws0[q]);
                                    assert(pos0[ts0[q] as int] == q + 1);
                                    assert(ts0[q] != t);
                                } else {
                                    assert(l.pk@[i as int] == k && l.cost@[i as int] == w);
                                }
                            }
                            assert forall|t2: int| 0 <= t2 < nk && #[trigger] pos@[t2] != 0 implies pos@[t2] <= cnt + 1 && ts@[pos@[t2] - 1] == t2 by {
                                if t2 != t { assert(pos@[t2] == pos0[t2]); }
                            }
                            assert forall|i1: int, t2: int| #![trigger is_last(kv, t2, l.pk@[i1])] 0 <= i1 < i + 1 && is_last(kv, t2, l.pk@[i1])
                                implies pos@[t2] != 0 && ws@[pos@[t2] - 1] <= l.cost@[i1] by {
                                if i1 == i {
                                    lemma_last_unique(kv, t2, t as int, k);
                                } else if t2 != t {
                                    assert(pos@[t2] == pos0[t2]);
                                    assert(pos0[t2] - 1 < cnt);
                                } else {
                                    assert(pos0[t2] != 0);
                                }
                            }
                        }
                        cnt = cnt + 1;
                    } else {
                        let q = p - 1;
                        if w < ws[q] {
                            ws[q] = w;
                        }
                        proof {
                            assert(q < cnt && ts@[q as int] == t);
                            assert forall|q2: int| 0 <= q2 < cnt implies #[trigger] ts@[q2] < nk && pos@[ts@[q2] as int] == q2 + 1 && min_src(l, kv[ts@[q2] as int], ws@[q2]) by {
                                if q2 == q && ws@[q2] != ws0[q2] {
                                    assert(l.pk@[i as int] == kv[t as int] && l.cost@[i as int] == ws@[q2]);
                                }
                            }
                            assert forall|i1: int, t2: int| #![trigger is_last(kv, t2, l.pk@[i1])] 0 <= i1 < i + 1 && is_last(kv, t2, l.pk@[i1])
                                implies pos@[t2] != 0 && ws@[pos@[t2] - 1] <= l.cost@[i1] by {
                                if i1 == i {
                                    lemma_last_unique(kv, t2, t as int, k);
                                } else {
                                    assert(pos0[t2] != 0 && ws0[pos0[t2] - 1] <= l.cost@[i1]);
                                }
                            }
                        }
                    }
                },
            }
            i = i + 1;
        }
        proof {
            assert forall|i1: int, t: int| #![trigger is_last(kv, t, l.pk@[i1])] 0 <= i1 < l.c@.len() && is_last(kv, t, l.pk@[i1])
                implies has_min(ts@, ws@, cnt as int, t, l.cost@[i1]) by {
                let q = pos@[t] - 1;
                assert(ts@[q] == t);
            }
        }
        (ts, ws, cnt)
    }
}

} // verus!
