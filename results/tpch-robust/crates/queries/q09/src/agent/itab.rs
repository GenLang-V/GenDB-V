//! The partsupp records inline in the slots of their hash index: segment `s` of the inline table holds, at slot `j`,
//! a copy of the record that slot `j` of index segment `s` names (four values: part key, supplier key, cost, group
//! slot), or `-1` as group slot where the index slot is empty. A lookup probes the same slots as `hindex::find` but
//! reads the keys, the cost and the group slot in one place: one cache miss per row instead of two (slot, then
//! record). Built in parallel, one task per segment; each task allocates its segment.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::psent::*;
use crate::agent::common::hindex::*;
use crate::agent::common::zeroed::*;
use crate::gendb_entry::work::put;

verus! {

/// Slot `j` of inline segment `v` copies the record that index slot `tab[j]` names (`-1` as group slot: empty).
pub open spec fn islot_ok(v: Seq<i64>, tab: Seq<u64>, j: int, ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    if tab[j] == 0 {
        v[4 * j + 3] == -1
    } else {
        &&& v[4 * j + 3] != -1
        &&& v[4 * j] == ks_k1(ks, eid(tab[j])) && v[4 * j + 1] == ks_k2(ks, eid(tab[j]))
        &&& rec_some(v, j, greps, sv, ps)
    }
}

pub open spec fn iseg_ok(v: Seq<i64>, tab: Seq<u64>, ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& v.len() == 4 * tab.len() && tab.len() < HI as int
    &&& forall|j: int| 0 <= j < tab.len() ==> #[trigger] islot_ok(v, tab, j, ks, greps, sv, ps)
}

/// The inline table of index `h` over the records `ks`.
pub open spec fn itab_ok(it: Seq<Vec<i64>>, h: HIndex, ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& it.len() == h.ns && h.tabs@.len() == h.ns
    &&& forall|s: int| 0 <= s < h.ns ==> #[trigger] iseg_ok(it[s]@, h.tabs@[s]@, ks, greps, sv, ps)
}

/// Position `p` (segment `p / HI`, slot `p % HI`) holds a record of a partsupp row with keys `(x, y)`.
pub open spec fn irec(it: Seq<Vec<i64>>, p: int, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>, x: i64, y: i64) -> bool {
    &&& 0 <= p && p / (HI as int) < it.len() && 4 * (p % (HI as int)) + 4 <= it[p / (HI as int)]@.len()
    &&& rec_some(it[p / (HI as int)]@, p % (HI as int), greps, sv, ps)
    &&& r4(it[p / (HI as int)]@, p % (HI as int), 0) == x && r4(it[p / (HI as int)]@, p % (HI as int), 1) == y
}

proof fn lemma_rec_copy(v: Seq<i64>, i: int, w: Seq<i64>, j: int, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>)
    requires
        rec_some(v, i, greps, sv, ps), 0 <= 4 * j, 4 * j + 4 <= w.len(),
        w[4 * j] == v[4 * i], w[4 * j + 1] == v[4 * i + 1], w[4 * j + 2] == v[4 * i + 2], w[4 * j + 3] == v[4 * i + 3],
    ensures rec_some(w, j, greps, sv, ps),
{
    let q = choose|q: int| #[trigger] rec_is(v, i, q, greps, sv, ps);
    assert(rec_is(w, j, q, greps, sv, ps));
}

/// The inline segment of index segment `tab`, written into the zeroed buffer `v`.
fn iseg(tab: &Vec<u64>, ch: &Vec<Vec<i64>>, v: Vec<i64>, Ghost(ks): Ghost<KeySrc>, Ghost(s): Ghost<int>, Ghost(ns): Ghost<u64>,
    Ghost(cap): Ghost<int>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Vec<i64>)
    requires
        seg_ok(tab@, s, ns, cap, ks), recs_ok(ks, greps, sv, ps), ks->ch@ == ch@, tab@.len() < HI as int, v@.len() == 4 * tab@.len(),
    ensures iseg_ok(r@, tab@, ks, greps, sv, ps),
    no_unwind
{
    let len = tab.len();
    let mut v = v;
    let vl = v.len();
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len, len == tab@.len(), len < HI as int, v@.len() == 4 * len, vl == 4 * len, seg_ok(tab@, s, ns, cap, ks),
            recs_ok(ks, greps, sv, ps), ks->ch@ == ch@,
            forall|x: int| 0 <= x < j ==> #[trigger] islot_ok(v@, tab@, x, ks, greps, sv, ps),
        decreases len - j,
    {
        let e = tab[j];
        let ghost v0 = v@;
        proof { assert(slot_ok(tab@, j as int, s, ns, cap, ks)); }
        let o = 4 * j;
        if e == 0 {
            put(&mut v, o, 0); put(&mut v, o + 1, 0); put(&mut v, o + 2, 0); put(&mut v, o + 3, -1);
        } else {
            let id = e / FB - 1;
            proof {
                assert(id as int == eid(e));
                assert(ks_valid(ks, id as int));
                assert(rec_some(ks->ch@[id as int / (HI as int)]@, id as int % (HI as int), greps, sv, ps));
            }
            let r: &Vec<i64> = &ch[(id / HI) as usize];
            let rl = r.len();
            let i4 = 4 * (id % HI);
            proof {
                assert(r@ == ks->ch@[id as int / (HI as int)]@);
                assert(i4 + 4 <= rl);
            }
            let i = i4 as usize;
            let a = r[i];
            let b = r[i + 1];
            let cc = r[i + 2];
            let d = r[i + 3];
            put(&mut v, o, a); put(&mut v, o + 1, b); put(&mut v, o + 2, cc); put(&mut v, o + 3, d);
            proof {
                lemma_rec_copy(r@, id as int % (HI as int), v@, j as int, greps, sv, ps);
                let q = choose|q: int| #[trigger] rec_is(v@, j as int, q, greps, sv, ps);
                assert(v@[4 * j + 3] >= 0);
            }
        }
        proof {
            assert forall|x: int| 0 <= x < j + 1 implies #[trigger] islot_ok(v@, tab@, x, ks, greps, sv, ps) by {
                if x < j {
                    assert(islot_ok(v0, tab@, x, ks, greps, sv, ps));
                    assert(v@[4 * x] == v0[4 * x] && v@[4 * x + 1] == v0[4 * x + 1] && v@[4 * x + 2] == v0[4 * x + 2]
                        && v@[4 * x + 3] == v0[4 * x + 3]);
                    if tab@[x] != 0 { lemma_rec_copy(v0, x, v@, x, greps, sv, ps); }
                }
            }
        }
        j = j + 1;
    }
    v
}

/// The inline segment `s`, allocated in `run`.
pub struct ITask {
    pub h: Arc<HIndex>,
    pub ks: KeySrc,
    pub s: usize,
    pub greps: Ghost<Seq<usize>>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for ITask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& hidx_ok(*self.h, self.ks) && recs_ok(self.ks, self.greps@, self.sv@, self.ps@)
        &&& self.s < self.h.ns && self.h.tabs@[self.s as int]@.len() < 0x4000_0000
    }

    open spec fn post(&self, out: Vec<i64>) -> bool {
        iseg_ok(out@, self.h.tabs@[self.s as int]@, self.ks, self.greps@, self.sv@, self.ps@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.s as u64, (self.s as u64).wrapping_add(1))
    }

    fn run(self) -> (out: Vec<i64>) {
        let ITask { h, ks, s, greps, sv, ps } = self;
        let h: &HIndex = &*h;
        let v = zeros_i64(4 * h.tabs[s].len());
        let ch: &Vec<Vec<i64>> = match &ks {
            KeySrc::Chunks { ch, nch } => &**ch,
            _ => { proof { assert(false); } return v; },
        };
        proof { assert(seg_ok(h.tabs@[s as int]@, s as int, h.ns, h.caps@[s as int] as int, ks)); }
        iseg(&h.tabs[s], ch, v, Ghost(ks), Ghost(s as int), Ghost(h.ns), Ghost(h.caps@[s as int] as int), greps, sv, ps)
    }
}

/// The inline table of `h`, one task per segment (the pool runs at most `workers` of them at a time; `None`: a
/// segment of 2^30 slots or more, about 10^11 records in all).
pub fn ibuild(h: Arc<HIndex>, ks: &KeySrc, workers: usize, dispatch: &mut Dispatch,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<Vec<Vec<i64>>>, WorkerFailure>)
    requires hidx_ok(*h, *ks), recs_ok(*ks, greps, sv, ps), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(it)) ==> itab_ok(it@, *h, *ks, greps, sv, ps),
{
    let ns = h.tabs.len();
    let mut tasks: Vec<ITask> = Vec::new();
    let mut s: usize = 0;
    while s < ns
        invariant
            s <= ns, ns == h.ns, hidx_ok(*h, *ks), recs_ok(*ks, greps, sv, ps), 1 <= workers <= MAX_WORKERS, tasks@.len() == s,
            forall|x: int| 0 <= x < s ==> (#[trigger] tasks@[x]).pre() && tasks@[x].h == h && tasks@[x].ks == *ks
                && tasks@[x].s == x && tasks@[x].greps@ == greps && tasks@[x].sv@ == sv && tasks@[x].ps@ == ps,
        decreases ns - s,
    {
        let len = h.tabs[s].len();
        if len >= 0x4000_0000 { return Ok(None); }
        tasks.push(ITask { h: h.clone(), ks: ks_clone(ks), s, greps: Ghost(greps), sv: Ghost(sv), ps: Ghost(ps) });
        s = s + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let mut outs = outs;
    let mut it: Vec<Vec<i64>> = Vec::new();
    let mut q: usize = 0;
    while q < ns
        invariant
            q <= ns, ns == h.ns, outs@.len() == ns - q, it@.len() == q,
            forall|x: int| 0 <= x < ns - q ==> tv[q + x].post(#[trigger] outs@[x]),
            forall|x: int| 0 <= x < ns ==> #[trigger] tv[x].h == h && tv[x].ks == *ks && tv[x].s == x
                && tv[x].greps@ == greps && tv[x].sv@ == sv && tv[x].ps@ == ps,
            forall|x: int| 0 <= x < it@.len() ==> #[trigger] iseg_ok(it@[x]@, h.tabs@[x]@, *ks, greps, sv, ps),
        decreases ns - q,
    {
        let ghost o0 = outs@;
        let v = outs.remove(0);
        proof {
            assert(tv[q as int].post(o0[0]));
            assert forall|x: int| 0 <= x < ns - (q + 1) implies tv[(q + 1) + x].post(#[trigger] outs@[x]) by {
                assert(outs@[x] == o0[x + 1]);
            }
        }
        it.push(v);
        q = q + 1;
    }
    Ok(Some(it))
}

/// The position of the record with keys `(x, y)`, if any: the probes of `hindex::find`, on the inline copies.
pub fn ifind(h: &HIndex, it: &Vec<Vec<i64>>, Ghost(ks): Ghost<KeySrc>, x: i64, y: i64,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: u64)
    requires hidx_ok(*h, ks), ks_wf(ks), itab_ok(it@, *h, ks, greps, sv, ps),
    ensures
        r != u64::MAX ==> irec(it@, r as int, greps, sv, ps, x, y),
        r == u64::MAX ==> !ks_has(ks, x, y),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let tab: &Vec<u64> = &h.tabs[s];
    let v: &Vec<i64> = &it[s];
    let cap = h.caps[s];
    let len = tab.len();
    proof {
        assert(seg_ok(tab@, s as int, h.ns, cap as int, ks));
        assert(iseg_ok(v@, tab@, ks, greps, sv, ps));
        lemma_home_bound(f as int, cap as int);
        assert(s < h.ns);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let vl = v.len();
    let mut j = h0;
    while j < len && v[4 * j + 3] != -1
        invariant
            hidx_ok(*h, ks), ks_wf(ks), tab@ == h.tabs@[s as int]@, len == tab@.len(), cap == h.caps@[s as int], v@ == it@[s as int]@,
            seg_ok(tab@, s as int, h.ns, cap as int, ks), iseg_ok(v@, tab@, ks, greps, sv, ps),
            s as int == hseg(hv, h.ns), f as int == hfp(hv), hv == khash(x, y), s < it@.len(),
            h0 as int == home(f as int, cap as int), h0 <= j, len < HI as int, v@.len() == 4 * len, vl == 4 * len, s < 256,
            forall|i: int| h0 <= i < j ==> #[trigger] tab@[i] != 0
                && !(ks_k1(ks, eid(tab@[i])) == x && ks_k2(ks, eid(tab@[i])) == y),
        decreases len - j,
    {
        proof { assert(islot_ok(v@, tab@, j as int, ks, greps, sv, ps)); }
        if v[4 * j] == x && v[4 * j + 1] == y {
            let p = (s as u64) * HI + j as u64;
            proof {
                assert(p as int / (HI as int) == s as int) by (nonlinear_arith) requires p == s * (HI as int) + j, 0 <= j < HI as int, s >= 0;
                assert(p as int % (HI as int) == j as int) by (nonlinear_arith) requires p == s * (HI as int) + j, 0 <= j < HI as int, s >= 0;
            }
            return p;
        }
        j = j + 1;
    }
    proof {
        if j < len { assert(islot_ok(v@, tab@, j as int, ks, greps, sv, ps)); }
        if ks_has(ks, x, y) {
            let id = choose|id: int| #[trigger] ks_valid(ks, id) && ks_k1(ks, id) == x && ks_k2(ks, id) == y;
            assert(ks_hash(ks, id) == hv);
            let jj = choose|jj: int| 0 <= jj < h.tabs@[hseg(ks_hash(ks, id), h.ns)]@.len()
                && h.tabs@[hseg(ks_hash(ks, id), h.ns)]@[jj] as int == ks_ent(ks, id);
            let ghost fid = hfp(ks_hash(ks, id));
            assert(0 <= fid < FB as int);
            lemma_ent(id, fid);
            assert(slot_ok(tab@, jj, s as int, h.ns, cap as int, ks));
            assert(eid(tab@[jj]) == id && efp(tab@[jj]) == fid);
            if jj < j {
                assert(tab@[jj] != 0);
            } else {
                assert(h0 <= j <= jj);
                assert(tab@[j as int] != 0);
            }
        }
    }
    u64::MAX
}

/// A read of the home slot of `(x, y)` (no meaning: it brings the slot's cache line in before `ifind`).
pub fn itouch(h: &HIndex, it: &Vec<Vec<i64>>, x: i64, y: i64, Ghost(ks): Ghost<KeySrc>,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (t: u64)
    requires hidx_ok(*h, ks), itab_ok(it@, *h, ks, greps, sv, ps),
    no_unwind
{
    let hv = khash_exec(x, y);
    let hh = hv / HI;
    proof { lemma_seg_bound(hv, h.ns); }
    let s = ((hh * h.ns) / HI) as usize;
    let f = hh % FB;
    let cap = h.caps[s];
    proof {
        assert(seg_ok(h.tabs@[s as int]@, s as int, h.ns, cap as int, ks));
        assert(iseg_ok(it@[s as int]@, h.tabs@[s as int]@, ks, greps, sv, ps));
        lemma_home_bound(f as int, cap as int);
    }
    let h0 = ((f as u128 * cap as u128) / FB as u128) as usize;
    let v: &Vec<i64> = &it[s];
    let vl = v.len();
    proof { assert(h0 < cap); assert(4 * h0 + 4 <= vl); }
    v[4 * h0] as u64
}

} // verus!
