//! The groups of the statement (one per `s_name` with a waiting row) from per-range counts of the selected
//! suppliers, in parallel and without a pass over all suppliers on the calling thread.
//!
//! Input: count lists `ps` (one per range of lineitem rows, each indexed by the compact supplier index `ci`) whose
//! sum per `ci` is the supplier's count over all rows (`parts_ok`).
//! 1. `GatherTask` (one per range of `ci`): sums the lists over its range, and puts every supplier with a positive
//!    count into the bucket of its name's partition (`part` of the name hash `nhash`): ascending `ci`, with the count
//!    and the hash (`ents_ok`).
//! 2. `GroupTask` (one per partition): groups the buckets of its partition in range order (`groups::find_group`
//!    over a key set of the partition's name hashes); a name lies in one partition only, so the partition's groups
//!    are the groups of the counts restricted to it (`totp`).
//! 3. `group_all` concatenates the partitions' groups: the groups of all counts (`grp_ok` over `tots`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::stores::StoresView;
use crate::agent::cols::*;
use crate::agent::nf::*;
use crate::agent::scan::*;
use crate::agent::groups::*;
use crate::agent::hashed::{part, part_of, split, bnd_ok};
use crate::agent::common::keymap::*;
use crate::agent::common::zeroed::*;

verus! {

// ------------------------------------------------------------------------------------------------ the counts

/// The sum of the count lists `ps[0..t)` at compact index `ci`.
pub open spec fn csum(ps: Seq<Vec<u64>>, ci: int, t: int) -> int
    decreases t,
{
    if t <= 0 { 0 } else { csum(ps, ci, t - 1) + ps[t - 1]@[ci] as int }
}

/// Each selected supplier's count over all lineitem rows (opaque: `lemma_tots_ok` states it).
#[verifier::opaque]
pub open spec fn tots(sv: StoresView, m: SupMap) -> Seq<u64> {
    Seq::new(m.nsel as nat, |ci: int| ksum(sv, ckey(m, ci), 0, n_l(sv)) as u64)
}

/// The count lists add up to each selected supplier's count.
pub open spec fn parts_ok(sv: StoresView, m: SupMap, ps: Seq<Vec<u64>>) -> bool {
    &&& forall|u: int| 0 <= u < ps.len() ==> (#[trigger] ps[u])@.len() >= m.nsel
    &&& forall|ci: int| 0 <= ci < m.nsel ==> #[trigger] csum(ps, ci, ps.len() as int) == ksum(sv, ckey(m, ci), 0, n_l(sv))
}

/// The partial sums ascend.
pub proof fn lemma_csum_mono(ps: Seq<Vec<u64>>, ci: int, s: int, t: int)
    requires 0 <= s <= t,
    ensures 0 <= csum(ps, ci, s) <= csum(ps, ci, t),
    decreases t - s,
{
    if s < t {
        lemma_csum_mono(ps, ci, s, t - 1);
    } else {
        lemma_csum_nonneg(ps, ci, s);
    }
}

proof fn lemma_csum_nonneg(ps: Seq<Vec<u64>>, ci: int, t: int)
    ensures 0 <= csum(ps, ci, t),
    decreases t,
{
    if t > 0 { lemma_csum_nonneg(ps, ci, t - 1); }
}

/// One more list.
pub proof fn lemma_csum_push(ps: Seq<Vec<u64>>, v: Vec<u64>, ci: int, t: int)
    requires 0 <= t <= ps.len(),
    ensures
        csum(ps.push(v), ci, t) == csum(ps, ci, t),
        csum(ps.push(v), ci, ps.len() + 1int) == csum(ps, ci, ps.len() as int) + v@[ci] as int,
{
    lemma_csum_push_pre(ps, v, ci, t);
    lemma_csum_push_last(ps, v, ci);
}

proof fn lemma_csum_push_last(ps: Seq<Vec<u64>>, v: Vec<u64>, ci: int)
    ensures csum(ps.push(v), ci, ps.len() + 1int) == csum(ps, ci, ps.len() as int) + v@[ci] as int,
{
    lemma_csum_push_pre(ps, v, ci, ps.len() as int);
    assert(ps.push(v)[ps.len() as int] == v);
}

proof fn lemma_csum_push_pre(ps: Seq<Vec<u64>>, v: Vec<u64>, ci: int, t: int)
    requires 0 <= t <= ps.len(),
    ensures csum(ps.push(v), ci, t) == csum(ps, ci, t),
    decreases t,
{
    if t > 0 {
        lemma_csum_push_pre(ps, v, ci, t - 1);
        assert(ps.push(v)[t - 1] == ps[t - 1]);
    }
}

/// `tots` holds the counts (each at most the lineitem row count).
pub proof fn lemma_tots_ok(sv: StoresView, m: SupMap)
    requires sv_facts(sv), n_l(sv) <= usize::MAX,
    ensures
        tot_ok(sv, m, tots(sv, m)),
        forall|ci: int| 0 <= ci < m.nsel ==> ksum(sv, #[trigger] ckey(m, ci), 0, n_l(sv)) <= n_l(sv),
{
    reveal(tots);
    assert forall|ci: int| 0 <= ci < m.nsel implies ksum(sv, #[trigger] ckey(m, ci), 0, n_l(sv)) <= n_l(sv) by {
        lemma_ksum_le(sv, ckey(m, ci), 0, n_l(sv));
    }
    assert forall|ci: int| 0 <= ci < m.nsel implies #[trigger] tots(sv, m)[ci] as int == ksum(sv, ckey(m, ci), 0, n_l(sv)) by {
        lemma_ksum_le(sv, ckey(m, ci), 0, n_l(sv));
    }
}

/// Count lists of consecutive ranges `[b[u], b[u + 1])` covering `[0, n_l)` add up to the counts.
pub proof fn lemma_parts_ranges(sv: StoresView, m: SupMap, ps: Seq<Vec<u64>>, b: Seq<usize>)
    requires
        bnd_ok(b, ps.len() as int, n_l(sv)),
        forall|u: int| 0 <= u < ps.len() ==> (#[trigger] ps[u])@.len() >= m.nsel,
        forall|u: int, ci: int| 0 <= u < ps.len() && 0 <= ci < m.nsel
            ==> #[trigger] ps[u]@[ci] as int == ksum(sv, ckey(m, ci), b[u] as int, b[u + 1] as int),
    ensures parts_ok(sv, m, ps),
{
    assert forall|ci: int| 0 <= ci < m.nsel implies #[trigger] csum(ps, ci, ps.len() as int) == ksum(sv, ckey(m, ci), 0, n_l(sv)) by {
        lemma_parts_prefix(sv, m, ps, b, ci, ps.len() as int);
    }
}

proof fn lemma_parts_prefix(sv: StoresView, m: SupMap, ps: Seq<Vec<u64>>, b: Seq<usize>, ci: int, t: int)
    requires
        bnd_ok(b, ps.len() as int, n_l(sv)), 0 <= ci < m.nsel, 0 <= t <= ps.len(),
        forall|u: int, cj: int| 0 <= u < ps.len() && 0 <= cj < m.nsel
            ==> #[trigger] ps[u]@[cj] as int == ksum(sv, ckey(m, cj), b[u] as int, b[u + 1] as int),
    ensures csum(ps, ci, t) == ksum(sv, ckey(m, ci), 0, b[t] as int),
    decreases t,
{
    if t > 0 {
        lemma_parts_prefix(sv, m, ps, b, ci, t - 1);
        assert(b[t - 1] <= b[(t - 1) + 1]);
        assert(ps[t - 1]@[ci] as int == ksum(sv, ckey(m, ci), b[t - 1] as int, b[t] as int));
        lemma_ksum_split(sv, ckey(m, ci), 0, b[t - 1] as int, b[t] as int);
    }
}

// ------------------------------------------------------------------------------------------------ partitions

/// The partition of selected supplier `ci`'s name among `pm + 1`.
pub open spec fn npart(sv: StoresView, m: SupMap, pm: u64, ci: int) -> int { part_of(pm, nhash(gname(sv, m, ci))) }

/// The counts of the suppliers whose name lies in partition `p` (0 for the others).
pub open spec fn totp(sv: StoresView, m: SupMap, pm: u64, p: int) -> Seq<u64> {
    Seq::new(m.nsel as nat, |ci: int| if npart(sv, m, pm, ci) == p { tots(sv, m)[ci] } else { 0 })
}

/// For a name of partition `p`, the restricted counts sum as the counts.
pub proof fn lemma_csel_part(sv: StoresView, m: SupMap, pm: u64, p: int, nm: Seq<u8>, k: int)
    requires part_of(pm, nhash(nm)) == p, 0 <= k <= m.nsel,
    ensures csel(sv, m, totp(sv, m, pm, p), nm, k) == csel(sv, m, tots(sv, m), nm, k),
    decreases k,
{
    if k > 0 {
        lemma_csel_part(sv, m, pm, p, nm, k - 1);
    }
}

/// An entry of a bucket: a selected supplier `ci` with its count `n` (positive) and its name hash `h`.
#[derive(Clone, Copy)]
pub struct GEnt {
    pub ci: usize,
    pub n: u64,
    pub h: u64,
}

/// Entry `e` describes selected supplier `e.ci` of partition `p`.
pub open spec fn ent_ok(sv: StoresView, m: SupMap, pm: u64, p: int, e: GEnt) -> bool {
    &&& e.ci < m.nsel
    &&& e.n as int == tots(sv, m)[e.ci as int] as int
    &&& e.n > 0
    &&& e.h == nhash(gname(sv, m, e.ci as int))
    &&& part_of(pm, e.h) == p
}

/// The bucket `es` of partition `p` over the suppliers `[lo, hi)`: ascending entries, and every supplier of the range
/// with a positive count in the partition has one.
pub open spec fn ents_ok(sv: StoresView, m: SupMap, pm: u64, p: int, es: Seq<GEnt>, lo: int, hi: int) -> bool {
    &&& forall|j: int| 0 <= j < es.len() ==> lo <= (#[trigger] es[j]).ci < hi && ent_ok(sv, m, pm, p, es[j])
    &&& forall|j: int, k: int| 0 <= j < k < es.len() ==> (#[trigger] es[j]).ci < (#[trigger] es[k]).ci
    &&& forall|ci: int| lo <= ci < hi && ci < m.nsel && (#[trigger] totp(sv, m, pm, p)[ci]) > 0
            ==> exists|j: int| 0 <= j < es.len() && (#[trigger] es[j]).ci as int == ci
}

/// Between two entries of a bucket (or before the first, or after the last) no supplier counts in the partition.
proof fn lemma_gap(sv: StoresView, m: SupMap, pm: u64, p: int, es: Seq<GEnt>, lo: int, hi: int, j: int, ci: int)
    requires
        ents_ok(sv, m, pm, p, es, lo, hi), 0 <= j <= es.len(), hi <= m.nsel,
        (if j == 0 { lo } else { es[j - 1].ci + 1 }) <= ci < (if j < es.len() { es[j].ci as int } else { hi }),
    ensures totp(sv, m, pm, p)[ci] == 0,
{
    if totp(sv, m, pm, p)[ci] > 0 {
        if j > 0 { assert(lo <= es[j - 1].ci); }
        assert(lo <= ci < hi);
        let x = choose|x: int| 0 <= x < es.len() && (#[trigger] es[x]).ci as int == ci;
        if x < j {
            if x < j - 1 { assert(es[x].ci < es[j - 1].ci); }
        } else {
            if x > j { assert(es[j].ci < es[x].ci); }
        }
    }
}

/// Groups stay through suppliers without a count.
proof fn lemma_grp_skip(sv: StoresView, m: SupMap, tot: Seq<u64>, grep: Seq<usize>, gt: Seq<u64>, k1: int, k2: int)
    requires
        grp_ok(sv, m, tot, grep, gt, k1), 0 <= k1 <= k2 <= m.nsel, tot.len() == m.nsel,
        forall|cj: int| k1 <= cj < k2 ==> #[trigger] tot[cj] == 0,
    ensures grp_ok(sv, m, tot, grep, gt, k2),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_grp_zero(sv, m, tot, grep, gt, k1);
        lemma_grp_skip(sv, m, tot, grep, gt, k1 + 1, k2);
    }
}

// ------------------------------------------------------------------------------------------------ 1. gather

/// The suppliers `[lo, hi)`: their counts summed over the lists, and the entries of each partition.
pub struct GatherTask {
    pub c: Cols,
    pub m: Arc<SupMap>,
    pub ps: Arc<Vec<Vec<u64>>>,
    pub lo: usize,
    pub hi: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for GatherTask {
    type Output = Vec<Vec<GEnt>>;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& sup_ok(*self.m, self.sv@)
        &&& parts_ok(self.sv@, *self.m, self.ps@)
        &&& self.lo <= self.hi <= self.m.nsel
        &&& self.pm < 0x10000
    }

    open spec fn post(&self, out: Vec<Vec<GEnt>>) -> bool {
        &&& out@.len() == self.pm + 1
        &&& forall|p: int| 0 <= p <= self.pm ==> ents_ok(self.sv@, *self.m, self.pm, p, (#[trigger] out@[p])@,
                self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<GEnt>>) {
        let GatherTask { c, m, ps, lo, hi, pm, sv } = self;
        gather(&c, &*m, &*ps, lo, hi, pm, sv)
    }
}

/// The counts of the suppliers `[lo, hi)`: the lists added position by position (each list read in order).
fn range_counts(m: &SupMap, ps: &Vec<Vec<u64>>, lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>) -> (acc: Vec<u64>)
    requires sv_facts(sv), n_l(sv) <= usize::MAX, parts_ok(sv, *m, ps@), lo <= hi <= m.nsel,
    ensures
        acc@.len() == hi - lo,
        forall|i: int| 0 <= i < hi - lo ==> #[trigger] acc@[i] == tots(sv, *m)[lo + i],
{
    let w = hi - lo;
    let np = ps.len();
    let ghost pv = ps@;
    proof { lemma_tots_ok(sv, *m); }
    let mut acc = zeros_u64(w);
    let mut u: usize = 0;
    while u < np
        invariant
            sv_facts(sv), n_l(sv) <= usize::MAX, parts_ok(sv, *m, pv), pv == ps@, np == pv.len(), lo <= hi <= m.nsel,
            w == hi - lo, u <= np, acc@.len() == w,
            forall|i: int| 0 <= i < w ==> #[trigger] acc@[i] as int == csum(pv, lo + i, u as int),
            forall|ci: int| 0 <= ci < m.nsel ==> ksum(sv, #[trigger] ckey(*m, ci), 0, n_l(sv)) <= n_l(sv),
        decreases np - u,
    {
        let pu: &Vec<u64> = &ps[u];
        proof { assert(pu@.len() >= m.nsel); }
        let mut i: usize = 0;
        while i < w
            invariant
                parts_ok(sv, *m, pv), pv == ps@, np == pv.len(), u < np, pu@ == pv[u as int]@, pu@.len() >= m.nsel,
                lo <= hi <= m.nsel, w == hi - lo, i <= w, acc@.len() == w, n_l(sv) <= usize::MAX,
                forall|x: int| 0 <= x < i ==> #[trigger] acc@[x] as int == csum(pv, lo + x, u + 1),
                forall|x: int| i <= x < w ==> #[trigger] acc@[x] as int == csum(pv, lo + x, u as int),
                forall|ci: int| 0 <= ci < m.nsel ==> ksum(sv, #[trigger] ckey(*m, ci), 0, n_l(sv)) <= n_l(sv),
            decreases w - i,
        {
            proof {
                let ci = lo + i;
                lemma_csum_mono(pv, ci, u + 1, np as int);
                assert(csum(pv, ci, np as int) == ksum(sv, ckey(*m, ci), 0, n_l(sv)));
            }
            acc.set(i, acc[i] + pu[lo + i]);
            i = i + 1;
        }
        u = u + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < hi - lo implies #[trigger] acc@[i] == tots(sv, *m)[lo + i] by {
            assert(csum(pv, lo + i, np as int) == ksum(sv, ckey(*m, lo + i), 0, n_l(sv)));
        }
    }
    acc
}

/// Supplier `ci` (entry `e`, partition `q`) joins bucket `q`: the buckets cover `[lo, ci + 1)`.
#[verifier::spinoff_prover]
proof fn lemma_gather_push(sv: StoresView, m: SupMap, pm: u64, b0: Seq<Vec<GEnt>>, bk: Seq<Vec<GEnt>>, lo: int, ci: int, q: int,
    e: GEnt)
    requires
        b0.len() == pm + 1, bk.len() == pm + 1, 0 <= q <= pm, 0 <= lo <= ci < m.nsel, e.ci == ci, ent_ok(sv, m, pm, q, e),
        forall|x: int| 0 <= x <= pm ==> ents_ok(sv, m, pm, x, (#[trigger] b0[x])@, lo, ci),
        bk[q]@ == b0[q]@.push(e),
        forall|x: int| 0 <= x <= pm && x != q ==> #[trigger] bk[x] == b0[x],
    ensures forall|x: int| 0 <= x <= pm ==> ents_ok(sv, m, pm, x, (#[trigger] bk[x])@, lo, ci + 1),
{
    assert forall|x: int| 0 <= x <= pm implies ents_ok(sv, m, pm, x, (#[trigger] bk[x])@, lo, ci + 1) by {
        let es = bk[x]@;
        let es0 = b0[x]@;
        assert(ents_ok(sv, m, pm, x, es0, lo, ci));
        if x == q {
            assert forall|j: int| 0 <= j < es.len() implies lo <= (#[trigger] es[j]).ci < ci + 1
                && ent_ok(sv, m, pm, x, es[j]) by {
                if j < es0.len() { assert(es[j] == es0[j]); }
            }
            assert forall|j: int, k: int| 0 <= j < k < es.len() implies (#[trigger] es[j]).ci < (#[trigger] es[k]).ci by {
                assert(es[j] == es0[j]);
                if k < es0.len() { assert(es[k] == es0[k]); }
            }
            assert forall|cj: int| lo <= cj < ci + 1 && cj < m.nsel && (#[trigger] totp(sv, m, pm, x)[cj]) > 0
                implies exists|j: int| 0 <= j < es.len() && (#[trigger] es[j]).ci as int == cj by {
                if cj == ci {
                    assert(es[es0.len() as int].ci as int == cj);
                } else {
                    let j = choose|j: int| 0 <= j < es0.len() && (#[trigger] es0[j]).ci as int == cj;
                    assert(es[j] == es0[j]);
                }
            }
        } else {
            assert(es == es0);
            assert forall|cj: int| lo <= cj < ci + 1 && cj < m.nsel && (#[trigger] totp(sv, m, pm, x)[cj]) > 0
                implies exists|j: int| 0 <= j < es.len() && (#[trigger] es[j]).ci as int == cj by {
                if cj == ci {
                    assert(npart(sv, m, pm, cj) == q);
                }
            }
        }
    }
}

/// Supplier `ci` without a positive count: the buckets cover `[lo, ci + 1)`.
#[verifier::spinoff_prover]
proof fn lemma_gather_skip(sv: StoresView, m: SupMap, pm: u64, bk: Seq<Vec<GEnt>>, lo: int, ci: int)
    requires
        bk.len() == pm + 1, 0 <= lo <= ci < m.nsel, tots(sv, m)[ci] == 0,
        forall|x: int| 0 <= x <= pm ==> ents_ok(sv, m, pm, x, (#[trigger] bk[x])@, lo, ci),
    ensures forall|x: int| 0 <= x <= pm ==> ents_ok(sv, m, pm, x, (#[trigger] bk[x])@, lo, ci + 1),
{
    assert forall|x: int| 0 <= x <= pm implies ents_ok(sv, m, pm, x, (#[trigger] bk[x])@, lo, ci + 1) by {
        let es = bk[x]@;
        assert forall|cj: int| lo <= cj < ci + 1 && cj < m.nsel && (#[trigger] totp(sv, m, pm, x)[cj]) > 0
            implies exists|j: int| 0 <= j < es.len() && (#[trigger] es[j]).ci as int == cj by {
            if cj == ci {
                assert(totp(sv, m, pm, x)[cj] == if npart(sv, m, pm, cj) == x { tots(sv, m)[cj] } else { 0 });
                assert(tots(sv, m)[cj] == 0);
            }
        }
    }
}

/// The entries of the suppliers `[lo, hi)`, one bucket per partition.
fn gather(c: &Cols, m: &SupMap, ps: &Vec<Vec<u64>>, lo: usize, hi: usize, pm: u64, Ghost(sv): Ghost<StoresView>)
    -> (bk: Vec<Vec<GEnt>>)
    requires cols_ok(*c, sv), sup_ok(*m, sv), parts_ok(sv, *m, ps@), lo <= hi <= m.nsel, pm < 0x10000,
    ensures
        bk@.len() == pm + 1,
        forall|p: int| 0 <= p <= pm ==> ents_ok(sv, *m, pm, p, (#[trigger] bk@[p])@, lo as int, hi as int),
{
    let acc = range_counts(m, ps, lo, hi, Ghost(sv));
    let np = pm as usize + 1;
    let mut bk: Vec<Vec<GEnt>> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant np == pm + 1, p <= np, bk@.len() == p, forall|q: int| 0 <= q < p ==> (#[trigger] bk@[q])@.len() == 0,
        decreases np - p,
    {
        bk.push(Vec::new());
        p = p + 1;
    }
    let mut ci: usize = lo;
    while ci < hi
        invariant
            cols_ok(*c, sv), sup_ok(*m, sv), lo <= ci <= hi, hi <= m.nsel, pm < 0x10000, np == pm + 1,
            acc@.len() == hi - lo, forall|i: int| 0 <= i < hi - lo ==> #[trigger] acc@[i] == tots(sv, *m)[lo + i],
            bk@.len() == np,
            forall|q: int| 0 <= q <= pm ==> ents_ok(sv, *m, pm, q, (#[trigger] bk@[q])@, lo as int, ci as int),
        decreases hi - ci,
    {
        let n = acc[ci - lo];
        if n > 0 {
            let s = m.sel[ci];
            let h = name_hash(c, s, Ghost(sv));
            let q = part(pm, h);
            let e = GEnt { ci, n, h };
            let ghost b0 = bk@;
            bk[q].push(e);
            proof {
                assert(acc@[ci - lo] == tots(sv, *m)[lo + (ci - lo)]);
                assert(ent_ok(sv, *m, pm, q as int, e));
                lemma_gather_push(sv, *m, pm, b0, bk@, lo as int, ci as int, q as int, e);
            }
        } else {
            proof {
                assert(acc@[ci - lo] == tots(sv, *m)[lo + (ci - lo)]);
                lemma_gather_skip(sv, *m, pm, bk@, lo as int, ci as int);
            }
        }
        ci = ci + 1;
    }
    bk
}

// ------------------------------------------------------------------------------------------------ 2. groups

/// The groups of one partition.
pub struct GrpOut {
    pub grep: Vec<usize>,
    pub gt: Vec<u64>,
}

/// The groups of partition `p` from the buckets of every supplier range `[cb[u], cb[u + 1])`.
pub struct GroupTask {
    pub c: Cols,
    pub m: Arc<SupMap>,
    pub gs: Arc<Vec<Vec<Vec<GEnt>>>>,
    pub cb: Arc<Vec<usize>>,
    pub p: usize,
    pub pm: u64,
    pub sv: Ghost<StoresView>,
}

pub open spec fn buckets_ok(sv: StoresView, m: SupMap, pm: u64, gs: Seq<Vec<Vec<GEnt>>>, cb: Seq<usize>) -> bool {
    &&& bnd_ok(cb, gs.len() as int, m.nsel as int)
    &&& forall|u: int| 0 <= u < gs.len() ==> (#[trigger] gs[u])@.len() == pm + 1
    &&& forall|u: int, p: int| 0 <= u < gs.len() && 0 <= p <= pm
            ==> ents_ok(sv, m, pm, p, (#[trigger] gs[u]@[p])@, cb[u] as int, cb[u + 1] as int)
}

impl WorkerTask for GroupTask {
    type Output = GrpOut;

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@)
        &&& sup_ok(*self.m, self.sv@)
        &&& buckets_ok(self.sv@, *self.m, self.pm, self.gs@, self.cb@)
        &&& self.p <= self.pm
    }

    open spec fn post(&self, out: GrpOut) -> bool {
        grp_ok(self.sv@, *self.m, totp(self.sv@, *self.m, self.pm, self.p as int), out.grep@, out.gt@, self.m.nsel as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, (self.p as u64).wrapping_add(1))
    }

    fn run(self) -> (out: GrpOut) {
        let GroupTask { c, m, gs, cb, p, pm, sv } = self;
        group_part(&c, &*m, &*gs, &*cb, p, pm, sv)
    }
}

/// Entry `e` (supplier `e.ci` with count `e.n == tot[e.ci]` and name hash `e.h`) joins the group of its name or
/// starts one.
fn add_entry(c: &Cols, m: &SupMap, grep: &mut Vec<usize>, gt: &mut Vec<u64>, hm: &KeyMap, gslot: &mut Vec<usize>,
    ov: &mut Vec<usize>, e: GEnt, Ghost(sv): Ghost<StoresView>, Ghost(tot): Ghost<Seq<u64>>)
    requires
        cols_ok(*c, sv), sup_ok(*m, sv), e.ci < m.nsel, tot.len() == m.nsel, e.n == tot[e.ci as int], e.n > 0,
        e.h == nhash(gname(sv, *m, e.ci as int)),
        grp_ok(sv, *m, tot, old(grep)@, old(gt)@, e.ci as int), gidx_ok(sv, *m, old(grep)@, *hm, old(gslot)@, old(ov)@),
    ensures
        grp_ok(sv, *m, tot, final(grep)@, final(gt)@, e.ci + 1), gidx_ok(sv, *m, final(grep)@, *hm, final(gslot)@, final(ov)@),
{
    let ci = e.ci;
    let (fg, hs) = find_group(c, m, grep, hm, gslot, ov, ci, e.h, Ghost(sv), Ghost(tot), Ghost(gt@));
    let ng = grep.len();
    let ghost (grep0, gt0) = (grep@, gt@);
    let t = e.n;
    if fg < ng {
        let x = gt[fg] as u128 + t as u128;
        let y: u64 = if x < CAP as u128 { x as u64 } else { CAP };
        gt.set(fg, y);
        proof {
            lemma_grp_join(sv, *m, tot, grep0, gt0, ci as int, fg as int, gt@);
        }
    } else {
        grep.push(ci);
        gt.push(if t < CAP { t } else { CAP });
        let ng1 = grep.len();
        proof {
            lemma_grp_new(sv, *m, tot, grep0, gt0, ci as int, grep@, gt@);
            assert(grep@[ng as int] == ci);
            assert(ng1 == ng + 1);
        }
        index_group(gslot, ov, hs, e.h, ng, Ghost(sv), Ghost(*m), Ghost(grep0), Ghost(grep@), Ghost(*hm));
    }
}

/// The groups of partition `p`: each entry joins the group of its name (found through a key set of the groups' name
/// hashes, as in `groups::build_groups`) or starts one.
fn group_part(c: &Cols, m: &SupMap, gs: &Vec<Vec<Vec<GEnt>>>, cb: &Vec<usize>, p: usize, pm: u64, Ghost(sv): Ghost<StoresView>)
    -> (out: GrpOut)
    requires cols_ok(*c, sv), sup_ok(*m, sv), buckets_ok(sv, *m, pm, gs@, cb@), p <= pm,
    ensures grp_ok(sv, *m, totp(sv, *m, pm, p as int), out.grep@, out.gt@, m.nsel as int),
{
    let ghost tp = totp(sv, *m, pm, p as int);
    let nu = gs.len();
    // the name hashes of the partition's entries: its key set (hashed, or sorted when they cluster in the table)
    let mut hv: Vec<u64> = Vec::new();
    let mut u: usize = 0;
    while u < nu
        invariant nu == gs@.len(), u <= nu, buckets_ok(sv, *m, pm, gs@, cb@), p <= pm,
        decreases nu - u,
    {
        proof { assert(gs@[u as int]@.len() == pm + 1); }
        let es: &Vec<GEnt> = &gs[u][p];
        let mut j: usize = 0;
        while j < es.len()
            invariant j <= es@.len(),
            decreases es@.len() - j,
        {
            hv.push(es[j].h);
            j = j + 1;
        }
        u = u + 1;
    }
    let hm = key_set(&hv);
    proof { lemma_km_sizes(hm); }
    let mut gslot = zeros_usize(hm.nslots);
    let mut ov: Vec<usize> = Vec::new();
    let mut grep: Vec<usize> = Vec::new();
    let mut gt: Vec<u64> = Vec::new();
    proof {
        lemma_gidx_empty(sv, *m, hm, gslot@);
        assert(grep@ =~= Seq::<usize>::empty() && ov@ =~= Seq::<usize>::empty());
        assert(cb@[0] == 0);
    }
    let mut u: usize = 0;
    while u < nu
        invariant
            cols_ok(*c, sv), sup_ok(*m, sv), buckets_ok(sv, *m, pm, gs@, cb@), p <= pm, nu == gs@.len(),
            tp == totp(sv, *m, pm, p as int), u <= nu,
            grp_ok(sv, *m, tp, grep@, gt@, cb@[u as int] as int),
            gidx_ok(sv, *m, grep@, hm, gslot@, ov@),
        decreases nu - u,
    {
        proof { assert(gs@[u as int]@.len() == pm + 1); }
        let es: &Vec<GEnt> = &gs[u][p];
        let ghost (lo, hi) = (cb@[u as int] as int, cb@[u + 1] as int);
        proof {
            assert(ents_ok(sv, *m, pm, p as int, es@, lo, hi));
            assert(cb@[u as int] <= cb@[u + 1] && cb@[u + 1] <= m.nsel);
        }
        let mut j: usize = 0;
        while j < es.len()
            invariant
                cols_ok(*c, sv), sup_ok(*m, sv), p <= pm, tp == totp(sv, *m, pm, p as int),
                ents_ok(sv, *m, pm, p as int, es@, lo, hi), 0 <= lo <= hi <= m.nsel, j <= es@.len(),
                grp_ok(sv, *m, tp, grep@, gt@, if j == 0 { lo } else { es@[j - 1].ci + 1 }),
                gidx_ok(sv, *m, grep@, hm, gslot@, ov@),
            decreases es@.len() - j,
        {
            let e = es[j];
            let ci = e.ci;
            proof {
                assert(ent_ok(sv, *m, pm, p as int, e));
                assert(tp[ci as int] == tots(sv, *m)[ci as int]);
                let k0 = if j == 0 { lo } else { es@[j - 1].ci + 1 };
                if j > 0 { assert(es@[j - 1].ci < es@[j as int].ci); }
                assert forall|cj: int| k0 <= cj < ci as int implies #[trigger] tp[cj] == 0 by {
                    lemma_gap(sv, *m, pm, p as int, es@, lo, hi, j as int, cj);
                }
                lemma_grp_skip(sv, *m, tp, grep@, gt@, k0, ci as int);
            }
            add_entry(c, m, &mut grep, &mut gt, &hm, &mut gslot, &mut ov, e, Ghost(sv), Ghost(tp));
            j = j + 1;
        }
        proof {
            let k0 = if es@.len() == 0 { lo } else { es@[es@.len() - 1].ci + 1 };
            assert forall|cj: int| k0 <= cj < hi implies #[trigger] tp[cj] == 0 by {
                lemma_gap(sv, *m, pm, p as int, es@, lo, hi, es@.len() as int, cj);
            }
            lemma_grp_skip(sv, *m, tp, grep@, gt@, k0, hi);
        }
        u = u + 1;
    }
    proof { assert(cb@[nu as int] == m.nsel); }
    GrpOut { grep, gt }
}

// ------------------------------------------------------------------------------------------------ 3. all groups

/// The groups of the partitions from `p` on, concatenated: `grp_ok` restricted to those partitions.
pub open spec fn cat_ok(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, gt: Seq<u64>, p: int) -> bool {
    &&& grep.len() == gt.len()
    &&& cat_elems(sv, m, pm, grep, p)
    &&& cat_distinct(sv, m, grep)
    &&& cat_counts(sv, m, grep, gt)
    &&& cat_cover(sv, m, pm, grep, p)
}

pub open spec fn cat_elems(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, p: int) -> bool {
    forall|g: int| 0 <= g < grep.len() ==> (#[trigger] grep[g]) < m.nsel && tots(sv, m)[grep[g] as int] > 0
        && npart(sv, m, pm, grep[g] as int) >= p
}

pub open spec fn cat_distinct(sv: StoresView, m: SupMap, grep: Seq<usize>) -> bool {
    forall|g: int, h: int| 0 <= g < grep.len() && 0 <= h < grep.len() && g != h
        ==> gname(sv, m, #[trigger] grep[g] as int) != gname(sv, m, #[trigger] grep[h] as int)
}

pub open spec fn cat_counts(sv: StoresView, m: SupMap, grep: Seq<usize>, gt: Seq<u64>) -> bool {
    forall|g: int| 0 <= g < grep.len() ==> #[trigger] gt[g] as int == capped(csel(sv, m, tots(sv, m), gname(sv, m, grep[g] as int), m.nsel as int))
        && csel(sv, m, tots(sv, m), gname(sv, m, grep[g] as int), m.nsel as int) > 0
}

pub open spec fn cat_cover(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, p: int) -> bool {
    forall|cj: int| 0 <= cj < m.nsel && tots(sv, m)[cj] > 0 && npart(sv, m, pm, cj) >= p
        ==> exists|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj)
}

/// Appending the groups of partition `p`: the representatives.
#[verifier::spinoff_prover]
proof fn lemma_cat_elems(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, p: int, pg: Seq<usize>, pt: Seq<u64>)
    requires cat_elems(sv, m, pm, grep, p + 1), 0 <= p, grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int),
    ensures cat_elems(sv, m, pm, grep + pg, p),
{
    let tp = totp(sv, m, pm, p);
    let n0 = grep.len() as int;
    assert forall|g: int| 0 <= g < (grep + pg).len() implies (#[trigger] (grep + pg)[g]) < m.nsel
        && tots(sv, m)[(grep + pg)[g] as int] > 0 && npart(sv, m, pm, (grep + pg)[g] as int) >= p by {
        if g >= n0 {
            assert((grep + pg)[g] == pg[g - n0]);
            assert(tp[pg[g - n0] as int] > 0);
        } else {
            assert((grep + pg)[g] == grep[g]);
        }
    }
}

/// A group of partition `p` counts as the name's suppliers of all partitions.
proof fn lemma_cat_count1(sv: StoresView, m: SupMap, pm: u64, p: int, pg: Seq<usize>, pt: Seq<u64>, g: int)
    requires grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int), 0 <= g < pg.len(),
    ensures
        pt[g] as int == capped(csel(sv, m, tots(sv, m), gname(sv, m, pg[g] as int), m.nsel as int)),
        csel(sv, m, tots(sv, m), gname(sv, m, pg[g] as int), m.nsel as int) > 0,
{
    assert(totp(sv, m, pm, p)[pg[g] as int] > 0);
    lemma_csel_part(sv, m, pm, p, gname(sv, m, pg[g] as int), m.nsel as int);
}

/// Appending the groups of partition `p`: the counts.
#[verifier::spinoff_prover]
proof fn lemma_cat_counts(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, gt: Seq<u64>, p: int, pg: Seq<usize>, pt: Seq<u64>)
    requires
        grep.len() == gt.len(), cat_counts(sv, m, grep, gt), grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int),
    ensures cat_counts(sv, m, grep + pg, gt + pt),
{
    let n0 = grep.len() as int;
    assert forall|g: int| 0 <= g < (grep + pg).len() implies #[trigger] (gt + pt)[g] as int
        == capped(csel(sv, m, tots(sv, m), gname(sv, m, (grep + pg)[g] as int), m.nsel as int))
        && csel(sv, m, tots(sv, m), gname(sv, m, (grep + pg)[g] as int), m.nsel as int) > 0 by {
        if g >= n0 {
            assert((grep + pg)[g] == pg[g - n0] && (gt + pt)[g] == pt[g - n0]);
            lemma_cat_count1(sv, m, pm, p, pg, pt, g - n0);
        } else {
            assert((grep + pg)[g] == grep[g] && (gt + pt)[g] == gt[g]);
        }
    }
}

/// Appending the groups of partition `p`: different names.
#[verifier::spinoff_prover]
proof fn lemma_cat_distinct(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, p: int, pg: Seq<usize>, pt: Seq<u64>)
    requires
        cat_elems(sv, m, pm, grep, p + 1), cat_distinct(sv, m, grep), 0 <= p,
        grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int),
    ensures cat_distinct(sv, m, grep + pg),
{
    let tp = totp(sv, m, pm, p);
    let g2 = grep + pg;
    let n0 = grep.len() as int;
    assert forall|g: int, h: int| 0 <= g < g2.len() && 0 <= h < g2.len() && g != h
        implies gname(sv, m, #[trigger] g2[g] as int) != gname(sv, m, #[trigger] g2[h] as int) by {
        if g >= n0 && h >= n0 {
            assert(g2[g] == pg[g - n0] && g2[h] == pg[h - n0]);
        } else if g >= n0 {
            assert(g2[g] == pg[g - n0] && g2[h] == grep[h]);
            assert(tp[pg[g - n0] as int] > 0);
        } else if h >= n0 {
            assert(g2[h] == pg[h - n0] && g2[g] == grep[g]);
            assert(tp[pg[h - n0] as int] > 0);
        } else {
            assert(g2[g] == grep[g] && g2[h] == grep[h]);
        }
    }
}

/// Appending the groups of partition `p`: every supplier of the partitions so far is represented.
#[verifier::spinoff_prover]
proof fn lemma_cat_cover(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, p: int, pg: Seq<usize>, pt: Seq<u64>)
    requires cat_cover(sv, m, pm, grep, p + 1), 0 <= p, grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int),
    ensures cat_cover(sv, m, pm, grep + pg, p),
{
    let tp = totp(sv, m, pm, p);
    let g2 = grep + pg;
    let n0 = grep.len() as int;
    assert forall|cj: int| 0 <= cj < m.nsel && tots(sv, m)[cj] > 0 && npart(sv, m, pm, cj) >= p
        implies exists|g: int| 0 <= g < g2.len() && #[trigger] gname(sv, m, g2[g] as int) == gname(sv, m, cj) by {
        if npart(sv, m, pm, cj) == p {
            assert(tp[cj] > 0);
            let g = choose|g: int| 0 <= g < pg.len() && #[trigger] gname(sv, m, pg[g] as int) == gname(sv, m, cj);
            assert(g2[n0 + g] == pg[g]);
        } else {
            let g = choose|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj);
            assert(g2[g] == grep[g]);
        }
    }
}

/// Appending the groups of partition `p`.
proof fn lemma_cat_step(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, gt: Seq<u64>, p: int, pg: Seq<usize>, pt: Seq<u64>)
    requires
        cat_ok(sv, m, pm, grep, gt, p + 1), 0 <= p,
        grp_ok(sv, m, totp(sv, m, pm, p), pg, pt, m.nsel as int),
    ensures cat_ok(sv, m, pm, grep + pg, gt + pt, p),
{
    lemma_cat_elems(sv, m, pm, grep, p, pg, pt);
    lemma_cat_counts(sv, m, pm, grep, gt, p, pg, pt);
    lemma_cat_distinct(sv, m, pm, grep, p, pg, pt);
    lemma_cat_cover(sv, m, pm, grep, p, pg, pt);
}

/// A name's partition is one of the `pm + 1`.
proof fn lemma_npart_le(sv: StoresView, m: SupMap, pm: u64, cj: int)
    ensures 0 <= npart(sv, m, pm, cj) <= pm,
{
    let x = nhash(gname(sv, m, cj)).wrapping_mul(crate::agent::hashed::PMULT) >> 40u64;
    assert(x & pm <= pm) by (bit_vector);
}

/// Every partition appended: every supplier with a count is represented.
#[verifier::spinoff_prover]
proof fn lemma_cat_cover_all(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>)
    requires cat_cover(sv, m, pm, grep, 0),
    ensures forall|cj: int| 0 <= cj < m.nsel && tots(sv, m)[cj] > 0
        ==> exists|g: int| 0 <= g < grep.len() && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj),
{
    assert forall|cj: int| 0 <= cj < m.nsel && tots(sv, m)[cj] > 0 implies exists|g: int| 0 <= g < grep.len()
        && #[trigger] gname(sv, m, grep[g] as int) == gname(sv, m, cj) by {
        lemma_npart_le(sv, m, pm, cj);
    }
}

/// Every partition appended: the groups of all counts.
#[verifier::spinoff_prover]
proof fn lemma_cat_all(sv: StoresView, m: SupMap, pm: u64, grep: Seq<usize>, gt: Seq<u64>)
    requires cat_ok(sv, m, pm, grep, gt, 0),
    ensures grp_ok(sv, m, tots(sv, m), grep, gt, m.nsel as int),
{
    let tot = tots(sv, m);
    let k = m.nsel as int;
    lemma_cat_cover_all(sv, m, pm, grep);
    assert(grep.len() == gt.len());
    assert(cat_elems(sv, m, pm, grep, 0));
    assert forall|g: int| 0 <= g < grep.len() implies (#[trigger] grep[g] as int) < k && grep[g] < m.nsel && tot[grep[g] as int] > 0 by {
        assert(grep[g] < m.nsel);
    }
    assert(cat_distinct(sv, m, grep));
    assert forall|g: int, h: int| 0 <= g < grep.len() && 0 <= h < grep.len() && g != h
        implies gname(sv, m, #[trigger] grep[g] as int) != gname(sv, m, #[trigger] grep[h] as int) by {}
    assert(cat_counts(sv, m, grep, gt));
    assert forall|g: int| 0 <= g < grep.len() implies #[trigger] gt[g] as int == capped(csel(sv, m, tot, gname(sv, m, grep[g] as int), k)) by {}
    assert forall|g: int| 0 <= g < grep.len() implies csel(sv, m, tot, gname(sv, m, #[trigger] grep[g] as int), k) > 0 by {
        assert(gt[g] as int == capped(csel(sv, m, tot, gname(sv, m, grep[g] as int), k)));
    }
}

/// Suppliers per gather task at least, and the partitions: about one per `GROUP_SUPS` selected suppliers, at least
/// one per worker when there are `GROUP_MIN` suppliers per worker, a power of two, at most `MAX_PARTS`.
pub const GATHER_SUPS: usize = 2048;
pub const GROUP_SUPS: usize = 16384;
pub const GROUP_MIN: usize = 2048;
pub const MAX_PARTS: usize = 1024;

/// The groups of all counts `ps` (see the module header).
pub fn group_all(c: &Cols, marc: &Arc<SupMap>, ps: Vec<Vec<u64>>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>) -> (r: Result<(Vec<usize>, Vec<u64>), WorkerFailure>)
    requires cols_ok(*c, sv), sup_ok(**marc, sv), parts_ok(sv, **marc, ps@), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(g) ==> grp_ok(sv, **marc, tots(sv, **marc), g.0@, g.1@, marc.nsel as int),
{
    let nsel = marc.nsel;
    if nsel == 0 {
        // no selected supplier: no group
        let grep: Vec<usize> = Vec::new();
        let gt: Vec<u64> = Vec::new();
        return Ok((grep, gt));
    }
    // the partitions; suppliers per task and per partition shrink with the names' length (`name_weight`)
    let w = name_weight(c);
    let gsups: usize = if GROUP_SUPS / w < 1 { 1 } else { GROUP_SUPS / w };
    let gmin: usize = if GROUP_MIN / w < 1 { 1 } else { GROUP_MIN / w };
    let tsups: usize = if GATHER_SUPS / w < 1 { 1 } else { GATHER_SUPS / w };
    let by_size = nsel / gsups;
    let per_worker = if nsel / gmin < workers { nsel / gmin } else { workers };
    let want = if by_size > per_worker { by_size } else { per_worker };
    let mut np: usize = 1;
    while np < want && np <= MAX_PARTS / 2
        invariant 1 <= np <= MAX_PARTS,
        decreases MAX_PARTS - np,
    {
        np = np * 2;
    }
    let pm: u64 = (np - 1) as u64;
    // 1. the buckets of each range of suppliers
    let wu = nsel / tsups;
    let nu: usize = if wu < 1 { 1 } else if wu < workers { wu } else { workers };
    let cb = split(nsel, nu);
    if nu == 1 && np == 1 {
        // few selected suppliers: one range and one partition on the calling thread
        let bk = gather(c, &**marc, &ps, 0, nsel, pm, Ghost(sv));
        let mut gs: Vec<Vec<Vec<GEnt>>> = Vec::new();
        gs.push(bk);
        proof {
            assert(cb@[0] == 0 && cb@[1] == nsel);
            assert(buckets_ok(sv, **marc, pm, gs@, cb@));
        }
        let o = group_part(c, &**marc, &gs, &cb, 0, pm, Ghost(sv));
        let mr: &SupMap = &**marc;
        proof {
            assert(cat_ok(sv, *mr, pm, Seq::<usize>::empty(), Seq::<u64>::empty(), 1)) by {
                assert forall|cj: int| 0 <= cj < mr.nsel && tots(sv, *mr)[cj] > 0 implies npart(sv, *mr, pm, cj) < 1 by {
                    lemma_npart_le(sv, *mr, pm, cj);
                }
            }
            lemma_cat_step(sv, *mr, pm, Seq::<usize>::empty(), Seq::<u64>::empty(), 0, o.grep@, o.gt@);
            assert(Seq::<usize>::empty() + o.grep@ =~= o.grep@);
            assert(Seq::<u64>::empty() + o.gt@ =~= o.gt@);
            lemma_cat_all(sv, *mr, pm, o.grep@, o.gt@);
        }
        return Ok((o.grep, o.gt));
    }
    let psa = Arc::new(ps);
    let mut at: Vec<GatherTask> = Vec::new();
    let mut u: usize = 0;
    while u < nu
        invariant
            cols_ok(*c, sv), sup_ok(**marc, sv), parts_ok(sv, **marc, psa@), 1 <= nu <= 64, u <= nu, nsel == marc.nsel,
            bnd_ok(cb@, nu as int, nsel as int), pm < 0x10000, at@.len() == u,
            forall|x: int| 0 <= x < u ==> (#[trigger] at@[x]).pre() && at@[x].lo == cb@[x] && at@[x].hi == cb@[x + 1]
                && *at@[x].m == **marc && at@[x].pm == pm && at@[x].sv@ == sv,
        decreases nu - u,
    {
        proof { assert(cb@[u as int] <= cb@[u + 1]); }
        at.push(GatherTask { c: *c, m: marc.clone(), ps: psa.clone(), lo: cb[u], hi: cb[u + 1], pm, sv: Ghost(sv) });
        u = u + 1;
    }
    let ghost atv = at@;
    let gs = match fork_join(dispatch, at) { Ok(v) => v, Err(e) => return Err(e) };
    proof {
        assert forall|x: int, q: int| 0 <= x < nu && 0 <= q <= pm
            implies ents_ok(sv, **marc, pm, q, (#[trigger] gs@[x]@[q])@, cb@[x] as int, cb@[x + 1] as int) by {
            assert(atv[x].post(gs@[x]));
        }
        assert forall|x: int| 0 <= x < nu implies (#[trigger] gs@[x])@.len() == pm + 1 by {
            assert(atv[x].post(gs@[x]));
        }
        assert(buckets_ok(sv, **marc, pm, gs@, cb@));
    }
    // 2. the groups of each partition
    let gsa = Arc::new(gs);
    let cba = Arc::new(cb);
    let mut gt_: Vec<GroupTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            cols_ok(*c, sv), sup_ok(**marc, sv), buckets_ok(sv, **marc, pm, gsa@, cba@), np == pm + 1, p <= np,
            gt_@.len() == p,
            forall|x: int| 0 <= x < p ==> (#[trigger] gt_@[x]).pre() && gt_@[x].p == x && *gt_@[x].m == **marc
                && gt_@[x].pm == pm && gt_@[x].sv@ == sv,
        decreases np - p,
    {
        gt_.push(GroupTask { c: *c, m: marc.clone(), gs: gsa.clone(), cb: cba.clone(), p, pm, sv: Ghost(sv) });
        p = p + 1;
    }
    let ghost gtv = gt_@;
    let outs = match fork_join(dispatch, gt_) { Ok(v) => v, Err(e) => return Err(e) };
    // 3. their concatenation (last partition first: each partition's lists move without a copy of their entries)
    let mr: &SupMap = &**marc;
    let ghost ov = outs@;
    let mut outs = outs;
    let mut grep: Vec<usize> = Vec::new();
    let mut gt: Vec<u64> = Vec::new();
    proof { assert(cat_cover(sv, *mr, pm, grep@, np as int)) by {
        assert forall|cj: int| 0 <= cj < mr.nsel && tots(sv, *mr)[cj] > 0 implies npart(sv, *mr, pm, cj) < np by {
            lemma_npart_le(sv, *mr, pm, cj);
        }
    } }
    let mut p: usize = np;
    while p > 0
        invariant
            sup_ok(**marc, sv), np == pm + 1, p <= np, ov.len() == np, gtv.len() == np, *mr == **marc, outs@ == ov.take(p as int),
            forall|x: int| 0 <= x < np ==> (#[trigger] gtv[x]).post(ov[x]) && gtv[x].p == x && *gtv[x].m == **marc
                && gtv[x].pm == pm && gtv[x].sv@ == sv,
            cat_ok(sv, *mr, pm, grep@, gt@, p as int),
        decreases p,
    {
        let ghost (g0, t0) = (grep@, gt@);
        let o = match outs.pop() { Some(o) => o, None => { proof { assert(false); } GrpOut { grep: Vec::new(), gt: Vec::new() } } };
        proof {
            assert(o == ov[p - 1]);
            assert(gtv[p - 1].post(ov[p - 1]));
            assert(grp_ok(sv, *mr, totp(sv, *mr, pm, p - 1), o.grep@, o.gt@, mr.nsel as int));
            lemma_cat_step(sv, *mr, pm, g0, t0, p - 1, o.grep@, o.gt@);
        }
        let GrpOut { grep: mut pg, gt: mut pt } = o;
        grep.append(&mut pg);
        gt.append(&mut pt);
        p = p - 1;
    }
    proof { lemma_cat_all(sv, *mr, pm, grep@, gt@); }
    Ok((grep, gt))
}

} // verus!
