//! Dense ids of exact codes: the build side's distinct codes numbered `0 .. D` through the partitioned set
//! (`partitioned_code_set`): the id of a code is its partition's offset plus the first position of the code among the partition's
//! codes, so two codes have one id exactly when they are equal (`lemma_dense_eq`), and a code no build row has (or
//! `NO_CODE`) has `NO_CODE`. Worker tasks compute the ids of both sides' rows over contiguous chunks. With dense
//! ids, the LEFT JOIN's code machinery (`left_join::probe_join`, one bucket per id) decides the key equalities
//! exactly.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::{NULL_ID, RowSet};
use crate::agent::joins::left::left_join::{NO_CODE, PROBE_MIN_ROWS};
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::left::partitioned_code_set::*;
use crate::agent::joins::from_block::lemma_and_le;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};

verus! {

/// The partitions' offsets: `offs[p]` codes in the partitions before `p` (`offs[np + 1]`: all, below `NULL_ID`).
pub open spec fn offs_ok(parts: Seq<PartSet>, offs: Seq<u64>, np: u64) -> bool {
    &&& offs.len() == np + 2
    &&& offs[0] == 0
    &&& forall|p: int| 0 <= p <= np ==> #[trigger] offs[p + 1] == offs[p] + parts[p].keys@.len()
    &&& offs[np + 1] < NULL_ID
}

pub open spec fn in_all(all: Seq<u64>, b: u64) -> bool {
    exists|j: int| 0 <= j < all.len() && #[trigger] all[j] == b
}

pub open spec fn dense_ok(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, all: Seq<u64>, b: u64, d: u64) -> bool {
    if b == NO_CODE || !in_all(all, b) {
        d == NO_CODE
    } else {
        exists|pos: int| is_first(parts[part_of(b, np) as int].keys@, b, pos) && d as int == offs[part_of(b, np) as int] + pos
    }
}

pub proof fn lemma_offs_mono(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, p: int, q: int)
    requires offs_ok(parts, offs, np), 0 <= p <= q <= np + 1,
    ensures offs[p] <= offs[q],
    decreases q - p,
{
    if p < q {
        lemma_offs_mono(parts, offs, np, p, q - 1);
        let pp = q - 1;
        assert(offs[pp + 1] == offs[pp] + parts[pp].keys@.len());
        assert(pp + 1 == q);
    }
}

pub proof fn lemma_dense_eq(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, all: Seq<u64>, b1: u64, d1: u64, b2: u64, d2: u64)
    requires
        pset_ok(parts, all, np),
        offs_ok(parts, offs, np),
        dense_ok(parts, offs, np, all, b1, d1),
        dense_ok(parts, offs, np, all, b2, d2),
        d1 != NO_CODE,
    ensures
        (d1 as int) < offs[np + 1],
        (d1 == d2) == (b1 == b2),
{
    let p1 = part_of(b1, np) as int;
    let p2 = part_of(b2, np) as int;
    lemma_and_le(hmix(b1), np);
    lemma_and_le(hmix(b2), np);
    let pos1 = choose|pos: int| is_first(parts[p1].keys@, b1, pos) && d1 as int == offs[p1] + pos;
    assert(offs[p1 + 1] == offs[p1] + parts[p1].keys@.len());
    lemma_offs_mono(parts, offs, np, p1 + 1, np + 1);
    if b1 == b2 {
        let pos2 = choose|pos: int| is_first(parts[p2].keys@, b2, pos) && d2 as int == offs[p2] + pos;
        lemma_first_unique(parts[p1].keys@, b1, pos1, pos2);
    }
    if d1 == d2 {
        assert(d2 != NO_CODE);
        let pos2 = choose|pos: int| is_first(parts[p2].keys@, b2, pos) && d2 as int == offs[p2] + pos;
        assert(offs[p2 + 1] == offs[p2] + parts[p2].keys@.len());
        if p1 < p2 {
            lemma_offs_mono(parts, offs, np, p1 + 1, p2);
        } else if p2 < p1 {
            lemma_offs_mono(parts, offs, np, p2 + 1, p1);
        } else {
            assert(pos1 == pos2);
        }
    }
}

pub fn dense_of(b: u64, parts: &Vec<PartSet>, offs: &Vec<u64>, np: u64, Ghost(all): Ghost<Seq<u64>>) -> (d: u64)
    requires
        pset_ok(parts@, all, np),
        offs_ok(parts@, offs@, np),
    ensures
        dense_ok(parts@, offs@, np, all, b, d),
    no_unwind
{
    if b == NO_CODE {
        return NO_CODE;
    }
    match find_code_p(b, parts, np, Ghost(all)) {
        Some(pos) => {
            let p = hmix_exec(b) & np;
            proof {
                assert(p == part_of(b, np));
                let ps = parts@[p as int];
                assert(part_ok(ps, all, np, p));
                assert(offs@[p + 1] == offs@[p as int] + ps.keys@.len());
                lemma_offs_mono(parts@, offs@, np, p + 1, np + 1);
            }
            let o = offs[p as usize];
            o + pos as u64
        },
        None => NO_CODE,
    }
}

pub fn part_offsets(parts: &Vec<PartSet>, np: u64, Ghost(all): Ghost<Seq<u64>>) -> (r: Option<Vec<u64>>)
    requires pset_ok(parts@, all, np),
    ensures r matches Some(offs) ==> offs_ok(parts@, offs@, np),
{
    let n = parts.len();
    let mut offs: Vec<u64> = Vec::new();
    offs.push(0);
    let mut p: usize = 0;
    while p < n
        invariant
            n == parts@.len(),
            n == np + 1,
            p <= n,
            offs@.len() == p + 1,
            offs@[0] == 0,
            forall|q: int| 0 <= q < p ==> #[trigger] offs@[q + 1] == offs@[q] + parts@[q].keys@.len(),
            offs@[p as int] < NULL_ID,
        decreases n - p,
    {
        let k = parts[p].keys.len() as u64;
        let o = offs[p];
        if k >= NULL_ID as u64 || o + k >= NULL_ID as u64 {
            return None;
        }
        let ghost o0 = offs@;
        offs.push(o + k);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] offs@[q + 1] == offs@[q] + parts@[q].keys@.len() by {
                if q < p {
                    assert(offs@[q + 1] == o0[q + 1] && offs@[q] == o0[q]);
                }
            }
        }
        p = p + 1;
    }
    Some(offs)
}

// ------------------------------------------------------------------------------------------- dense ids of the rows

/// One task: the dense ids of probing rows `lo .. hi` (left ids `lids`).
pub struct LDenseTask {
    pub pk: Arc<Vec<PKey>>,
    pub npk: Ghost<int>,
    pub lset: Arc<RowSet>,
    pub parts: Arc<Vec<PartSet>>,
    pub offs: Arc<Vec<u64>>,
    pub np: u64,
    pub all: Ghost<Seq<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u64>,
}

pub open spec fn ldense(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, all: Seq<u64>, pk: Seq<PKey>, lids: Seq<u32>,
    lo: int, hi: int, v: Seq<u64>) -> bool {
    &&& v.len() == hi - lo
    &&& forall|k: int| 0 <= k < hi - lo ==> dense_ok(parts, offs, np, all, pcode(pk, lids[lo + k]), #[trigger] v[k])
}

impl WorkerTask for LDenseTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& pkeys_wf((*self.pk)@, self.npk@)
        &&& (*self.lset).ids@.len() >= 1
        &&& forall|i: int| 0 <= i < (*self.lset).ids@[0]@.len() ==> #[trigger] (*self.lset).ids@[0]@[i] == NULL_ID
            || ((*self.lset).ids@[0]@[i] as int) < self.npk@
        &&& pset_ok((*self.parts)@, self.all@, self.np)
        &&& offs_ok((*self.parts)@, (*self.offs)@, self.np)
        &&& self.lo <= self.hi <= (*self.lset).ids@[0]@.len()
        &&& self.buf@.len() == self.hi - self.lo
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        ldense((*self.parts)@, (*self.offs)@, self.np, self.all@, (*self.pk)@, (*self.lset).ids@[0]@, self.lo as int, self.hi as int, out@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let LDenseTask { pk, npk, lset, parts, offs, np, all, lo, hi, buf } = self;
        let mut b = buf;
        let ks: &Vec<PKey> = &*pk;
        let ls: &RowSet = &*lset;
        let li: &Vec<u32> = &ls.ids[0];
        let ps: &Vec<PartSet> = &*parts;
        let os: &Vec<u64> = &*offs;
        let m = hi - lo;
        let mut k: usize = 0;
        while k < m
            invariant
                pkeys_wf(ks@, npk@),
                forall|i: int| 0 <= i < li@.len() ==> #[trigger] li@[i] == NULL_ID || (li@[i] as int) < npk@,
                pset_ok(ps@, all@, np),
                offs_ok(ps@, os@, np),
                lo <= hi <= li@.len(),
                m == hi - lo,
                k <= m,
                b@.len() == m,
                forall|x: int| 0 <= x < k ==> dense_ok(ps@, os@, np, all@, pcode(ks@, li@[lo + x]), #[trigger] b@[x]),
            decreases m - k,
        {
            let id = li[lo + k];
            let c = pcode_exec(ks, id, npk);
            let d = dense_of(c, ps, os, np, all);
            put(&mut b, k, d);
            k = k + 1;
        }
        b
    }
}

/// One task: the dense ids of build rows `lo .. hi`.
pub struct RDenseTask {
    pub bk: Arc<Vec<BKey>>,
    pub pk: Ghost<Seq<PKey>>,
    pub npk: Ghost<int>,
    pub nr: usize,
    pub parts: Arc<Vec<PartSet>>,
    pub offs: Arc<Vec<u64>>,
    pub np: u64,
    pub all: Ghost<Seq<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u64>,
}

pub open spec fn rdense(parts: Seq<PartSet>, offs: Seq<u64>, np: u64, all: Seq<u64>, bk: Seq<BKey>, lo: int, hi: int,
    v: Seq<u64>) -> bool {
    &&& v.len() == hi - lo
    &&& forall|k: int| 0 <= k < hi - lo ==> dense_ok(parts, offs, np, all, bcode(bk, lo + k), #[trigger] v[k])
}

impl WorkerTask for RDenseTask {
    type Output = Vec<u64>;

    open spec fn pre(&self) -> bool {
        &&& pkeys_wf(self.pk@, self.npk@)
        &&& bkeys_wf((*self.bk)@, self.nr as int)
        &&& keys_agree(self.pk@, (*self.bk)@)
        &&& pset_ok((*self.parts)@, self.all@, self.np)
        &&& offs_ok((*self.parts)@, (*self.offs)@, self.np)
        &&& self.lo <= self.hi <= self.nr
        &&& self.buf@.len() == self.hi - self.lo
    }

    open spec fn post(&self, out: Vec<u64>) -> bool {
        rdense((*self.parts)@, (*self.offs)@, self.np, self.all@, (*self.bk)@, self.lo as int, self.hi as int, out@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<u64>) {
        let RDenseTask { bk, pk, npk, nr, parts, offs, np, all, lo, hi, buf } = self;
        let mut b = buf;
        let ks: &Vec<BKey> = &*bk;
        let ps: &Vec<PartSet> = &*parts;
        let os: &Vec<u64> = &*offs;
        let m = hi - lo;
        let mut k: usize = 0;
        while k < m
            invariant
                pkeys_wf(pk@, npk@),
                bkeys_wf(ks@, nr as int),
                keys_agree(pk@, ks@),
                pset_ok(ps@, all@, np),
                offs_ok(ps@, os@, np),
                lo <= hi <= nr,
                m == hi - lo,
                k <= m,
                b@.len() == m,
                forall|x: int| 0 <= x < k ==> dense_ok(ps@, os@, np, all@, bcode(ks@, lo + x), #[trigger] b@[x]),
            decreases m - k,
        {
            let c = bcode_exec(ks, lo + k, pk, npk, Ghost(nr as int));
            let d = dense_of(c, ps, os, np, all);
            put(&mut b, k, d);
            k = k + 1;
        }
        b
    }
}

pub fn chunking(n: usize, workers: usize) -> (r: (usize, usize))
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= r.0 <= MAX_WORKERS, r.0 <= workers, r.1 * r.0 <= n, r.1 == n / r.0,
{
    let mut nt: usize = 1;
    if workers > 1 && n >= 2 * PROBE_MIN_ROWS {
        nt = n / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1;
    }
    (nt, size)
}

/// The dense ids of every probing row (left ids), in order (`None`: a worker failed).
pub fn left_dense(pk: &Arc<Vec<PKey>>, Ghost(npk): Ghost<int>, lset: &Arc<RowSet>, parts: &Arc<Vec<PartSet>>,
    offs: &Arc<Vec<u64>>, np: u64, Ghost(all): Ghost<Seq<u64>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u64>>)
    requires
        pkeys_wf((**pk)@, npk),
        (**lset).ids@.len() >= 1,
        forall|i: int| 0 <= i < (**lset).ids@[0]@.len() ==> #[trigger] (**lset).ids@[0]@[i] == NULL_ID || ((**lset).ids@[0]@[i] as int) < npk,
        pset_ok((**parts)@, all, np),
        offs_ok((**parts)@, (**offs)@, np),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(v) ==> ldense((**parts)@, (**offs)@, np, all, (**pk)@, (**lset).ids@[0]@, 0, (**lset).ids@[0]@.len() as int, v@),
{
    let ghost ps = (**parts)@;
    let ghost os = (**offs)@;
    let ghost li = (**lset).ids@[0]@;
    let ghost ks = (**pk)@;
    let n = (**lset).ids[0].len();
    let (nt, size) = chunking(n, workers);
    let mut tasks: Vec<LDenseTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n == li.len(),
            (**lset).ids@.len() >= 1,
            li == (**lset).ids@[0]@, ps == (**parts)@, os == (**offs)@, ks == (**pk)@,
            pkeys_wf(ks, npk),
            forall|x: int| 0 <= x < li.len() ==> #[trigger] li[x] == NULL_ID || (li[x] as int) < npk,
            pset_ok(ps, all, np),
            offs_ok(ps, os, np),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].pk)@ == ks && (*tasks@[q].lset).ids@[0]@ == li && (*tasks@[q].parts)@ == ps && (*tasks@[q].offs)@ == os
                &&& tasks@[q].np == np && tasks@[q].all@ == all
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, n as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, n as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, n as int);
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let task = LDenseTask {
            pk: pk.clone(), npk: Ghost(npk), lset: lset.clone(), parts: parts.clone(), offs: offs.clone(), np, all: Ghost(all),
            lo, hi, buf: vec![0u64; hi - lo],
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<Vec<u64>> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<Vec<u64>> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut res: Vec<u64> = Vec::with_capacity(n);
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= n,
            n == li.len(),
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].pk)@ == ks && (*ts[j].lset).ids@[0]@ == li && (*ts[j].parts)@ == ps && (*ts[j].offs)@ == os
                &&& ts[j].np == np && ts[j].all@ == all
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, n as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, n as int)
            },
            0 <= chunk_lo(q as int, size as int, nt as int, n as int) <= n,
            ldense(ps, os, np, all, ks, li, 0, chunk_lo(q as int, size as int, nt as int, n as int), res@),
        decreases nt - q,
    {
        let o = &outs[q];
        let ghost r0 = res@;
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, n as int);
        }
        let ol = o.len();
        extend_u64(&mut res, o, ol);
        proof {
            let a = chunk_lo(q as int, size as int, nt as int, n as int);
            let b = chunk_lo(q + 1, size as int, nt as int, n as int);
            assert forall|k: int| 0 <= k < b implies dense_ok(ps, os, np, all, pcode(ks, li[0 + k]), #[trigger] res@[k]) by {
                if k < a {
                    assert(res@[k] == r0[k]);
                } else {
                    assert(res@[k] == o@[k - a]);
                    assert(dense_ok(ps, os, np, all, pcode(ks, li[a + (k - a)]), o@[k - a]));
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some(res)
}

/// The dense ids of every build row, in order (`None`: a worker failed).
pub fn right_dense(bk: &Arc<Vec<BKey>>, Ghost(pk): Ghost<Seq<PKey>>, Ghost(npk): Ghost<int>, nr: usize, parts: &Arc<Vec<PartSet>>,
    offs: &Arc<Vec<u64>>, np: u64, Ghost(all): Ghost<Seq<u64>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<Vec<u64>>)
    requires
        pkeys_wf(pk, npk),
        bkeys_wf((**bk)@, nr as int),
        keys_agree(pk, (**bk)@),
        pset_ok((**parts)@, all, np),
        offs_ok((**parts)@, (**offs)@, np),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(v) ==> rdense((**parts)@, (**offs)@, np, all, (**bk)@, 0, nr as int, v@),
{
    let ghost ps = (**parts)@;
    let ghost os = (**offs)@;
    let ghost bks = (**bk)@;
    let n = nr;
    let (nt, size) = chunking(n, workers);
    let mut tasks: Vec<RDenseTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= n,
            n == nr,
            ps == (**parts)@, os == (**offs)@, bks == (**bk)@,
            pkeys_wf(pk, npk),
            bkeys_wf(bks, nr as int),
            keys_agree(pk, bks),
            pset_ok(ps, all, np),
            offs_ok(ps, os, np),
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].bk)@ == bks && (*tasks@[q].parts)@ == ps && (*tasks@[q].offs)@ == os
                &&& tasks@[q].np == np && tasks@[q].all@ == all
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, n as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, n as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, n as int);
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let task = RDenseTask {
            bk: bk.clone(), pk: Ghost(pk), npk: Ghost(npk), nr, parts: parts.clone(), offs: offs.clone(), np, all: Ghost(all),
            lo, hi, buf: vec![0u64; hi - lo],
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<Vec<u64>> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<Vec<u64>> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut res: Vec<u64> = Vec::with_capacity(n);
    proof {
        assert(0 * size == 0) by (nonlinear_arith);
        assert(chunk_lo(0, size as int, nt as int, n as int) == 0);
    }
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            size * nt <= n,
            outs@.len() == nt,
            ts.len() == nt,
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(outs@[j])
                &&& (*ts[j].bk)@ == bks && (*ts[j].parts)@ == ps && (*ts[j].offs)@ == os
                &&& ts[j].np == np && ts[j].all@ == all
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, n as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, n as int)
            },
            0 <= chunk_lo(q as int, size as int, nt as int, n as int) <= n,
            rdense(ps, os, np, all, bks, 0, chunk_lo(q as int, size as int, nt as int, n as int), res@),
        decreases nt - q,
    {
        let o = &outs[q];
        let ghost r0 = res@;
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            lemma_cbnd(q as int, size as int, nt as int, n as int);
        }
        let ol = o.len();
        extend_u64(&mut res, o, ol);
        proof {
            let a = chunk_lo(q as int, size as int, nt as int, n as int);
            let b = chunk_lo(q + 1, size as int, nt as int, n as int);
            assert forall|k: int| 0 <= k < b implies dense_ok(ps, os, np, all, bcode(bks, 0 + k), #[trigger] res@[k]) by {
                if k < a {
                    assert(res@[k] == r0[k]);
                } else {
                    assert(res@[k] == o@[k - a]);
                    assert(dense_ok(ps, os, np, all, bcode(bks, a + (k - a)), o@[k - a]));
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert(chunk_lo(nt as int, size as int, nt as int, n as int) == n);
    }
    Some(res)
}

pub fn extend_u64(v: &mut Vec<u64>, buf: &Vec<u64>, k: usize)
    requires k <= buf@.len(),
    ensures final(v)@ == old(v)@ + buf@.subrange(0, k as int),
{
    let chunk = vstd::slice::slice_subrange(buf.as_slice(), 0, k);
    let ghost before = v@;
    v.extend_from_slice(chunk);
    proof {
        assert forall|j: int| 0 <= j < chunk@.len() implies #[trigger] v@[before.len() + j] == chunk@[j] by {
            assert(vstd::pervasive::cloned::<u64>(chunk@[j], v@[before.len() + j]));
        }
        assert(v@ =~= before + chunk@);
    }
}

} // verus!
