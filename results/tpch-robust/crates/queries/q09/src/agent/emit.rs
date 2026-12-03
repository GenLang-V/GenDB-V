//! The output of the sparse group tables (`sparse`) in parallel, without a serial pass over all slots.
//!
//! 1. Bounds `bnd[0] = 0 <= bnd[1] <= .. <= bnd[t] = u64::MAX` from quantiles of a sample of the slots' sort keys
//!    `rank(group) * w + (w - 1 - year offset)`, where `rank` is the name rank of the group (`scan2::group_order`).
//! 2. `BucketTask` (one per residue table): each slot with a qualifying row, with its sort key and amount, into the
//!    bucket of the range its key lies in.
//! 3. `EmitTask` q: bucket q of every residue table, ordered by the key (two counting passes, else a merge sort), as
//!    entries; checks that adjacent entries are in output order (`answer::entry_lt`) and writes its rows as column
//!    chunks.
//! 4. The calling thread checks each chunk's flag and the order at each chunk boundary, and appends the chunks.
//! The ranks, the bounds and the buckets decide only the speed: every slot lies in some bucket, and the order is
//! checked on the names. When a check fails (correct ranks never fail one) the caller takes the serial path.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::results::*;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::entries::*;
use crate::agent::nations::*;
use crate::agent::scan2::*;
use crate::agent::sorting::*;
use crate::agent::sparse::*;
use crate::agent::common::hindex::run_tasks;

verus! {

/// The (nation group, year) of slot `k`.
pub open spec fn kent(greps: Seq<usize>, ylo: int, w: int, k: int) -> (int, int) {
    (greps[k / w] as int, ylo + k % w)
}

/// Each entry is a group's first row with qualifying rows in its year, and their amount.
pub open spec fn eok(es: Seq<Entry>, sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    forall|i: int| 0 <= i < es.len() ==> 0 <= (#[trigger] es[i]).a < n_n(sv) && nrep(sv, es[i].a as int) == es[i].a
        && tsum(sv, ps, es[i].a as int, es[i].y as int, 0, 0, n) > 0
        && es[i].sum as int == tsum(sv, ps, es[i].a as int, es[i].y as int, 1, 0, n)
}

/// Some entry has key `k`.
pub open spec fn has_ent(es: Seq<Entry>, k: (int, int)) -> bool {
    exists|x: int| 0 <= x < es.len() && #[trigger] ekey(es[x]) == k
}

/// Slot `k` with a qualifying row, and its amount, over rows `0..n`.
pub open spec fn slot_ok(k: u64, a: i128, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    &&& k < greps.len() * w
    &&& a as int == ssum(sv, ps, greps, ylo, w, k as int, 1, 0, n)
    &&& ssum(sv, ps, greps, ylo, w, k as int, 0, 0, n) > 0
}

/// Slot `k` is in some bucket.
pub open spec fn in_bk(kk: Seq<Vec<u64>>, k: u64) -> bool {
    exists|q: int, j: int| 0 <= q < kk.len() && 0 <= j < kk[q]@.len() && #[trigger] kk[q]@[j] == k
}

/// The buckets of one residue table: `t` buckets of slots (sort keys `sk`, slots `kk`, amounts `ac`), each slot with
/// a qualifying row, every slot of the table with a qualifying row in some bucket.
pub struct BOut {
    pub sk: Vec<Vec<u64>>,
    pub kk: Vec<Vec<u64>>,
    pub ac: Vec<Vec<i128>>,
}

pub open spec fn bout_ok(b: BOut, tab: STab, t: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    &&& b.sk@.len() == t && b.kk@.len() == t && b.ac@.len() == t
    &&& forall|q: int| 0 <= q < t ==> (#[trigger] b.kk@[q])@.len() == b.ac@[q]@.len() && b.sk@[q]@.len() == b.kk@[q]@.len()
    &&& forall|q: int, j: int| 0 <= q < t && 0 <= j < b.kk@[q]@.len() ==>
        slot_ok(#[trigger] b.kk@[q]@[j], b.ac@[q]@[j], greps, ylo, w, sv, ps, n)
    &&& forall|i: int| 0 <= i < tab.keys@.len() && #[trigger] tab.cnt@[i] > 0 ==> in_bk(b.kk@, tab.keys@[i])
}

/// Rows `0..m` of a column chunk: well formed from offset 0, row `i` the row of entry `es[i]`.
pub open spec fn chunk_ok(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, es: Seq<Entry>,
    sv: StoresView, ps: Seq<Literal>) -> bool
{
    &&& offs.len() == es.len() + 1 && ys.len() == es.len() && sums.len() == es.len()
    &&& offs[0] == 0 && offs[es.len() as int] == bytes.len()
    &&& forall|i: int| 0 <= i < es.len() ==> #[trigger] offs[i] <= offs[i + 1] && offs[i + 1] <= bytes.len()
    &&& forall|i: int| 0 <= i < es.len() ==> #[trigger] col_row(offs, bytes, ys, sums, i, entry_row(sv, ps, ekey(es[i])))
}

// ------------------------------------------------------------------------------------------------ the buckets

/// The sort key of slot `k`: the name rank of its group, then its year descending (0 for a rank out of range).
fn skey(k: u64, rank: &Vec<usize>, w: usize) -> u64
    requires w >= 1,
{
    let g = k / (w as u64);
    let yi = k % (w as u64);
    let r: u64 = if g < rank.len() as u64 { rank[g as usize] as u64 } else { 0 };
    if r < 0x4000_0000 && w <= 0x100_0000 && yi < w as u64 {
        proof { assert(r * (w as u64) <= 0x4000_0000 * 0x100_0000) by (nonlinear_arith) requires r < 0x4000_0000, w <= 0x100_0000; }
        r * (w as u64) + (w as u64 - 1 - yi)
    } else {
        0
    }
}

/// The range of the bounds that key `s` lies in (the last range for keys at or above its start).
fn bucket_of_key(bnd: &Vec<u64>, t: usize, s: u64) -> (q: usize)
    requires t >= 1,
    ensures q < t,
{
    // the largest q < t with bnd[q] <= s, by halving
    let mut lo: usize = 0;
    let mut hi: usize = t;
    while hi - lo > 1
        invariant lo < hi <= t,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if mid < bnd.len() && bnd[mid] <= s { lo = mid; } else { hi = mid; }
    }
    lo
}

pub struct BucketTask {
    pub ts: Arc<Vec<STab>>,
    pub p: usize,
    pub np: usize,
    pub rank: Arc<Vec<usize>>,
    pub bnd: Arc<Vec<u64>>,
    pub t: usize,
    pub w: usize,
    pub greps: Ghost<Seq<usize>>,
    pub ylo: Ghost<int>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for BucketTask {
    type Output = BOut;

    open spec fn pre(&self) -> bool {
        &&& self.p < self.np && self.ts@.len() == self.np && 1 <= self.t <= MAX_CHUNKS && self.w >= 1
        &&& stab_ok(self.ts@[self.p as int], self.np as int, self.p as int, self.greps@, self.ylo@, self.w as int, self.sv@, self.ps@,
            0, n_l(self.sv@))
    }

    open spec fn post(&self, out: BOut) -> bool {
        bout_ok(out, self.ts@[self.p as int], self.t as int, self.greps@, self.ylo@, self.w as int, self.sv@, self.ps@, n_l(self.sv@))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: BOut) {
        let ghost greps = self.greps@;
        let ghost ylo = self.ylo@;
        let ghost sv = self.sv@;
        let ghost ps = self.ps@;
        let ghost n = n_l(sv);
        let ghost wi = self.w as int;
        let tab: &STab = &self.ts[self.p];
        let rank: &Vec<usize> = &*self.rank;
        let bnd: &Vec<u64> = &*self.bnd;
        let (t, w) = (self.t, self.w);
        let mut sk: Vec<Vec<u64>> = Vec::new();
        let mut kk: Vec<Vec<u64>> = Vec::new();
        let mut ac: Vec<Vec<i128>> = Vec::new();
        let mut q: usize = 0;
        while q < t
            invariant
                q <= t, sk@.len() == q, kk@.len() == q, ac@.len() == q,
                forall|x: int| 0 <= x < q ==> (#[trigger] kk@[x])@.len() == 0 && ac@[x]@.len() == 0 && sk@[x]@.len() == 0,
            decreases t - q,
        {
            sk.push(Vec::new());
            kk.push(Vec::new());
            ac.push(Vec::new());
            q = q + 1;
        }
        let nk = tab.keys.len();
        let mut i: usize = 0;
        while i < nk
            invariant
                i <= nk, nk == tab.keys@.len(), *tab == self.ts@[self.p as int], t == self.t, w == self.w, wi == w, w >= 1, t >= 1,
                greps == self.greps@, ylo == self.ylo@, sv == self.sv@, ps == self.ps@, n == n_l(sv),
                stab_ok(*tab, self.np as int, self.p as int, greps, ylo, wi, sv, ps, 0, n),
                sk@.len() == t && kk@.len() == t && ac@.len() == t,
                forall|x: int| 0 <= x < t ==> (#[trigger] kk@[x])@.len() == ac@[x]@.len() && sk@[x]@.len() == kk@[x]@.len(),
                forall|x: int, j: int| 0 <= x < t && 0 <= j < kk@[x]@.len() ==>
                    slot_ok(#[trigger] kk@[x]@[j], ac@[x]@[j], greps, ylo, wi, sv, ps, n),
                forall|i2: int| 0 <= i2 < i && #[trigger] tab.cnt@[i2] > 0 ==> in_bk(kk@, tab.keys@[i2]),
            decreases nk - i,
        {
            if tab.cnt[i] > 0 {
                let k = tab.keys[i];
                let a = tab.acc[i];
                proof {
                    assert(tab.acc@[i as int] as int == ssum(sv, ps, greps, ylo, wi, k as int, 1, 0, n));
                    assert(slot_ok(k, a, greps, ylo, wi, sv, ps, n));
                }
                let s = skey(k, rank, w);
                let b = bucket_of_key(bnd, t, s);
                let ghost kk0 = kk@;
                let ghost ac0 = ac@;
                let ghost sk0 = sk@;
                sk[b].push(s);
                kk[b].push(k);
                ac[b].push(a);
                proof {
                    assert forall|x: int| 0 <= x < t implies (#[trigger] kk@[x])@.len() == ac@[x]@.len() && sk@[x]@.len() == kk@[x]@.len() by {
                        if x != b { assert(kk@[x] == kk0[x] && ac@[x] == ac0[x] && sk@[x] == sk0[x]); }
                    }
                    assert forall|x: int, j: int| 0 <= x < t && 0 <= j < kk@[x]@.len() implies
                        slot_ok(#[trigger] kk@[x]@[j], ac@[x]@[j], greps, ylo, wi, sv, ps, n) by {
                        if x != b {
                            assert(kk@[x] == kk0[x] && ac@[x] == ac0[x]);
                        } else if j < kk0[x]@.len() {
                            assert(kk@[x]@[j] == kk0[x]@[j] && ac@[x]@[j] == ac0[x]@[j]);
                        } else {
                            assert(kk@[x]@[j] == k && ac@[x]@[j] == a);
                        }
                    }
                    assert forall|i2: int| 0 <= i2 < i + 1 && #[trigger] tab.cnt@[i2] > 0 implies in_bk(kk@, tab.keys@[i2]) by {
                        if i2 < i {
                            assert(in_bk(kk0, tab.keys@[i2]));
                            let (x, j) = choose|x: int, j: int| 0 <= x < kk0.len() && 0 <= j < kk0[x]@.len() && #[trigger] kk0[x]@[j] == tab.keys@[i2];
                            if x != b { assert(kk@[x] == kk0[x]); } else { assert(kk@[x]@[j] == kk0[x]@[j]); }
                            assert(kk@[x]@[j] == tab.keys@[i2]);
                        } else {
                            let j = kk0[b as int]@.len() as int;
                            assert(kk@[b as int]@[j] == k);
                        }
                    }
                }
            }
            i = i + 1;
        }
        BOut { sk, kk, ac }
    }
}

/// The most chunks of one call.
pub const MAX_CHUNKS: usize = 256;

/// `bnd` cuts `0..u64::MAX` into consecutive ranges.
pub open spec fn bnd_ok(bnd: Seq<u64>, t: int) -> bool {
    &&& t >= 1 && bnd.len() == t + 1 && bnd[0] == 0 && bnd[t] == u64::MAX
    &&& forall|q: int| 0 <= q < t ==> #[trigger] bnd[q] <= bnd[q + 1]
}

/// `t` ranges from quantiles of a sample of the sort keys (every `stride`-th slot of each table): about equal entry
/// counts per range for any distribution of the keys.
fn key_bounds(ts: &Vec<STab>, rank: &Vec<usize>, w: usize, t: usize) -> (bnd: Vec<u64>)
    requires t >= 1, t <= MAX_CHUNKS, w >= 1,
    ensures bnd_ok(bnd@, t as int),
{
    let mut nk: u64 = 0;
    let mut p: usize = 0;
    while p < ts.len()
        invariant p <= ts@.len(), nk <= 0x1_0000_0000_0000,
        decreases ts@.len() - p,
    {
        let l = ts[p].keys.len() as u64;
        if l <= 0x1_0000_0000_0000 - nk { nk = nk + l; }
        p = p + 1;
    }
    let want = (t as u64) * 64;
    let st = (nk / want) as usize;
    let stride: usize = if st >= 1 { st } else { 1 };
    let mut samp: Vec<u64> = Vec::new();
    let mut p: usize = 0;
    while p < ts.len()
        invariant p <= ts@.len(), stride >= 1, w >= 1,
        decreases ts@.len() - p,
    {
        let v: &Vec<u64> = &ts[p].keys;
        let mut i: usize = 0;
        while i < v.len()
            invariant stride >= 1, w >= 1,
            decreases v@.len() - i,
        {
            samp.push(skey(v[i], rank, w));
            if i > usize::MAX - stride || i + stride >= v.len() { break; }
            i = i + stride;
        }
        p = p + 1;
    }
    let ns = samp.len();
    let k = ByU64 { k: samp };
    let ord = msort(&k, ns);
    let mut bnd: Vec<u64> = Vec::with_capacity(t + 1);
    bnd.push(0);
    let mut q: usize = 1;
    while q < t
        invariant
            1 <= q <= t, t <= MAX_CHUNKS, bnd@.len() == q, bnd@[0] == 0,
            forall|x: int| 0 <= x < q - 1 ==> #[trigger] bnd@[x] <= bnd@[x + 1],
        decreases t - q,
    {
        let x: usize = if (ns as u64) < 0x1_0000_0000 {
            proof { assert((ns as u64) * (q as u64) <= 0x1_0000_0000 * 256) by (nonlinear_arith) requires (ns as u64) < 0x1_0000_0000, q <= 256; }
            ((ns as u64) * (q as u64) / (t as u64)) as usize
        } else {
            0
        };
        let cand: u64 = if x < ord.len() && ord[x] < k.k.len() { k.k[ord[x]] } else { 0 };
        let prev = bnd[q - 1];
        bnd.push(if cand > prev { cand } else { prev });
        q = q + 1;
    }
    bnd.push(u64::MAX);
    bnd
}

// ------------------------------------------------------------------------------------------------ one chunk

/// Bucket `q` of every residue table: sort keys, slots and amounts.
fn gather(bo: &Vec<BOut>, q: usize, Ghost(t): Ghost<int>, Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(n): Ghost<int>, Ghost(ts): Ghost<Seq<STab>>)
    -> (r: (Vec<u64>, Vec<u64>, Vec<i128>))
    requires
        q < t, bo@.len() == ts.len(),
        forall|p: int| 0 <= p < bo@.len() ==> #[trigger] bout_ok(bo@[p], ts[p], t, greps, ylo, w, sv, ps, n),
    ensures
        r.0@.len() == r.1@.len() && r.2@.len() == r.1@.len(),
        forall|j: int| 0 <= j < r.1@.len() ==> slot_ok(#[trigger] r.1@[j], r.2@[j], greps, ylo, w, sv, ps, n),
        forall|p: int, j: int| 0 <= p < bo@.len() && 0 <= j < bo@[p].kk@[q as int]@.len() ==> r.1@.contains(#[trigger] bo@[p].kk@[q as int]@[j]),
{
    let mut ls: Vec<u64> = Vec::new();
    let mut lk: Vec<u64> = Vec::new();
    let mut la: Vec<i128> = Vec::new();
    let mut p: usize = 0;
    while p < bo.len()
        invariant
            p <= bo@.len(), q < t, bo@.len() == ts.len(), ls@.len() == lk@.len() && la@.len() == lk@.len(),
            forall|x: int| 0 <= x < bo@.len() ==> #[trigger] bout_ok(bo@[x], ts[x], t, greps, ylo, w, sv, ps, n),
            forall|j: int| 0 <= j < lk@.len() ==> slot_ok(#[trigger] lk@[j], la@[j], greps, ylo, w, sv, ps, n),
            forall|x: int, j: int| 0 <= x < p && 0 <= j < bo@[x].kk@[q as int]@.len() ==> lk@.contains(#[trigger] bo@[x].kk@[q as int]@[j]),
        decreases bo@.len() - p,
    {
        let b: &BOut = &bo[p];
        proof { assert(bout_ok(*b, ts[p as int], t, greps, ylo, w, sv, ps, n)); }
        let vs: &Vec<u64> = &b.sk[q];
        let vk: &Vec<u64> = &b.kk[q];
        let va: &Vec<i128> = &b.ac[q];
        let m = vk.len();
        let base = lk.len();
        let mut j: usize = 0;
        while j < m
            invariant
                j <= m, m == vk@.len(), vs@.len() == m, va@.len() == m, *vk == b.kk@[q as int], *va == b.ac@[q as int],
                p < bo@.len(), *b == bo@[p as int], bout_ok(*b, ts[p as int], t, greps, ylo, w, sv, ps, n), q < t,
                ls@.len() == lk@.len() && la@.len() == lk@.len(), lk@.len() == base + j,
                forall|j2: int| 0 <= j2 < lk@.len() ==> slot_ok(#[trigger] lk@[j2], la@[j2], greps, ylo, w, sv, ps, n),
                forall|x: int, j2: int| 0 <= x < p && 0 <= j2 < bo@[x].kk@[q as int]@.len() ==> lk@.contains(#[trigger] bo@[x].kk@[q as int]@[j2]),
                forall|j2: int| 0 <= j2 < j ==> lk@[base + j2] == #[trigger] vk@[j2],
            decreases m - j,
        {
            let ghost lk0 = lk@;
            let ghost la0 = la@;
            proof { assert(slot_ok(vk@[j as int], va@[j as int], greps, ylo, w, sv, ps, n)); }
            ls.push(vs[j]);
            lk.push(vk[j]);
            la.push(va[j]);
            proof {
                assert forall|j2: int| 0 <= j2 < lk@.len() implies slot_ok(#[trigger] lk@[j2], la@[j2], greps, ylo, w, sv, ps, n) by {
                    if j2 < lk0.len() { assert(lk@[j2] == lk0[j2] && la@[j2] == la0[j2]); }
                }
                assert forall|x: int, j2: int| 0 <= x < p && 0 <= j2 < bo@[x].kk@[q as int]@.len() implies lk@.contains(#[trigger] bo@[x].kk@[q as int]@[j2]) by {
                    assert(lk0.contains(bo@[x].kk@[q as int]@[j2]));
                    let y = choose|y: int| 0 <= y < lk0.len() && lk0[y] == bo@[x].kk@[q as int]@[j2];
                    assert(lk@[y] == lk0[y]);
                }
                assert forall|j2: int| 0 <= j2 < j + 1 implies lk@[base + j2] == #[trigger] vk@[j2] by {
                    if j2 < j { assert(lk@[base + j2] == lk0[base + j2]); }
                }
            }
            j = j + 1;
        }
        proof {
            assert forall|x: int, j2: int| 0 <= x < p + 1 && 0 <= j2 < bo@[x].kk@[q as int]@.len() implies lk@.contains(#[trigger] bo@[x].kk@[q as int]@[j2]) by {
                if x == p { assert(lk@[base + j2] == vk@[j2]); }
            }
        }
        p = p + 1;
    }
    (ls, lk, la)
}

/// The positions `0..m` ordered by the sort keys `ls` (name rank `s / w`, then `s % w`): two counting passes when
/// both ranges are small for the count, else a merge sort; the identity when the result is not a permutation (never).
fn chunk_order(ls: Vec<u64>, w: usize) -> (ord: Vec<usize>)
    requires w >= 1,
    ensures perm_of(ord@, ls@.len() as int),
{
    let m = ls.len();
    let mut smin: u64 = u64::MAX;
    let mut smax: u64 = 0;
    let mut i: usize = 0;
    while i < m
        invariant i <= m, m == ls@.len(),
        decreases m - i,
    {
        let s = ls[i];
        if s < smin { smin = s; }
        if s > smax { smax = s; }
        i = i + 1;
    }
    let wu = w as u64;
    let rlo = if m > 0 { smin / wu } else { 0 };
    let rhi = smax / wu;
    let n1u = if rhi >= rlo && rhi - rlo < u64::MAX { rhi - rlo + 1 } else { 1 };
    let n1 = n1u as usize;
    let lim = if (m as u64) < 0x1_0000_0000_0000 { 4 * (m as u64) + 0x1_0000 } else { 0 };
    let ord = if n1u <= lim && wu <= lim && n1 < usize::MAX && w < usize::MAX {
        let mut k1: Vec<usize> = Vec::with_capacity(m);
        let mut k2: Vec<usize> = Vec::with_capacity(m);
        let mut i: usize = 0;
        while i < m
            invariant i <= m, m == ls@.len(), k1@.len() == i, k2@.len() == i, wu >= 1,
            decreases m - i,
        {
            let s = ls[i];
            let r = s / wu;
            k1.push(if r >= rlo { (r - rlo) as usize } else { 0 });
            k2.push((s % wu) as usize);
            i = i + 1;
        }
        radix2(&k1, n1, &k2, w, m)
    } else {
        let k = ByU64 { k: ls };
        msort(&k, m)
    };
    if is_perm(&ord, m) { ord } else { ident(m) }
}

/// The entries of the slots `lk` (amounts `la`) in the order `ord`.
fn chunk_entries(lk: &Vec<u64>, la: &Vec<i128>, ord: &Vec<usize>, greps: &Vec<usize>, ylo: i64, w: usize,
    Ghost(c): Ghost<Cols>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (es: Vec<Entry>)
    requires
        cols_ok(c, sv), lk@.len() == la@.len(), perm_of(ord@, lk@.len() as int),
        forall|j: int| 0 <= j < lk@.len() ==> slot_ok(#[trigger] lk@[j], la@[j], greps@, ylo as int, w as int, sv, ps, n_l(sv)),
        forall|g: int| 0 <= g < greps@.len() ==> #[trigger] greps@[g] < c.nn && nrep(sv, greps@[g] as int) == greps@[g],
        -0x1_0000_0000 < ylo < 0x1_0000_0000, 1 <= w <= 0x100_0000,
    ensures
        es@.len() == lk@.len(), eok(es@, sv, ps, n_l(sv)),
        forall|j: int| 0 <= j < lk@.len() ==> #[trigger] has_ent(es@, kent(greps@, ylo as int, w as int, lk@[j] as int)),
{
    let ghost n = n_l(sv);
    let ghost wi = w as int;
    let ng = greps.len();
    let m = ord.len();
    let mut es: Vec<Entry> = Vec::with_capacity(m);
    let mut x: usize = 0;
    while x < m
        invariant
            x <= m, m == ord@.len(), m == lk@.len(), lk@.len() == la@.len(), perm_of(ord@, m as int), n == n_l(sv), wi == w,
            ng == greps@.len(), cols_ok(c, sv), -0x1_0000_0000 < ylo < 0x1_0000_0000, 1 <= w <= 0x100_0000,
            forall|j: int| 0 <= j < lk@.len() ==> slot_ok(#[trigger] lk@[j], la@[j], greps@, ylo as int, wi, sv, ps, n),
            forall|g: int| 0 <= g < greps@.len() ==> #[trigger] greps@[g] < c.nn && nrep(sv, greps@[g] as int) == greps@[g],
            es@.len() == x, eok(es@, sv, ps, n),
            forall|y: int| 0 <= y < x ==> ekey(#[trigger] es@[y]) == kent(greps@, ylo as int, wi, lk@[ord@[y] as int] as int),
        decreases m - x,
    {
        let j = ord[x];
        let kk = lk[j];
        proof {
            assert(slot_ok(lk@[j as int], la@[j as int], greps@, ylo as int, wi, sv, ps, n));
            assert(kk < ng * w);
            assert(0 <= (kk as int) / wi < ng) by (nonlinear_arith) requires 0 <= kk < ng * wi, wi >= 1;
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(kk as int, wi);
        }
        let g = (kk / w as u64) as usize;
        let yi = (kk % w as u64) as usize;
        let e = Entry { a: greps[g], y: ylo + yi as i64, sum: la[j] };
        let ghost es0 = es@;
        es.push(e);
        proof {
            assert(greps@[g as int] < c.nn && nrep(sv, greps@[g as int] as int) == greps@[g as int]);
            assert forall|y: int| 0 <= y < x + 1 implies ekey(#[trigger] es@[y]) == kent(greps@, ylo as int, wi, lk@[ord@[y] as int] as int) by {
                if y < x { assert(es@[y] == es0[y]); }
            }
            assert forall|y: int| 0 <= y < es@.len() implies 0 <= (#[trigger] es@[y]).a < n_n(sv) && nrep(sv, es@[y].a as int) == es@[y].a
                && tsum(sv, ps, es@[y].a as int, es@[y].y as int, 0, 0, n) > 0
                && es@[y].sum as int == tsum(sv, ps, es@[y].a as int, es@[y].y as int, 1, 0, n) by {
                if y < x { assert(es@[y] == es0[y]); }
            }
        }
        x = x + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < lk@.len() implies #[trigger] has_ent(es@, kent(greps@, ylo as int, wi, lk@[j] as int)) by {
            assert(holds(ord@, m as int, j));
            let y = choose|y: int| 0 <= y < m && #[trigger] ord@[y] == j;
            assert(ekey(es@[y]) == kent(greps@, ylo as int, wi, lk@[ord@[y] as int] as int));
        }
    }
    es
}

/// Whether adjacent entries are in output order.
fn chunk_sorted(c: &Cols, es: &Vec<Entry>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(n): Ghost<int>) -> (r: bool)
    requires cols_ok(*c, sv), eok(es@, sv, ps, n),
    ensures r ==> forall|x: int| 0 < x < es@.len() ==> entry_lt(sv, ekey(#[trigger] es@[x - 1]), ekey(es@[x])),
{
    let m = es.len();
    let mut x: usize = 1;
    while x < m
        invariant
            1 <= x, m == es@.len(), cols_ok(*c, sv), eok(es@, sv, ps, n),
            forall|y: int| 0 < y < x && y < m ==> entry_lt(sv, ekey(#[trigger] es@[y - 1]), ekey(es@[y])),
        decreases m - x,
    {
        if !entry_lt_cols(c, es[x - 1], es[x], Ghost(sv)) {
            return false;
        }
        x = x + 1;
    }
    true
}

/// The rows of the entries as column chunks (offsets from 0).
fn chunk_cols(c: &Cols, es: &Vec<Entry>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(Vec<usize>, Vec<u8>, Vec<i128>, Vec<i128>)>)
    requires cols_ok(*c, sv), eok(es@, sv, ps, n_l(sv)),
    ensures r matches Some((offs, bytes, ys, sums)) ==> chunk_ok(offs@, bytes@, ys@, sums@, es@, sv, ps),
{
    let ghost n = n_l(sv);
    let m = es.len();
    let (mut offs, mut bytes) = text_column();
    let mut ys: Vec<i128> = Vec::with_capacity(m);
    let mut sums: Vec<i128> = Vec::with_capacity(m);
    let mut p: usize = 0;
    while p < m
        invariant
            p <= m, m == es@.len(), eok(es@, sv, ps, n), cols_ok(*c, sv), n == n_l(sv),
            offs@.len() == p + 1, offs@[0] == 0, offs@[p as int] == bytes@.len(), ys@.len() == p, sums@.len() == p,
            forall|i: int| 0 <= i < p ==> #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len(),
            forall|i: int| 0 <= i < p ==> #[trigger] col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ekey(es@[i]))),
        decreases m - p,
    {
        let e = es[p];
        let (ns, ne) = nation_name(c, e.a, Ghost(sv));
        let bl = bytes.len();
        let nl = ne - ns;
        if bl >= usize::MAX / 2 || nl >= usize::MAX / 2 {
            return None;
        }
        let ghost o0 = offs@;
        let ghost b0 = bytes@;
        let ghost y0 = ys@;
        let ghost s0 = sums@;
        push_range(&mut offs, &mut bytes, c.nbytes, ns, ne);
        ys.push(e.y as i128);
        sums.push(e.sum);
        proof {
            let k = ekey(e);
            assert(bytes@.subrange(o0[p as int] as int, offs@[p + 1] as int) =~= nname(sv, e.a as int));
            assert(offs@[0] == o0[0]);
            assert forall|i: int| 0 <= i < p + 1 implies #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len() by {
                if i < p { assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1]); }
            }
            assert forall|i: int| 0 <= i < p + 1 implies #[trigger] col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ekey(es@[i]))) by {
                if i < p {
                    assert(col_row(o0, b0, y0, s0, i, entry_row(sv, ps, ekey(es@[i]))));
                    assert(offs@[i] == o0[i] && offs@[i + 1] == o0[i + 1] && ys@[i] == y0[i] && sums@[i] == s0[i]);
                    assert(bytes@.subrange(offs@[i] as int, offs@[i + 1] as int) =~= b0.subrange(o0[i] as int, o0[i + 1] as int));
                } else {
                    assert(es@[i] == e);
                    assert(entry_row(sv, ps, k)[0] == Val::Text(nname(sv, e.a as int)));
                }
            }
        }
        p = p + 1;
    }
    Some((offs, bytes, ys, sums))
}


pub struct EmitTask {
    pub c: Cols,
    pub bo: Arc<Vec<BOut>>,
    pub q: usize,
    pub t: usize,
    pub greps: Arc<Vec<usize>>,
    pub ylo: i64,
    pub w: usize,
    pub ts: Ghost<Seq<STab>>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// A chunk: its entries, whether they are in order, and its rows as column chunks.
pub struct EOut {
    pub es: Vec<Entry>,
    pub ok: bool,
    pub offs: Vec<usize>,
    pub bytes: Vec<u8>,
    pub ys: Vec<i128>,
    pub sums: Vec<i128>,
}

/// The chunk of bucket `q`: its entries, one for each slot of the bucket in every table, in order when `ok`.
pub open spec fn eout_ok(o: EOut, bo: Seq<BOut>, q: int, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& eok(o.es@, sv, ps, n_l(sv))
    &&& forall|p: int, j: int| 0 <= p < bo.len() && 0 <= j < bo[p].kk@[q]@.len() ==>
        has_ent(o.es@, kent(greps, ylo, w, #[trigger] bo[p].kk@[q]@[j] as int))
    &&& o.ok ==> (forall|x: int| 0 < x < o.es@.len() ==> entry_lt(sv, ekey(#[trigger] o.es@[x - 1]), ekey(o.es@[x])))
        && chunk_ok(o.offs@, o.bytes@, o.ys@, o.sums@, o.es@, sv, ps)
}

/// The groups and the years as the entries need them.
pub open spec fn grp_ok(c: Cols, greps: Seq<usize>, ylo: int, w: int, sv: StoresView) -> bool {
    &&& cols_ok(c, sv)
    &&& forall|g: int| 0 <= g < greps.len() ==> #[trigger] greps[g] < c.nn && nrep(sv, greps[g] as int) == greps[g]
    &&& -0x1_0000_0000 < ylo < 0x1_0000_0000 && 1 <= w <= 0x100_0000
}

impl WorkerTask for EmitTask {
    type Output = EOut;

    open spec fn pre(&self) -> bool {
        &&& grp_ok(self.c, self.greps@, self.ylo as int, self.w as int, self.sv@)
        &&& self.q < self.t && self.bo@.len() == self.ts@.len()
        &&& forall|p: int| 0 <= p < self.bo@.len() ==> #[trigger] bout_ok(self.bo@[p], self.ts@[p], self.t as int, self.greps@,
            self.ylo as int, self.w as int, self.sv@, self.ps@, n_l(self.sv@))
    }

    open spec fn post(&self, out: EOut) -> bool {
        eout_ok(out, self.bo@, self.q as int, self.greps@, self.ylo as int, self.w as int, self.sv@, self.ps@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.q as u64, self.q as u64)
    }

    fn run(self) -> (out: EOut) {
        let EmitTask { c, bo, q, t, greps, ylo, w, ts: tsg, sv: svg, ps: psg } = self;
        let ghost sv = svg@;
        let ghost ps = psg@;
        let ghost n = n_l(sv);
        let ghost tsv = tsg@;
        let bor: &Vec<BOut> = &*bo;
        let gr: &Vec<usize> = &*greps;
        let (ls, lk, la) = gather(bor, q, Ghost(t as int), Ghost(gr@), Ghost(ylo as int), Ghost(w as int), Ghost(sv), Ghost(ps), Ghost(n),
            Ghost(tsv));
        let ord = chunk_order(ls, w);
        let es = chunk_entries(&lk, &la, &ord, gr, ylo, w, Ghost(c), Ghost(sv), Ghost(ps));
        proof {
            assert forall|p: int, j: int| 0 <= p < bor@.len() && 0 <= j < bor@[p].kk@[q as int]@.len() implies
                has_ent(es@, kent(gr@, ylo as int, w as int, #[trigger] bor@[p].kk@[q as int]@[j] as int)) by {
                assert(lk@.contains(bor@[p].kk@[q as int]@[j]));
                let y = choose|y: int| 0 <= y < lk@.len() && lk@[y] == bor@[p].kk@[q as int]@[j];
                assert(has_ent(es@, kent(gr@, ylo as int, w as int, lk@[y] as int)));
            }
        }
        let sorted = chunk_sorted(&c, &es, Ghost(sv), Ghost(ps), Ghost(n));
        if !sorted {
            return EOut { es, ok: false, offs: Vec::new(), bytes: Vec::new(), ys: Vec::new(), sums: Vec::new() };
        }
        match chunk_cols(&c, &es, Ghost(sv), Ghost(ps)) {
            Some((offs, bytes, ys, sums)) => EOut { es, ok: true, offs, bytes, ys, sums },
            None => EOut { es, ok: false, offs: Vec::new(), bytes: Vec::new(), ys: Vec::new(), sums: Vec::new() },
        }
    }
}

// ------------------------------------------------------------------------------------------------ the answer

/// The rows so far: valid groups with rows, adjacent pairs in order.
pub open spec fn ent_ok(sv: StoresView, ps: Seq<Literal>, n: int, ent: Seq<(int, int)>) -> bool {
    &&& forall|i: int| 0 <= i < ent.len() ==> 0 <= (#[trigger] ent[i]).0 < n_n(sv) && nrep(sv, ent[i].0) == ent[i].0
        && tsum(sv, ps, ent[i].0, ent[i].1, 0, 0, n) > 0
    &&& forall|x: int| 0 < x < ent.len() ==> entry_lt(sv, #[trigger] ent[x - 1], ent[x])
}

/// The columns so far hold the rows of `ent`.
pub open spec fn acc_ok(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, ent: Seq<(int, int)>,
    sv: StoresView, ps: Seq<Literal>) -> bool
{
    &&& offs.len() == ent.len() + 1 && offs[ent.len() as int] == bytes.len() && ys.len() == ent.len() && sums.len() == ent.len()
    &&& forall|i: int| 0 <= i < ent.len() ==> #[trigger] offs[i] <= offs[i + 1] && offs[i + 1] <= bytes.len()
    &&& forall|i: int| 0 <= i < ent.len() ==> #[trigger] col_row(offs, bytes, ys, sums, i, entry_row(sv, ps, ent[i]))
}

/// A checked chunk after the rows so far.
proof fn lemma_ent_step(sv: StoresView, ps: Seq<Literal>, n: int, ent0: Seq<(int, int)>, es: Seq<Entry>, last: Entry)
    requires
        ent_ok(sv, ps, n, ent0), eok(es, sv, ps, n), es.len() > 0,
        forall|x: int| 0 < x < es.len() ==> entry_lt(sv, ekey(#[trigger] es[x - 1]), ekey(es[x])),
        ent0.len() > 0 ==> ent0[ent0.len() - 1] == ekey(last) && entry_lt(sv, ekey(last), ekey(es[0])),
    ensures
        ent_ok(sv, ps, n, ent0 + es.map_values(|e: Entry| ekey(e))),
{
    let ent = ent0 + es.map_values(|e: Entry| ekey(e));
    let r0 = ent0.len() as int;
    assert forall|i: int| 0 <= i < ent.len() implies 0 <= (#[trigger] ent[i]).0 < n_n(sv) && nrep(sv, ent[i].0) == ent[i].0
        && tsum(sv, ps, ent[i].0, ent[i].1, 0, 0, n) > 0 by {
        if i < r0 { assert(ent[i] == ent0[i]); } else { assert(ent[i] == ekey(es[i - r0])); }
    }
    assert forall|x: int| 0 < x < ent.len() implies entry_lt(sv, #[trigger] ent[x - 1], ent[x]) by {
        if x < r0 {
            assert(ent[x - 1] == ent0[x - 1] && ent[x] == ent0[x]);
            assert(entry_lt(sv, ent0[x - 1], ent0[x]));
        } else if x == r0 {
            assert(ent[x - 1] == ekey(last) && ent[x] == ekey(es[0]));
        } else {
            let k = x - r0;
            assert(0 < k < es.len());
            assert(entry_lt(sv, ekey(es[k - 1]), ekey(es[k])));
            assert(ent[x - 1] == ekey(es[k - 1]) && ent[x] == ekey(es[k]));
        }
    }
}

/// A row of the columns before an append.
proof fn lemma_old_row(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, offs0: Seq<usize>, bytes0: Seq<u8>,
    ys0: Seq<i128>, sums0: Seq<i128>, obv: Seq<u8>, oyv: Seq<i128>, osv: Seq<i128>, i: int, row: Row)
    requires
        col_row(offs0, bytes0, ys0, sums0, i, row), 0 <= i < ys0.len(), i < sums0.len(),
        offs[i] == offs0[i], offs[i + 1] == offs0[i + 1], offs0[i] <= offs0[i + 1] <= bytes0.len(),
        bytes == bytes0 + obv, ys == ys0 + oyv, sums == sums0 + osv,
    ensures col_row(offs, bytes, ys, sums, i, row),
{
    assert(bytes.subrange(offs[i] as int, offs[i + 1] as int) =~= bytes0.subrange(offs0[i] as int, offs0[i + 1] as int));
    assert(ys[i] == ys0[i] && sums[i] == sums0[i]);
}

/// A row of an appended chunk.
proof fn lemma_new_row(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, bytes0: Seq<u8>,
    ys0: Seq<i128>, sums0: Seq<i128>, oo: Seq<usize>, obv: Seq<u8>, oyv: Seq<i128>, osv: Seq<i128>, base: int, i: int, jj: int, row: Row)
    requires
        col_row(oo, obv, oyv, osv, jj, row), 0 <= jj < oyv.len(), jj < osv.len(), i == ys0.len() + jj, i == sums0.len() + jj,
        offs[i] == base + oo[jj], offs[i + 1] == base + oo[jj + 1], oo[jj] <= oo[jj + 1] <= obv.len(), base == bytes0.len(),
        bytes == bytes0 + obv, ys == ys0 + oyv, sums == sums0 + osv,
    ensures col_row(offs, bytes, ys, sums, i, row),
{
    assert(bytes.subrange(offs[i] as int, offs[i + 1] as int) =~= obv.subrange(oo[jj] as int, oo[jj + 1] as int));
    assert(ys[i] == oyv[jj] && sums[i] == osv[jj]);
}

/// The columns after an append hold the rows of `ent` and then those of the chunk.
proof fn lemma_append_final(offs: Seq<usize>, bytes: Seq<u8>, ys: Seq<i128>, sums: Seq<i128>, offs0: Seq<usize>, bytes0: Seq<u8>,
    ys0: Seq<i128>, sums0: Seq<i128>, oo: Seq<usize>, obv: Seq<u8>, oyv: Seq<i128>, osv: Seq<i128>, ent: Seq<(int, int)>,
    es: Seq<Entry>, base: int, sv: StoresView, ps: Seq<Literal>)
    requires
        acc_ok(offs0, bytes0, ys0, sums0, ent, sv, ps), chunk_ok(oo, obv, oyv, osv, es, sv, ps), base == bytes0.len(),
        bytes == bytes0 + obv, ys == ys0 + oyv, sums == sums0 + osv,
        offs.len() == ent.len() + 1 + es.len(), offs[(ent.len() + es.len()) as int] == base + oo[es.len() as int],
        forall|i: int| 0 <= i < ent.len() + es.len() ==> #[trigger] offs[i] <= offs[i + 1] && offs[i + 1] <= bytes.len(),
        forall|i: int| 0 <= i <= ent.len() ==> #[trigger] offs[i] == offs0[i],
        forall|i: int| 0 <= i < es.len() ==> #[trigger] offs[ent.len() + i + 1] == base + oo[i + 1],
    ensures
        acc_ok(offs, bytes, ys, sums, ent + es.map_values(|e: Entry| ekey(e)), sv, ps),
{
    let r0 = ent.len() as int;
    let mq = es.len() as int;
    let ent2 = ent + es.map_values(|e: Entry| ekey(e));
    assert(ent2.len() == r0 + mq);
    assert forall|i: int| 0 <= i < ent2.len() implies #[trigger] col_row(offs, bytes, ys, sums, i, entry_row(sv, ps, ent2[i])) by {
        if i < r0 {
            assert(col_row(offs0, bytes0, ys0, sums0, i, entry_row(sv, ps, ent[i])));
            assert(offs[i] == offs0[i] && offs[i + 1] == offs0[i + 1]);
            assert(offs0[i] <= offs0[i + 1] <= bytes0.len());
            assert(ent2[i] == ent[i]);
            lemma_old_row(offs, bytes, ys, sums, offs0, bytes0, ys0, sums0, obv, oyv, osv, i, entry_row(sv, ps, ent[i]));
        } else {
            let jj = i - r0;
            assert(col_row(oo, obv, oyv, osv, jj, entry_row(sv, ps, ekey(es[jj]))));
            assert(ent2[i] == ekey(es[jj]));
            if jj == 0 {
                assert(offs[i] == offs0[r0] && offs0[r0] == bytes0.len() && oo[0] == 0);
            } else {
                assert(offs[r0 + (jj - 1) + 1] == base + oo[jj - 1 + 1]);
            }
            assert(offs[i] == base + oo[jj]);
            assert(offs[r0 + jj + 1] == base + oo[jj + 1]);
            assert(oo[jj] <= oo[jj + 1] && oo[jj + 1] <= obv.len());
            lemma_new_row(offs, bytes, ys, sums, bytes0, ys0, sums0, oo, obv, oyv, osv, base, i, jj, entry_row(sv, ps, ekey(es[jj])));
        }
    }
}

/// Appends the column chunk of entries `es` (moving its bytes and values) to the columns of the rows `ent`.
fn append_chunk(offs: &mut Vec<usize>, bytes: &mut Vec<u8>, ys: &mut Vec<i128>, sums: &mut Vec<i128>,
    oo: &Vec<usize>, ob: &mut Vec<u8>, oy: &mut Vec<i128>, osm: &mut Vec<i128>,
    Ghost(ent): Ghost<Seq<(int, int)>>, Ghost(es): Ghost<Seq<Entry>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    requires
        acc_ok(old(offs)@, old(bytes)@, old(ys)@, old(sums)@, ent, sv, ps),
        chunk_ok(oo@, old(ob)@, old(oy)@, old(osm)@, es, sv, ps),
    ensures
        acc_ok(final(offs)@, final(bytes)@, final(ys)@, final(sums)@, ent + es.map_values(|e: Entry| ekey(e)), sv, ps),
{
    let ghost offs0 = offs@;
    let ghost bytes0 = bytes@;
    let ghost ys0 = ys@;
    let ghost sums0 = sums@;
    let ghost obv = ob@;
    let ghost oyv = oy@;
    let ghost osv = osm@;
    let ghost r0 = ent.len() as int;
    let mq = oo.len() - 1;
    let base = bytes.len();
    bytes.append(ob);
    ys.append(oy);
    sums.append(osm);
    let bl = bytes.len();
    proof {
        assert(bytes@ == bytes0 + obv);
        assert(base + obv.len() == bl);
    }
    let mut j: usize = 0;
    while j < mq
        invariant
            j <= mq, mq == es.len(), oo@.len() == mq + 1, chunk_ok(oo@, obv, oyv, osv, es, sv, ps), base == bytes0.len(),
            bytes@ == bytes0 + obv, bl == bytes@.len(), r0 == ent.len(),
            offs@.len() == r0 + 1 + j, offs@[r0 + j] == base + oo@[j as int],
            forall|i: int| 0 <= i < r0 + j ==> #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len(),
            forall|i: int| 0 <= i <= r0 ==> #[trigger] offs@[i] == offs0[i],
            forall|i: int| 0 <= i < j ==> #[trigger] offs@[r0 + i + 1] == base + oo@[i + 1],
            acc_ok(offs0, bytes0, ys0, sums0, ent, sv, ps),
        decreases mq - j,
    {
        let ghost of0 = offs@;
        proof {
            assert(oo@[j as int] <= oo@[j + 1] && oo@[j + 1] <= obv.len());
        }
        let v = oo[j + 1];
        offs.push(base + v);
        proof {
            assert forall|i: int| 0 <= i < r0 + j + 1 implies #[trigger] offs@[i] <= offs@[i + 1] && offs@[i + 1] <= bytes@.len() by {
                if i < r0 + j { assert(offs@[i] == of0[i] && offs@[i + 1] == of0[i + 1]); }
            }
            assert forall|i: int| 0 <= i <= r0 implies #[trigger] offs@[i] == offs0[i] by { assert(offs@[i] == of0[i]); }
            assert forall|i: int| 0 <= i < j + 1 implies #[trigger] offs@[r0 + i + 1] == base + oo@[i + 1] by {
                if i < j { assert(offs@[r0 + i + 1] == of0[r0 + i + 1]); }
            }
        }
        j = j + 1;
    }
    proof {
        assert(ys@ == ys0 + oyv && sums@ == sums0 + osv);
        lemma_append_final(offs@, bytes@, ys@, sums@, offs0, bytes0, ys0, sums0, oo@, obv, oyv, osv, ent, es, base as int, sv, ps);
    }
}

/// Adjacent pairs in order: every pair in order (the groups are first rows).
proof fn lemma_ent_chain(sv: StoresView, ent: Seq<(int, int)>, p: int, q: int)
    requires
        0 <= p < q < ent.len(),
        forall|i: int| 0 <= i < ent.len() ==> 0 <= (#[trigger] ent[i]).0 && nrep(sv, ent[i].0) == ent[i].0,
        forall|x: int| 0 < x < ent.len() ==> entry_lt(sv, #[trigger] ent[x - 1], ent[x]),
    ensures entry_lt(sv, ent[p], ent[q]),
    decreases q - p,
{
    assert(entry_lt(sv, ent[q - 1], ent[q]));
    if q - 1 > p {
        lemma_ent_chain(sv, ent, p, q - 1);
        lemma_entry_order(sv, ent[p], ent[q - 1], ent[q]);
    }
}

/// The answer of the residue tables `ts` of all rows as columns, built in parallel (`None` when a check failed).
pub fn emit_sparse(c: &Cols, ts: Arc<Vec<STab>>, np: usize, greps: &Vec<usize>, rord: &Vec<usize>, ylo: i64, w: usize,
    workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(ResultColumns, Ghost<Seq<(int, int)>>)>, WorkerFailure>)
    requires
        cols_ok(*c, sv), ts@.len() == np, np >= 1, greps_distinct(greps@), 1 <= workers <= MAX_WORKERS,
        forall|p: int| 0 <= p < np ==> #[trigger] stab_ok(ts@[p], np as int, p, greps@, ylo as int, w as int, sv, ps, 0, n_l(sv)),
        forall|g: int| 0 <= g < greps@.len() ==> #[trigger] greps@[g] < c.nn && nrep(sv, greps@[g] as int) == greps@[g],
        -0x1_0000_0000 < ylo < 0x1_0000_0000, 1 <= w <= 0x100_0000, greps@.len() <= 0x1000_0000,
        greps@.len() * w <= 0x1_0000_0000_0000,
    ensures r matches Ok(Some((rc, ent))) ==> answer_ok(sv, ps, ent@, n_l(sv)) && columns_wf(rc)
        && columns_view(rc) == answer_rows(sv, ps, ent@),
{
    let ghost n = n_l(sv);
    let ghost wi = w as int;
    let ghost tv = ts@;
    proof { lemma_abs_bounded(tv, np as int, greps@, ylo as int, wi, sv, ps, n); }
    // the name rank of each group slot
    let ng = greps.len();
    let gord = group_order(c, greps, rord, Ghost(sv));
    let mut rank: Vec<usize> = zeros_usize_e(ng);
    let mut q: usize = 0;
    while q < ng
        invariant q <= ng, rank@.len() == ng, gord@.len() == ng,
        decreases ng - q,
    {
        let g = gord[q];
        if g < ng { rank.set(g, q); }
        q = q + 1;
    }
    // 1. the bounds of the chunks: one per worker, more for many slots (about 64K slots per chunk, cache-sized sorts)
    let mut nk: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant p <= np, np == ts@.len(),
        decreases np - p,
    {
        let l = ts[p].keys.len();
        if l <= usize::MAX - nk { nk = nk + l; }
        p = p + 1;
    }
    let tk = nk / 0x1_0000;
    let t = if tk > workers { if tk < MAX_CHUNKS { tk } else { MAX_CHUNKS } } else { workers };
    let bnd = key_bounds(&*ts, &rank, w, t);
    // 2. the buckets of each residue table
    let rank_a = Arc::new(rank);
    let bnd_a = Arc::new(bnd);
    let mut btasks: Vec<BucketTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == tv.len(), ts@ == tv, w >= 1, wi == w, btasks@.len() == p, 1 <= t <= MAX_CHUNKS, n == n_l(sv),
            forall|x: int| 0 <= x < np ==> #[trigger] stab_ok(tv[x], np as int, x, greps@, ylo as int, wi, sv, ps, 0, n),
            forall|x: int| 0 <= x < p ==> (#[trigger] btasks@[x]).pre() && btasks@[x].ts@ == tv && btasks@[x].p == x
                && btasks@[x].t == t && btasks@[x].w == w && btasks@[x].greps@ == greps@ && btasks@[x].ylo@ == ylo as int
                && btasks@[x].sv@ == sv && btasks@[x].ps@ == ps,
        decreases np - p,
    {
        btasks.push(BucketTask { ts: ts.clone(), p, np, rank: rank_a.clone(), bnd: bnd_a.clone(), t, w, greps: Ghost(greps@),
            ylo: Ghost(ylo as int), sv: Ghost(sv), ps: Ghost(ps) });
        p = p + 1;
    }
    let ghost bv = btasks@;
    let bo = match run_tasks(btasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    proof {
        assert forall|x: int| 0 <= x < np implies #[trigger] bout_ok(bo@[x], tv[x], t as int, greps@, ylo as int, wi, sv, ps, n) by {
            assert(bv[x].post(bo@[x]));
        }
    }
    // 3. the chunks
    let bo_a = Arc::new(bo);
    let gr_a = Arc::new(copy_usizes_e(greps));
    let mut etasks: Vec<EmitTask> = Vec::new();
    let mut q: usize = 0;
    while q < t
        invariant
            q <= t, t <= MAX_CHUNKS, etasks@.len() == q, ts@ == tv, gr_a@ == greps@, wi == w, n == n_l(sv),
            bo_a@.len() == np, np == tv.len(), grp_ok(*c, greps@, ylo as int, wi, sv),
            forall|x: int| 0 <= x < np ==> #[trigger] bout_ok(bo_a@[x], tv[x], t as int, greps@, ylo as int, wi, sv, ps, n),
            forall|x: int| 0 <= x < q ==> (#[trigger] etasks@[x]).pre() && etasks@[x].bo@ == bo_a@ && etasks@[x].q == x
                && etasks@[x].greps@ == gr_a@ && etasks@[x].ylo == ylo && etasks@[x].w == w && etasks@[x].sv@ == sv && etasks@[x].ps@ == ps,
        decreases t - q,
    {
        etasks.push(EmitTask { c: *c, bo: bo_a.clone(), q, t, greps: gr_a.clone(), ylo, w, ts: Ghost(tv), sv: Ghost(sv), ps: Ghost(ps) });
        q = q + 1;
    }
    let ghost ev = etasks@;
    let mut outs = match run_tasks(etasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost full = outs@;
    proof {
        assert forall|x: int| 0 <= x < t implies #[trigger] eout_ok(full[x], bo_a@, x, gr_a@, ylo as int, wi, sv, ps) by {
            assert(ev[x].post(full[x]));
        }
    }
    // 4. the chunks appended, each checked and in order after the one before
    let ghost mut ent: Seq<(int, int)> = Seq::empty();
    let (mut offs, mut bytes) = text_column();
    let mut ys: Vec<i128> = Vec::new();
    let mut sums: Vec<i128> = Vec::new();
    // the result's size, reserved at once (no copies on growth)
    let mut nr: usize = 0;
    let mut nb: usize = 0;
    let mut q: usize = 0;
    while q < outs.len()
        invariant q <= outs@.len(),
        decreases outs@.len() - q,
    {
        let (r1, b1) = (outs[q].es.len(), outs[q].bytes.len());
        if r1 <= usize::MAX - nr { nr = nr + r1; }
        if b1 <= usize::MAX - nb { nb = nb + b1; }
        q = q + 1;
    }
    offs.reserve(nr);
    bytes.reserve(nb);
    ys.reserve(nr);
    sums.reserve(nr);
    let mut last: Entry = Entry { a: 0, y: 0, sum: 0 };
    let mut q: usize = 0;
    proof { assert(outs@ =~= full.subrange(0, t as int)); }
    while q < t
        invariant
            q <= t, full.len() == t, outs@ == full.subrange(q as int, t as int), n == n_l(sv), wi == w, cols_ok(*c, sv),
            ts@ == tv, gr_a@ == greps@, bo_a@.len() == np, np == tv.len(),
            forall|x: int| 0 <= x < np ==> #[trigger] bout_ok(bo_a@[x], tv[x], t as int, greps@, ylo as int, wi, sv, ps, n),
            forall|x: int| 0 <= x < t ==> #[trigger] eout_ok(full[x], bo_a@, x, gr_a@, ylo as int, wi, sv, ps),
            ent_ok(sv, ps, n, ent), ys@.len() == ent.len(),
            ent.len() > 0 ==> ent[ent.len() - 1] == ekey(last) && last.a < c.nn,
            forall|x: int, y: int| 0 <= x < q && 0 <= y < full[x].es@.len() ==> ent.contains(ekey(#[trigger] full[x].es@[y])),
            acc_ok(offs@, bytes@, ys@, sums@, ent, sv, ps),
        decreases t - q,
    {
        let ghost o2 = outs@;
        let mut o = outs.remove(0);
        proof {
            assert(o2[0] == full[q as int]);
            assert(outs@ =~= full.subrange(q + 1, t as int));
            assert(eout_ok(full[q as int], bo_a@, q as int, gr_a@, ylo as int, wi, sv, ps));
            assert(eok(o.es@, sv, ps, n));
        }
        if !o.ok {
            return Ok(None);
        }
        let mq = o.es.len();
        if mq > 0 {
            if ys.len() > 0 {
                proof { assert(o.es@[0].a < n_n(sv)); assert(o.es@[0].a < c.nn); }
                if !entry_lt_cols(c, last, o.es[0], Ghost(sv)) {
                    return Ok(None);
                }
            }
            let ghost ent0 = ent;
            let ghost es = o.es@;
            append_chunk(&mut offs, &mut bytes, &mut ys, &mut sums, &o.offs, &mut o.bytes, &mut o.ys, &mut o.sums,
                Ghost(ent0), Ghost(es), Ghost(sv), Ghost(ps));
            proof {
                ent = ent0 + es.map_values(|e: Entry| ekey(e));
                lemma_ent_step(sv, ps, n, ent0, es, last);
                assert forall|x: int, y: int| 0 <= x < q + 1 && 0 <= y < full[x].es@.len() implies ent.contains(ekey(#[trigger] full[x].es@[y])) by {
                    if x < q {
                        assert(ent0.contains(ekey(full[x].es@[y])));
                        let i = choose|i: int| 0 <= i < ent0.len() && ent0[i] == ekey(full[x].es@[y]);
                        assert(ent[i] == ent0[i]);
                    } else {
                        assert(ent[ent0.len() + y] == ekey(es[y]));
                    }
                }
            }
            last = o.es[mq - 1];
            proof {
                assert(ent[ent.len() - 1] == ekey(es[mq - 1]));
                assert(last.a < n_n(sv));
            }
        } else {
            proof {
                assert forall|x: int, y: int| 0 <= x < q + 1 && 0 <= y < full[x].es@.len() implies ent.contains(ekey(#[trigger] full[x].es@[y])) by {
                    assert(x < q);
                }
            }
        }
        q = q + 1;
    }
    let rows = ys.len();
    let mut cols: Vec<ResultColumn> = Vec::new();
    cols.push(ResultColumn::Text { offsets: offs, bytes });
    cols.push(ResultColumn::Num { coeffs: ys, scale: 0 });
    cols.push(ResultColumn::Num { coeffs: sums, scale: 4 });
    let rc = ResultColumns { rows, columns: cols };
    proof {
        assert(columns_wf(rc)) by {
            assert forall|k: int| 0 <= k < rc.columns@.len() implies column_wf(#[trigger] rc.columns@[k], rc.rows as nat) by {}
        }
        let out = answer_rows(sv, ps, ent);
        assert forall|i: int, k: int| 0 <= i < out.len() && 0 <= k < rc.columns@.len() implies
            #[trigger] out[i][k] == column_value(rc.columns@[k], i) by {
            assert(col_row(offs@, bytes@, ys@, sums@, i, entry_row(sv, ps, ent[i])));
        }
        lemma_columns_view_eq(rc, out);
        // every non-empty group and year is an entry
        lemma_abs_bounded(tv, np as int, greps@, ylo as int, wi, sv, ps, n);
        assert forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
            implies ent.contains((a, y)) by {
            let ngi = gr_a@.len() as int;
            let g = choose|g: int| 0 <= g < greps@.len() && greps@[g] == a && ylo <= y < ylo + wi;
            let yi = y - ylo;
            lemma_gslot(g, yi, wi, ngi);
            let kk = g * wi + yi;
            let p = kk % (np as int);
            assert(0 <= p < np);
            assert(stab_ok(tv[p], np as int, p, greps@, ylo as int, wi, sv, ps, 0, n));
            let tp = tv[p];
            assert(ssum(sv, ps, greps@, ylo as int, wi, kk, 0, 0, n) == tsum(sv, ps, a, y, 0, 0, n));
            assert(tp.idx@.contains_key(kk as u64));
            let i = tp.idx@[kk as u64] as int;
            assert(tp.keys@[i] == kk as u64);
            assert(0 <= i < tp.keys@.len());
            assert(tp.acc@[i] as int == ssum(sv, ps, greps@, ylo as int, wi, tp.keys@[i] as int, 1, 0, n));
            assert(tp.cnt@[i] as int == ssum(sv, ps, greps@, ylo as int, wi, tp.keys@[i] as int, 0, 0, n));
            assert(tp.cnt@[i] > 0);
            assert(bout_ok(bo_a@[p], tv[p], t as int, greps@, ylo as int, wi, sv, ps, n));
            assert(in_bk(bo_a@[p].kk@, tp.keys@[i]));
            let (x, j) = choose|x: int, j: int| 0 <= x < bo_a@[p].kk@.len() && 0 <= j < bo_a@[p].kk@[x]@.len()
                && #[trigger] bo_a@[p].kk@[x]@[j] == tp.keys@[i];
            assert(0 <= x < t);
            assert(eout_ok(full[x], bo_a@, x, gr_a@, ylo as int, wi, sv, ps));
            assert(has_ent(full[x].es@, kent(gr_a@, ylo as int, wi, bo_a@[p].kk@[x]@[j] as int)));
            assert(kent(gr_a@, ylo as int, wi, kk) == (a, y));
            let e = choose|e: int| 0 <= e < full[x].es@.len() && #[trigger] ekey(full[x].es@[e]) == (a, y);
            assert(ent.contains(ekey(full[x].es@[e])));
        }
        assert forall|i: int, j: int| 0 <= i < j < ent.len() implies entry_lt(sv, #[trigger] ent[i], #[trigger] ent[j]) by {
            lemma_ent_chain(sv, ent, i, j);
        }
        assert forall|i: int| 0 <= i < ent.len() implies 0 <= (#[trigger] ent[i]).0 < n_n(sv) && nrep(sv, ent[i].0) == ent[i].0
            && tsum(sv, ps, ent[i].0, ent[i].1, 0, 0, n) > 0 by {}
    }
    Ok(Some((rc, Ghost(ent))))
}

/// A vector of `n` zeros.
fn zeros_usize_e(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    let mut v: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@.len() == i,
        decreases n - i,
    {
        v.push(0);
        i = i + 1;
    }
    v
}

/// A copy of a vector of indices.
fn copy_usizes_e(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        i = i + 1;
        proof { assert(r@ =~= v@.subrange(0, i as int)); }
    }
    proof { assert(r@ =~= v@); }
    r
}

} // verus!
