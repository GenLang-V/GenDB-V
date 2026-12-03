//! A partitioned hash set of the build side's exact codes, built in parallel: worker tasks over contiguous chunks
//! of the build rows compute the rows' codes (`dictionary_join_keys::bcode_exec`) and their partition (low bits of the code's
//! hash `hmix`, partition mask `np`); then one task per partition gathers its codes from every chunk, in row order
//! (`filt`), and chains them per local bucket (higher hash bits, `left_join::chains_ok`) in buffers of its own (a
//! partition holds about `1/(np + 1)` of the codes). `find_code_p` finds a code exactly when some build row has it.
//! No division per code.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::joins::left::left_join::{NO_CODE, first_from, chains_ok, PROBE_MIN_ROWS};
use crate::agent::joins::left::dictionary_join_keys::*;
use crate::agent::joins::from_block::lemma_and_le;
use crate::agent::support::chunk_bounds::{chunk_lo, lemma_cbnd};

verus! {

pub const MAX_PARTS: u64 = 64;

/// The partition id of `NO_CODE`.
pub const NO_PART: u8 = 255;

pub open spec fn flat(cs: Seq<Seq<u64>>) -> Seq<u64>
    decreases cs.len(),
{
    if cs.len() == 0 { Seq::empty() } else { flat(cs.drop_last()) + cs.last() }
}

/// The hash of a code (multiplicative, high bits folded down).
pub open spec fn hmix(x: u64) -> u64 {
    let h = x.wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
    h ^ (h >> 29u64)
}

pub fn hmix_exec(x: u64) -> (r: u64)
    ensures r == hmix(x),
    no_unwind
{
    let h = x.wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
    h ^ (h >> 29u64)
}

/// Code `x` belongs to partition `p` (partition mask `np`: the partitions are `0 ..= np`).
pub open spec fn pin(x: u64, np: u64, p: u64) -> bool {
    x != NO_CODE && hmix(x) & np == p
}

pub open spec fn filt(s: Seq<u64>, np: u64, p: u64) -> Seq<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        filt(s.drop_last(), np, p) + if pin(s.last(), np, p) { seq![s.last()] } else { Seq::<u64>::empty() }
    }
}

pub open spec fn pid_of(x: u64, np: u64) -> u8 {
    if x == NO_CODE { NO_PART } else { (hmix(x) & np) as u8 }
}

/// The local bucket of a code in a partition of `span` buckets (`span - 1` a bit mask).
pub open spec fn lbk(x: u64, np: u64, span: u64) -> u64 {
    (hmix(x) >> 8u64) & ((span - 1) as u64)
}

pub open spec fn lbseq(ks: Seq<u64>, np: u64, span: u64) -> Seq<u64> {
    Seq::new(ks.len(), |i: int| lbk(ks[i], np, span))
}

/// One partition: its codes, in build-row order, chained per local bucket.
pub struct PartSet {
    pub keys: Vec<u64>,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub span: u64,
}

pub open spec fn part_ok(ps: PartSet, all: Seq<u64>, np: u64, p: u64) -> bool {
    &&& ps.keys@ == filt(all, np, p)
    &&& ps.keys@.len() < NULL_ID
    &&& 0 < ps.span < NO_CODE
    &&& ps.head@.len() == ps.span
    &&& chains_ok(lbseq(ps.keys@, np, ps.span), ps.span as nat, ps.head@, ps.next@, 0)
}

pub open spec fn pset_ok(parts: Seq<PartSet>, all: Seq<u64>, np: u64) -> bool {
    &&& np < MAX_PARTS
    &&& parts.len() == np + 1
    &&& forall|p: int| 0 <= p <= np ==> part_ok(#[trigger] parts[p], all, np, p as u64)
}

pub proof fn lemma_filt_has(s: Seq<u64>, np: u64, p: u64, b: u64)
    requires pin(b, np, p),
    ensures
        (exists|i: int| 0 <= i < filt(s, np, p).len() && #[trigger] filt(s, np, p)[i] == b)
            == (exists|j: int| 0 <= j < s.len() && #[trigger] s[j] == b),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_filt_has(d, np, p, b);
        let fd = filt(d, np, p);
        let fs = filt(s, np, p);
        assert forall|i: int| 0 <= i < fd.len() implies #[trigger] fs[i] == fd[i] by {}
        if exists|j: int| 0 <= j < s.len() && #[trigger] s[j] == b {
            let j = choose|j: int| 0 <= j < s.len() && #[trigger] s[j] == b;
            if j < d.len() {
                assert(d[j] == b);
                let i = choose|i: int| 0 <= i < fd.len() && #[trigger] fd[i] == b;
                assert(fs[i] == b);
            } else {
                assert(s.last() == b);
                assert(fs[fd.len() as int] == b);
            }
        }
        if exists|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == b {
            let i = choose|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == b;
            if i < fd.len() {
                assert(fd[i] == b);
                let j = choose|j: int| 0 <= j < d.len() && #[trigger] d[j] == b;
                assert(s[j] == b);
            } else {
                assert(s[s.len() - 1] == b);
            }
        }
    }
}

pub proof fn lemma_filt_push(s: Seq<u64>, x: u64, np: u64, p: u64)
    ensures filt(s.push(x), np, p) == filt(s, np, p) + if pin(x, np, p) { seq![x] } else { Seq::<u64>::empty() },
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn lemma_flat_take(cs: Seq<Seq<u64>>, q: int)
    requires 0 <= q < cs.len(),
    ensures flat(cs.take(q + 1)) == flat(cs.take(q)) + cs[q],
{
    assert(cs.take(q + 1).drop_last() =~= cs.take(q));
}

pub open spec fn is_first(s: Seq<u64>, b: u64, pos: int) -> bool {
    &&& 0 <= pos < s.len()
    &&& s[pos] == b
    &&& forall|x: int| 0 <= x < pos ==> #[trigger] s[x] != b
}

pub proof fn lemma_first_unique(s: Seq<u64>, b: u64, p1: int, p2: int)
    requires is_first(s, b, p1), is_first(s, b, p2),
    ensures p1 == p2,
{
    if p1 < p2 { assert(s[p1] != b); } else if p2 < p1 { assert(s[p2] != b); }
}

pub open spec fn part_of(b: u64, np: u64) -> u64 {
    hmix(b) & np
}

/// The first position of code `b` (not `NO_CODE`) among its partition's codes (`None`: no build row has it; no
/// allocation, cannot unwind).
pub fn find_code_p(b: u64, parts: &Vec<PartSet>, np: u64, Ghost(all): Ghost<Seq<u64>>) -> (r: Option<usize>)
    requires
        b != NO_CODE,
        pset_ok(parts@, all, np),
    ensures
        part_of(b, np) <= np,
        (r is Some) == exists|j: int| 0 <= j < all.len() && #[trigger] all[j] == b,
        r matches Some(pos) ==> is_first(parts@[part_of(b, np) as int].keys@, b, pos as int),
    no_unwind
{
    let h = hmix_exec(b);
    let p = h & np;
    proof {
        lemma_and_le(h, np);
    }
    let ps = &parts[p as usize];
    proof {
        assert(part_ok(parts@[p as int], all, np, p));
    }
    let ghost ks = ps.keys@;
    let ghost bs = lbseq(ks, np, ps.span);
    let ghost nk = ks.len() as int;
    let span = ps.span;
    let hb = (h >> 8u64) & (span - 1);
    proof {
        lemma_and_le(h >> 8u64, (span - 1) as u64);
    }
    let hl = ps.head.len();
    proof {
        assert((hb as int) < hl as int);
    }
    let hu = hb as usize;
    let mut cur = ps.head[hu];
    proof {
        assert(first_from(bs, hu as int, 0, ps.head@[hu as int]));
    }
    let ghost mut pos: int = 0;
    while cur != NULL_ID
        invariant
            b != NO_CODE,
            pset_ok(parts@, all, np),
            h == hmix(b),
            p == h & np,
            p <= np,
            ps == parts@[p as int],
            ks == ps.keys@,
            nk == ks.len(),
            nk < NULL_ID,
            span == ps.span,
            0 < span < NO_CODE,
            bs == lbseq(ks, np, span),
            chains_ok(bs, span as nat, ps.head@, ps.next@, 0),
            hb == (h >> 8u64) & ((span - 1) as u64),
            hb < span,
            0 <= pos <= nk,
            first_from(bs, hb as int, pos, cur),
            forall|x: int| 0 <= x < pos ==> #[trigger] ks[x] != b,
        decreases nk - pos,
    {
        let j = cur;
        proof {
            assert forall|x: int| pos <= x < j implies #[trigger] ks[x] != b by {
                assert(bs[x] as int != hb as int);
                if ks[x] == b {
                    assert(bs[x] == lbk(b, np, span));
                }
            }
        }
        if ps.keys[j as usize] == b {
            proof {
                lemma_filt_has(all, np, p, b);
                assert(ks[j as int] == b);
            }
            return Some(j as usize);
        }
        proof {
            assert(bs[j as int] == hb);
            assert((bs[j as int] as int) < span);
            pos = j + 1;
        }
        cur = ps.next[j as usize];
    }
    proof {
        lemma_filt_has(all, np, p, b);
        assert forall|x: int| 0 <= x < nk implies #[trigger] ks[x] != b by {
            if x >= pos {
                assert(bs[x] as int != hb as int);
                if ks[x] == b {
                    assert(bs[x] == lbk(b, np, span));
                }
            }
        }
    }
    None
}

// ------------------------------------------------------------------------------------------- build, phase 1: codes

/// One code task: the codes and partition ids of build rows `lo .. hi`, and the code count per partition (a sizing
/// hint only).
pub struct RcTask {
    pub bk: Arc<Vec<BKey>>,
    pub pk: Ghost<Seq<PKey>>,
    pub npk: Ghost<int>,
    pub nr: usize,
    pub np: u64,
    pub lo: usize,
    pub hi: usize,
    pub buf: Vec<u64>,
    pub pid: Vec<u8>,
    pub counts: Vec<u64>,
}

pub open spec fn rc_chunk(bk: Seq<BKey>, lo: int, hi: int) -> Seq<u64> {
    Seq::new((hi - lo) as nat, |k: int| bcode(bk, lo + k))
}

pub open spec fn pids_of(s: Seq<u64>, np: u64) -> Seq<u8> {
    Seq::new(s.len(), |k: int| pid_of(s[k], np))
}

impl WorkerTask for RcTask {
    type Output = (Vec<u64>, Vec<u8>, Vec<u64>);

    open spec fn pre(&self) -> bool {
        &&& pkeys_wf(self.pk@, self.npk@)
        &&& bkeys_wf((*self.bk)@, self.nr as int)
        &&& keys_agree(self.pk@, (*self.bk)@)
        &&& self.lo <= self.hi <= self.nr
        &&& self.buf@.len() == self.hi - self.lo
        &&& self.pid@.len() == self.hi - self.lo
        &&& self.np < MAX_PARTS
        &&& self.counts@.len() == self.np + 1
    }

    open spec fn post(&self, out: (Vec<u64>, Vec<u8>, Vec<u64>)) -> bool {
        &&& out.0@ == rc_chunk((*self.bk)@, self.lo as int, self.hi as int)
        &&& out.1@ == pids_of(out.0@, self.np)
        &&& out.2@.len() == self.np + 1
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, Vec<u8>, Vec<u64>)) {
        let RcTask { bk, pk, npk, nr, np, lo, hi, buf, pid, counts } = self;
        let mut b = buf;
        let mut d = pid;
        let mut cn = counts;
        let ks: &Vec<BKey> = &*bk;
        let m = hi - lo;
        let mut k: usize = 0;
        while k < m
            invariant
                pkeys_wf(pk@, npk@),
                bkeys_wf(ks@, nr as int),
                keys_agree(pk@, ks@),
                ks@ == (*bk)@,
                lo <= hi <= nr,
                m == hi - lo,
                np < MAX_PARTS,
                k <= m,
                b@.len() == m,
                d@.len() == m,
                cn@.len() == np + 1,
                forall|x: int| 0 <= x < k ==> #[trigger] b@[x] == bcode(ks@, lo + x),
                forall|x: int| 0 <= x < k ==> #[trigger] d@[x] == pid_of(b@[x], np),
            decreases m - k,
        {
            let c = bcode_exec(ks, lo + k, pk, npk, Ghost(nr as int));
            put(&mut b, k, c);
            if c == NO_CODE {
                put(&mut d, k, NO_PART);
            } else {
                let p = hmix_exec(c) & np;
                proof {
                    lemma_and_le(hmix(c), np);
                }
                put(&mut d, k, p as u8);
                let v = cn[p as usize];
                if v < u64::MAX {
                    put(&mut cn, p as usize, v + 1);
                }
            }
            k = k + 1;
        }
        proof {
            assert(b@ =~= rc_chunk(ks@, lo as int, hi as int));
            assert(d@ =~= pids_of(b@, np));
        }
        (b, d, cn)
    }
}

// ------------------------------------------------------------------------------------------- build, phase 2: partitions

/// The local chains of a partition's codes in preallocated buffers (no allocation, cannot unwind).
pub fn build_lchains(keys: &Vec<u64>, np: u64, span: u64, head: &mut Vec<u32>, next: &mut Vec<u32>)
    requires
        keys@.len() < NULL_ID,
        0 < span < NO_CODE,
        old(head)@.len() == span,
        old(next)@.len() == keys@.len(),
    ensures
        chains_ok(lbseq(keys@, np, span), span as nat, final(head)@, final(next)@, 0),
    no_unwind
{
    let ghost bs = lbseq(keys@, np, span);
    let n = keys.len();
    let hl = head.len();
    let mut h: usize = 0;
    while h < hl
        invariant
            hl == head@.len(),
            h <= hl,
            forall|x: int| 0 <= x < h ==> #[trigger] head@[x] == NULL_ID,
        decreases hl - h,
    {
        put(head, h, NULL_ID);
        h = h + 1;
    }
    proof {
        assert forall|b: int| 0 <= b < span implies first_from(bs, b, n as int, #[trigger] head@[b]) by {}
    }
    let mut j: usize = n;
    while j > 0
        invariant
            n == keys@.len(),
            n < NULL_ID,
            0 < span < NO_CODE,
            bs == lbseq(keys@, np, span),
            head@.len() == span,
            next@.len() == n,
            j <= n,
            chains_ok(bs, span as nat, head@, next@, j as int),
        decreases j,
    {
        let jj = j - 1;
        let c0 = keys[jj];
        let hb = (hmix_exec(c0) >> 8u64) & (span - 1);
        proof {
            lemma_and_le(hmix(c0) >> 8u64, (span - 1) as u64);
        }
        let hl2 = head.len();
        proof {
            assert((hb as int) < hl2 as int);
        }
        let cu = hb as usize;
        proof {
            assert(bs[jj as int] == cu as u64);
        }
        let hh = head[cu];
        let ghost h0 = head@;
        let ghost n0 = next@;
        put(next, jj, hh);
        put(head, cu, jj as u32);
        proof {
            assert forall|b: int| 0 <= b < span implies first_from(bs, b, jj as int, #[trigger] head@[b]) by {
                if b == cu as int {
                    assert(head@[b] == jj as u32);
                } else {
                    assert(head@[b] == h0[b]);
                    assert(first_from(bs, b, j as int, h0[b]));
                }
            }
            assert forall|x: int| jj <= x < bs.len() && (bs[x] as int) < span implies
                first_from(bs, bs[x] as int, x + 1, #[trigger] next@[x]) by {
                if x == jj as int {
                    assert(next@[x] == h0[cu as int]);
                    assert(first_from(bs, cu as int, j as int, h0[cu as int]));
                } else {
                    assert(next@[x] == n0[x]);
                }
            }
        }
        j = jj;
    }
}

pub open spec fn cviews(cs: Seq<Vec<u64>>) -> Seq<Seq<u64>> {
    Seq::new(cs.len(), |q: int| cs[q]@)
}

/// One partition task: gathers partition `p`'s codes from every chunk into `keys` (exactly its length, else it
/// fails) and chains them.
pub struct PartTask {
    pub chunks: Arc<Vec<Vec<u64>>>,
    pub pids: Arc<Vec<Vec<u8>>>,
    pub np: u64,
    pub p: u64,
    pub keys: Vec<u64>,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub span: u64,
}

pub open spec fn chunks_ok(cs: Seq<Vec<u64>>, ds: Seq<Vec<u8>>, np: u64) -> bool {
    &&& cs.len() == ds.len()
    &&& forall|q: int| 0 <= q < cs.len() ==> (#[trigger] ds[q])@ == pids_of(cs[q]@, np)
}

impl WorkerTask for PartTask {
    type Output = (PartSet, bool);

    open spec fn pre(&self) -> bool {
        &&& chunks_ok((*self.chunks)@, (*self.pids)@, self.np)
        &&& self.np < MAX_PARTS
        &&& self.p <= self.np
        &&& 0 < self.span < NO_CODE
        &&& self.head@.len() == self.span
        &&& self.next@.len() == self.keys@.len()
        &&& self.keys@.len() < NULL_ID
    }

    open spec fn post(&self, out: (PartSet, bool)) -> bool {
        out.1 ==> part_ok(out.0, flat(cviews((*self.chunks)@)), self.np, self.p)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p, if self.p < u64::MAX { self.p + 1 } else { self.p })
    }

    fn run(self) -> (out: (PartSet, bool)) {
        let PartTask { chunks, pids, np, p, keys, head, next, span } = self;
        let mut ks = keys;
        let mut hd = head;
        let mut nx = next;
        let cs: &Vec<Vec<u64>> = &*chunks;
        let ds: &Vec<Vec<u8>> = &*pids;
        let ghost cv = cviews(cs@);
        let nq = cs.len();
        let cap = ks.len();
        let pp = p as u8;
        let ghost mut got: Seq<u64> = Seq::empty();
        let mut k: usize = 0;
        proof {
            assert(cv.take(0) =~= Seq::<Seq<u64>>::empty());
        }
        let mut q: usize = 0;
        while q < nq
            invariant
                chunks_ok(cs@, ds@, np),
                cv == cviews(cs@),
                np < MAX_PARTS,
                p <= np,
                pp == p as u8,
                nq == cs@.len(),
                q <= nq,
                cap == ks@.len(),
                k <= cap,
                got.len() == k,
                got == filt(flat(cv.take(q as int)), np, p),
                forall|x: int| 0 <= x < k ==> #[trigger] ks@[x] == got[x],
            decreases nq - q,
        {
            let c = &cs[q];
            let d = &ds[q];
            let m = c.len();
            proof {
                assert(d@ == pids_of(c@, np));
                assert(cv[q as int] == c@);
                lemma_flat_take(cv, q as int);
            }
            let ghost base = flat(cv.take(q as int));
            proof {
                assert(c@.take(0) =~= Seq::<u64>::empty());
                assert(base + c@.take(0) =~= base);
            }
            let mut i: usize = 0;
            while i < m
                invariant
                    chunks_ok(cs@, ds@, np),
                    np < MAX_PARTS,
                    p <= np,
                    pp == p as u8,
                    m == c@.len(),
                    d@ == pids_of(c@, np),
                    i <= m,
                    cap == ks@.len(),
                    k <= cap,
                    got.len() == k,
                    got == filt(base + c@.take(i as int), np, p),
                    forall|x: int| 0 <= x < k ==> #[trigger] ks@[x] == got[x],
                decreases m - i,
            {
                let x = c[i];
                proof {
                    assert(d@[i as int] == pid_of(x, np));
                    assert((base + c@.take(i + 1)) =~= (base + c@.take(i as int)).push(x));
                    lemma_filt_push(base + c@.take(i as int), x, np, p);
                    if x != NO_CODE {
                        lemma_and_le(hmix(x), np);
                        assert(((hmix(x) & np) as u8 == pp) == (hmix(x) & np == p));
                    }
                }
                if d[i] == pp {
                    if k >= cap {
                        return (PartSet { keys: ks, head: hd, next: nx, span }, false);
                    }
                    let ghost g0 = got;
                    put(&mut ks, k, x);
                    proof {
                        got = got.push(x);
                        assert forall|y: int| 0 <= y < k + 1 implies #[trigger] ks@[y] == got[y] by {
                            if y < k { assert(ks@[y] == g0[y]); }
                        }
                    }
                    k = k + 1;
                } else {
                    proof {
                        assert(got + Seq::<u64>::empty() =~= got);
                    }
                }
                i = i + 1;
            }
            proof {
                assert(c@.take(m as int) =~= c@);
            }
            q = q + 1;
        }
        if k != cap {
            return (PartSet { keys: ks, head: hd, next: nx, span }, false);
        }
        proof {
            assert(cv.take(nq as int) =~= cv);
            assert(ks@ =~= got);
        }
        build_lchains(&ks, np, span, &mut hd, &mut nx);
        (PartSet { keys: ks, head: hd, next: nx, span }, true)
    }
}

pub proof fn lemma_flat_chunks(bk: Seq<BKey>, cv: Seq<Seq<u64>>, size: int, nt: int, n: int, q: int)
    requires
        1 <= nt,
        0 <= size,
        size * nt <= n,
        cv.len() == nt,
        0 <= q <= nt,
        forall|x: int| 0 <= x < nt ==> #[trigger] cv[x] == rc_chunk(bk, chunk_lo(x, size, nt, n), chunk_lo(x + 1, size, nt, n)),
    ensures
        flat(cv.take(q)) == Seq::new(chunk_lo(q, size, nt, n) as nat, |j: int| bcode(bk, j)),
    decreases q,
{
    if q == 0 {
        assert(cv.take(0) =~= Seq::<Seq<u64>>::empty());
        assert(0 * size == 0) by (nonlinear_arith);
        assert(Seq::new(0, |j: int| bcode(bk, j)) =~= Seq::<u64>::empty());
    } else {
        lemma_flat_chunks(bk, cv, size, nt, n, q - 1);
        lemma_flat_take(cv, q - 1);
        lemma_cbnd(q - 1, size, nt, n);
        let a = chunk_lo(q - 1, size, nt, n);
        let b = chunk_lo(q, size, nt, n);
        assert(Seq::new(a as nat, |j: int| bcode(bk, j)) + rc_chunk(bk, a, b) =~= Seq::new(b as nat, |j: int| bcode(bk, j)));
    }
}

/// The partitioned set of the codes of every build row, built on up to `workers` tasks per phase (`None`: a worker
/// failed or a sizing hint was wrong). Returns the partitions and the partition mask.
pub fn build_pset(bk: &Arc<Vec<BKey>>, nr: usize, Ghost(pk): Ghost<Seq<PKey>>, Ghost(npk): Ghost<int>, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<(Vec<PartSet>, u64)>)
    requires
        pkeys_wf(pk, npk),
        bkeys_wf((**bk)@, nr as int),
        keys_agree(pk, (**bk)@),
        nr < NULL_ID,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(pr) ==> pset_ok(pr.0@, Seq::new(nr as nat, |j: int| bcode((**bk)@, j)), pr.1),
{
    let ghost bks = (**bk)@;
    let ghost all = Seq::new(nr as nat, |j: int| bcode(bks, j));
    let mut nt: usize = 1;
    if workers > 1 && nr >= 2 * PROBE_MIN_ROWS {
        nt = nr / PROBE_MIN_ROWS;
        if nt > workers {
            nt = workers;
        }
    }
    // partitions: the largest power of two up to the task count
    let mut npc: usize = 1;
    while npc * 2 <= nt
        invariant 1 <= npc <= nt, nt <= MAX_WORKERS,
        decreases nt - npc,
    {
        npc = npc * 2;
    }
    let np = (npc - 1) as u64;
    let size = nr / nt;
    proof {
        assert(size * nt <= nr) by (nonlinear_arith) requires size == nr / nt, nt >= 1;
    }
    // phase 1: codes per chunk
    let mut tasks: Vec<RcTask> = Vec::new();
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            1 <= nt <= MAX_WORKERS,
            1 <= npc <= nt,
            np == (npc - 1) as u64,
            size * nt <= nr,
            pkeys_wf(pk, npk),
            bkeys_wf(bks, nr as int),
            keys_agree(pk, bks),
            bks == (**bk)@,
            tasks@.len() == i,
            forall|q: int| 0 <= q < i ==> {
                &&& (#[trigger] tasks@[q]).pre()
                &&& (*tasks@[q].bk)@ == bks
                &&& tasks@[q].np == np
                &&& tasks@[q].lo == chunk_lo(q, size as int, nt as int, nr as int)
                &&& tasks@[q].hi == chunk_lo(q + 1, size as int, nt as int, nr as int)
            },
        decreases nt - i,
    {
        proof {
            lemma_cbnd(i as int, size as int, nt as int, nr as int);
            assert(i * size <= nr) by (nonlinear_arith) requires i < nt, size * nt <= nr, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= nr) by (nonlinear_arith) requires i + 1 < nt, size * nt <= nr, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { nr } else { lo + size };
        proof {
            assert(lo as int == chunk_lo(i as int, size as int, nt as int, nr as int));
            assert(hi as int == chunk_lo(i + 1, size as int, nt as int, nr as int));
        }
        let task = RcTask {
            bk: bk.clone(),
            pk: Ghost(pk),
            npk: Ghost(npk),
            nr,
            np,
            lo,
            hi,
            buf: vec![0u64; hi - lo],
            pid: vec![0u8; hi - lo],
            counts: vec![0u64; npc],
        };
        tasks.push(task);
        i = i + 1;
    }
    let ghost ts = tasks@;
    let outs: Vec<(Vec<u64>, Vec<u8>, Vec<u64>)> = if nt == 1 {
        let mut tk = tasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(Vec<u64>, Vec<u8>, Vec<u64>)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut chunks: Vec<Vec<u64>> = Vec::new();
    let mut pids: Vec<Vec<u8>> = Vec::new();
    let mut cnt: Vec<u64> = vec![0u64; npc];
    let mut outs = outs;
    let ghost os = outs@;
    let mut q: usize = 0;
    while q < nt
        invariant
            q <= nt,
            np == (npc - 1) as u64,
            1 <= npc <= nt,
            1 <= nt <= MAX_WORKERS,
            size * nt <= nr,
            nr < NULL_ID,
            os.len() == nt,
            outs@.len() == nt - q,
            ts.len() == nt,
            forall|x: int| 0 <= x < nt - q ==> #[trigger] outs@[x] == os[q + x],
            forall|j: int| 0 <= j < nt ==> {
                &&& (#[trigger] ts[j]).post(os[j])
                &&& (*ts[j].bk)@ == bks
                &&& ts[j].np == np
                &&& ts[j].lo == chunk_lo(j, size as int, nt as int, nr as int)
                &&& ts[j].hi == chunk_lo(j + 1, size as int, nt as int, nr as int)
            },
            chunks@.len() == q,
            pids@.len() == q,
            cnt@.len() == npc,
            forall|x: int| 0 <= x < q ==> (#[trigger] chunks@[x])@ == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
                chunk_lo(x + 1, size as int, nt as int, nr as int)),
            forall|x: int| 0 <= x < q ==> (#[trigger] pids@[x])@ == pids_of(chunks@[x]@, np),
            forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
        decreases nt - q,
    {
        let o = outs.remove(0);
        proof {
            assert(o == os[q as int]);
            assert(ts[q as int].post(os[q as int]));
        }
        let (c, d, cn) = o;
        let mut p: usize = 0;
        while p < npc
            invariant
                p <= npc,
                cnt@.len() == npc,
                cn@.len() == npc,
                nr < NULL_ID,
                forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
            decreases npc - p,
        {
            let v = cnt[p] + if cn[p] <= nr as u64 { cn[p] } else { nr as u64 };
            put(&mut cnt, p, if v <= nr as u64 { v } else { nr as u64 });
            p = p + 1;
        }
        let ghost c0 = chunks@;
        let ghost d0 = pids@;
        chunks.push(c);
        pids.push(d);
        proof {
            assert forall|x: int| 0 <= x < q + 1 implies (#[trigger] chunks@[x])@ == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
                chunk_lo(x + 1, size as int, nt as int, nr as int)) by {
                if x < q { assert(chunks@[x] == c0[x]); }
            }
            assert forall|x: int| 0 <= x < q + 1 implies (#[trigger] pids@[x])@ == pids_of(chunks@[x]@, np) by {
                if x < q { assert(pids@[x] == d0[x]); assert(chunks@[x] == c0[x]); }
            }
        }
        q = q + 1;
    }
    proof {
        let cv = cviews(chunks@);
        assert forall|x: int| 0 <= x < nt implies #[trigger] cv[x] == rc_chunk(bks, chunk_lo(x, size as int, nt as int, nr as int),
            chunk_lo(x + 1, size as int, nt as int, nr as int)) by {}
        lemma_flat_chunks(bks, cv, size as int, nt as int, nr as int, nt as int);
        assert(cv.take(nt as int) =~= cv);
        assert(chunk_lo(nt as int, size as int, nt as int, nr as int) == nr);
        assert(flat(cv) =~= all);
    }
    // phase 2: one task per partition
    let ca = Arc::new(chunks);
    let da = Arc::new(pids);
    let mut ptasks: Vec<PartTask> = Vec::new();
    let mut p: usize = 0;
    while p < npc
        invariant
            p <= npc,
            np == (npc - 1) as u64,
            1 <= npc <= nt,
            1 <= nt <= MAX_WORKERS,
            nr < NULL_ID,
            cnt@.len() == npc,
            forall|x: int| 0 <= x < npc ==> #[trigger] cnt@[x] <= nr,
            chunks_ok((*ca)@, (*da)@, np),
            flat(cviews((*ca)@)) == all,
            ptasks@.len() == p,
            forall|x: int| 0 <= x < p ==> {
                &&& (#[trigger] ptasks@[x]).pre()
                &&& (*ptasks@[x].chunks)@ == (*ca)@
                &&& ptasks@[x].np == np
                &&& ptasks@[x].p == x as u64
            },
        decreases npc - p,
    {
        let c = cnt[p] as usize;
        // buckets: a power of two above the partition's code count
        let mut span: usize = 1;
        while span <= c && span < 0x4000_0000
            invariant 1 <= span <= 0x8000_0000,
            decreases 0x8000_0000 - span,
        {
            span = span * 2;
        }
        let task = PartTask {
            chunks: ca.clone(),
            pids: da.clone(),
            np,
            p: p as u64,
            keys: vec![0u64; c],
            head: vec![0u32; span],
            next: vec![0u32; c],
            span: span as u64,
        };
        proof {
            assert(task.pre());
        }
        ptasks.push(task);
        p = p + 1;
    }
    let ghost pts = ptasks@;
    let pouts: Vec<(PartSet, bool)> = if npc == 1 {
        let mut tk = ptasks;
        let t0 = tk.remove(0);
        let o = t0.run();
        let mut v: Vec<(PartSet, bool)> = Vec::new();
        v.push(o);
        v
    } else {
        match fork_join(dispatch, ptasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    };
    let mut parts: Vec<PartSet> = Vec::new();
    let mut pouts = pouts;
    let ghost pos_ = pouts@;
    let mut x: usize = 0;
    while x < npc
        invariant
            x <= npc,
            np == (npc - 1) as u64,
            1 <= npc <= MAX_WORKERS,
            pos_.len() == npc,
            pouts@.len() == npc - x,
            pts.len() == npc,
            forall|y: int| 0 <= y < npc - x ==> #[trigger] pouts@[y] == pos_[x + y],
            forall|y: int| 0 <= y < npc ==> {
                &&& (#[trigger] pts[y]).post(pos_[y])
                &&& (*pts[y].chunks)@ == (*ca)@
                &&& pts[y].np == np
                &&& pts[y].p == y as u64
            },
            flat(cviews((*ca)@)) == all,
            parts@.len() == x,
            forall|y: int| 0 <= y < x ==> part_ok(#[trigger] parts@[y], all, np, y as u64),
        decreases npc - x,
    {
        let o = pouts.remove(0);
        proof {
            assert(o == pos_[x as int]);
            assert(pts[x as int].post(pos_[x as int]));
        }
        let (ps, ok) = o;
        if !ok {
            return None;
        }
        let ghost p0 = parts@;
        parts.push(ps);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies part_ok(#[trigger] parts@[y], all, np, y as u64) by {
                if y < x { assert(parts@[y] == p0[y]); }
            }
        }
        x = x + 1;
    }
    Some((parts, np))
}

} // verus!
