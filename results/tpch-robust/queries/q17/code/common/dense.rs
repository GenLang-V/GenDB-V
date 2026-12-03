//! A dense key set: keys whose values span a range `kmin..=kmax` at most a small multiple of their count (found in
//! the data, `dense_fits`), held as a bitmap and a slot table over the range instead of filters and hash tables.
//! Key `k` of the range has offset `d = k - kmin`; the range is cut into pieces of `2^ps` offsets, piece
//! `d >> ps` holds at local position `l = d & (2^ps - 1)` the slot + 1 of a key with that offset (0: none) and bit
//! `l` of its bitmap. A probe outside the range, or with a clear bit, is no key; the bitmap is exact, so phase A of
//! the scan passes only the rows of listed keys, and phase B reads one table entry per hit.
//! The pieces are built in parallel (`PieceTask`), each from all keys, so that a task writes only its own piece.
use vstd::prelude::*;
use std::sync::Arc;
use crate::agent::common::bits::bit;
use crate::agent::common::keyset::lemma_or_bit;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;

verus! {

/// A piece has `2^ps` offsets, `MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS`.
pub const MIN_PIECE_BITS: u64 = 12;
pub const MAX_PIECE_BITS: u64 = 26;
/// Dense: the range has fewer than `DENSE_FACTOR` offsets per key (the bitmap then has at most as many bits per key
/// as the first filter would) and fewer than `2^MAX_PIECE_BITS` offsets (256 MiB of table).
pub const DENSE_FACTOR: u64 = 32;
/// `2^MAX_PIECE_BITS`: the range spans fewer offsets.
pub const DENSE_MAX_SPAN: i64 = 0x400_0000;

/// The sizes of a piece of `2^ps` offsets.
pub proof fn lemma_ps(ps: u64)
    requires MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS,
    ensures
        4096 <= (1u64 << ps) <= 0x400_0000, (1u64 << sub(ps, 6u64)) <= 0x10_0000,
        sub(1u64 << ps, 1u64) == (1u64 << ps) - 1,
{
    assert((12u64 <= ps && ps <= 26u64) ==> 4096u64 <= (1u64 << ps) && (1u64 << ps) <= 0x400_0000u64) by (bit_vector);
    assert((12u64 <= ps && ps <= 26u64) ==> (1u64 << sub(ps, 6u64)) <= 0x10_0000u64) by (bit_vector);
}

/// One piece: slot + 1 per offset (0: no key), and one bit per offset.
pub struct DPiece {
    pub tab: Vec<u32>,
    pub bits: Vec<u64>,
}

/// Key `k` is in the range.
pub open spec fn in_dr(k: i64, kmin: i64, kmax: i64) -> bool { kmin <= k <= kmax }

/// The offset of key `k` in the range (`k` in the range).
pub open spec fn doff(k: i64, kmin: i64) -> u64 { (k - kmin) as u64 }

/// The piece and the local position of offset `d`.
pub open spec fn dpart(d: u64, ps: u64) -> u64 { d >> ps }
pub open spec fn dloc(d: u64, ps: u64) -> u64 { d & sub(1u64 << ps, 1u64) }

/// Piece `p` of the keys `keys`: every key of the piece has its entry and its bit; every entry names a key at its
/// position.
pub open spec fn piece_ok(keys: Seq<i64>, kmin: i64, kmax: i64, ps: u64, p: int, pc: DPiece) -> bool {
    &&& pc.tab@.len() == (1u64 << ps) as int
    &&& pc.bits@.len() == (1u64 << sub(ps, 6u64)) as int
    &&& forall|s: int| 0 <= s < keys.len() && in_dr(#[trigger] keys[s], kmin, kmax) && dpart(doff(keys[s], kmin), ps) == p ==>
            pc.tab@[dloc(doff(keys[s], kmin), ps) as int] != 0
            && bit(pc.bits@[(dloc(doff(keys[s], kmin), ps) >> 6u64) as int], dloc(doff(keys[s], kmin), ps) & 63u64)
    &&& forall|l: int| 0 <= l < pc.tab@.len() && #[trigger] pc.tab@[l] != 0 ==>
            pc.tab@[l] <= keys.len() && in_dr(keys[pc.tab@[l] - 1], kmin, kmax)
            && dpart(doff(keys[pc.tab@[l] - 1], kmin), ps) == p && dloc(doff(keys[pc.tab@[l] - 1], kmin), ps) == l
}

/// The dense key set's invariant: every key in the range, and every piece of the range well formed.
pub open spec fn dense_ok(keys: Seq<i64>, kmin: i64, kmax: i64, ps: u64, pcs: Seq<DPiece>) -> bool {
    &&& MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS
    &&& kmin <= kmax
    &&& kmax - kmin < DENSE_MAX_SPAN
    &&& pcs.len() == dpart(doff(kmax, kmin), ps) + 1
    &&& forall|s: int| 0 <= s < keys.len() ==> in_dr(#[trigger] keys[s], kmin, kmax)
    &&& forall|p: int| 0 <= p < pcs.len() ==> piece_ok(keys, kmin, kmax, ps, p, #[trigger] pcs[p])
}

/// Key `k`'s bit is set (the candidates of phase A).
pub open spec fn dense_has(pcs: Seq<DPiece>, kmin: i64, kmax: i64, ps: u64, k: i64) -> bool {
    in_dr(k, kmin, kmax)
        && dpart(doff(k, kmin), ps) < pcs.len()
        && bit(pcs[dpart(doff(k, kmin), ps) as int].bits@[(dloc(doff(k, kmin), ps) >> 6u64) as int], dloc(doff(k, kmin), ps) & 63u64)
}

/// Bounds of the positions of an offset: its piece is at most the last piece, its local position and bitmap word
/// are inside the piece.
pub proof fn lemma_pos(d: u64, dm: u64, ps: u64)
    requires MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS, d <= dm,
    ensures
        dpart(d, ps) <= dpart(dm, ps),
        dloc(d, ps) < (1u64 << ps),
        dloc(d, ps) >> 6u64 < (1u64 << sub(ps, 6u64)),
        dloc(d, ps) & 63u64 < 64,
        (1u64 << ps) <= (1u64 << MAX_PIECE_BITS),
{
    assert(d <= dm ==> d >> ps <= dm >> ps) by (bit_vector);
    assert((12u64 <= ps && ps <= 26u64) ==> d & sub(1u64 << ps, 1u64) < (1u64 << ps)) by (bit_vector);
    assert((12u64 <= ps && ps <= 26u64) ==> (d & sub(1u64 << ps, 1u64)) >> 6u64 < (1u64 << sub(ps, 6u64))) by (bit_vector);
    assert((d & sub(1u64 << ps, 1u64)) & 63u64 < 64u64) by (bit_vector);
    assert((12u64 <= ps && ps <= 26u64) ==> (1u64 << ps) <= (1u64 << 26u64)) by (bit_vector);
}

/// Two offsets with the same piece and local position are equal.
pub proof fn lemma_pos_inj(d1: u64, d2: u64, ps: u64)
    requires ps < 64, dpart(d1, ps) == dpart(d2, ps), dloc(d1, ps) == dloc(d2, ps),
    ensures d1 == d2,
{
    assert((ps < 64 && d1 >> ps == d2 >> ps && d1 & sub(1u64 << ps, 1u64) == d2 & sub(1u64 << ps, 1u64)) ==> d1 == d2) by (bit_vector);
}

/// Every key of a dense set has its bit set.
pub proof fn lemma_dense_has(keys: Seq<i64>, kmin: i64, kmax: i64, ps: u64, pcs: Seq<DPiece>, s: int)
    requires dense_ok(keys, kmin, kmax, ps, pcs), 0 <= s < keys.len(),
    ensures dense_has(pcs, kmin, kmax, ps, keys[s]),
{
    let k = keys[s];
    assert(in_dr(k, kmin, kmax));
    lemma_pos(doff(k, kmin), doff(kmax, kmin), ps);
    let p = dpart(doff(k, kmin), ps) as int;
    assert(piece_ok(keys, kmin, kmax, ps, p, pcs[p]));
}

/// Piece `p` of the keys (`2^ps` offsets): a pass over all keys, writing the entries and bits of the keys of the
/// piece.
pub fn build_piece(keys: &Vec<i64>, kmin: i64, kmax: i64, ps: u64, p: u64) -> (pc: DPiece)
    requires MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS, keys@.len() < 0x8000_0000, kmin <= kmax, kmax - kmin < DENSE_MAX_SPAN,
    ensures piece_ok(keys@, kmin, kmax, ps, p as int, pc),
{
    proof { lemma_ps(ps); }
    let m: u64 = (1u64 << ps) - 1;
    let sz = (1u64 << ps) as usize;
    let wz = (1u64 << (ps - 6)) as usize;
    let mut tab: Vec<u32> = vec![0u32; sz];
    let mut bits: Vec<u64> = vec![0u64; wz];
    proof {
        assert forall|l: int| 0 <= l < sz implies tab@[l] == 0 by {
            assert(vstd::pervasive::cloned(0u32, tab@[l]));
        }
        assert forall|w: int| 0 <= w < wz implies bits@[w] == 0 by {
            assert(vstd::pervasive::cloned(0u64, bits@[w]));
        }
    }
    let n = keys.len();
    let mut s: usize = 0;
    while s < n
        invariant
            MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS, m == sub(1u64 << ps, 1u64), n == keys@.len(), n < 0x8000_0000, s <= n,
            kmin <= kmax, kmax - kmin < DENSE_MAX_SPAN,
            sz as int == (1u64 << ps) as int, wz as int == (1u64 << sub(ps, 6u64)) as int,
            tab@.len() == sz, bits@.len() == wz,
            forall|t: int| 0 <= t < s && in_dr(#[trigger] keys@[t], kmin, kmax) && dpart(doff(keys@[t], kmin), ps) == p ==>
                tab@[dloc(doff(keys@[t], kmin), ps) as int] != 0
                && bit(bits@[(dloc(doff(keys@[t], kmin), ps) >> 6u64) as int], dloc(doff(keys@[t], kmin), ps) & 63u64),
            forall|l: int| 0 <= l < sz && #[trigger] tab@[l] != 0 ==>
                tab@[l] <= s && in_dr(keys@[tab@[l] - 1], kmin, kmax)
                && dpart(doff(keys@[tab@[l] - 1], kmin), ps) == p && dloc(doff(keys@[tab@[l] - 1], kmin), ps) == l,
        decreases n - s,
    {
        let k = keys[s];
        if kmin <= k && k <= kmax {
            let d = (k - kmin) as u64;
            assert(d == doff(k, kmin));
            if d >> ps == p {
                let l = d & m;
                proof { lemma_pos(d, d, ps); }
                let w = (l >> 6) as usize;
                let b = l & 63;
                let ghost tab0 = tab@;
                let ghost bits0 = bits@;
                tab.set(l as usize, (s + 1) as u32);
                let old = bits[w];
                bits.set(w, old | (1u64 << b));
                proof {
                    lemma_or_bit(old, b, 0);
                    assert forall|t: int| 0 <= t < s + 1 && in_dr(#[trigger] keys@[t], kmin, kmax) && dpart(doff(keys@[t], kmin), ps) == p implies
                        tab@[dloc(doff(keys@[t], kmin), ps) as int] != 0
                        && bit(bits@[(dloc(doff(keys@[t], kmin), ps) >> 6u64) as int], dloc(doff(keys@[t], kmin), ps) & 63u64) by {
                        let dt = doff(keys@[t], kmin);
                        lemma_pos(dt, dt, ps);
                        let lt = dloc(dt, ps);
                        if t < s {
                            assert(tab0[lt as int] != 0);
                            if (lt >> 6u64) as int == w as int {
                                lemma_or_bit(old, b, lt & 63u64);
                            }
                        } else {
                            assert(dt == d);
                        }
                    }
                    assert forall|q: int| 0 <= q < sz && #[trigger] tab@[q] != 0 implies
                        tab@[q] <= s + 1 && in_dr(keys@[tab@[q] - 1], kmin, kmax)
                        && dpart(doff(keys@[tab@[q] - 1], kmin), ps) == p && dloc(doff(keys@[tab@[q] - 1], kmin), ps) == q by {
                        if q != l as int {
                            assert(tab@[q] == tab0[q]);
                        } else {
                            assert(tab@[q] == (s + 1) as u32);
                            assert(keys@[tab@[q] - 1] == k);
                        }
                    }
                }
            }
        }
        s = s + 1;
    }
    DPiece { tab, bits }
}

/// One task: piece `p`.
pub struct PieceTask {
    pub keys: Arc<Vec<i64>>,
    pub kmin: i64,
    pub kmax: i64,
    pub ps: u64,
    pub p: u64,
}

impl WorkerTask for PieceTask {
    type Output = DPiece;

    open spec fn pre(&self) -> bool {
        &&& MIN_PIECE_BITS <= self.ps <= MAX_PIECE_BITS
        &&& self.keys@.len() < 0x8000_0000
        &&& self.kmin <= self.kmax && self.kmax - self.kmin < DENSE_MAX_SPAN
    }

    open spec fn post(&self, out: DPiece) -> bool {
        piece_ok(self.keys@, self.kmin, self.kmax, self.ps, self.p as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p, if self.p < 0xFFFF_FFFF_FFFF_FFFFu64 { self.p + 1 } else { self.p })
    }

    fn run(self) -> (out: DPiece) {
        build_piece(&*self.keys, self.kmin, self.kmax, self.ps, self.p)
    }
}

/// The range of the keys when they are dense: `Some((kmin, kmax))` when there is at least one key, fewer than
/// `2^31` keys, and the range has fewer than `DENSE_FACTOR` offsets per key and fewer than `2^MAX_PIECE_BITS`.
pub fn dense_fits(keys: &Vec<i64>) -> (r: Option<(i64, i64)>)
    ensures
        r matches Some((kmin, kmax)) ==> kmin <= kmax && kmax - kmin < DENSE_MAX_SPAN
            && keys@.len() < 0x8000_0000
            && forall|s: int| 0 <= s < keys@.len() ==> in_dr(#[trigger] keys@[s], kmin, kmax),
{
    let n = keys.len();
    if n == 0 || n >= 0x8000_0000 {
        return None;
    }
    let mut kmin = keys[0];
    let mut kmax = keys[0];
    let mut s: usize = 1;
    while s < n
        invariant
            n == keys@.len(), 1 <= s <= n, kmin <= kmax,
            forall|t: int| 0 <= t < s ==> in_dr(#[trigger] keys@[t], kmin, kmax),
        decreases n - s,
    {
        let k = keys[s];
        if k < kmin { kmin = k; }
        if k > kmax { kmax = k; }
        s = s + 1;
    }
    let span = kmax as i128 - kmin as i128;
    proof { assert((n as i128) * 32 <= 0x10_0000_0000) by (nonlinear_arith) requires n < 0x8000_0000; }
    let lim = (n as i128) * (DENSE_FACTOR as i128);
    if span < DENSE_MAX_SPAN as i128 && span < lim {
        Some((kmin, kmax))
    } else {
        None
    }
}

/// The pieces of a dense key set: piece size `2^ps` with about one piece per worker (one with one worker), built in
/// parallel.
pub fn dense_build(keys: &Arc<Vec<i64>>, kmin: i64, kmax: i64, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<(u64, Vec<DPiece>), WorkerFailure>)
    requires
        1 <= workers <= MAX_WORKERS, kmin <= kmax, kmax - kmin < DENSE_MAX_SPAN, keys@.len() < 0x8000_0000,
        forall|s: int| 0 <= s < keys@.len() ==> in_dr(#[trigger] keys@[s], kmin, kmax),
    ensures r matches Ok((ps, pcs)) ==> dense_ok(keys@, kmin, kmax, ps, pcs@),
{
    let dm = (kmax - kmin) as u64;
    let mut ps: u64 = MIN_PIECE_BITS;
    while ps < MAX_PIECE_BITS && (dm >> ps) as usize >= workers
        invariant MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS,
        decreases MAX_PIECE_BITS - ps,
    {
        ps = ps + 1;
    }
    proof { assert((dm >> ps) <= dm) by (bit_vector); }
    let np = ((dm >> ps) + 1) as usize;
    let mut tasks: Vec<PieceTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np as int == dpart(dm, ps) + 1, MIN_PIECE_BITS <= ps <= MAX_PIECE_BITS, keys@.len() < 0x8000_0000,
            kmin <= kmax, kmax - kmin < DENSE_MAX_SPAN,
            tasks@.len() == p,
            forall|t: int| 0 <= t < p ==> (#[trigger] tasks@[t]).pre() && tasks@[t].p == t && tasks@[t].ps == ps
                && tasks@[t].keys@ == keys@ && tasks@[t].kmin == kmin && tasks@[t].kmax == kmax,
        decreases np - p,
    {
        tasks.push(PieceTask { keys: keys.clone(), kmin, kmax, ps, p: p as u64 });
        p = p + 1;
    }
    let ghost tasks0 = tasks@;
    let pcs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert(dm == doff(kmax, kmin));
        assert forall|q: int| 0 <= q < pcs@.len() implies piece_ok(keys@, kmin, kmax, ps, q, #[trigger] pcs@[q]) by {
            assert(tasks0[q].post(pcs@[q]));
        }
    }
    Ok((ps, pcs))
}

/// The slot of key `k` in a dense set: `None` when it is no key.
#[inline(always)]
pub fn dense_slot(pcs: &Vec<DPiece>, kmin: i64, kmax: i64, ps: u64, k: i64, Ghost(keys): Ghost<Seq<i64>>) -> (r: Option<usize>)
    requires dense_ok(keys, kmin, kmax, ps, pcs@),
    ensures
        r matches Some(s) ==> s < keys.len() && keys[s as int] == k,
        r is None ==> forall|s: int| 0 <= s < keys.len() ==> #[trigger] keys[s] != k,
    no_unwind
{
    if k < kmin || k > kmax {
        return None;
    }
    let d = (k - kmin) as u64;
    proof { lemma_pos(d, doff(kmax, kmin), ps); lemma_ps(ps); }
    let p = (d >> ps) as usize;
    let l = (d & ((1u64 << ps) - 1)) as usize;
    assert(p as u64 == dpart(d, ps) && l as u64 == dloc(d, ps));
    let pc = &pcs[p];
    proof { assert(piece_ok(keys, kmin, kmax, ps, p as int, pcs@[p as int])); }
    let c = pc.tab[l];
    if c == 0 {
        proof {
            assert forall|s: int| 0 <= s < keys.len() implies #[trigger] keys[s] != k by {
                if keys[s] == k {
                    assert(doff(keys[s], kmin) == d);
                    assert(in_dr(keys[s], kmin, kmax));
                    assert(pcs@[p as int].tab@[dloc(doff(keys[s], kmin), ps) as int] != 0);
                }
            }
        }
        None
    } else {
        proof {
            let kk = keys[c - 1];
            lemma_pos_inj(doff(kk, kmin), d, ps);
        }
        Some((c - 1) as usize)
    }
}

} // verus!
