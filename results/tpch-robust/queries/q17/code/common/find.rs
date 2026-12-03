//! Whether a byte string occurs in a byte slice at all (`absent_in`), searched in blocks of positions: a position
//! can start the string only when its byte is the string's first byte and the byte `n - 1` further on is its last
//! byte; a block tests both for all its positions without a branch (vector compares), and only the positions of a
//! block where some position passes both are compared in full. A text value that equals the string is the string at the
//! value's offset, so a string absent from a text column's bytes is no value of the column (`lemma_absent_text`).
//!
//! `lit_present` searches the first `FIND_HEAD` positions on the calling thread (a string that occurs often is found
//! there), then the rest in parallel tasks over guided ranges; each task stops at its first occurrence.
//! No property of the bytes is assumed: when the two end bytes of the string occur together in many blocks (a string
//! that differs from common values only inside), a range gives up after a bounded number of such blocks and answers
//! "may occur", and the caller reads the rows as without the search.
use vstd::prelude::*;
use crate::link::query::{TextView, text_at, text_wf};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::common::ranges::*;

verus! {

/// The bytes `lit` start at position `p` of `b`.
pub open spec fn occurs_at(b: Seq<u8>, lit: Seq<u8>, p: int) -> bool {
    0 <= p && p + lit.len() <= b.len() && b.subrange(p, p + lit.len()) == lit
}

/// `lit` starts at no position of `lo..hi`.
pub open spec fn absent_in(b: Seq<u8>, lit: Seq<u8>, lo: int, hi: int) -> bool {
    forall|p: int| lo <= p < hi ==> !#[trigger] occurs_at(b, lit, p)
}

/// Positions tested per block of the search.
pub const BLK: usize = 64;

/// `(x ^ f) | (y ^ l)` is zero exactly when `x == f` and `y == l`.
proof fn lemma_pair_zero(x: u8, f: u8, y: u8, l: u8)
    ensures (((x ^ f) | (y ^ l)) == 0) == (x == f && y == l),
{
    assert((((x ^ f) | (y ^ l)) == 0u8) == (x == f && y == l)) by (bit_vector);
}

/// Whether `lit` (`n >= 1` bytes) starts at position `p` (`p + n <= nb`): byte by byte, stopping at the first
/// difference.
fn eq_at(b: &[u8], nb: usize, p: usize, lit: &[u8], n: usize) -> (r: bool)
    requires nb == b@.len(), n == lit@.len(), n >= 1, p + n <= nb,
    ensures r == occurs_at(b@, lit@, p as int),
{
    let mut j: usize = 0;
    while j < n && b[p + j] == lit[j]
        invariant
            nb == b@.len(), n == lit@.len(), p + n <= nb, j <= n,
            forall|q: int| 0 <= q < j ==> #[trigger] b@[p + q] == lit@[q],
        decreases n - j,
    {
        j = j + 1;
    }
    proof {
        let v = b@.subrange(p as int, p + n);
        if j == n {
            assert forall|q: int| 0 <= q < n implies v[q] == lit@[q] by {
                assert(v[q] == b@[p + q]);
            }
            assert(v =~= lit@);
        } else {
            assert(v[j as int] == b@[p + j]);
            assert(v[j as int] != lit@[j as int]);
        }
    }
    j == n
}

/// Whether `lit` (`n >= 1` bytes) may start at some position of `lo..hi` (`hi + n <= b.len() + 1`): `false` only
/// when it starts at none; `true` when found, or when more than one block in 16 (at least 4) had a candidate. Blocks of `BLK` positions: per position the first byte and the byte `n - 1` further on
/// are compared with the literal's first and last byte, and the block keeps the minimum of
/// `(x ^ first) | (y ^ last)` (zero exactly at a position where both agree), a loop without branches on the data
/// that the compiler turns into vector compares; only in a block whose minimum is zero are the positions where both
/// bytes agree compared in full.
pub fn find_in(b: &[u8], lit: &[u8], n: usize, lo: usize, hi: usize) -> (found: bool)
    requires n == lit@.len(), n >= 1, lo <= hi, hi + n <= b@.len() + 1,
    ensures !found ==> absent_in(b@, lit@, lo as int, hi as int),
{
    let nb = b.len();
    let f = lit[0];
    let l = lit[n - 1];
    // the last bytes are read from the slice that starts `n - 1` bytes later, at the same index as the first bytes
    let b2 = vstd::slice::slice_subrange(b, n - 1, nb);
    let nb2 = b2.len();
    let mut p = lo;
    // blocks with a candidate allowed: one in 16 blocks, at least 4
    let budget = (hi - lo) / (16 * BLK) + 4;
    let mut hits: usize = 0;
    while hi - p >= BLK && nb2 - p >= BLK
        invariant
            hits <= budget,
            nb == b@.len(), n == lit@.len(), n >= 1, lo <= p <= hi, hi + n <= nb + 1, f == lit@[0], l == lit@[n - 1],
            b2@ == b@.subrange(n - 1, nb as int), nb2 == b2@.len(), nb2 == nb - (n - 1), p <= nb2,
            absent_in(b@, lit@, lo as int, p as int),
        decreases hi - p,
    {
        let xs = vstd::slice::slice_subrange(b, p, p + BLK);
        let ys = vstd::slice::slice_subrange(b2, p, p + BLK);
        assert(xs@.len() == BLK && ys@.len() == BLK);
        let mut mn: u8 = 255;
        let mut i: usize = 0;
        while i < BLK
            invariant
                xs@ == b@.subrange(p as int, p + BLK), ys@ == b2@.subrange(p as int, p + BLK), i <= BLK,
                xs@.len() == BLK, ys@.len() == BLK,
                mn != 0 ==> forall|q: int| 0 <= q < i ==> !(#[trigger] xs@[q] == f && ys@[q] == l),
            decreases BLK - i,
        {
            let x = xs[i];
            let y = ys[i];
            let z = (x ^ f) | (y ^ l);
            proof { lemma_pair_zero(x, f, y, l); }
            if z < mn {
                mn = z;
            }
            i = i + 1;
        }
        if mn == 0 {
            // a block with a candidate: give up when too many blocks had one (the string's end bytes are common
            // in the column; the caller then reads the rows), else compare the candidates in full
            if hits >= budget {
                return true;
            }
            hits = hits + 1;
            let mut j: usize = 0;
            while j < BLK
                invariant
                    nb == b@.len(), n == lit@.len(), n >= 1, lo <= p, p + BLK <= hi, hi + n <= nb + 1, j <= BLK,
                    xs@ == b@.subrange(p as int, p + BLK), ys@ == b2@.subrange(p as int, p + BLK),
                    xs@.len() == BLK, ys@.len() == BLK, b2@ == b@.subrange(n - 1, nb as int), nb2 == nb - (n - 1),
                    p + BLK <= nb2, f == lit@[0], l == lit@[n - 1],
                    absent_in(b@, lit@, lo as int, p + j),
                decreases BLK - j,
            {
                if xs[j] == f && ys[j] == l {
                    if eq_at(b, nb, p + j, lit, n) {
                        return true;
                    }
                } else {
                    proof {
                        let q = p + j;
                        assert(xs@[j as int] == b@[q]);
                        assert(ys@[j as int] == b2@[q]);
                        assert(b2@[q] == b@[(n - 1) + q]);
                        if occurs_at(b@, lit@, q) {
                            assert(b@.subrange(q, q + n)[0] == lit@[0]);
                            assert(b@.subrange(q, q + n)[n - 1] == lit@[n - 1]);
                        }
                    }
                }
                proof {
                    assert(!occurs_at(b@, lit@, p + j));
                    assert forall|q: int| lo <= q < p + j + 1 implies !#[trigger] occurs_at(b@, lit@, q) by {
                        if q < p + j { assert(!occurs_at(b@, lit@, q)); }
                    }
                }
                j = j + 1;
            }
        } else {
            proof {
                assert forall|q: int| lo <= q < p + BLK implies !#[trigger] occurs_at(b@, lit@, q) by {
                    if q >= p && occurs_at(b@, lit@, q) {
                        let i = q - p;
                        assert(b@.subrange(q, q + n)[0] == lit@[0]);
                        assert(b@.subrange(q, q + n)[n - 1] == lit@[n - 1]);
                        assert(xs@[i] == b@[q]);
                        assert(ys@[i] == b2@[q]);
                        assert(b2@[q] == b@[(n - 1) + q]);
                    }
                }
            }
        }
        p = p + BLK;
    }
    // the rest one position at a time
    while p < hi
        invariant
            nb == b@.len(), n == lit@.len(), n >= 1, lo <= p <= hi, hi + n <= nb + 1,
            absent_in(b@, lit@, lo as int, p as int),
        decreases hi - p,
    {
        if eq_at(b, nb, p, lit, n) {
            return true;
        }
        p = p + 1;
    }
    false
}

/// A string absent from a text column's bytes is no value of the column.
pub proof fn lemma_absent_text(t: TextView, np: int, lit: Seq<u8>, r: int)
    requires text_wf(t, np), 0 <= r < np, lit.len() >= 1, absent_in(t.bytes, lit, 0, t.bytes.len() - lit.len() + 1),
    ensures text_at(t, r) != lit,
{
    if text_at(t, r) == lit {
        let p = t.offsets[r] as int;
        assert(t.offsets[r + 1] - p == lit.len());
        assert(occurs_at(t.bytes, lit, p));
    }
}

/// Positions searched on the calling thread before the parallel tasks.
pub const FIND_HEAD: usize = 65536;
/// Positions per task at least (1 MiB of bytes).
pub const MIN_FIND_POS: usize = 1048576;

/// One task: whether `lit` starts at a position of `lo..hi`.
pub struct FindTask {
    pub b: &'static [u8],
    pub lit: &'static [u8],
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for FindTask {
    type Output = bool;

    open spec fn pre(&self) -> bool {
        &&& self.lit@.len() >= 1
        &&& self.lo <= self.hi
        &&& self.hi + self.lit@.len() <= self.b@.len() + 1
    }

    open spec fn post(&self, out: bool) -> bool {
        !out ==> absent_in(self.b@, self.lit@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: bool) {
        find_in(self.b, self.lit, self.lit.len(), self.lo, self.hi)
    }
}

/// Whether `lit` (at least one byte) may start at some position of `b`: `false` only when it starts at none;
/// `true` when found or when a range gave up (`find_in`).
pub fn lit_present(b: &'static [u8], lit: &'static [u8], workers: usize, dispatch: &mut Dispatch) -> (r: Result<bool, WorkerFailure>)
    requires lit@.len() >= 1, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(false) ==> absent_in(b@, lit@, 0, b@.len() - lit@.len() + 1),
{
    let nb = b.len();
    let n = lit.len();
    if n > nb {
        return Ok(false);
    }
    let npos = nb - n + 1;
    let head = if npos > FIND_HEAD { FIND_HEAD } else { npos };
    if find_in(b, lit, n, 0, head) {
        return Ok(true);
    }
    if head == npos {
        return Ok(false);
    }
    let rest = npos - head;
    let bnd = plan_ranges(rest, workers, MIN_FIND_POS);
    let nt = bnd.len() - 1;
    let mut tasks: Vec<FindTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            bnd_ok(bnd@, rest as int), nt == bnd@.len() - 1, k <= nt, tasks@.len() == k, rest == npos - head,
            npos == nb - n + 1, nb == b@.len(), n == lit@.len(), n >= 1,
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].b@ == b@ && tasks@[t].lit@ == lit@
                && tasks@[t].lo == head + bnd@[t] && tasks@[t].hi == head + bnd@[t + 1],
        decreases nt - k,
    {
        let lo = head + bnd[k];
        let hi = head + bnd[k + 1];
        tasks.push(FindTask { b, lit, lo, hi });
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut t: usize = 0;
    while t < nt
        invariant
            bnd_ok(bnd@, rest as int), nt == bnd@.len() - 1, t <= nt, outs@.len() == nt, rest == npos - head,
            npos == nb - n + 1, nb == b@.len(), n == lit@.len(),
            forall|u: int| 0 <= u < nt ==> (#[trigger] tasks0[u]).post(outs@[u]) && tasks0[u].b@ == b@
                && tasks0[u].lit@ == lit@ && tasks0[u].lo == head + bnd@[u] && tasks0[u].hi == head + bnd@[u + 1],
            absent_in(b@, lit@, 0, head + bnd@[t as int]),
        decreases nt - t,
    {
        if outs[t] {
            return Ok(true);
        }
        proof {
            assert(tasks0[t as int].post(outs@[t as int]));
            assert(absent_in(b@, lit@, head + bnd@[t as int], head + bnd@[t + 1]));
            assert forall|p: int| 0 <= p < head + bnd@[t + 1] implies !#[trigger] occurs_at(b@, lit@, p) by {
                if p >= head + bnd@[t as int] {
                    assert(!occurs_at(b@, lit@, p));
                }
            }
        }
        t = t + 1;
    }
    Ok(false)
}

} // verus!
