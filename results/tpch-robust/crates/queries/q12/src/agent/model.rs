//! A model of the orders key column, fitted to the data of the call: the row of a key is guessed from samples and
//! found by a bounded search near the guess. Nothing about the keys is assumed: every answer is checked against
//! `o_orderkey` (`model_find` returns a row only where the key is), and a key the search does not reach is reported
//! as unknown (`no`), never as absent.
//!
//! The fit (`build_model`): `ns` segments of equal row counts (`split_at`), their first keys `samp[i]` at rows
//! `pos[i]` (and the last key at `pos[ns] = no - 1`); a directory of `nd` buckets over `[kmin, kmin + range]`
//! (`bucket_of`: the key's offset shifted right by `shift`) whose entry `dir[b]` is the first sample of bucket `b`
//! or later; and per segment its rows per key (`slope`, 32.32 fixed point). A lookup (`model_find`) takes the
//! samples of the key's bucket, binary-searches the segment whose first key is at most the key, interpolates the row
//! in the segment and gallops from there within the segment. When the column is in key order, every present key is
//! found; when it is not, the cost is still bounded by the logarithms of the sample and segment sizes.
use vstd::prelude::*;
use crate::agent::plan::{split_at, lemma_split};

verus! {

/// Most segments: the samples, rows and slopes of 32768 segments take 768 KB (they stay in the L2 cache).
pub const MAX_SEGMENTS: usize = 32768;

/// Rows per segment at least (fewer segments for small tables).
pub const SEGMENT_ROWS: usize = 64;

pub struct Model {
    pub ns: usize,
    pub samp: Vec<i64>,
    pub pos: Vec<usize>,
    pub slope: Vec<u64>,
    pub dir: Vec<u32>,
    pub nd: usize,
    pub kmin: i64,
    pub range: u64,
    pub shift: u64,
    /// The half width of the first search window around the interpolated row (from `model_test`).
    pub win: usize,
}

/// The array lengths and ranges of a model.
pub open spec fn shape_ok(m: &Model) -> bool {
    &&& m.ns <= MAX_SEGMENTS
    &&& m.samp@.len() == m.ns + 1
    &&& m.pos@.len() == m.ns + 1
    &&& m.slope@.len() == m.ns + 1
    &&& 1 <= m.nd <= 4 * MAX_SEGMENTS
    &&& m.dir@.len() == m.nd + 1
    &&& m.shift < 64
}

/// The shape of a model of a column of `no` keys (only bounds: the model's values are guesses).
pub open spec fn model_ok(m: &Model, no: int) -> bool {
    &&& shape_ok(m)
    &&& m.ns > 0 ==> no > 0
    &&& m.ns > 0 ==> forall|i: int| 0 <= i <= m.ns ==> #[trigger] m.pos@[i] < no
    &&& forall|i: int| 0 <= i < m.ns ==> #[trigger] m.pos@[i] <= m.pos@[i + 1]
}

/// The bucket of key `k`: its offset from `kmin`, shifted right by `shift`, clamped into `[0, nd)`.
fn bucket_of(kmin: i64, range: u64, shift: u64, nd: usize, k: i64) -> (b: usize)
    requires 1 <= nd, shift < 64,
    ensures b < nd,
    no_unwind
{
    if k <= kmin {
        0
    } else {
        let d = (k as i128 - kmin as i128) as u64;
        if d > range {
            nd - 1
        } else {
            let x = d >> shift;
            if x < nd as u64 { x as usize } else { nd - 1 }
        }
    }
}

/// The model of the key column `okey` (`no` rows).
pub fn build_model(okey: &[i64], no: usize) -> (m: Model)
    requires okey@.len() == no,
    ensures model_ok(&m, no as int),
{
    if no == 0 {
        let mut samp: Vec<i64> = Vec::new();
        samp.push(0);
        let mut pos: Vec<usize> = Vec::new();
        pos.push(0);
        let mut slope: Vec<u64> = Vec::new();
        slope.push(0);
        let mut dir: Vec<u32> = Vec::new();
        dir.push(0);
        dir.push(0);
        return Model { ns: 0, samp, pos, slope, dir, nd: 1, kmin: 0, range: 0, shift: 0, win: 0 };
    }
    let ns0 = no / SEGMENT_ROWS;
    let ns = if ns0 < 1 { 1 } else if ns0 > MAX_SEGMENTS { MAX_SEGMENTS } else { ns0 };
    // the samples: the first row of each segment, and the last row
    let mut samp: Vec<i64> = Vec::new();
    let mut pos: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ns
        invariant
            okey@.len() == no, 1 <= ns <= MAX_SEGMENTS, ns <= no, i <= ns,
            samp@.len() == i, pos@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] pos@[j] == split_at(no as int, ns as int, j),
        decreases ns - i,
    {
        proof {
            lemma_split(no as int, ns as int, i as int);
            assert(no / ns >= 1) by (nonlinear_arith) requires ns <= no, 1 <= ns;
        }
        let p = i * (no / ns) + if i < no % ns { i } else { no % ns };
        pos.push(p);
        samp.push(okey[p]);
        i = i + 1;
    }
    pos.push(no - 1);
    samp.push(okey[no - 1]);
    proof {
        assert forall|j: int| 0 <= j <= ns implies #[trigger] pos@[j] < no by {
            if j < ns {
                lemma_split(no as int, ns as int, j);
                assert(no / ns >= 1) by (nonlinear_arith) requires ns <= no, 1 <= ns;
            }
        }
        assert forall|j: int| 0 <= j < ns implies #[trigger] pos@[j] <= pos@[j + 1] by {
            lemma_split(no as int, ns as int, j);
            if j + 1 < ns {
                assert(pos@[j + 1] == split_at(no as int, ns as int, j + 1));
            } else {
                assert(no / ns >= 1) by (nonlinear_arith) requires ns <= no, 1 <= ns;
            }
        }
    }
    // the directory over the key range of the samples
    let kmin = samp[0];
    let kmax = samp[ns];
    let range: u64 = if kmax > kmin { (kmax as i128 - kmin as i128) as u64 } else { 0 };
    let mut nd: usize = 1;
    while nd < 2 * ns
        invariant 1 <= nd < 4 * ns, 1 <= ns <= MAX_SEGMENTS,
        decreases 4 * ns - nd,
    {
        nd = nd * 2;
    }
    let mut shift: u64 = 0;
    while shift < 63 && (range >> shift) >= nd as u64
        invariant shift <= 63,
        decreases 63 - shift,
    {
        shift = shift + 1;
    }
    let mut dir: Vec<u32> = Vec::new();
    let mut s: usize = 0;
    let mut b: usize = 0;
    while b <= nd
        invariant
            samp@.len() == ns + 1, 1 <= nd <= 4 * MAX_SEGMENTS, ns <= MAX_SEGMENTS, b <= nd + 1, s <= ns + 1,
            shift < 64, dir@.len() == b,
        decreases nd + 1 - b,
    {
        while s <= ns && bucket_of(kmin, range, shift, nd, samp[s]) < b
            invariant samp@.len() == ns + 1, 1 <= nd, s <= ns + 1, shift < 64, ns <= MAX_SEGMENTS,
            decreases ns + 1 - s,
        {
            s = s + 1;
        }
        dir.push(s as u32);
        b = b + 1;
    }
    // rows per key of each segment, 32.32 fixed point
    let mut slope: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < ns
        invariant
            samp@.len() == ns + 1, pos@.len() == ns + 1, j <= ns, slope@.len() == j,
            forall|t: int| 0 <= t < ns ==> #[trigger] pos@[t] <= pos@[t + 1],
        decreases ns - j,
    {
        let s0 = samp[j];
        let s1 = samp[j + 1];
        let x: u64 = if s1 > s0 {
            let dk = (s1 as i128 - s0 as i128) as u128;
            let dp = (pos[j + 1] - pos[j]) as u128;
            assert(dp * 4294967296 < 0x1_0000_0000_0000_0000_0000_0000u128) by (nonlinear_arith)
                requires dp < 0x1_0000_0000_0000_0000u128;
            let y = (dp * 4294967296) / dk;
            if y > u64::MAX as u128 { u64::MAX } else { y as u64 }
        } else {
            0
        };
        slope.push(x);
        j = j + 1;
    }
    slope.push(0);
    Model { ns, samp, pos, slope, dir, nd, kmin, range, shift, win: 0 }
}

/// The segment of key `k`: the last sample of the key's bucket range whose key is at most `k` (a guess).
fn seg_of(m: &Model, k: i64) -> (i: usize)
    requires shape_ok(m), m.ns > 0,
    ensures i < m.ns,
    no_unwind
{
    let b = bucket_of(m.kmin, m.range, m.shift, m.nd, k);
    let a0 = m.dir[b] as usize;
    let z0 = m.dir[b + 1] as usize;
    let mut lo: usize = if a0 > 0 { a0 - 1 } else { 0 };
    if lo >= m.ns {
        lo = m.ns - 1;
    }
    let mut hi: usize = if z0 > m.ns { m.ns } else { z0 };
    if hi <= lo {
        hi = lo + 1;
    }
    while hi - lo > 1
        invariant lo < hi <= m.ns, m.samp@.len() == m.ns + 1,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if m.samp[mid] <= k { lo = mid; } else { hi = mid; }
    }
    lo
}

/// A row in `(a, b)` holding `k`, by binary search (`no` when it ends without one).
fn bsearch(okey: &[i64], no: usize, k: i64, a: usize, b: usize) -> (r: usize)
    requires okey@.len() == no, a < b < no,
    ensures r < no ==> okey@[r as int] == k,
    no_unwind
{
    let mut lo = a;
    let mut hi = b;
    while hi - lo > 1
        invariant okey@.len() == no, lo < hi < no,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let v = okey[mid];
        if v == k {
            return mid;
        }
        if v < k { lo = mid; } else { hi = mid; }
    }
    no
}

/// A row in `[lo, hi]` holding `k`, by galloping from `g` towards the key (`no` when the search ends without one).
fn gallop(okey: &[i64], no: usize, k: i64, lo: usize, hi: usize, g: usize) -> (r: usize)
    requires okey@.len() == no, lo <= g <= hi < no,
    ensures r < no ==> okey@[r as int] == k,
    no_unwind
{
    let v = okey[g];
    if v == k {
        return g;
    }
    let mut step: usize = 1;
    if v < k {
        let mut a = g;
        while a < hi
            invariant okey@.len() == no, g <= a <= hi < no, 1 <= step,
            decreases hi - a,
        {
            let b = if hi - a > step { a + step } else { hi };
            let vb = okey[b];
            if vb == k {
                return b;
            }
            if vb > k {
                return bsearch(okey, no, k, a, b);
            }
            a = b;
            if step < 0x4000_0000 { step = step * 2; }
        }
        no
    } else {
        let mut a = g;
        while a > lo
            invariant okey@.len() == no, lo <= a <= g < no, 1 <= step,
            decreases a - lo,
        {
            let b = if a - lo > step { a - step } else { lo };
            let vb = okey[b];
            if vb == k {
                return b;
            }
            if vb < k {
                return bsearch(okey, no, k, b, a);
            }
            a = b;
            if step < 0x4000_0000 { step = step * 2; }
        }
        no
    }
}

/// A row of `okey` holding `k`, or `no` (unknown: the model's search did not find it).
/// The segment of key `k` (its rows `[p0, p1]`) and the interpolated row `g` in it.
fn model_guess(m: &Model, no: usize, k: i64) -> (r: (usize, usize, usize))
    requires model_ok(m, no as int), m.ns > 0,
    ensures r.0 <= r.2 <= r.1 < no,
    no_unwind
{
    let i = seg_of(m, k);
    let p0 = m.pos[i];
    let p1 = m.pos[i + 1];
    let s0 = m.samp[i];
    let g = if k <= s0 {
        p0
    } else {
        let d = (k as i128 - s0 as i128) as u64 as u128;
        let sl = m.slope[i] as u128;
        assert((d as int) * (sl as int) <= u128::MAX as int) by (nonlinear_arith)
            requires d as int <= u64::MAX as int, sl as int <= u64::MAX as int;
        let off = (d * sl) >> 32u32;
        let span = (p1 - p0) as u128;
        p0 + (if off > span { span } else { off }) as usize
    };
    (p0, p1, g)
}

pub fn model_find(m: &Model, okey: &[i64], no: usize, k: i64) -> (r: usize)
    requires model_ok(m, no as int), okey@.len() == no,
    ensures r < no ==> okey@[r as int] == k,
    no_unwind
{
    if m.ns == 0 {
        return no;
    }
    let (p0, p1, g) = model_guess(m, no, k);
    gallop(okey, no, k, p0, p1, g)
}

/// The rows of the keys `keys[0 .. nq]`, searched together so that their cache misses overlap: per key the model's
/// segment and interpolated row; then a branch-free binary search over the rows within `win` of that row, one halving
/// step per round for every key; a key not found there is searched in its whole segment (`model_find`). `lo[t]` ends
/// as a row `< no` holding `keys[t]`, or `no` (unknown).
pub fn model_find_batch(m: &Model, okey: &[i64], no: usize, keys: &Vec<i64>, nq: usize, lo: &mut Vec<usize>,
    ln: &mut Vec<usize>)
    requires
        model_ok(m, no as int), okey@.len() == no, nq <= keys@.len(), nq <= old(lo)@.len(), nq <= old(ln)@.len(),
    ensures
        final(lo)@.len() == old(lo)@.len(), final(ln)@.len() == old(ln)@.len(),
        forall|t: int| 0 <= t < nq ==> #[trigger] final(lo)@[t] <= no
            && (final(lo)@[t] < no ==> okey@[final(lo)@[t] as int] == keys@[t]),
    no_unwind
{
    let ghost (l0, n0) = (lo@.len(), ln@.len());
    if m.ns == 0 {
        let mut t: usize = 0;
        while t < nq
            invariant nq <= lo@.len(), lo@.len() == l0, ln@.len() == n0, forall|u: int| 0 <= u < t ==> #[trigger] lo@[u] == no,
            decreases nq - t,
        {
            lo[t] = no;
            t = t + 1;
        }
        return;
    }
    let w = m.win;
    let mut t: usize = 0;
    while t < nq
        invariant
            model_ok(m, no as int), m.ns > 0, nq <= lo@.len(), nq <= ln@.len(), lo@.len() == l0, ln@.len() == n0,
            nq <= keys@.len(), okey@.len() == no,
            forall|u: int| 0 <= u < t ==> 1 <= #[trigger] ln@[u] && lo@[u] + ln@[u] <= no,
        decreases nq - t,
    {
        let (p0, p1, g) = model_guess(m, no, keys[t]);
        let a = if g - p0 > w { g - w } else { p0 };
        let b = if p1 - g > w { g + w } else { p1 };
        let ghost (lo0, ln0) = (lo@, ln@);
        lo[t] = a;
        ln[t] = b - a + 1;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies 1 <= #[trigger] ln@[u] && lo@[u] + ln@[u] <= no by {
                if u < t { assert(ln@[u] == ln0[u] && lo@[u] == lo0[u]); }
            }
        }
        t = t + 1;
    }
    let mut more = true;
    let mut r: usize = 0;
    while more && r < 64
        invariant
            okey@.len() == no, nq <= lo@.len(), nq <= ln@.len(), lo@.len() == l0, ln@.len() == n0, nq <= keys@.len(),
            model_ok(m, no as int),
            forall|u: int| 0 <= u < nq ==> 1 <= #[trigger] ln@[u] && lo@[u] + ln@[u] <= no,
        decreases 64 - r,
    {
        more = false;
        let mut t: usize = 0;
        while t < nq
            invariant
                okey@.len() == no, nq <= lo@.len(), nq <= ln@.len(), lo@.len() == l0, ln@.len() == n0, nq <= keys@.len(),
                forall|u: int| 0 <= u < nq ==> 1 <= #[trigger] ln@[u] && lo@[u] + ln@[u] <= no,
            decreases nq - t,
        {
            let n = ln[t];
            if n > 1 {
                let half = n / 2;
                let b = lo[t];
                let mid = b + half;
                let v = okey[mid];
                let nb = if v <= keys[t] { mid } else { b };
                let ghost (lo0, ln0) = (lo@, ln@);
                lo[t] = nb;
                ln[t] = n - half;
                proof {
                    assert forall|u: int| 0 <= u < nq implies 1 <= #[trigger] ln@[u] && lo@[u] + ln@[u] <= no by {
                        if u != t { assert(ln@[u] == ln0[u] && lo@[u] == lo0[u]); }
                    }
                }
                more = more || n - half > 1;
            }
            t = t + 1;
        }
        r = r + 1;
    }
    let ghost ln1 = ln@;
    let mut t: usize = 0;
    while t < nq
        invariant
            okey@.len() == no, nq <= lo@.len(), lo@.len() == l0, ln@.len() == n0, nq <= keys@.len(), ln@ == ln1,
            model_ok(m, no as int),
            forall|u: int| t <= u < nq ==> 1 <= #[trigger] ln1[u] && lo@[u] + ln1[u] <= no,
            forall|u: int| 0 <= u < t ==> #[trigger] lo@[u] <= no && (lo@[u] < no ==> okey@[lo@[u] as int] == keys@[u]),
        decreases nq - t,
    {
        proof { assert(1 <= ln1[t as int] && lo@[t as int] + ln1[t as int] <= no); }
        let b = lo[t];
        let k = keys[t];
        let x = if okey[b] == k {
            b
        } else {
            let y = model_find(m, okey, no, k);
            if y < no { y } else { no }
        };
        let ghost lo0 = lo@;
        lo[t] = x;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] lo@[u] <= no && (lo@[u] < no ==> okey@[lo@[u] as int] == keys@[u]) by {
                if u < t { assert(lo@[u] == lo0[u]); }
            }
            assert forall|u: int| t + 1 <= u < nq implies 1 <= #[trigger] ln1[u] && lo@[u] + ln1[u] <= no by {
                assert(lo@[u] == lo0[u]);
            }
        }
        t = t + 1;
    }
}

/// On `tests` keys at rows evenly spaced and away from the model's samples: how many the model does not find, and
/// the largest distance between a found row and its interpolated row.
pub fn model_test(m: &Model, okey: &[i64], no: usize, tests: usize) -> (r: (usize, usize))
    requires model_ok(m, no as int), okey@.len() == no, 1 <= tests <= no,
    ensures r.0 <= tests,
{
    if m.ns == 0 {
        return (tests, 0);
    }
    let half = (no / tests) / 2 + 3;
    let mut n: usize = 0;
    let mut err: usize = 0;
    let mut j: usize = 0;
    while j < tests
        invariant model_ok(m, no as int), okey@.len() == no, 1 <= tests <= no, j <= tests, n <= j, m.ns > 0,
        decreases tests - j,
    {
        proof {
            lemma_split(no as int, tests as int, j as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(no as int, tests as int);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(no as int, tests as int);
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(no as int, tests as int);
            let (qq, rr) = ((no as int) / (tests as int), (no as int) % (tests as int));
            assert(qq >= 1) by (nonlinear_arith)
                requires no as int == (tests as int) * qq + rr, 0 <= rr < tests as int, 1 <= tests as int <= no as int, qq >= 0;
            assert(split_at(no as int, tests as int, j as int) < no);
        }
        let r0 = j * (no / tests) + if j < no % tests { j } else { no % tests };
        let r = if no - r0 > half { r0 + half } else { r0 };
        let k = okey[r];
        let (p0, p1, g) = model_guess(m, no, k);
        let f = gallop(okey, no, k, p0, p1, g);
        if f >= no {
            n = n + 1;
        } else {
            let d = if f >= g { f - g } else { g - f };
            if d > err { err = d; }
        }
        j = j + 1;
    }
    (n, err)
}

} // verus!
