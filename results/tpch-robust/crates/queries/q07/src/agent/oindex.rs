//! The orders' key index of the search mode (`OIndex`): where in the order-key column a key should be when the keys
//! ascend, for any spread of the key values.
//!
//! - segments: the rows in segments of `SEG` rows; `seg[2 s]` is the key at the first row of segment `s` and
//!   `seg[2 s + 1]` the segment's rows per key (32.32 fixed point, from its first key to the next segment's);
//! - radix table: the key range in `nb` buckets of `1 << shift` keys; `rad[b]` is the number of segments whose first
//!   key lies in a bucket below `b`, so a key of bucket `b` lies in one of the segments `rad[b] - 1 ..= rad[b + 1] - 1`
//!   (usually one or two; a bisection over the samples otherwise);
//! - in its segment a key's row is guessed by the segment's slope, then probed (`scan::cand_probes`) and bisected
//!   within the segment (`seg_find`).
//! The index is built in one parallel pass over every `SEG`-th key (`SampTask`) and one serial pass over the samples
//! (`oix_build`). `ok` is false when the sampled keys do not ascend: the orders are then not sorted by key and the
//! query builds the orders' map instead. Nothing about the index needs to be true for the answers: a search only
//! accepts a row that holds the key, and a search that does not find its key makes the scan fall back to the map.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;

verus! {

/// Rows per segment (a power of two: `1 << SBITS`).
pub const SEG: usize = 4096;
pub const SBITS: u64 = 12;

/// The index (meaningful only when `ok`).
pub struct OIndex {
    pub ok: bool,
    pub no: usize,
    pub nseg: usize,
    pub seg: Vec<u64>,
    pub kmin: i64,
    pub shift: u64,
    pub nb: usize,
    pub rad: Vec<u32>,
}

/// The index's shape: what its lookups need to stay in bounds.
pub open spec fn oix_ok(ix: OIndex, no: int) -> bool {
    ix.ok ==> {
        &&& ix.no == no && 1 <= ix.nseg && (ix.nseg - 1) * SEG < no && ix.nseg * SEG < usize::MAX
        &&& ix.seg@.len() == 2 * ix.nseg
        &&& 1 <= ix.nb && ix.rad@.len() == ix.nb + 1 && ix.shift < 64
        &&& forall|b: int| 0 <= b < ix.rad@.len() ==> #[trigger] ix.rad@[b] as int <= ix.nseg
    }
}

/// An index that is not used (`ok == false`).
pub fn oix_none(no: usize) -> (ix: OIndex)
    ensures oix_ok(ix, no as int), !ix.ok,
{
    OIndex { ok: false, no, nseg: 0, seg: Vec::new(), kmin: 0, shift: 0, nb: 0, rad: Vec::new() }
}

/// One task: the entries of segments `sl..sh` (`out[2 (s - sl)]`, `out[2 (s - sl) + 1]`) and whether the keys at the
/// sampled rows of these segments ascend strictly up to the next segment's first key (or the last key).
pub struct SampTask {
    pub okey: &'static [i64],
    pub no: usize,
    pub sl: usize,
    pub sh: usize,
    pub out: Vec<u64>,
}

pub open spec fn samp_pre(x: SampTask) -> bool {
    &&& x.okey@.len() == x.no
    &&& x.sl <= x.sh && (x.sh as int) * SEG < x.no + SEG && (x.sh as int) * SEG < usize::MAX
    &&& x.out@.len() == 2 * (x.sh - x.sl)
}

impl WorkerTask for SampTask {
    type Output = (Vec<u64>, bool);

    open spec fn pre(&self) -> bool {
        samp_pre(*self)
    }

    open spec fn post(&self, out: (Vec<u64>, bool)) -> bool {
        out.0@.len() == 2 * (self.sh - self.sl)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.sl as u64, self.sh as u64)
    }

    fn run(self) -> (out: (Vec<u64>, bool)) {
        let ghost x = self;
        let SampTask { okey, no, sl, sh, out } = self;
        let mut out = out;
        let mut asc = true;
        let mut s = sl;
        while s < sh
            invariant
                samp_pre(x), okey == x.okey, no == x.no, sl == x.sl, sh == x.sh, sl <= s <= sh,
                out@.len() == 2 * (sh - sl),
            decreases sh - s,
        {
            proof {
                assert((s as int) * SEG < no) by (nonlinear_arith) requires s < sh, (sh as int) * SEG < no + SEG;
                assert((s as int) * SEG < usize::MAX) by (nonlinear_arith) requires s < sh, (sh as int) * SEG < usize::MAX;
            }
            let r = s * SEG;
            let k0 = okey[r];
            let full = no - r > SEG;
            let r1 = if full { r + SEG } else { no - 1 };
            let k1 = okey[r1];
            let rows: u64 = if full { SEG as u64 } else { (no - r) as u64 };
            let slope: u64 = if k1 > k0 {
                let span: u64 = (k1 as i128 - k0 as i128) as u64;
                (rows << 32u64) / span
            } else {
                if r1 != r {
                    asc = false;
                }
                rows << 32u64
            };
            out[2 * (s - sl)] = k0 as u64;
            out[2 * (s - sl) + 1] = slope;
            s = s + 1;
        }
        (out, asc)
    }
}

/// The bucket of key `k` among `nb` buckets of `1 << shift` keys from `kmin` (keys below `kmin` in bucket 0, keys
/// beyond the range in the last bucket).
#[inline(always)]
pub fn key_bucket(k: i64, kmin: i64, shift: u64, nb: usize) -> (b: usize)
    requires 1 <= nb, shift < 64,
    ensures b < nb,
    no_unwind
{
    if k <= kmin {
        0
    } else {
        let d: u64 = (k as i128 - kmin as i128) as u64;
        let q: u64 = d >> shift;
        if q >= (nb - 1) as u64 { nb - 1 } else { q as usize }
    }
}

/// The segment that should hold key `k`: the last segment whose first key is at most `k` among those that the radix
/// table allows (`rad[b] - 1 ..= rad[b + 1] - 1` for `k`'s bucket `b`); exact when the keys ascend. One comparison
/// when the bucket holds at most one segment start (most buckets: there are at least as many buckets as segments),
/// else a bisection over the bucket's samples with a conditional move per step.
#[inline(always)]
pub fn oix_seg(ix: &OIndex, k: i64) -> (s: usize)
    requires oix_ok(*ix, ix.no as int), ix.ok,
    ensures s < ix.nseg,
    no_unwind
{
    let b = key_bucket(k, ix.kmin, ix.shift, ix.nb);
    let lo = ix.rad[b] as usize;
    let hi = ix.rad[b + 1] as usize;
    let mut a: usize = if lo > 0 { lo - 1 } else { 0 };
    let c: usize = if hi > 0 { hi - 1 } else { 0 };
    if a >= ix.nseg { a = ix.nseg - 1; }
    let c = if c >= ix.nseg { ix.nseg - 1 } else if c < a { a } else { c };
    // the answer is in a ..= c; len candidates from a
    let mut len: usize = c - a + 1;
    while len > 1
        invariant oix_ok(*ix, ix.no as int), ix.ok, 1 <= len, a + len <= ix.nseg,
        decreases len,
    {
        let half = len / 2;
        let up = (ix.seg[2 * (a + half)] as i64) <= k;
        a = if up { a + half } else { a };
        len = len - half;
    }
    a
}

/// The rows `lo..hi` of segment `s` and the guess of key `k`'s row in it by the segment's slope.
#[inline(always)]
pub fn oix_guess(ix: &OIndex, s: usize, k: i64) -> (r: (usize, usize, usize))
    requires oix_ok(*ix, ix.no as int), ix.ok, s < ix.nseg,
    ensures r.0 <= r.2 < r.1 <= ix.no, r.1 - r.0 <= SEG,
    no_unwind
{
    proof {
        assert((s as int) * SEG <= (ix.nseg - 1) * SEG) by (nonlinear_arith) requires s < ix.nseg;
    }
    let lo = s * SEG;
    let hi = if ix.no - lo > SEG { lo + SEG } else { ix.no };
    let k0 = ix.seg[2 * s] as i64;
    let slope = ix.seg[2 * s + 1];
    let g = if k <= k0 {
        lo
    } else {
        let d: u64 = (k as i128 - k0 as i128) as u64;
        proof {
            assert((d as int) * (slope as int) + 0x8000_0000 <= u128::MAX as int) by (nonlinear_arith)
                requires 0 <= d < 0x1_0000_0000_0000_0000, 0 <= slope < 0x1_0000_0000_0000_0000;
        }
        // rounded to the nearest row: exact for evenly spaced keys
        let off = ((d as u128) * (slope as u128) + 0x8000_0000u128) >> 32u128;
        if off < (hi - lo) as u128 { lo + off as usize } else { hi - 1 }
    };
    (lo, hi, g)
}

/// The next probe after row `h` (key `x`) for key `k` in rows `lo..hi`: `k - x` rows further (keys taken as locally
/// consecutive), at most 8 rows away.
#[inline(always)]
pub fn oix_step(lo: usize, hi: usize, h: usize, x: i64, k: i64) -> (r: usize)
    requires lo <= h < hi,
    ensures lo <= r < hi,
    no_unwind
{
    let d: i128 = k as i128 - x as i128;
    let s: i128 = if d > 8 { 8 } else if d < -8 { -8 } else { d };
    let r: i128 = h as i128 + s;
    if r < lo as i128 { lo } else if r >= hi as i128 { hi - 1 } else { r as usize }
}

/// The rows of `lo..hi` that can hold key `k` when row `h` holds `x` and the keys ascend: distinct integer keys lie
/// at most `|k - x|` rows from `h`.
#[inline(always)]
pub fn oix_bracket(lo: usize, hi: usize, h: usize, x: i64, k: i64) -> (r: (usize, usize))
    requires lo <= h < hi,
    ensures lo <= r.0 <= r.1 <= hi,
    no_unwind
{
    if x < k {
        let d: u64 = (k as i128 - x as i128) as u64;
        let r = if d < (hi - h - 1) as u64 { h + 1 + d as usize } else { hi };
        (h + 1, r)
    } else if x == k {
        (h, h + 1)
    } else {
        let d: u64 = (x as i128 - k as i128) as u64;
        let l = if d < (h - lo) as u64 { h - d as usize } else { lo };
        (l, h)
    }
}

/// The row of key `k` among rows `lo..hi` by bisection (sorted keys are found in `log2(hi - lo)` probes); `None` when
/// the probed rows do not hold `k`.
pub fn seg_find(okey: &[i64], no: usize, k: i64, lo: usize, hi: usize) -> (r: Option<usize>)
    requires okey@.len() == no, lo <= hi <= no,
    ensures r matches Some(j) ==> j < no && okey@[j as int] == k,
    no_unwind
{
    let mut l = lo;
    let mut r = hi;
    while l < r
        invariant okey@.len() == no, l <= r <= no,
        decreases r - l,
    {
        let m = l + (r - l) / 2;
        let y = okey[m];
        if y == k {
            return Some(m);
        }
        if y < k {
            l = m + 1;
        } else {
            r = m;
        }
    }
    None
}

/// The index of the order keys (`ok == false` when there are no orders, the sampled keys do not ascend, or the
/// segment count does not fit the radix table's entries).
pub fn oix_build(okey: &'static [i64], no: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Result<OIndex, WorkerFailure>)
    requires okey@.len() == no, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ix) ==> oix_ok(ix, no as int),
{
    if no == 0 || no as u64 >= 0x1_0000_0000_0000u64 || no > usize::MAX - 2 * SEG {
        return Ok(oix_none(no));
    }
    let nseg = (no - 1) / SEG + 1;
    proof {
        assert((nseg - 1) * SEG <= no - 1) by (nonlinear_arith) requires nseg == (no - 1) / (SEG as int) + 1;
        assert(nseg * SEG < no + SEG) by (nonlinear_arith) requires nseg == (no - 1) / (SEG as int) + 1;
    }
    // parallel samples: at most one task per core, at least 4096 segments per task
    let cap: usize = if workers > 32 { 32 } else { workers };
    let nt: usize = if nseg / 4096 + 1 < cap { nseg / 4096 + 1 } else { cap };
    let mut tasks: Vec<SampTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            okey@.len() == no, 1 <= nt <= 32, t <= nt, tasks@.len() == t, nseg * SEG < no + SEG, no < 0x1_0000_0000_0000,
            1 <= nseg, no <= usize::MAX - 2 * SEG,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre()
                && tasks@[u].sh - tasks@[u].sl == crate::agent::plan::split_at(nseg as int, nt as int, u + 1)
                    - crate::agent::plan::split_at(nseg as int, nt as int, u),
        decreases nt - t,
    {
        proof { crate::agent::plan::lemma_split(nseg as int, nt as int, t as int); }
        let sl = t * (nseg / nt) + if t < nseg % nt { t } else { nseg % nt };
        let sh = sl + nseg / nt + if t < nseg % nt { 1usize } else { 0usize };
        proof {
            assert((sh as int) * SEG <= nseg * SEG) by (nonlinear_arith) requires sh <= nseg;
        }
        let task = SampTask { okey, no, sl, sh, out: vec![0u64; 2 * (sh - sl)] };
        assert(task.pre());
        let ghost tasks_prev = tasks@;
        tasks.push(task);
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies (#[trigger] tasks@[u]).pre()
                && tasks@[u].sh - tasks@[u].sl == crate::agent::plan::split_at(nseg as int, nt as int, u + 1)
                    - crate::agent::plan::split_at(nseg as int, nt as int, u) by {
                if u < t { assert(tasks@[u] == tasks_prev[u]); }
            }
        }
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut outs = outs;
    let mut seg: Vec<u64> = Vec::with_capacity(2 * nseg);
    let mut asc = true;
    let mut t: usize = 0;
    let ghost outs0 = outs@;
    proof {
        crate::agent::plan::lemma_split(nseg as int, nt as int, 0);
        assert forall|u: int| 0 <= u < nt implies (#[trigger] outs0[u]).0@.len()
            == 2 * (crate::agent::plan::split_at(nseg as int, nt as int, u + 1) - crate::agent::plan::split_at(nseg as int, nt as int, u)) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    while t < nt
        invariant
            1 <= nt, t <= nt, outs0.len() == nt, outs@ == outs0.subrange(t as int, nt as int),
            forall|u: int| 0 <= u < nt ==> (#[trigger] outs0[u]).0@.len()
                == 2 * (crate::agent::plan::split_at(nseg as int, nt as int, u + 1) - crate::agent::plan::split_at(nseg as int, nt as int, u)),
            seg@.len() == 2 * crate::agent::plan::split_at(nseg as int, nt as int, t as int),
            1 <= nseg,
        decreases nt - t,
    {
        proof { crate::agent::plan::lemma_split(nseg as int, nt as int, t as int); }
        let (mut v, a) = outs.remove(0);
        assert(v@.len() == outs0[t as int].0@.len());
        seg.append(&mut v);
        asc = asc && a;
        t = t + 1;
        proof { assert(outs@ =~= outs0.subrange(t as int, nt as int)); }
    }
    proof { crate::agent::plan::lemma_split(nseg as int, nt as int, (nt - 1) as int); }
    if !asc || nseg >= 0x8000_0000usize {
        return Ok(oix_none(no));
    }
    let kmin = okey[0];
    let kmax = okey[no - 1];
    if kmax < kmin {
        return Ok(oix_none(no));
    }
    // the radix table: nb buckets (a power of two at least the segment count), each of 1 << shift keys
    let span: u64 = (kmax as i128 - kmin as i128) as u64;
    let mut nb: usize = 1;
    while nb < nseg
        invariant 1 <= nb <= 2 * nseg, nseg < 0x8000_0000,
        decreases 2 * nseg - nb,
    {
        nb = nb * 2;
    }
    let mut shift: u64 = 0;
    while shift < 63 && (span >> shift) >= nb as u64
        invariant shift <= 63,
        decreases 63 - shift,
    {
        shift = shift + 1;
    }
    let mut rad: Vec<u32> = Vec::with_capacity(nb + 1);
    let mut s: usize = 0;
    let mut b: usize = 0;
    while b <= nb
        invariant
            seg@.len() == 2 * nseg, 1 <= nb <= 2 * nseg, nseg < 0x8000_0000, s <= nseg, b <= nb + 1, rad@.len() == b, shift < 64,
            forall|i: int| 0 <= i < rad@.len() ==> #[trigger] rad@[i] as int <= nseg,
        decreases nb + 1 - b,
    {
        while s < nseg && key_bucket(seg[2 * s] as i64, kmin, shift, nb) < b
            invariant seg@.len() == 2 * nseg, s <= nseg, 1 <= nb, shift < 64, nseg < 0x8000_0000,
            decreases nseg - s,
        {
            s = s + 1;
        }
        let ghost r0 = rad@;
        rad.push(s as u32);
        proof {
            assert forall|i: int| 0 <= i < rad@.len() implies #[trigger] rad@[i] as int <= nseg by {
                if i < r0.len() { assert(rad@[i] == r0[i]); }
            }
        }
        b = b + 1;
    }
    let ix = OIndex { ok: true, no, nseg, seg, kmin, shift, nb, rad };
    assert(ix.seg@.len() == 2 * ix.nseg);
    assert(ix.rad@.len() == ix.nb + 1);
    assert((ix.nseg - 1) * SEG < no);
    assert(ix.nseg * SEG < usize::MAX);
    Ok(ix)
}

} // verus!
