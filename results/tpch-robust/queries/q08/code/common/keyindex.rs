//! Key → row index over one stored `i64` key column, built inside a query call from what one parallel pass finds.
//!
//! Layouts (`KeyIndex::mode`):
//! - `LINEAR`: every key is the first key plus its row (checked on every row); a lookup is one subtraction.
//! - `SORTED`: the keys strictly increase (checked on every row); `dir` holds every `SEG`-th key, and a lookup
//!   searches `dir`, then one segment, each by an interpolated guess checked in a window of `WIN` rows, falling
//!   back to binary search (at most `log2(rows)` steps whatever the key distribution).
//! - `HASH`: open addressing in `nparts` partitions (`parts[p]`: `mask + 1` slots of `(key, row + 1)`, `0` empty),
//!   built in parallel from the rows whose bit is set in a selection bitmap (`sel`): count per partition, scatter
//!   the rows, insert per partition. Every slot holds a key with its row (`tsound`). A parallel pass looks every
//!   selected key up (`hcomplete`); only if that certificate failed is the index `SCAN` (linear search).
//! - `GUESS`: nothing checked; `probe` searches as if the keys were sorted (interpolated guess, galloping, binary
//!   search) and answers a row only after comparing its key, else "not found here". Callers that need a definite
//!   answer fall back to a checked layout when a probe fails.
//!
//! `lookup` returns a row holding the key, or `None` when no selected row holds it (`LINEAR`/`SORTED` cover all
//! rows). Phases split rows into `split_at` ranges, one task each; each task allocates its output (samples, bounds,
//! counts, scattered rows, tables) itself.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work;
use crate::agent::common::bits::{bit, word_bit, low_index, lemma_bit_zero, lemma_clear_lowest};

verus! {

pub const LINEAR: u8 = 0;
pub const SORTED: u8 = 1;
pub const HASH: u8 = 2;
pub const SCAN: u8 = 3;
pub const GUESS: u8 = 4;
pub const RANGE: u8 = 5;

/// Rows per segment of a `RANGE` index.
pub const RSEG: usize = 64;

/// Rows per directory segment of a sorted column.
pub const SEG: usize = 256;
/// Rows per directory segment of a `GUESS` column (sampled without a check).
pub const GSEG: usize = 1024;
/// Half width (rows) of the window in which an interpolated guess is checked before a binary search.
pub const WIN: usize = 8;
/// Multiplier of the key hash (odd, so the hash is a bijection of `u64`).
pub const HMUL: u64 = 0x9E37_79B9_7F4A_7C15;

// ------------------------------------------------------------------------------------------------ row ranges

/// Start of range `k` of `w` near-equal ranges over `0..n`.
pub open spec fn split_at(n: int, w: int, k: int) -> int {
    k * (n / w) + if k < n % w { k } else { n % w }
}

pub proof fn lemma_split(n: int, w: int, k: int)
    requires 0 <= n, 1 <= w, 0 <= k < w,
    ensures
        split_at(n, w, k + 1) == split_at(n, w, k) + n / w + if k < n % w { 1int } else { 0int },
        0 <= split_at(n, w, k) <= split_at(n, w, k + 1) <= n,
        split_at(n, w, 0) == 0,
        split_at(n, w, w) == n,
{
    let (q, r) = (n / w, n % w);
    assert(n == w * q + r && 0 <= r < w && 0 <= q) by (nonlinear_arith) requires q == n / w, r == n % w, 0 <= n, 1 <= w;
    assert((k + 1) * q == k * q + q) by (nonlinear_arith);
    assert(w * q == q * w) by (nonlinear_arith);
    assert(0 <= k * q) by (nonlinear_arith) requires 0 <= k, 0 <= q;
    assert((k + 1) * q <= w * q) by (nonlinear_arith) requires k + 1 <= w, 0 <= q;
    assert(0 * q == 0);
}

/// End of range `k` (the start of range `k + 1`), computed.
fn range_end(n: usize, w: usize, k: usize, lo: usize) -> (hi: usize)
    requires 1 <= w, k < w, lo == split_at(n as int, w as int, k as int),
    ensures hi == split_at(n as int, w as int, k + 1), lo <= hi <= n,
{
    proof { lemma_split(n as int, w as int, k as int); }
    lo + n / w + if k < n % w { 1 } else { 0 }
}

// ------------------------------------------------------------------------------------------------ running tasks

/// `fork_join`, except that a single task runs on the calling thread (no hand-off to a pool thread).
pub fn run_tasks<T: WorkerTask>(dispatch: &mut Dispatch, tasks: Vec<T>) -> (r: Result<Vec<T::Output>, WorkerFailure>)
    requires
        tasks.len() <= MAX_WORKERS,
        forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        r matches Ok(outs) ==> outs.len() == tasks.len()
            && forall|i: int| 0 <= i < tasks.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    if tasks.len() == 1 {
        let ghost t0 = tasks@;
        let mut tasks = tasks;
        let t = tasks.remove(0);
        proof { assert(t == t0[0]); assert(t.pre()); }
        let o = t.run();
        let mut outs: Vec<T::Output> = Vec::new();
        outs.push(o);
        proof { assert(outs@[0] == o); }
        return Ok(outs);
    }
    fork_join(dispatch, tasks)
}

// ------------------------------------------------------------------------------------------------ selection bitmaps

/// A bitmap selecting all `n` rows.
pub open spec fn ones(n: nat) -> Seq<u64> { Seq::new((n + 63) / 64, |_i: int| 0xffff_ffff_ffff_ffffu64) }

pub proof fn lemma_ones(n: nat, r: int)
    requires 0 <= r < n,
    ensures word_bit(ones(n), r),
{
    let u = (r % 64) as u64;
    assert(u < 64 ==> (0xffff_ffff_ffff_ffffu64 >> u) & 1u64 == 1u64) by (bit_vector);
}

/// The all-rows bitmap.
pub fn all_rows(n: usize) -> (v: Vec<u64>)
    ensures v@ == ones(n as nat),
{
    let nw = n / 64 + if n % 64 != 0 { 1 } else { 0 };
    let v = work::filled(nw, 0xffff_ffff_ffff_ffffu64);
    proof { assert(v@ =~= ones(n as nat)); }
    v
}

/// `n` zero keys/rows (an empty hash table; allocated by the task that fills it).
pub fn zeros_i64(n: usize) -> (v: Vec<i64>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0i64),
{
    let v = vec![0i64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies v@[i] == 0i64 by { assert(cloned(0i64, v@[i])); }
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0i64));
    }
    v
}

/// `n` zero entries.
pub fn zeros_usize(n: usize) -> (v: Vec<usize>)
    ensures v@.len() == n,
{
    vec![0usize; n]
}

/// Bit `r` of a bitmap whose words cover `r`.
#[inline]
pub fn sel_bit(sel: &Vec<u64>, r: usize) -> (b: bool)
    requires r / 64 < sel@.len(),
    ensures b == word_bit(sel@, r as int),
    no_unwind
{
    let w = sel[r / 64];
    let u = (r % 64) as u64;
    proof { assert((w >> u) & 1 <= 1) by (bit_vector); }
    (w >> u) & 1 == 1
}

// ------------------------------------------------------------------------------------------------ the index

pub struct KeyIndex {
    /// The key column and its row count.
    pub keys: &'static [i64],
    pub n: usize,
    pub mode: u8,
    /// `LINEAR`: the key of row 0. `SORTED`: the first and last keys and the rows per key unit in 32.32 fixed
    /// point (only for the guess).
    pub base: i64,
    pub top: i64,
    pub slope: u64,
    /// `SORTED`: `dir[i]` is the key of row `i * SEG`. `RANGE`: `dir[s]` is at most every key of the rows from
    /// `s * RSEG` on, and `rmax[s]` at least every key of the rows before `(s + 1) * RSEG` (`range_ok`).
    pub dir: Vec<i64>,
    pub rmax: Vec<i64>,
    /// `HASH`: the partitions, their slot mask, and the selection the tables were built from.
    pub nparts: usize,
    pub mask: u64,
    pub parts: Vec<Vec<i64>>,
    pub sel: Ghost<Seq<u64>>,
}

pub open spec fn key_hash(k: i64) -> u64 { (k as u64).wrapping_mul(HMUL) }

/// The partition of key `k`: the high 32 hash bits scaled to `np`.
pub open spec fn hpart(k: i64, np: int) -> int { ((key_hash(k) >> 32u64) as int * np) / 0x1_0000_0000 }

/// The home slot of key `k`: high hash bits (the low bits of a product depend only on the low bits of the key, so
/// keys spaced by a power of two would share few home slots).
pub open spec fn hhome(k: i64, mask: u64) -> u64 { (key_hash(k) >> 32u64) & mask }

/// Slot `d` of the probe sequence from `home`.
pub open spec fn hslot(home: u64, d: int, mask: u64) -> int { (home.wrapping_add(d as u64) & mask) as int }

/// The linear probe for `k` from step `d`: the row of the first slot holding `k`, stopping at an empty slot.
pub open spec fn tfind(t: Seq<i64>, mask: u64, k: i64, home: u64, d: int) -> Option<int>
    decreases mask as int + 1 - d,
{
    if d < 0 || d > mask as int {
        None
    } else {
        let s = hslot(home, d, mask);
        if !(2 * s + 1 < t.len()) {
            None
        } else if t[2 * s + 1] == 0 {
            None
        } else if t[2 * s] == k {
            Some(t[2 * s + 1] - 1)
        } else {
            tfind(t, mask, k, home, d + 1)
        }
    }
}

pub open spec fn hfind(ix: KeyIndex, k: i64) -> Option<int> {
    let p = hpart(k, ix.nparts as int);
    if 0 <= p < ix.parts@.len() { tfind(ix.parts@[p]@, ix.mask, k, hhome(k, ix.mask), 0) } else { None }
}

/// Every occupied slot of table `t` holds a key with its row (`row + 1` at the odd position).
pub open spec fn tsound(t: Seq<i64>, keys: Seq<i64>, n: int) -> bool {
    forall|j: int| 0 <= j < t.len() && j % 2 == 1 && #[trigger] t[j] != 0 ==> 0 < t[j] <= n && keys[t[j] - 1] == t[j - 1]
}

pub open spec fn hwf(ix: KeyIndex) -> bool {
    &&& 1 <= ix.nparts <= MAX_WORKERS
    &&& ix.parts@.len() == ix.nparts
    &&& ix.mask < 0x1_0000_0000_0000
    &&& forall|p: int| 0 <= p < ix.nparts ==> (#[trigger] ix.parts@[p])@.len() == 2 * (ix.mask + 1)
}

pub open spec fn hsound(ix: KeyIndex) -> bool {
    forall|p: int| 0 <= p < ix.parts@.len() ==> tsound((#[trigger] ix.parts@[p])@, ix.keys@, ix.n as int)
}

pub open spec fn hcomplete(ix: KeyIndex) -> bool {
    forall|r: int| 0 <= r < ix.n && #[trigger] word_bit(ix.sel@, r) ==> hfind(ix, ix.keys@[r]) is Some
}

pub open spec fn lin_ok(keys: Seq<i64>, base: i64, n: int) -> bool {
    forall|r: int| 0 <= r < n ==> #[trigger] keys[r] as int == base as int + r
}

pub open spec fn sorted(keys: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> keys[i] < keys[j]
}

/// `dir` holds the key of every `SEG`-th row.
pub open spec fn seg_dir_ok(dir: Seq<i64>, keys: Seq<i64>, n: int) -> bool {
    &&& dir.len() * SEG >= n
    &&& forall|i: int| 0 <= i < dir.len() ==> i * SEG < n && #[trigger] dir[i] == keys[i * SEG]
}

/// The segment bounds of a `RANGE` index: per row, its segment's suffix minimum and prefix maximum bound its key; both
/// sequences are non-decreasing.
pub open spec fn range_ok(keys: Seq<i64>, n: int, smin: Seq<i64>, pmax: Seq<i64>) -> bool {
    &&& smin.len() == pmax.len() && smin.len() * RSEG >= n
    &&& forall|r: int| 0 <= r < n ==> smin[r / RSEG as int] <= #[trigger] keys[r] && keys[r] <= pmax[r / RSEG as int]
    &&& forall|s: int, t: int| 0 <= s <= t < smin.len() ==> #[trigger] smin[s] <= #[trigger] smin[t]
    &&& forall|s: int, t: int| 0 <= s <= t < pmax.len() ==> #[trigger] pmax[s] <= #[trigger] pmax[t]
}

pub open spec fn index_ok(ix: KeyIndex) -> bool {
    &&& ix.keys@.len() == ix.n
    &&& ix.mode == LINEAR ==> lin_ok(ix.keys@, ix.base, ix.n as int)
    &&& ix.mode == SORTED ==> sorted(ix.keys@) && seg_dir_ok(ix.dir@, ix.keys@, ix.n as int)
    &&& ix.mode == HASH ==> hwf(ix) && hsound(ix) && hcomplete(ix)
    &&& ix.mode == RANGE ==> range_ok(ix.keys@, ix.n as int, ix.dir@, ix.rmax@)
}

/// The lookup's guarantee: a row holding `k`, or no selected row holds it.
pub open spec fn found_ok(ix: KeyIndex, k: i64, r: Option<usize>) -> bool {
    match r {
        Some(j) => j < ix.n && ix.keys@[j as int] == k,
        None => (forall|x: int| 0 <= x < ix.n && #[trigger] word_bit(ix.sel@, x) ==> ix.keys@[x] != k)
            && (ix.mode != HASH ==> forall|x: int| 0 <= x < ix.n ==> #[trigger] ix.keys@[x] != k),
    }
}

// ------------------------------------------------------------------------------------------------ lookups

/// A probe that found `k` found a row holding it.
proof fn lemma_tfind_sound(t: Seq<i64>, keys: Seq<i64>, n: int, mask: u64, k: i64, home: u64, d: int)
    requires tsound(t, keys, n), tfind(t, mask, k, home, d) is Some,
    ensures 0 <= tfind(t, mask, k, home, d)->Some_0 < n, keys[tfind(t, mask, k, home, d)->Some_0] == k,
    decreases mask as int + 1 - d,
{
    if 0 <= d <= mask as int {
        let s = hslot(home, d, mask);
        if 2 * s + 1 < t.len() && t[2 * s + 1] != 0 && t[2 * s] != k {
            lemma_tfind_sound(t, keys, n, mask, k, home, d + 1);
        } else {
            assert((2 * s + 1) % 2 == 1);
            assert(t[2 * s + 1] != 0);
        }
    }
}

/// The partition of `k`.
#[inline]
pub fn hpart_of(k: i64, np: usize) -> (p: usize)
    requires 1 <= np <= MAX_WORKERS,
    ensures p as int == hpart(k, np as int), p < np,
    no_unwind
{
    let h = (k as u64).wrapping_mul(HMUL);
    let hi = h >> 32;
    proof {
        assert(h >> 32u64 <= 0xffff_ffffu64) by (bit_vector);
        assert(hi * np <= 0xffff_ffff * 64) by (nonlinear_arith) requires hi <= 0xffff_ffff, np <= 64;
    }
    let x = hi * (np as u64);
    proof {
        assert(x >> 32u64 == x / 0x1_0000_0000u64) by (bit_vector);
        assert(x / 0x1_0000_0000 < np) by (nonlinear_arith) requires x == hi * np, hi <= 0xffff_ffff, np >= 1;
    }
    (x >> 32) as usize
}

/// The probe of `parts[p]` for `k`, exactly `hfind`.
pub fn hash_find(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires hwf(*ix), hsound(*ix),
    ensures
        match r {
            Some(j) => hfind(*ix, k) == Some(j as int),
            None => hfind(*ix, k) is None,
        },
    no_unwind
{
    let p = hpart_of(k, ix.nparts);
    let t: &Vec<i64> = &ix.parts[p];
    let tl = t.len();
    let mask = ix.mask;
    let home = ((k as u64).wrapping_mul(HMUL) >> 32) & mask;
    let ghost tv = t@;
    let ghost n = ix.n as int;
    let ghost keys = ix.keys@;
    proof {
        assert(tsound(tv, keys, n));
        assert(tv.len() == 2 * (mask + 1));
        assert(hfind(*ix, k) == tfind(tv, mask, k, home, 0));
    }
    let mut d: u64 = 0;
    while d <= mask
        invariant
            tv == t@, tl == tv.len(), tv.len() == 2 * (mask + 1), mask < 0x1_0000_0000_0000, tsound(tv, keys, n),
            home == hhome(k, mask), d <= mask + 1,
            hfind(*ix, k) == tfind(tv, mask, k, home, d as int), n == ix.n,
        decreases mask + 1 - d,
    {
        let s = home.wrapping_add(d) & mask;
        proof {
            assert(home.wrapping_add(d) & mask <= mask) by (bit_vector);
            assert(s as int == hslot(home, d as int, mask));
            assert(2 * s + 1 < tl);
        }
        let i = 2 * (s as usize);
        let row = t[i + 1];
        proof {
            assert(i as int == 2 * hslot(home, d as int, mask));
            assert(tfind(tv, mask, k, home, d as int) == (if tv[i + 1] == 0 { None } else if tv[i as int] == k {
                Some(tv[i + 1] - 1) } else { tfind(tv, mask, k, home, d + 1) }));
        }
        if row == 0 {
            return None;
        }
        if t[i] == k {
            proof {
                assert((i + 1) % 2 == 1);
                assert(tv[i + 1] != 0);
                assert(0 < tv[i + 1] <= n);
                assert(row == tv[i + 1]);
                assert(0 <= row - 1 < ix.n);
            }
            return Some((row - 1) as usize);
        }
        d = d + 1;
    }
    None
}

/// The rows `lo..hi` of a sorted sequence: those up to `p` hold keys at most `k`, the rest keys above `k`.
pub open spec fn split_gt(a: Seq<i64>, lo: int, hi: int, k: i64, p: int) -> bool {
    &&& lo <= p <= hi
    &&& forall|i: int| lo <= i < p ==> #[trigger] a[i] <= k
    &&& forall|i: int| p <= i < hi ==> #[trigger] a[i] > k
}

/// The first row of `lo..hi` holding a key above `k` (in a sorted column), trying the window around `g` first.
#[inline]
pub fn first_gt(a: &[i64], lo: usize, hi: usize, k: i64, g: usize, Ghost(len): Ghost<int>) -> (p: usize)
    requires lo <= hi <= len, a@.len() == len, forall|i: int, j: int| lo <= i < j < hi ==> a@[i] < a@[j],
    ensures split_gt(a@, lo as int, hi as int, k, p as int),
    no_unwind
{
    let mut l = lo;
    let mut h = hi;
    if lo < g && g < hi {
        let wl = if g - lo > WIN { g - WIN } else { lo };
        let wh = if hi - g > WIN { g + WIN } else { hi };
        if a[wl] <= k && (wh == hi || a[wh] > k) {
            l = wl + 1;
            h = wh;
        }
    }
    while l < h
        invariant
            lo <= l <= h <= hi <= len, a@.len() == len, forall|i: int, j: int| lo <= i < j < hi ==> a@[i] < a@[j],
            forall|i: int| lo <= i < l ==> #[trigger] a@[i] <= k,
            forall|i: int| h <= i < hi ==> #[trigger] a@[i] > k,
        decreases h - l,
    {
        let mid = l + (h - l) / 2;
        if a[mid] <= k {
            l = mid + 1;
        } else {
            h = mid;
        }
    }
    l
}

/// `first_gt` over the directory.
#[inline]
pub fn first_gt_vec(a: &Vec<i64>, lo: usize, hi: usize, k: i64, g: usize) -> (p: usize)
    requires lo <= hi <= a@.len(), forall|i: int, j: int| lo <= i < j < hi ==> a@[i] < a@[j],
    ensures split_gt(a@, lo as int, hi as int, k, p as int),
    no_unwind
{
    let mut l = lo;
    let mut h = hi;
    if lo < g && g < hi {
        let wl = if g - lo > WIN { g - WIN } else { lo };
        let wh = if hi - g > WIN { g + WIN } else { hi };
        if a[wl] <= k && (wh == hi || a[wh] > k) {
            l = wl + 1;
            h = wh;
        }
    }
    while l < h
        invariant
            lo <= l <= h <= hi <= a@.len(), forall|i: int, j: int| lo <= i < j < hi ==> a@[i] < a@[j],
            forall|i: int| lo <= i < l ==> #[trigger] a@[i] <= k,
            forall|i: int| h <= i < hi ==> #[trigger] a@[i] > k,
        decreases h - l,
    {
        let mid = l + (h - l) / 2;
        if a[mid] <= k {
            l = mid + 1;
        } else {
            h = mid;
        }
    }
    l
}

/// The interpolated position of `k` among `cnt` rows whose keys run from `a0` to `a1`: `lo + (k - a0) * cnt /
/// (a1 - a0 + 1)`, clamped to `lo..lo + cnt` (only a starting point: any value is correct).
#[inline]
pub fn guess(lo: usize, cnt: usize, a0: i64, a1: i64, k: i64) -> (g: usize)
    no_unwind
{
    if k <= a0 || a1 <= a0 || cnt == 0 {
        return lo;
    }
    if k >= a1 {
        return if usize::MAX - lo >= cnt { lo + cnt - 1 } else { lo };
    }
    let num = ((k as i128) - (a0 as i128)) as u128;
    let span = ((a1 as i128) - (a0 as i128)) as u128 + 1;
    proof {
        assert(num < 0x1_0000_0000_0000_0000u128);
        assert(num * (cnt as u128) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (nonlinear_arith)
            requires num < 0x1_0000_0000_0000_0000u128, cnt <= 0xffff_ffff_ffff_ffffu128;
    }
    let off = (num * (cnt as u128)) / span;
    if off < cnt as u128 && (usize::MAX - lo) as u128 >= off { lo + off as usize } else { lo }
}

/// The row of key `k` in a sorted column, by the directory.
fn sorted_search(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires index_ok(*ix), ix.mode == SORTED,
    ensures
        match r {
            Some(j) => j < ix.n && ix.keys@[j as int] == k,
            None => forall|x: int| 0 <= x < ix.n ==> ix.keys@[x] != k,
        },
    no_unwind
{
    let n = ix.n;
    let nd = ix.dir.len();
    if n == 0 || nd == 0 {
        proof {
            assert(n * 0 == 0);
        }
        return None;
    }
    let ghost keys = ix.keys@;
    let ghost dir = ix.dir@;
    proof {
        assert forall|i: int, j: int| 0 <= i < j < nd implies dir[i] < dir[j] by {
            assert(i * SEG < j * SEG) by (nonlinear_arith) requires i < j;
            assert(dir[i] == keys[i * SEG] && dir[j] == keys[j * SEG]);
        }
    }
    let g0 = guess(0, nd, ix.dir[0], ix.dir[nd - 1], k);
    let gt = first_gt_vec(&ix.dir, 0, nd, k, g0);
    if gt == 0 {
        proof {
            assert(dir[0] == keys[0 * SEG]);
            assert forall|x: int| 0 <= x < n implies keys[x] != k by {
                if x > 0 { assert(keys[0] < keys[x]); }
            }
        }
        return None;
    }
    let s = gt - 1;
    proof {
        assert(s * SEG < n);
    }
    let lo = s * SEG;
    let hi = if n - lo > SEG { lo + SEG } else { n };
    let a1 = if gt < nd { ix.dir[gt] } else { ix.keys[n - 1] };
    let g = guess(lo, hi - lo, ix.dir[s], a1, k);
    proof {
        assert forall|i: int, j: int| lo <= i < j < hi implies keys[i] < keys[j] by {}
    }
    let p = first_gt(ix.keys, lo, hi, k, g, Ghost(n as int));
    proof {
        assert(dir[s as int] == keys[s * SEG]);
        assert(keys[lo as int] <= k);
        assert(p > lo);
    }
    if ix.keys[p - 1] == k {
        return Some(p - 1);
    }
    proof {
        assert forall|x: int| 0 <= x < n implies keys[x] != k by {
            if x < p - 1 {
                assert(keys[x] < keys[p - 1]);
            } else if x >= hi {
                assert(hi < n);
                assert(gt < nd) by {
                    if gt >= nd {
                        assert(nd * SEG >= n);
                        assert(hi == n) by (nonlinear_arith) requires lo == (nd - 1) * SEG, nd * SEG >= n, hi == if n - lo > SEG { lo + SEG } else { n as int };
                    }
                }
                assert(hi == gt * SEG) by (nonlinear_arith) requires lo == s * SEG, gt == s + 1, hi < n, hi == if n - lo > SEG { lo + SEG } else { n as int };
                assert(dir[gt as int] == keys[gt * SEG]);
                assert(dir[gt as int] > k);
                if x > hi { assert(keys[hi as int] < keys[x]); }
            }
        }
    }
    None
}

/// The row of key `k` in a sorted column: the row the global interpolation names, a few rows around it, else the
/// directory search.
#[inline]
fn sorted_find(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires index_ok(*ix), ix.mode == SORTED,
    ensures
        match r {
            Some(j) => j < ix.n && ix.keys@[j as int] == k,
            None => forall|x: int| 0 <= x < ix.n ==> ix.keys@[x] != k,
        },
    no_unwind
{
    let n = ix.n;
    if n == 0 {
        return None;
    }
    let ghost keys = ix.keys@;
    let g: usize = if k <= ix.base {
        0
    } else if k >= ix.top {
        n - 1
    } else {
        let d = ((k as i128) - (ix.base as i128)) as u128;
        let off = if d < 0x1_0000_0000_0000_0000u128 {
            proof {
                assert(d * (ix.slope as u128) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (nonlinear_arith)
                    requires d < 0x1_0000_0000_0000_0000u128, ix.slope <= 0xffff_ffff_ffff_ffffu64;
            }
            (d * (ix.slope as u128)) / 0x1_0000_0000u128
        } else { 0 };
        if off < n as u128 { off as usize } else { n - 1 }
    };
    let x = ix.keys[g];
    if x == k {
        return Some(g);
    }
    if x < k {
        let lim = if n - g > WIN { g + WIN } else { n };
        let mut j = g + 1;
        while j < lim
            invariant index_ok(*ix), ix.mode == SORTED, keys == ix.keys@, n == ix.n, g < j <= lim <= n, keys[j - 1] < k,
            decreases lim - j,
        {
            let y = ix.keys[j];
            if y == k {
                return Some(j);
            }
            if y > k {
                proof {
                    assert forall|z: int| 0 <= z < n implies keys[z] != k by {
                        if z < j - 1 { assert(keys[z] < keys[j - 1]); }
                        if z > j { assert(keys[j as int] < keys[z]); }
                    }
                }
                return None;
            }
            j = j + 1;
        }
    } else {
        let lim = if g > WIN { g - WIN } else { 0 };
        let mut j = g;
        while j > lim
            invariant index_ok(*ix), ix.mode == SORTED, keys == ix.keys@, n == ix.n, lim <= j <= g < n, keys[j as int] > k,
            decreases j - lim,
        {
            let y = ix.keys[j - 1];
            if y == k {
                return Some(j - 1);
            }
            if y < k {
                proof {
                    assert forall|z: int| 0 <= z < n implies keys[z] != k by {
                        if z < j - 1 { assert(keys[z] < keys[j - 1]); }
                        if z > j { assert(keys[j as int] < keys[z]); }
                    }
                }
                return None;
            }
            j = j - 1;
        }
    }
    sorted_search(ix, k)
}

/// A row holding `k`, searched as if the keys were sorted; `None` proves nothing.
pub fn probe(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires ix.keys@.len() == ix.n,
    ensures r matches Some(j) ==> j < ix.n && ix.keys@[j as int] == k,
    no_unwind
{
    let n = ix.n;
    if n == 0 {
        return None;
    }
    let g: usize = if k <= ix.base {
        0
    } else if k >= ix.top {
        n - 1
    } else {
        let d = ((k as i128) - (ix.base as i128)) as u128;
        let off = if d < 0x1_0000_0000_0000_0000u128 {
            proof {
                assert(d * (ix.slope as u128) <= 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128) by (nonlinear_arith)
                    requires d < 0x1_0000_0000_0000_0000u128, ix.slope <= 0xffff_ffff_ffff_ffffu64;
            }
            (d * (ix.slope as u128)) / 0x1_0000_0000u128
        } else { 0 };
        if off < n as u128 { off as usize } else { n - 1 }
    };
    let x = ix.keys[g];
    if x == k {
        return Some(g);
    }
    // a few rows around the guess
    if x < k {
        let lim = if n - g > WIN { g + WIN } else { n };
        let mut j = g + 1;
        while j < lim
            invariant ix.keys@.len() == n, n == ix.n, j <= lim, lim <= n,
            decreases lim - j,
        {
            let y = ix.keys[j];
            if y == k {
                return Some(j);
            }
            if y > k {
                return None;
            }
            j = j + 1;
        }
    } else {
        let lim = if g > WIN { g - WIN } else { 0 };
        let mut j = g;
        while j > lim
            invariant ix.keys@.len() == n, n == ix.n, lim <= j, j < n,
            decreases j,
        {
            let y = ix.keys[j - 1];
            if y == k {
                return Some(j - 1);
            }
            if y < k {
                return None;
            }
            j = j - 1;
        }
    }
    // the directory: the last sampled segment start at most `k`, then that segment
    let nd = ix.dir.len();
    if nd > 0 && ix.dir[0] <= k {
        let mut l: usize = 0;
        let mut h: usize = nd;
        while h - l > 1
            invariant l < h <= nd, nd == ix.dir@.len(), n == ix.n, ix.keys@.len() == n,
            decreases h - l,
        {
            let mid = l + (h - l) / 2;
            if ix.dir[mid] <= k { l = mid; } else { h = mid; }
        }
        if l < n / GSEG + 1 && l * GSEG < n {
            let lo = l * GSEG;
            let hi = if n - lo > GSEG { lo + GSEG } else { n };
            let a1 = if l + 1 < nd { ix.dir[l + 1] } else { ix.top };
            let g2 = guess(lo, hi - lo, ix.dir[l], a1, k);
            let mut a = lo;
            let mut b = hi;
            if lo < g2 && g2 < hi {
                let wl = if g2 - lo > WIN { g2 - WIN } else { lo };
                let wh = if hi - g2 > WIN { g2 + WIN } else { hi };
                if ix.keys[wl] <= k && (wh == hi || ix.keys[wh] > k) {
                    a = wl;
                    b = wh;
                }
            }
            while b - a > 1
                invariant lo <= a < b <= hi, hi <= n, ix.keys@.len() == n, n == ix.n,
                decreases b - a,
            {
                let mid = a + (b - a) / 2;
                if ix.keys[mid] <= k { a = mid; } else { b = mid; }
            }
            return if ix.keys[a] == k { Some(a) } else { None };
        }
        return None;
    }
    // no directory: gallop away from the guess to a row on the other side of `k`, then binary search between
    let (mut l, mut h) = if x < k {
        let mut lo = g;
        let mut hi = g;
        let mut step: usize = 1;
        let mut go = true;
        while go && hi < n - 1
            invariant ix.keys@.len() == n, n == ix.n, n >= 1, g <= lo <= hi, hi < n, go ==> lo == hi, step >= 1,
            decreases n - 1 - hi,
        {
            let nh = if n - 1 - lo > step { lo + step } else { n - 1 };
            if ix.keys[nh] >= k {
                hi = nh;
                go = false;
            } else {
                lo = nh;
                hi = nh;
                step = if step < 0x4000_0000 { 2 * step } else { step };
            }
        }
        (lo, hi)
    } else {
        let mut lo = g;
        let mut hi = g;
        let mut step: usize = 1;
        let mut go = true;
        while go && lo > 0
            invariant ix.keys@.len() == n, n == ix.n, lo <= hi, hi <= g, g < n, go ==> lo == hi, step >= 1,
            decreases lo,
        {
            let nl = if hi > step { hi - step } else { 0 };
            if ix.keys[nl] <= k {
                lo = nl;
                go = false;
            } else {
                lo = nl;
                hi = nl;
                step = if step < 0x4000_0000 { 2 * step } else { step };
            }
        }
        (lo, hi)
    };
    while l < h
        invariant ix.keys@.len() == n, n == ix.n, l <= h, h < n,
        decreases h - l,
    {
        let mid = l + (h - l) / 2;
        if ix.keys[mid] < k {
            l = mid + 1;
        } else {
            h = mid;
        }
    }
    if ix.keys[l] == k { Some(l) } else { None }
}

/// The `GUESS` index of a column: the interpolation of its first and last keys, nothing checked.
pub fn guess_index(keys: &'static [i64], n: usize, dir: Vec<i64>) -> (ix: KeyIndex)
    requires keys@.len() == n,
    ensures index_ok(ix), ix.keys == keys, ix.n == n, ix.mode == GUESS,
{
    let (base, top, slope) = if n > 0 {
        let a = keys[0];
        let b = keys[n - 1];
        let span = if b > a { ((b as i128) - (a as i128)) as u128 } else { 0 };
        let s = if span > 0 { ((n as u128 - 1) * 0x1_0000_0000u128) / span } else { 0 };
        (a, b, if s > 0x1_0000_0000u128 { 0x1_0000_0000u64 } else { s as u64 })
    } else {
        (0, 0, 0)
    };
    KeyIndex { keys, n, rmax: Vec::new(), mode: GUESS, base, top, slope, dir, nparts: 1, mask: 0, parts: Vec::new(),
        sel: Ghost(Seq::empty()) }
}

/// The keys of rows `s * GSEG` for the segments `s_lo..s_hi` (no check).
pub struct SampleTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub s_lo: usize,
    pub s_hi: usize,
}

impl WorkerTask for SampleTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.s_lo <= self.s_hi
    }

    open spec fn post(&self, out: Vec<i64>) -> bool {
        out@.len() == self.s_hi - self.s_lo
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.s_lo as u64, self.s_hi as u64)
    }

    fn run(self) -> (out: Vec<i64>) {
        let mut out: Vec<i64> = Vec::with_capacity(self.s_hi - self.s_lo);
        let mut s = self.s_lo;
        while s < self.s_hi
            invariant self.keys@.len() == self.n, self.s_lo <= s <= self.s_hi, out@.len() == s - self.s_lo,
            decreases self.s_hi - s,
        {
            let k = if s < self.n / GSEG + 1 && s * GSEG < self.n { self.keys[s * GSEG] } else { 0 };
            out.push(k);
            s = s + 1;
        }
        out
    }
}

/// The `GSEG` samples of a column, in `workers` tasks (no check: only `probe` reads them).
pub fn sample_dir(keys: &'static [i64], n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Vec<i64>, WorkerFailure>)
    requires keys@.len() == n, 1 <= workers <= MAX_WORKERS,
{
    let nseg = n / GSEG + if n % GSEG != 0 { 1 } else { 0 };
    let mut tasks: Vec<SampleTask> = Vec::new();
    let mut s_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant keys@.len() == n, 1 <= workers <= MAX_WORKERS, k <= workers, tasks@.len() == k,
            s_lo == split_at(nseg as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre(),
        decreases workers - k,
    {
        let s_hi = range_end(nseg, workers, k, s_lo);
        tasks.push(SampleTask { keys, n, s_lo, s_hi });
        s_lo = s_hi;
        k = k + 1;
    }
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut outs = outs;
    let mut dir: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    while t < workers
        invariant t <= workers, outs@.len() == workers - t,
        decreases workers - t,
    {
        let mut w = outs.remove(0);
        dir.append(&mut w);
        t = t + 1;
    }
    Ok(dir)
}

/// Whether `samples` evenly spaced keys strictly increase (a cheap hint for choosing a strategy; proves nothing).
pub fn looks_sorted(keys: &'static [i64], n: usize, samples: usize) -> (b: bool)
    requires keys@.len() == n,
{
    if n < 2 || samples < 2 {
        return true;
    }
    let stride = if n / samples > 1 { n / samples } else { 1 };
    let mut prev = keys[0];
    let mut r = stride;
    while r < n
        invariant keys@.len() == n, stride >= 1,
        decreases n - r,
    {
        let x = keys[r];
        if x <= prev {
            return false;
        }
        prev = x;
        r = if n - r > stride { r + stride } else { n };
    }
    keys[n - 1] >= prev
}

/// A row holding `k`, or none among the selected rows.
#[inline]
pub fn lookup(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires index_ok(*ix),
    ensures found_ok(*ix, k, r),
    no_unwind
{
    if ix.mode == LINEAR {
        let d = (k as i128) - (ix.base as i128);
        if 0 <= d && d < ix.n as i128 {
            proof { assert(ix.keys@[d as int] as int == ix.base as int + d); }
            return Some(d as usize);
        }
        proof {
            assert forall|x: int| 0 <= x < ix.n implies ix.keys@[x] != k by {
                assert(ix.keys@[x] as int == ix.base as int + x);
            }
        }
        return None;
    }
    if ix.mode == SORTED {
        return sorted_find(ix, k);
    }
    if ix.mode == RANGE {
        return range_find(ix, k);
    }
    if ix.mode == HASH {
        let r = hash_find(ix, k);
        proof {
            let p = hpart(k, ix.nparts as int);
            match r {
                Some(j) => {
                    assert(tsound(ix.parts@[p]@, ix.keys@, ix.n as int));
                    lemma_tfind_sound(ix.parts@[p]@, ix.keys@, ix.n as int, ix.mask, k, hhome(k, ix.mask), 0);
                },
                None => {
                    assert forall|x: int| 0 <= x < ix.n && #[trigger] word_bit(ix.sel@, x) implies ix.keys@[x] != k by {
                        assert(hfind(*ix, ix.keys@[x]) is Some);
                    }
                },
            }
        }
        return r;
    }
    let mut j: usize = 0;
    while j < ix.n
        invariant index_ok(*ix), j <= ix.n, forall|x: int| 0 <= x < j ==> ix.keys@[x] != k,
        decreases ix.n - j,
    {
        if ix.keys[j] == k {
            return Some(j);
        }
        j = j + 1;
    }
    None
}

// ------------------------------------------------------------------------------------------------ the RANGE index

/// The segments `b..a` that can hold key `k`: `a` counts the segments whose suffix minimum is at most `k`, `b` those
/// whose prefix maximum is below `k`.
fn range_bounds(smin: &Vec<i64>, pmax: &Vec<i64>, k: i64) -> (r: (usize, usize))
    requires
        smin@.len() == pmax@.len(),
        forall|s: int, t: int| 0 <= s <= t < smin@.len() ==> #[trigger] smin@[s] <= #[trigger] smin@[t],
        forall|s: int, t: int| 0 <= s <= t < pmax@.len() ==> #[trigger] pmax@[s] <= #[trigger] pmax@[t],
    ensures
        r.0 <= smin@.len(), r.1 <= pmax@.len(),
        forall|s: int| r.0 <= s < smin@.len() ==> #[trigger] smin@[s] > k,
        forall|s: int| 0 <= s < r.1 ==> #[trigger] pmax@[s] < k,
    no_unwind
{
    let ns = smin.len();
    let mut lo: usize = 0;
    let mut hi: usize = ns;
    while lo < hi
        invariant
            smin@.len() == ns, lo <= hi <= ns,
            forall|s: int, t: int| 0 <= s <= t < smin@.len() ==> #[trigger] smin@[s] <= #[trigger] smin@[t],
            forall|s: int| hi <= s < ns ==> #[trigger] smin@[s] > k,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if smin[mid] <= k {
            lo = mid + 1;
        } else {
            proof {
                assert forall|s: int| mid <= s < ns implies #[trigger] smin@[s] > k by {
                    assert(smin@[mid as int] <= smin@[s]);
                }
            }
            hi = mid;
        }
    }
    let a = lo;
    let mut lo: usize = 0;
    let mut hi: usize = ns;
    while lo < hi
        invariant
            pmax@.len() == ns, lo <= hi <= ns,
            forall|s: int, t: int| 0 <= s <= t < pmax@.len() ==> #[trigger] pmax@[s] <= #[trigger] pmax@[t],
            forall|s: int| 0 <= s < lo ==> #[trigger] pmax@[s] < k,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if pmax[mid] < k {
            proof {
                assert forall|s: int| 0 <= s < mid + 1 implies #[trigger] pmax@[s] < k by {
                    assert(pmax@[s] <= pmax@[mid as int]);
                }
            }
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    (a, lo)
}

/// A row holding `k` in a `RANGE` index: a linear search of the segments whose bounds admit `k`.
fn range_find(ix: &KeyIndex, k: i64) -> (r: Option<usize>)
    requires index_ok(*ix), ix.mode == RANGE,
    ensures found_ok(*ix, k, r),
    no_unwind
{
    let n = ix.n;
    let (a, b) = range_bounds(&ix.dir, &ix.rmax, k);
    if b >= a {
        proof {
            assert forall|x: int| 0 <= x < n implies ix.keys@[x] != k by {
                let s = x / RSEG as int;
                assert(ix.dir@[s] <= ix.keys@[x] && ix.keys@[x] <= ix.rmax@[s]);
            }
        }
        return None;
    }
    // rows `b * RSEG .. a * RSEG`, capped at `n`
    proof {
        assert(b <= n / RSEG ==> b * RSEG <= n) by (nonlinear_arith);
        assert(a <= n / RSEG ==> a * RSEG <= n) by (nonlinear_arith);
        assert(b > n / RSEG ==> b * RSEG >= n) by (nonlinear_arith);
        assert(a > n / RSEG ==> a * RSEG >= n) by (nonlinear_arith);
    }
    let lo = if b <= n / RSEG { b * RSEG } else { n };
    let hi = if a <= n / RSEG { a * RSEG } else { n };
    let mut j = if lo < hi { lo } else { hi };
    while j < hi
        invariant index_ok(*ix), ix.mode == RANGE, n == ix.n, lo <= j || j == hi, j <= hi, hi <= n,
            forall|x: int| lo <= x < j ==> ix.keys@[x] != k,
        decreases hi - j,
    {
        if ix.keys[j] == k {
            return Some(j);
        }
        j = j + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < n implies ix.keys@[x] != k by {
            let s = x / RSEG as int;
            assert(ix.dir@[s] <= ix.keys@[x] && ix.keys@[x] <= ix.rmax@[s]);
            if ix.keys@[x] == k {
                assert(s < a);
                assert(s >= b);
                assert(x >= b * RSEG) by (nonlinear_arith) requires s == x / 64, s >= b, x >= 0;
                assert(x < a * RSEG) by (nonlinear_arith) requires s == x / 64, s < a, x >= 0;
                assert(lo <= x < hi);
            }
        }
    }
    None
}

/// `x` lies at or beyond `k` (`strict`: beyond).
pub open spec fn past(x: i64, k: i64, strict: bool) -> bool { if strict { x > k } else { x >= k } }

#[inline]
fn past_exec(x: i64, k: i64, strict: bool) -> (b: bool)
    ensures b == past(x, k, strict),
    no_unwind
{
    if strict { x > k } else { x >= k }
}

/// The first entry of a non-decreasing `v` at or beyond `k`, galloping from entry `h` (a nearby earlier answer).
fn first_past(v: &Vec<i64>, k: i64, strict: bool, h: usize) -> (r: usize)
    requires forall|s: int, t: int| 0 <= s <= t < v@.len() ==> #[trigger] v@[s] <= #[trigger] v@[t],
    ensures
        r <= v@.len(),
        forall|s: int| 0 <= s < r ==> !past(#[trigger] v@[s], k, strict),
        forall|s: int| r <= s < v@.len() ==> past(#[trigger] v@[s], k, strict),
    no_unwind
{
    let n = v.len();
    let mut lo: usize = 0;
    let mut hi: usize = n;
    let mut step: usize = 1;
    let mut go = true;
    if h < n && !past_exec(v[h], k, strict) {
        proof {
            assert forall|s: int| 0 <= s < h + 1 implies !past(#[trigger] v@[s], k, strict) by { assert(v@[s] <= v@[h as int]); }
        }
        lo = h + 1;
        while go && lo < hi
            invariant
                n == v@.len(), lo <= hi <= n, step >= 1,
                forall|s: int, t: int| 0 <= s <= t < v@.len() ==> #[trigger] v@[s] <= #[trigger] v@[t],
                forall|s: int| 0 <= s < lo ==> !past(#[trigger] v@[s], k, strict),
                forall|s: int| hi <= s < n ==> past(#[trigger] v@[s], k, strict),
            decreases hi - lo,
        {
            let t = if hi - lo > step { lo + step } else { hi - 1 };
            if past_exec(v[t], k, strict) {
                proof {
                    assert forall|s: int| t <= s < n implies past(#[trigger] v@[s], k, strict) by { assert(v@[t as int] <= v@[s]); }
                }
                hi = t;
                go = false;
            } else {
                proof {
                    assert forall|s: int| 0 <= s < t + 1 implies !past(#[trigger] v@[s], k, strict) by { assert(v@[s] <= v@[t as int]); }
                }
                lo = t + 1;
                if step <= n / 2 { step = step * 2; }
            }
        }
    } else {
        if h < n {
            proof {
                assert forall|s: int| h <= s < n implies past(#[trigger] v@[s], k, strict) by { assert(v@[h as int] <= v@[s]); }
            }
            hi = h;
        }
        while go && lo < hi
            invariant
                n == v@.len(), lo <= hi <= n, step >= 1,
                forall|s: int, t: int| 0 <= s <= t < v@.len() ==> #[trigger] v@[s] <= #[trigger] v@[t],
                forall|s: int| 0 <= s < lo ==> !past(#[trigger] v@[s], k, strict),
                forall|s: int| hi <= s < n ==> past(#[trigger] v@[s], k, strict),
            decreases hi - lo,
        {
            let t = if hi - lo > step { hi - step } else { lo };
            if past_exec(v[t], k, strict) {
                proof {
                    assert forall|s: int| t <= s < n implies past(#[trigger] v@[s], k, strict) by { assert(v@[t as int] <= v@[s]); }
                }
                hi = t;
                if step <= n / 2 { step = step * 2; }
            } else {
                proof {
                    assert forall|s: int| 0 <= s < t + 1 implies !past(#[trigger] v@[s], k, strict) by { assert(v@[s] <= v@[t as int]); }
                }
                lo = t + 1;
                go = false;
            }
        }
    }
    // binary search of lo..hi
    while lo < hi
        invariant
            n == v@.len(), lo <= hi <= n,
            forall|s: int, t: int| 0 <= s <= t < v@.len() ==> #[trigger] v@[s] <= #[trigger] v@[t],
            forall|s: int| 0 <= s < lo ==> !past(#[trigger] v@[s], k, strict),
            forall|s: int| hi <= s < n ==> past(#[trigger] v@[s], k, strict),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if past_exec(v[mid], k, strict) {
            proof {
                assert forall|s: int| mid <= s < n implies past(#[trigger] v@[s], k, strict) by { assert(v@[mid as int] <= v@[s]); }
            }
            hi = mid;
        } else {
            proof {
                assert forall|s: int| 0 <= s < mid + 1 implies !past(#[trigger] v@[s], k, strict) by { assert(v@[s] <= v@[mid as int]); }
            }
            lo = mid + 1;
        }
    }
    lo
}

/// `range_find` with both segment bounds searched from segment `h` (the previous lookup's lower bound, when the keys
/// looked up rise slowly), and that bound for the next lookup.
pub fn range_find_from(ix: &KeyIndex, k: i64, h: usize) -> (r: (Option<usize>, usize))
    requires index_ok(*ix), ix.mode == RANGE,
    ensures found_ok(*ix, k, r.0),
    no_unwind
{
    let n = ix.n;
    let a = first_past(&ix.dir, k, true, h);
    let b = first_past(&ix.rmax, k, false, h);
    proof {
        assert forall|s: int| a <= s < ix.dir@.len() implies #[trigger] ix.dir@[s] > k by { assert(past(ix.dir@[s], k, true)); }
        assert forall|s: int| 0 <= s < b implies #[trigger] ix.rmax@[s] < k by { assert(!past(ix.rmax@[s], k, false)); }
    }
    if b >= a {
        proof {
            assert forall|x: int| 0 <= x < n implies ix.keys@[x] != k by {
                let s = x / RSEG as int;
                assert(ix.dir@[s] <= ix.keys@[x] && ix.keys@[x] <= ix.rmax@[s]);
            }
        }
        return (None, b);
    }
    proof {
        assert(b <= n / RSEG ==> b * RSEG <= n) by (nonlinear_arith);
        assert(a <= n / RSEG ==> a * RSEG <= n) by (nonlinear_arith);
        assert(b > n / RSEG ==> b * RSEG >= n) by (nonlinear_arith);
        assert(a > n / RSEG ==> a * RSEG >= n) by (nonlinear_arith);
    }
    let lo = if b <= n / RSEG { b * RSEG } else { n };
    let hi = if a <= n / RSEG { a * RSEG } else { n };
    let mut j = if lo < hi { lo } else { hi };
    while j < hi
        invariant index_ok(*ix), ix.mode == RANGE, n == ix.n, lo <= j || j == hi, j <= hi, hi <= n,
            forall|x: int| lo <= x < j ==> ix.keys@[x] != k,
        decreases hi - j,
    {
        if ix.keys[j] == k {
            return (Some(j), b);
        }
        j = j + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < n implies ix.keys@[x] != k by {
            let s = x / RSEG as int;
            assert(ix.dir@[s] <= ix.keys@[x] && ix.keys@[x] <= ix.rmax@[s]);
            if ix.keys@[x] == k {
                assert(s < a);
                assert(s >= b);
                assert(x >= b * RSEG) by (nonlinear_arith) requires s == x / 64, s >= b, x >= 0;
                assert(x < a * RSEG) by (nonlinear_arith) requires s == x / 64, s < a, x >= 0;
                assert(lo <= x < hi);
            }
        }
    }
    (None, b)
}

/// The number of segments a `RANGE` lookup of `k` scans (a hint for choosing the index).
pub fn range_span(ix: &KeyIndex, k: i64) -> (w: usize)
    requires index_ok(*ix), ix.mode == RANGE,
{
    let (a, b) = range_bounds(&ix.dir, &ix.rmax, k);
    if a > b { a - b } else { 0 }
}

/// The minimum and maximum keys of the segments `s_lo..s_hi` (`RSEG` rows each, the last one shorter).
pub struct RangeTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub s_lo: usize,
    pub s_hi: usize,
}

/// Every row of segments `s_lo..s_hi` has its key between its segment's entries of `mins` and `maxs`.
pub open spec fn seg_bounds(keys: Seq<i64>, n: int, s_lo: int, s_hi: int, mins: Seq<i64>, maxs: Seq<i64>) -> bool {
    &&& mins.len() == s_hi - s_lo && maxs.len() == s_hi - s_lo
    &&& forall|r: int| s_lo * RSEG <= r < s_hi * RSEG && r < n ==>
            mins[r / RSEG as int - s_lo] <= #[trigger] keys[r] && keys[r] <= maxs[r / RSEG as int - s_lo]
}

impl WorkerTask for RangeTask {
    type Output = (Vec<i64>, Vec<i64>);

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.s_lo <= self.s_hi
        &&& self.s_hi <= self.n / RSEG + 1
    }

    open spec fn post(&self, out: (Vec<i64>, Vec<i64>)) -> bool {
        seg_bounds(self.keys@, self.n as int, self.s_lo as int, self.s_hi as int, out.0@, out.1@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.s_lo as u64, self.s_hi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, Vec<i64>)) {
        let keys = self.keys;
        let n = self.n;
        let mut mins: Vec<i64> = Vec::with_capacity(self.s_hi - self.s_lo);
        let mut maxs: Vec<i64> = Vec::with_capacity(self.s_hi - self.s_lo);
        let mut s = self.s_lo;
        while s < self.s_hi
            invariant
                keys@.len() == n, self.s_lo <= s <= self.s_hi, self.s_hi <= n / RSEG + 1,
                mins@.len() == s - self.s_lo, maxs@.len() == s - self.s_lo,
                forall|r: int| self.s_lo * RSEG <= r < s * RSEG && r < n ==>
                    mins@[r / RSEG as int - self.s_lo] <= #[trigger] keys@[r] && keys@[r] <= maxs@[r / RSEG as int - self.s_lo],
            decreases self.s_hi - s,
        {
            proof { assert(s * RSEG <= n) by (nonlinear_arith) requires s < n / 64 + 1; }
            let lo = s * RSEG;
            let hi = if n - lo > RSEG { lo + RSEG } else { n };
            let mut mn = i64::MAX;
            let mut mx = i64::MIN;
            let mut r = lo;
            while r < hi
                invariant keys@.len() == n, lo <= r <= hi, hi <= n,
                    forall|x: int| lo <= x < r ==> mn <= #[trigger] keys@[x] && keys@[x] <= mx,
                decreases hi - r,
            {
                let k = keys[r];
                if k < mn { mn = k; }
                if k > mx { mx = k; }
                r = r + 1;
            }
            let ghost m0 = mins@;
            let ghost x0 = maxs@;
            mins.push(mn);
            maxs.push(mx);
            proof {
                assert forall|x: int| self.s_lo * RSEG <= x < (s + 1) * RSEG && x < n implies
                    mins@[x / RSEG as int - self.s_lo] <= #[trigger] keys@[x] && keys@[x] <= maxs@[x / RSEG as int - self.s_lo] by {
                    if x < s * RSEG {
                        assert(x / RSEG as int - self.s_lo != s - self.s_lo) by (nonlinear_arith) requires x < s * 64, x >= 0;
                        assert(mins@[x / RSEG as int - self.s_lo] == m0[x / RSEG as int - self.s_lo]);
                        assert(maxs@[x / RSEG as int - self.s_lo] == x0[x / RSEG as int - self.s_lo]);
                    } else {
                        assert(x / RSEG as int == s) by (nonlinear_arith) requires s * 64 <= x < (s + 1) * 64;
                        assert(lo <= x < hi);
                    }
                }
            }
            s = s + 1;
        }
        (mins, maxs)
    }
}

/// The `RANGE` index of a key column: segment minima and maxima in `workers` tasks, then the suffix minima and
/// prefix maxima.
pub fn range_index(keys: &'static [i64], n: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<KeyIndex, WorkerFailure>)
    requires keys@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ix) ==> index_ok(ix) && ix.keys == keys && ix.n == n && ix.mode == RANGE
        && ix.sel@ == ones(n as nat),
{
    let ns = n / RSEG + if n % RSEG != 0 { 1 } else { 0 };
    let mut tasks: Vec<RangeTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            keys@.len() == n, 1 <= workers <= MAX_WORKERS, k <= workers, tasks@.len() == k,
            ns == n / RSEG + if n % RSEG != 0 { 1int } else { 0int },
            lo == split_at(ns as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].keys == keys && tasks@[t].n == n
                && tasks@[t].s_lo == split_at(ns as int, workers as int, t)
                && tasks@[t].s_hi == split_at(ns as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(ns as int, workers as int, k as int); }
        let hi = range_end(ns, workers, k, lo);
        tasks.push(RangeTask { keys, n, s_lo: lo, s_hi: hi });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    // the segment bounds in order, with the prefix maxima
    let mut smin: Vec<i64> = Vec::with_capacity(ns);
    let mut pmax: Vec<i64> = Vec::with_capacity(ns);
    let mut run = i64::MIN;
    proof { lemma_split(ns as int, workers as int, 0); }
    let mut t: usize = 0;
    while t < workers
        invariant
            keys@.len() == n, 1 <= workers <= MAX_WORKERS, t <= workers, outs@.len() == workers, tasks0.len() == workers,
            ns == n / RSEG + if n % RSEG != 0 { 1int } else { 0int },
            forall|u: int| 0 <= u < workers ==> (#[trigger] tasks0[u]).post(outs@[u]) && tasks0[u].keys == keys
                && tasks0[u].n == n && tasks0[u].s_lo == split_at(ns as int, workers as int, u)
                && tasks0[u].s_hi == split_at(ns as int, workers as int, u + 1),
            smin@.len() == split_at(ns as int, workers as int, t as int), pmax@.len() == smin@.len(),
            forall|r: int| 0 <= r < n && r < smin@.len() * RSEG ==>
                smin@[r / RSEG as int] <= #[trigger] keys@[r] && keys@[r] <= pmax@[r / RSEG as int],
            forall|s: int, u: int| 0 <= s <= u < pmax@.len() ==> #[trigger] pmax@[s] <= #[trigger] pmax@[u],
            pmax@.len() > 0 ==> pmax@[pmax@.len() - 1] == run,
        decreases workers - t,
    {
        proof {
            lemma_split(ns as int, workers as int, t as int);
            assert(tasks0[t as int].post(outs@[t as int]));
        }
        let mins: &Vec<i64> = &outs[t].0;
        let maxs: &Vec<i64> = &outs[t].1;
        let m = mins.len();
        let ghost base = smin@.len();
        let mut i: usize = 0;
        while i < m
            invariant
                keys@.len() == n, m == mins@.len(), m == maxs@.len(), i <= m,
                base == split_at(ns as int, workers as int, t as int),
                m == split_at(ns as int, workers as int, t + 1) - base,
                seg_bounds(keys@, n as int, base as int, base + m, mins@, maxs@),
                smin@.len() == base + i, pmax@.len() == smin@.len(),
                forall|r: int| 0 <= r < n && r < smin@.len() * RSEG ==>
                    smin@[r / RSEG as int] <= #[trigger] keys@[r] && keys@[r] <= pmax@[r / RSEG as int],
                forall|s: int, u: int| 0 <= s <= u < pmax@.len() ==> #[trigger] pmax@[s] <= #[trigger] pmax@[u],
                pmax@.len() > 0 ==> pmax@[pmax@.len() - 1] == run,
            decreases m - i,
        {
            let ghost p0 = pmax@;
            let ghost q0 = smin@;
            if maxs[i] > run { run = maxs[i]; }
            smin.push(mins[i]);
            pmax.push(run);
            proof {
                assert forall|r: int| 0 <= r < n && r < smin@.len() * RSEG implies
                    smin@[r / RSEG as int] <= #[trigger] keys@[r] && keys@[r] <= pmax@[r / RSEG as int] by {
                    if r < q0.len() * RSEG {
                        assert(r / (RSEG as int) < q0.len()) by (nonlinear_arith) requires r < q0.len() * 64, r >= 0;
                        assert(smin@[r / RSEG as int] == q0[r / RSEG as int]);
                        assert(pmax@[r / RSEG as int] == p0[r / RSEG as int]);
                    } else {
                        assert(r / RSEG as int == q0.len()) by (nonlinear_arith)
                            requires q0.len() * 64 <= r < (q0.len() + 1) * 64;
                        assert(base * RSEG <= r < (base + m) * RSEG) by (nonlinear_arith)
                            requires q0.len() == base + i, i < m, q0.len() * 64 <= r < (q0.len() + 1) * 64;
                        assert(mins@[r / RSEG as int - base] <= keys@[r] && keys@[r] <= maxs@[r / RSEG as int - base]);
                    }
                }
                assert forall|s: int, u: int| 0 <= s <= u < pmax@.len() implies #[trigger] pmax@[s] <= #[trigger] pmax@[u] by {
                    if u < p0.len() { assert(pmax@[s] == p0[s] && pmax@[u] == p0[u]); }
                    else if s < p0.len() { assert(pmax@[s] == p0[s]); assert(p0[s] <= p0[p0.len() - 1]); }
                }
            }
            i = i + 1;
        }
        t = t + 1;
    }
    proof { lemma_split(ns as int, workers as int, (workers - 1) as int); }
    // the suffix minima, from the last segment back
    let ghost q1 = smin@;
    let mut s = smin.len();
    let mut low = i64::MAX;
    while s > 0
        invariant
            smin@.len() == q1.len(), s <= q1.len(),
            forall|x: int| 0 <= x < s ==> #[trigger] smin@[x] == q1[x],
            forall|x: int| s <= x < q1.len() ==> #[trigger] smin@[x] <= q1[x],
            forall|x: int, u: int| s <= x <= u < q1.len() ==> #[trigger] smin@[x] <= #[trigger] smin@[u],
            s < q1.len() ==> smin@[s as int] == low,
            forall|x: int| s <= x < q1.len() ==> low <= #[trigger] smin@[x],
        decreases s,
    {
        s = s - 1;
        let v = smin[s];
        if v < low { low = v; }
        let ghost z0 = smin@;
        smin.set(s, low);
        proof {
            assert forall|x: int, u: int| s <= x <= u < q1.len() implies #[trigger] smin@[x] <= #[trigger] smin@[u] by {
                if x == s as int { if u > x { assert(z0[u] == smin@[u]); } } else { assert(z0[x] == smin@[x] && z0[u] == smin@[u]); }
            }
        }
    }
    proof {
        assert forall|r: int| 0 <= r < n implies smin@[r / RSEG as int] <= #[trigger] keys@[r] && keys@[r] <= pmax@[r / RSEG as int] by {
            assert(r < q1.len() * RSEG);
            assert(q1[r / RSEG as int] <= keys@[r]);
        }
        assert(smin@.len() * RSEG >= n);
    }
    let sel = all_rows(n);
    proof { assert(sel@ =~= ones(n as nat)); }
    Ok(KeyIndex { keys, n, rmax: pmax, mode: RANGE, base: 0, top: 0, slope: 0, dir: smin, nparts: 1, mask: 0,
        parts: Vec::new(), sel: Ghost(sel@) })
}

// ------------------------------------------------------------------------------------------------ the layout pass

/// One task of the layout pass: whether the keys of rows `cut(s_lo)..cut(s_hi)` (segments `s_lo..s_hi`) rise by
/// one, whether they strictly increase, and the keys of the segments' first rows.
pub struct LayoutTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub s_lo: usize,
    pub s_hi: usize,
}

pub open spec fn steps_one(keys: Seq<i64>, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r && r + 1 < hi ==> #[trigger] keys[r + 1] as int == keys[r] as int + 1
}

pub open spec fn steps_up(keys: Seq<i64>, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r && r + 1 < hi ==> #[trigger] keys[r] < keys[r + 1]
}

/// The first row of segment `s`, capped at `n`.
pub open spec fn cut(s: int, n: int) -> int { if s * SEG < n { s * SEG } else { n } }

/// `cut(s, n)`, computed without overflow.
fn cut_exec(s: usize, n: usize) -> (r: usize)
    ensures r as int == cut(s as int, n as int),
    no_unwind
{
    if s > n / SEG {
        proof { assert(s * SEG >= n) by (nonlinear_arith) requires s > n / SEG; }
        n
    } else {
        proof { assert(s * SEG <= n) by (nonlinear_arith) requires s <= n / SEG; }
        if s * SEG < n { s * SEG } else { n }
    }
}

/// The +1 and increasing tests of the pairs `(r, r + 1)` inside `from..end`.
fn check_steps(keys: &[i64], n: usize, from: usize, end: usize) -> (r: (bool, bool))
    requires keys@.len() == n, from < end <= n,
    ensures
        r.0 ==> r.1 && steps_one(keys@, from as int, end as int),
        r.1 ==> steps_up(keys@, from as int, end as int),
    no_unwind
{
    let mut a = keys[from];
    let mut lin = true;
    let mut up = true;
    let mut r = from;
    while r + 1 < end
        invariant
            keys@.len() == n, from <= r < end, end <= n, a == keys@[r as int],
            lin ==> up,
            lin ==> steps_one(keys@, from as int, r + 1),
            up ==> steps_up(keys@, from as int, r + 1),
        decreases end - r,
    {
        let b = keys[r + 1];
        if b <= a {
            return (false, false);
        }
        if (b as i128) - (a as i128) != 1 {
            lin = false;
        }
        a = b;
        r = r + 1;
    }
    (lin, up)
}

pub open spec fn seg_lo(t: LayoutTask) -> int { cut(t.s_lo as int, t.n as int) }
pub open spec fn seg_hi(t: LayoutTask) -> int { cut(t.s_hi as int, t.n as int) }

impl WorkerTask for LayoutTask {
    type Output = (bool, bool, Vec<i64>);

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.s_lo <= self.s_hi
        &&& self.s_lo < self.s_hi ==> (self.s_hi - 1) * SEG < self.n
    }

    open spec fn post(&self, out: (bool, bool, Vec<i64>)) -> bool {
        &&& out.0 ==> out.1 && steps_one(self.keys@, seg_lo(*self), seg_hi(*self))
        &&& out.1 ==> steps_up(self.keys@, seg_lo(*self), seg_hi(*self))
        &&& out.2@.len() == self.s_hi - self.s_lo
        &&& out.1 ==> forall|i: int| 0 <= i < out.2@.len() ==> #[trigger] out.2@[i] == self.keys@[(self.s_lo + i) * SEG]
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.s_lo as u64, self.s_hi as u64)
    }

    fn run(self) -> (out: (bool, bool, Vec<i64>)) {
        let keys = self.keys;
        let n = self.n;
        let mut out: Vec<i64> = Vec::with_capacity(self.s_hi - self.s_lo);
        if self.s_lo >= self.s_hi {
            return (true, true, out);
        }
        proof {
            assert(self.s_lo * SEG < n) by (nonlinear_arith) requires self.s_lo < self.s_hi, (self.s_hi - 1) * SEG < n;
            assert(seg_lo(self) == self.s_lo * SEG);
        }
        let lo0 = self.s_lo * SEG;
        let hi0 = cut_exec(self.s_hi, n);
        proof { assert(lo0 < hi0); }
        // the samples
        let mut s = self.s_lo;
        while s < self.s_hi
            invariant
                keys@.len() == n, self.s_lo <= s <= self.s_hi, (self.s_hi - 1) * SEG < n,
                out@.len() == s - self.s_lo,
                forall|i: int| 0 <= i < s - self.s_lo ==> #[trigger] out@[i] == keys@[(self.s_lo + i) * SEG],
            decreases self.s_hi - s,
        {
            proof { assert(s * SEG < n) by (nonlinear_arith) requires s < self.s_hi, (self.s_hi - 1) * SEG < n; }
            let ghost out0 = out@;
            out.push(keys[s * SEG]);
            proof {
                assert forall|i: int| 0 <= i < s + 1 - self.s_lo implies #[trigger] out@[i] == keys@[(self.s_lo + i) * SEG] by {
                    if i < s - self.s_lo { assert(out@[i] == out0[i]); }
                }
            }
            s = s + 1;
        }
        // the steps
        let (lin, up) = check_steps(keys, n, lo0, hi0);
        (lin, up, out)
    }
}

/// Adjacent steps of one give `key = base + row`.
proof fn lemma_lin(keys: Seq<i64>, n: int, r: int)
    requires steps_one(keys, 0, n), 0 <= r < n, keys.len() == n,
    ensures keys[r] as int == keys[0] as int + r,
    decreases r,
{
    if r > 0 {
        lemma_lin(keys, n, r - 1);
        assert(keys[(r - 1) + 1] as int == keys[r - 1] as int + 1);
    }
}

/// Adjacent increases give a sorted column.
proof fn lemma_up(keys: Seq<i64>, n: int, i: int, j: int)
    requires steps_up(keys, 0, n), 0 <= i < j < n, keys.len() == n,
    ensures keys[i] < keys[j],
    decreases j - i,
{
    assert(keys[(j - 1)] < keys[(j - 1) + 1]);
    if j - 1 > i {
        lemma_up(keys, n, i, j - 1);
    }
}


/// What the layout pass found: linear (`lin`), sorted with its directory (`up`, `dir`), or neither.
pub struct Layout {
    pub lin: bool,
    pub up: bool,
    pub dir: Vec<i64>,
}

pub open spec fn layout_ok(l: Layout, keys: Seq<i64>, n: int) -> bool {
    &&& l.lin ==> l.up && steps_one(keys, 0, n)
    &&& l.up ==> steps_up(keys, 0, n) && seg_dir_ok(l.dir@, keys, n)
}

/// Increasing steps over `0..a1` and `a1..a2` and the pair across `a1` give increasing steps over `0..a2`.
proof fn lemma_join_up(keys: Seq<i64>, a1: int, a2: int)
    requires
        0 <= a1 <= a2, steps_up(keys, 0, a1), steps_up(keys, a1, a2),
        0 < a1 < a2 ==> keys[a1 - 1] < keys[a1],
    ensures steps_up(keys, 0, a2),
{
    assert forall|r: int| 0 <= r && r + 1 < a2 implies #[trigger] keys[r] < keys[r + 1] by {
        if r + 1 < a1 {
        } else if r + 1 == a1 {
        } else {
            assert(a1 <= r);
        }
    }
}

/// The same for steps of one.
proof fn lemma_join_one(keys: Seq<i64>, a1: int, a2: int)
    requires
        0 <= a1 <= a2, steps_one(keys, 0, a1), steps_one(keys, a1, a2),
        0 < a1 < a2 ==> keys[a1] as int == keys[a1 - 1] as int + 1,
    ensures steps_one(keys, 0, a2),
{
    assert forall|r: int| 0 <= r && r + 1 < a2 implies #[trigger] keys[r + 1] as int == keys[r] as int + 1 by {
        if r + 1 < a1 {
        } else if r + 1 == a1 {
        } else {
            assert(a1 <= r);
        }
    }
}

/// One range of the layout pass merged after the ranges before it (`a1..a2` its rows, `s_lo` its first segment).
#[verifier::rlimit(150)]
fn merge_range(keys: &[i64], n: usize, a1: usize, a2: usize, s_lo: usize, lin: bool, up: bool, dir: &mut Vec<i64>,
    samples: &Vec<i64>, l1: bool, u1: bool) -> (r: (bool, bool))
    requires
        keys@.len() == n, a1 <= a2 <= n,
        lin ==> up,
        lin ==> steps_one(keys@, 0, a1 as int),
        up ==> steps_up(keys@, 0, a1 as int) && old(dir)@.len() == s_lo
            && forall|i: int| 0 <= i < old(dir)@.len() ==> #[trigger] old(dir)@[i] == keys@[i * SEG],
        l1 ==> u1 && steps_one(keys@, a1 as int, a2 as int),
        u1 ==> steps_up(keys@, a1 as int, a2 as int)
            && forall|i: int| 0 <= i < samples@.len() ==> #[trigger] samples@[i] == keys@[(s_lo + i) * SEG],
    ensures
        r.0 ==> r.1,
        r.0 ==> steps_one(keys@, 0, a2 as int),
        r.1 ==> steps_up(keys@, 0, a2 as int) && final(dir)@.len() == s_lo + samples@.len()
            && forall|i: int| 0 <= i < final(dir)@.len() ==> #[trigger] final(dir)@[i] == keys@[i * SEG],
{
    if !(up && u1) {
        return (false, false);
    }
    let mut bl = true;
    let mut bu = true;
    if a1 > 0 && a1 < a2 {
        let a = keys[a1 - 1];
        let b = keys[a1];
        bu = a < b;
        bl = (b as i128) - (a as i128) == 1;
    }
    let ghost dir0 = dir@;
    let ns = samples.len();
    let mut i: usize = 0;
    while i < ns
        invariant
            ns == samples@.len(), i <= ns, dir@.len() == dir0.len() + i,
            forall|x: int| 0 <= x < dir0.len() ==> #[trigger] dir@[x] == dir0[x],
            forall|x: int| 0 <= x < i ==> #[trigger] dir@[dir0.len() + x] == samples@[x],
        decreases ns - i,
    {
        dir.push(samples[i]);
        i = i + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < dir@.len() implies #[trigger] dir@[x] == keys@[x * SEG] by {
            if x >= dir0.len() {
                let y = x - dir0.len();
                assert(dir@[dir0.len() + y] == samples@[y]);
                assert(s_lo + y == x);
            } else {
                assert(dir@[x] == dir0[x]);
            }
        }
        if bu {
            lemma_join_up(keys@, a1 as int, a2 as int);
        }
        if lin && l1 && bl && bu {
            lemma_join_one(keys@, a1 as int, a2 as int);
        }
    }
    (lin && l1 && bl && bu, bu)
}

/// The layout pass over `keys` (`n` rows) in `workers` tasks of whole segments.
pub fn layout(keys: &'static [i64], n: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Layout, WorkerFailure>)
    requires keys@.len() == n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(l) ==> layout_ok(l, keys@, n as int),
{
    let nseg = n / SEG + if n % SEG != 0 { 1 } else { 0 };
    proof {
        assert(nseg * SEG >= n) by (nonlinear_arith) requires nseg == n / SEG + if n % SEG != 0 { 1int } else { 0int };
        assert(nseg == 0 || (nseg - 1) * SEG < n) by (nonlinear_arith) requires nseg == n / SEG + if n % SEG != 0 { 1int } else { 0int };
    }
    let mut tasks: Vec<LayoutTask> = Vec::new();
    let mut s_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            keys@.len() == n, 1 <= workers <= MAX_WORKERS, k <= workers,
            nseg == 0 || (nseg - 1) * SEG < n,
            tasks@.len() == k, s_lo == split_at(nseg as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].keys == keys && tasks@[t].n == n
                && tasks@[t].s_lo == split_at(nseg as int, workers as int, t)
                && tasks@[t].s_hi == split_at(nseg as int, workers as int, t + 1),
        decreases workers - k,
    {
        let s_hi = range_end(nseg, workers, k, s_lo);
        proof {
            if s_lo < s_hi {
                assert((s_hi - 1) * SEG < n) by (nonlinear_arith) requires s_hi <= nseg, s_lo < s_hi, (nseg - 1) * SEG < n;
            }
        }
        tasks.push(LayoutTask { keys, n, s_lo, s_hi });
        s_lo = s_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof { lemma_split(nseg as int, workers as int, 0); }
    // combine in range order: the flags, the pair across each range boundary, the directory
    let mut lin = true;
    let mut up = true;
    let mut dir: Vec<i64> = Vec::new();
    let mut s_lo: usize = 0;
    let mut t: usize = 0;
    while t < workers
        invariant
            keys@.len() == n, 1 <= workers <= MAX_WORKERS, t <= workers,
            outs@ == outs0, outs0.len() == workers, tasks0.len() == workers,
            s_lo == split_at(nseg as int, workers as int, t as int),
            forall|u: int| 0 <= u < workers ==> (#[trigger] tasks0[u]).keys == keys && tasks0[u].n == n
                && tasks0[u].s_lo == split_at(nseg as int, workers as int, u)
                && tasks0[u].s_hi == split_at(nseg as int, workers as int, u + 1)
                && tasks0[u].post(outs0[u]),
            lin ==> up,
            lin ==> steps_one(keys@, 0, cut(s_lo as int, n as int)),
            up ==> steps_up(keys@, 0, cut(s_lo as int, n as int)),
            up ==> dir@.len() == s_lo,
            up ==> forall|i: int| 0 <= i < dir@.len() ==> #[trigger] dir@[i] == keys@[i * SEG],
        decreases workers - t,
    {
        proof { lemma_split(nseg as int, workers as int, t as int); }
        let s_hi = range_end(nseg, workers, t, s_lo);
        let ghost tk = tasks0[t as int];
        let l1 = outs[t].0;
        let u1 = outs[t].1;
        let samples: &Vec<i64> = &outs[t].2;
        let a1 = cut_exec(s_lo, n);
        let a2 = cut_exec(s_hi, n);
        proof {
            assert(tk.post(outs0[t as int]));
            assert(seg_lo(tk) == a1 && seg_hi(tk) == a2);
            assert(a1 <= a2) by (nonlinear_arith) requires s_lo <= s_hi, a1 == cut(s_lo as int, n as int), a2 == cut(s_hi as int, n as int);
            assert(samples@ == outs0[t as int].2@);
            assert(samples@.len() == s_hi - s_lo);
        }
        let (l2, u2) = merge_range(keys, n, a1, a2, s_lo, lin, up, &mut dir, samples, l1, u1);
        lin = l2;
        up = u2;
        s_lo = s_hi;
        t = t + 1;
    }
    proof {
        assert(s_lo == nseg);
        assert(cut(nseg as int, n as int) == n);
        if up {
            assert(dir@.len() * SEG >= n);
            assert forall|i: int| 0 <= i < dir@.len() implies i * SEG < n && #[trigger] dir@[i] == keys@[i * SEG] by {
                assert(i * SEG < n) by (nonlinear_arith) requires 0 <= i < nseg, nseg == 0 || (nseg - 1) * SEG < n;
            }
        }
    }
    Ok(Layout { lin, up, dir })
}

/// The `LINEAR` or `SORTED` index the layout allows (`SORTED` only when `allow_sorted`), else none.
pub fn ordered_index(keys: &'static [i64], n: usize, lay: Layout, allow_sorted: bool) -> (r: Option<KeyIndex>)
    requires keys@.len() == n, layout_ok(lay, keys@, n as int),
    ensures r matches Some(ix) ==> index_ok(ix) && ix.keys == keys && ix.n == n && ix.sel@ == ones(n as nat) && ix.mode != GUESS,
{
    if lay.lin && n > 0 {
        let base = keys[0];
        proof {
            assert forall|r: int| 0 <= r < n implies #[trigger] keys@[r] as int == base as int + r by {
                lemma_lin(keys@, n as int, r);
            }
        }
        return Some(KeyIndex { keys, n, rmax: Vec::new(), mode: LINEAR, base, top: 0, slope: 0, dir: Vec::new(), nparts: 1, mask: 0, parts: Vec::new(),
            sel: Ghost(ones(n as nat)) });
    }
    if lay.up && allow_sorted {
        proof {
            assert forall|i: int, j: int| 0 <= i < j < keys@.len() implies keys@[i] < keys@[j] by {
                lemma_up(keys@, n as int, i, j);
            }
        }
        let (base, top, slope) = if n > 0 {
            let a = keys[0];
            let b = keys[n - 1];
            let span = ((b as i128) - (a as i128)) as u128;
            let s = if span > 0 { ((n as u128 - 1) * 0x1_0000_0000u128) / span } else { 0 };
            (a, b, if s > 0x1_0000_0000u128 { 0x1_0000_0000u64 } else { s as u64 })
        } else {
            (0, 0, 0)
        };
        return Some(KeyIndex { keys, n, rmax: Vec::new(), mode: SORTED, base, top, slope, dir: lay.dir, nparts: 1, mask: 0, parts: Vec::new(),
            sel: Ghost(ones(n as nat)) });
    }
    None
}

// ------------------------------------------------------------------------------------------------ the hash build

/// Phase 1: per partition, the selected rows of `lo..hi`.
pub struct CountTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub sel: Arc<Vec<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
}

impl WorkerTask for CountTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.lo <= self.hi <= self.n
        &&& 1 <= self.np <= MAX_WORKERS
        &&& (*self.sel)@.len() * 64 >= self.n
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        out@.len() == self.np
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let sel: &Vec<u64> = &*self.sel;
        let mut out = zeros_usize(self.np);
        let mut r = self.lo;
        while r < self.hi
            invariant
                self.keys@.len() == self.n, self.lo <= r <= self.hi, self.hi <= self.n, 1 <= self.np <= MAX_WORKERS,
                out@.len() == self.np, sel@ == (*self.sel)@, sel@.len() * 64 >= self.n,
            decreases self.hi - r,
        {
            proof { assert(r / 64 < sel@.len()) by (nonlinear_arith) requires r < self.n, sel@.len() * 64 >= self.n; }
            if sel_bit(sel, r) {
                let p = hpart_of(self.keys[r], self.np);
                let c = out[p];
                if c < usize::MAX {
                    work::put(&mut out, p, c + 1);
                }
            }
            r = r + 1;
        }
        out
    }
}

/// Phase 2: the selected rows of `lo..hi`, grouped by partition at the positions `cur[p]..end[p]` of a buffer of
/// `total` entries.
pub struct ScatterTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub sel: Arc<Vec<u64>>,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
    pub cur: Vec<usize>,
    pub end: Vec<usize>,
    pub total: usize,
}

impl WorkerTask for ScatterTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.lo <= self.hi <= self.n
        &&& 1 <= self.np <= MAX_WORKERS
        &&& self.cur@.len() == self.np
        &&& self.end@.len() == self.np
        &&& (*self.sel)@.len() * 64 >= self.n
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        out@.len() == self.total
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let sel: &Vec<u64> = &*self.sel;
        let mut cur = self.cur;
        let end = self.end;
        let mut buf = zeros_usize(self.total);
        let ghost blen = buf@.len();
        let nb = buf.len();
        let mut r = self.lo;
        while r < self.hi
            invariant
                self.keys@.len() == self.n, self.lo <= r <= self.hi, self.hi <= self.n, 1 <= self.np <= MAX_WORKERS,
                cur@.len() == self.np, end@.len() == self.np, buf@.len() == blen, nb == blen,
                sel@ == (*self.sel)@, sel@.len() * 64 >= self.n,
            decreases self.hi - r,
        {
            proof { assert(r / 64 < sel@.len()) by (nonlinear_arith) requires r < self.n, sel@.len() * 64 >= self.n; }
            if sel_bit(sel, r) {
                let p = hpart_of(self.keys[r], self.np);
                let c = cur[p];
                if c < end[p] && c < nb {
                    work::put(&mut buf, c, r);
                    work::put(&mut cur, p, c + 1);
                }
            }
            r = r + 1;
        }
        buf
    }
}

/// Insert key `k` of row `row` at the first empty slot of its probe sequence (a full table is left unchanged).
fn insert(table: &mut Vec<i64>, mask: u64, k: i64, row: usize, Ghost(keys): Ghost<Seq<i64>>, Ghost(n): Ghost<int>)
    requires
        old(table)@.len() == 2 * (mask + 1), mask < 0x1_0000_0000_0000, tsound(old(table)@, keys, n),
        keys.len() == n, row < n, n < 0x4000_0000_0000_0000, keys[row as int] == k,
    ensures final(table)@.len() == old(table)@.len(), tsound(final(table)@, keys, n),
    no_unwind
{
    let home = ((k as u64).wrapping_mul(HMUL) >> 32) & mask;
    let tl = table.len();
    let mut d: u64 = 0;
    while d <= mask
        invariant
            table@.len() == 2 * (mask + 1), old(table)@.len() == 2 * (mask + 1), tl == table@.len(), mask < 0x1_0000_0000_0000, tsound(table@, keys, n),
            keys.len() == n, row < n, n < 0x4000_0000_0000_0000, keys[row as int] == k, d <= mask + 1,
        decreases mask + 1 - d,
    {
        let s = home.wrapping_add(d) & mask;
        proof {
            assert(home.wrapping_add(d) & mask <= mask) by (bit_vector);
            assert(2 * s + 1 < tl);
        }
        let i = 2 * (s as usize);
        if table[i + 1] == 0 {
            let ghost t0 = table@;
            proof { assert(t0[i + 1] == 0); }
            work::put(table, i, k);
            let ghost t1 = table@;
            proof {
                assert(t1 == t0.update(i as int, k));
                assert forall|j: int| 0 <= j < t1.len() && j % 2 == 1 && #[trigger] t1[j] != 0 implies
                    0 < t1[j] <= n && keys[t1[j] - 1] == t1[j - 1] by {
                    assert(j != i as int);
                    assert(t1[j] == t0[j]);
                    assert(j != i + 1);
                    assert(j - 1 != i as int);
                    assert(t1[j - 1] == t0[j - 1]);
                    assert(t0[j] != 0);
                }
            }
            proof { assert(row < n); assert((row as i64) as int == row as int); }
            let v: i64 = row as i64 + 1;
            work::put(table, i + 1, v);
            proof {
                let t2 = table@;
                assert(t2 == t1.update(i + 1, v));
                assert(t1[i as int] == k);
                assert forall|j: int| 0 <= j < t2.len() && j % 2 == 1 && #[trigger] t2[j] != 0 implies
                    0 < t2[j] <= n && keys[t2[j] - 1] == t2[j - 1] by {
                    if j == i + 1 {
                        assert(t2[j] == v);
                        assert(v - 1 == row as int);
                        assert(t2[j - 1] == t1[i as int]);
                    } else {
                        assert(t2[j] == t1[j]);
                        assert(j - 1 != i + 1);
                        assert(t2[j - 1] == t1[j - 1]);
                    }
                }
            }
            return;
        }
        d = d + 1;
    }
}

/// An empty table of `mask + 1` slots of `(key, row + 1)` (every entry zero), allocated by the task that fills it.
fn empty_table(mask: u64, Ghost(keys): Ghost<Seq<i64>>, Ghost(n): Ghost<int>) -> (t: Vec<i64>)
    requires mask < 0x1_0000_0000_0000, 2 * (mask + 1) <= usize::MAX,
    ensures t@.len() == 2 * (mask + 1), tsound(t@, keys, n),
{
    let cap = mask + 1;
    let t = zeros_i64(2 * (cap as usize));
    proof {
        assert forall|j: int| 0 <= j < t@.len() && j % 2 == 1 && #[trigger] t@[j] != 0 implies
            0 < t@[j] <= n && keys[t@[j] - 1] == t@[j - 1] by {}
    }
    t
}

/// Phase 3: the table of partition `p` from every task's rows of that partition.
pub struct BuildTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub p: usize,
    pub bufs: Arc<Vec<Vec<usize>>>,
    pub starts: Arc<Vec<Vec<usize>>>,
    pub mask: u64,
}

impl WorkerTask for BuildTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.n < 0x4000_0000_0000_0000
        &&& self.mask < 0x1_0000_0000_0000
        &&& 2 * (self.mask + 1) <= usize::MAX
    }

    open spec fn post(&self, out: Vec<i64>) -> bool {
        out@.len() == 2 * (self.mask + 1) && tsound(out@, self.keys@, self.n as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: Vec<i64>) {
        let bufs: &Vec<Vec<usize>> = &*self.bufs;
        let starts: &Vec<Vec<usize>> = &*self.starts;
        let mut table = empty_table(self.mask, Ghost(self.keys@), Ghost(self.n as int));
        let nt = if bufs.len() < starts.len() { bufs.len() } else { starts.len() };
        let p = self.p;
        let mut t: usize = 0;
        while t < nt
            invariant
                self.keys@.len() == self.n, self.n < 0x4000_0000_0000_0000, self.mask < 0x1_0000_0000_0000,
                table@.len() == 2 * (self.mask + 1), tsound(table@, self.keys@, self.n as int),
                nt <= bufs@.len(), nt <= starts@.len(), t <= nt,
            decreases nt - t,
        {
            let st: &Vec<usize> = &starts[t];
            let bf: &Vec<usize> = &bufs[t];
            if p < st.len() && p + 1 < st.len() {
                let a = st[p];
                let b = st[p + 1];
                let nb = bf.len();
                let mut x = a;
                while x < b
                    invariant
                        self.keys@.len() == self.n, self.n < 0x4000_0000_0000_0000, self.mask < 0x1_0000_0000_0000,
                        table@.len() == 2 * (self.mask + 1), tsound(table@, self.keys@, self.n as int),
                        nb == bf@.len(), a <= x <= b || (x == a && a > b),
                    decreases b - x,
                {
                    if x < nb {
                        let row = bf[x];
                        if row < self.n {
                            insert(&mut table, self.mask, self.keys[row], row, Ghost(self.keys@), Ghost(self.n as int));
                        }
                    }
                    x = x + 1;
                }
            }
            t = t + 1;
        }
        table
    }
}

/// The certificate: every selected row of `lo..hi` is found.
pub struct CertTask {
    pub ix: Arc<KeyIndex>,
    pub sel: Arc<Vec<u64>>,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for CertTask {
    type Output = bool;

    open spec fn pre(&self) -> bool {
        &&& hwf(*self.ix) && hsound(*self.ix)
        &&& (*self.ix).keys@.len() == (*self.ix).n
        &&& self.lo <= self.hi <= (*self.ix).n
        &&& (*self.sel)@ == (*self.ix).sel@
        &&& (*self.sel)@.len() * 64 >= (*self.ix).n
    }

    open spec fn post(&self, out: bool) -> bool {
        out ==> forall|r: int| self.lo <= r < self.hi && #[trigger] word_bit((*self.ix).sel@, r) ==> hfind(*self.ix, (*self.ix).keys@[r]) is Some
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: bool) {
        let ix: &KeyIndex = &*self.ix;
        let sel: &Vec<u64> = &*self.sel;
        let mut r = self.lo;
        while r < self.hi
            invariant
                hwf(*ix), hsound(*ix), ix.keys@.len() == ix.n, self.lo <= r <= self.hi, self.hi <= ix.n, *ix == *self.ix,
                sel@ == ix.sel@, sel@.len() * 64 >= ix.n,
                forall|x: int| self.lo <= x < r && #[trigger] word_bit(ix.sel@, x) ==> hfind(*ix, ix.keys@[x]) is Some,
            decreases self.hi - r,
        {
            proof { assert(r / 64 < sel@.len()) by (nonlinear_arith) requires r < ix.n, sel@.len() * 64 >= ix.n; }
            if sel_bit(sel, r) {
                if hash_find(ix, ix.keys[r]).is_none() {
                    return false;
                }
            }
            r = r + 1;
        }
        true
    }
}

/// Whether table `t` holds `k` (exactly `tfind(..) is Some`).
fn table_has(t: &Vec<i64>, mask: u64, k: i64) -> (b: bool)
    requires t@.len() == 2 * (mask + 1), mask < 0x1_0000_0000_0000,
    ensures b == (tfind(t@, mask, k, hhome(k, mask), 0) is Some),
    no_unwind
{
    let tl = t.len();
    let home = ((k as u64).wrapping_mul(HMUL) >> 32) & mask;
    let ghost tv = t@;
    let mut d: u64 = 0;
    while d <= mask
        invariant
            tv == t@, t@.len() == 2 * (mask + 1), tl == tv.len(), mask < 0x1_0000_0000_0000, home == hhome(k, mask), d <= mask + 1,
            (tfind(tv, mask, k, home, 0) is Some) == (tfind(tv, mask, k, home, d as int) is Some),
        decreases mask + 1 - d,
    {
        let s = home.wrapping_add(d) & mask;
        proof {
            assert(home.wrapping_add(d) & mask <= mask) by (bit_vector);
            assert(s as int == hslot(home, d as int, mask));
            assert(2 * s + 1 < tl);
        }
        let i = 2 * (s as usize);
        proof {
            assert(tfind(tv, mask, k, home, d as int) == (if tv[i + 1] == 0 { None } else if tv[i as int] == k {
                Some(tv[i + 1] - 1) } else { tfind(tv, mask, k, home, d + 1) }));
        }
        if t[i + 1] == 0 {
            return false;
        }
        if t[i] == k {
            return true;
        }
        d = d + 1;
    }
    false
}

/// Table `t` holds key `k`.
pub open spec fn tfound(t: Seq<i64>, mask: u64, k: i64) -> bool { tfind(t, mask, k, hhome(k, mask), 0) is Some }

/// The rows `64 w + u` of the set bits `u` of `x` whose key falls in partition `p` are found in `table`.
fn check_word(table: &Vec<i64>, keys: &[i64], n: usize, x: u64, w: usize, p: usize, np: usize, mask: u64) -> (ok: bool)
    requires
        keys@.len() == n, table@.len() == 2 * (mask + 1), mask < 0x1_0000_0000_0000, 1 <= np <= MAX_WORKERS,
        w * 64 + 63 < 0x8000_0000_0000_0000, w <= n / 64, n < 0x4000_0000_0000_0000,
    ensures
        ok ==> forall|u: u64| u < 64 && #[trigger] bit(x, u) && 64 * w + u < n && hpart(keys@[64 * w + u], np as int) == p
            ==> tfound(table@, mask, keys@[64 * w + u]),
    no_unwind
{
    let mut m = x;
    while m != 0
        invariant
            keys@.len() == n, table@.len() == 2 * (mask + 1), mask < 0x1_0000_0000_0000, 1 <= np <= MAX_WORKERS,
            w * 64 + 63 < 0x8000_0000_0000_0000, w <= n / 64, n < 0x4000_0000_0000_0000,
            forall|u: u64| u < 64 && #[trigger] bit(m, u) ==> bit(x, u),
            forall|u: u64| u < 64 && #[trigger] bit(x, u) && !bit(m, u) && 64 * w + u < n && hpart(keys@[64 * w + u], np as int) == p
                ==> tfound(table@, mask, keys@[64 * w + u]),
        decreases m,
    {
        let t = low_index(m);
        let r = w * 64 + (t as usize);
        if r < n {
            let k = keys[r];
            if hpart_of(k, np) == p {
                if !table_has(table, mask, k) {
                    return false;
                }
            }
        }
        let ghost m0 = m;
        proof { assert(m & sub(m, 1u64) < m) by (bit_vector) requires m != 0u64; }
        m = m & (m - 1);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (bit(m0, u) && u != t) by {
                lemma_clear_lowest(m0, t, u);
            }
            assert forall|u: u64| u < 64 && #[trigger] bit(x, u) && !bit(m, u) && 64 * w + u < n && hpart(keys@[64 * w + u], np as int) == p
                implies tfound(table@, mask, keys@[64 * w + u]) by {
                if u == t {
                    assert(r as int == 64 * w + u);
                } else {
                    assert(!bit(m0, u));
                }
            }
        }
    }
    proof {
        assert forall|u: u64| u < 64 && #[trigger] bit(x, u) && 64 * w + u < n && hpart(keys@[64 * w + u], np as int) == p
            implies tfound(table@, mask, keys@[64 * w + u]) by {
            lemma_bit_zero(u);
        }
    }
    true
}

/// Every selected row whose key falls in partition `p` is found in table `t`.
pub open spec fn pbuild_done(t: Seq<i64>, keys: Seq<i64>, sel: Seq<u64>, n: int, p: int, np: int, mask: u64) -> bool {
    forall|r: int| 0 <= r < n && #[trigger] word_bit(sel, r) && hpart(keys[r], np) == p
        ==> tfind(t, mask, keys[r], hhome(keys[r], mask), 0) is Some
}

/// The partition of a key is one of the `np` partitions.
pub proof fn lemma_hpart_range(k: i64, np: int)
    requires 1 <= np <= MAX_WORKERS,
    ensures 0 <= hpart(k, np) < np,
{
    let hi = key_hash(k) >> 32u64;
    assert(key_hash(k) >> 32u64 <= 0xffff_ffffu64) by (bit_vector);
    assert((hi as int * np) / 0x1_0000_0000 < np) by (nonlinear_arith) requires hi <= 0xffff_ffff, np >= 1;
    assert((hi as int * np) / 0x1_0000_0000 >= 0) by (nonlinear_arith) requires hi >= 0, np >= 1;
}

/// One-round build of partition `p`: every selected row whose key falls in `p` is inserted, then looked up (`ok`:
/// all found). Each task walks the set bits of the whole selection, so this suits selections that are small against
/// the tasks times the rows.
pub struct PBuildTask {
    pub keys: &'static [i64],
    pub n: usize,
    pub sel: Arc<Vec<u64>>,
    pub p: usize,
    pub np: usize,
    pub mask: u64,
}

impl WorkerTask for PBuildTask {
    type Output = (Vec<i64>, bool);

    open spec fn pre(&self) -> bool {
        &&& self.keys@.len() == self.n
        &&& self.n < 0x4000_0000_0000_0000
        &&& self.mask < 0x1_0000_0000_0000
        &&& 2 * (self.mask + 1) <= usize::MAX
        &&& 1 <= self.np <= MAX_WORKERS
        &&& (*self.sel)@.len() * 64 >= self.n
    }

    open spec fn post(&self, out: (Vec<i64>, bool)) -> bool {
        &&& out.0@.len() == 2 * (self.mask + 1)
        &&& tsound(out.0@, self.keys@, self.n as int)
        &&& out.1 ==> pbuild_done(out.0@, self.keys@, (*self.sel)@, self.n as int, self.p as int, self.np as int, self.mask)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.np as u64)
    }

    #[verifier::rlimit(100)]
    fn run(self) -> (out: (Vec<i64>, bool)) {
        let sel: &Vec<u64> = &*self.sel;
        let keys = self.keys;
        let n = self.n;
        let np = self.np;
        let p = self.p;
        let mask = self.mask;
        let mut table = empty_table(mask, Ghost(keys@), Ghost(n as int));
        let nw0 = sel.len();
        let nw = if nw0 > n / 64 + 1 { n / 64 + 1 } else { nw0 };
        // insert
        let mut w: usize = 0;
        while w < nw
            invariant
                keys@.len() == n, n < 0x4000_0000_0000_0000, mask < 0x1_0000_0000_0000, table@.len() == 2 * (mask + 1),
                tsound(table@, keys@, n as int), nw <= sel@.len(), nw <= n / 64 + 1, w <= nw, 1 <= np <= MAX_WORKERS,
                keys == self.keys, n == self.n, mask == self.mask, np == self.np, p == self.p,
            decreases nw - w,
        {
            let mut m = sel[w];
            proof { assert(w * 64 + 63 < 0x8000_0000_0000_0000) by (nonlinear_arith) requires w <= n / 64, n < 0x4000_0000_0000_0000; }
            while m != 0
                invariant
                    keys@.len() == n, n < 0x4000_0000_0000_0000, mask < 0x1_0000_0000_0000, table@.len() == 2 * (mask + 1),
                    tsound(table@, keys@, n as int), w < nw, nw <= n / 64 + 1, 1 <= np <= MAX_WORKERS,
                    w * 64 + 63 < 0x8000_0000_0000_0000,
                decreases m,
            {
                let t = low_index(m);
                let r = w * 64 + (t as usize);
                if r < n {
                    let k = keys[r];
                    if hpart_of(k, np) == p {
                        insert(&mut table, mask, k, r, Ghost(keys@), Ghost(n as int));
                    }
                }
                proof { assert(m & sub(m, 1u64) < m) by (bit_vector) requires m != 0u64; }
                m = m & (m - 1);
            }
            w = w + 1;
        }
        // look every one up
        let ghost tv = table@;
        let mut w: usize = 0;
        while w < nw
            invariant
                keys@.len() == n, n < 0x4000_0000_0000_0000, mask < 0x1_0000_0000_0000, table@ == tv, tv.len() == 2 * (mask + 1),
                tsound(tv, keys@, n as int), keys == self.keys, n == self.n, mask == self.mask, np == self.np, p == self.p,
                nw <= sel@.len(), nw <= n / 64 + 1, w <= nw, 1 <= np <= MAX_WORKERS, sel@ == (*self.sel)@,
                nw == sel@.len() || 64 * nw >= n, sel@.len() * 64 >= n,
                forall|r: int| 0 <= r < 64 * w && r < n && #[trigger] word_bit(sel@, r) && hpart(keys@[r], np as int) == p
                    ==> tfind(tv, mask, keys@[r], hhome(keys@[r], mask), 0) is Some,
            decreases nw - w,
        {
            let x = sel[w];
            proof { assert(w * 64 + 63 < 0x8000_0000_0000_0000) by (nonlinear_arith) requires w <= n / 64, n < 0x4000_0000_0000_0000; }
            if !check_word(&table, keys, n, x, w, p, np, mask) {
                return (table, false);
            }
            proof {
                assert forall|r: int| 0 <= r < 64 * (w + 1) && r < n && #[trigger] word_bit(sel@, r) && hpart(keys@[r], np as int) == p
                    implies tfind(tv, mask, keys@[r], hhome(keys@[r], mask), 0) is Some by {
                    if r >= 64 * w {
                        assert(r / 64 == w);
                        let u = (r % 64) as u64;
                        assert(r == 64 * w + u);
                        assert(bit(x, u));
                        assert(tfound(tv, mask, keys@[64 * w + u]));
                    }
                }
            }
            w = w + 1;
        }
        proof {
            assert forall|r: int| 0 <= r < n && #[trigger] word_bit(sel@, r) && hpart(keys@[r], np as int) == p
                implies tfind(tv, mask, keys@[r], hhome(keys@[r], mask), 0) is Some by {
                assert(r < 64 * nw);
            }
        }
        (table, true)
    }
}

/// The number of set bits of the words covering `n` rows (a hint for choosing a build; proves nothing).
pub fn sel_count(sel: &Vec<u64>, n: usize) -> (c: u64) {
    let nw0 = sel.len();
    let nw = if nw0 > n / 64 + 1 { n / 64 + 1 } else { nw0 };
    let mut c: u64 = 0;
    let mut w: usize = 0;
    while w < nw
        invariant nw <= sel@.len(), w <= nw,
        decreases nw - w,
    {
        let x = sel[w];
        let a = x.wrapping_sub((x >> 1) & 0x5555_5555_5555_5555u64);
        let b = (a & 0x3333_3333_3333_3333u64).wrapping_add((a >> 2) & 0x3333_3333_3333_3333u64);
        let d = (b.wrapping_add(b >> 4)) & 0x0f0f_0f0f_0f0f_0f0fu64;
        let f = d.wrapping_mul(0x0101_0101_0101_0101u64) >> 56;
        c = c.wrapping_add(f);
        w = w + 1;
    }
    c
}

/// The one-round `HASH` index, or none when a partition overflowed its table.
fn hash_index1(keys: &'static [i64], n: usize, sel: Arc<Vec<u64>>, cnt: u64, np: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<KeyIndex>, WorkerFailure>)
    requires keys@.len() == n, n < 0x4000_0000_0000_0000, (*sel)@.len() * 64 >= n, 1 <= np <= MAX_WORKERS,
    ensures r matches Ok(Some(ix)) ==> index_ok(ix) && ix.keys == keys && ix.n == n && ix.sel@ == (*sel)@ && ix.mode == HASH,
{
    // tables at load at most about 0.4 for partitions up to 1.25 times the average
    let want: u128 = ((cnt as u128) / (np as u128) + 1) * 5 / 2;
    let mut cap: u64 = 16;
    while (cap as u128) < want && cap < 0x8000_0000_0000
        invariant 16 <= cap <= 0x1_0000_0000_0000,
        decreases 0x1_0000_0000_0000 - cap,
    {
        cap = cap * 2;
    }
    if (cap as u128) * 2 > usize::MAX as u128 {
        return Ok(None);
    }
    let mask = cap - 1;
    let mut tasks: Vec<PBuildTask> = Vec::new();
    let mut q: usize = 0;
    while q < np
        invariant
            keys@.len() == n, n < 0x4000_0000_0000_0000, mask < 0x1_0000_0000_0000, q <= np, 1 <= np <= MAX_WORKERS,
            mask == cap - 1, (cap as u128) * 2 <= usize::MAX as u128, (*sel)@.len() * 64 >= n,
            tasks@.len() == q,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && tasks@[t].mask == mask && tasks@[t].keys == keys
                && tasks@[t].n == n && tasks@[t].p == t && tasks@[t].np == np && (*tasks@[t].sel)@ == (*sel)@,
        decreases np - q,
    {
        tasks.push(PBuildTask { keys, n, sel: sel.clone(), p: q, np, mask });
        q = q + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|t: int| 0 <= t < np implies tasks0[t].post(#[trigger] outs0[t]) by {}
    }
    let mut outs = outs;
    let mut parts: Vec<Vec<i64>> = Vec::new();
    let mut allok = true;
    let mut q: usize = 0;
    while q < np
        invariant
            q <= np, outs0.len() == np, tasks0.len() == np, outs@ == outs0.subrange(q as int, np as int),
            parts@.len() == q,
            forall|j: int| 0 <= j < q ==> (#[trigger] parts@[j])@ == outs0[j].0@,
            allok ==> forall|j: int| 0 <= j < q ==> (#[trigger] outs0[j]).1,
        decreases np - q,
    {
        let (tb, ok) = outs.remove(0);
        proof {
            assert(outs0[q as int].0 == tb && outs0[q as int].1 == ok);
            assert(outs@ == outs0.subrange(q + 1, np as int));
        }
        parts.push(tb);
        allok = allok && ok;
        q = q + 1;
    }
    if !allok {
        return Ok(None);
    }
    let ix = KeyIndex { keys, n, rmax: Vec::new(), mode: HASH, base: 0, top: 0, slope: 0, dir: Vec::new(), nparts: np, mask, parts, sel: Ghost((*sel)@) };
    proof {
        assert forall|t: int| 0 <= t < np implies (#[trigger] ix.parts@[t])@.len() == 2 * (mask + 1)
            && tsound(ix.parts@[t]@, keys@, n as int) by {
            assert(tasks0[t].post(outs0[t]));
        }
        assert forall|r: int| 0 <= r < n && #[trigger] word_bit(ix.sel@, r) implies hfind(ix, ix.keys@[r]) is Some by {
            let k = keys@[r];
            let p = hpart(k, np as int);
            lemma_hpart_range(k, np as int);
            assert(tasks0[p].post(outs0[p]));
            assert(outs0[p].1);
            assert(tasks0[p].p == p);
        }
    }
    Ok(Some(ix))
}

/// The `HASH` index of the rows selected by `sel`, built and certified in `workers` tasks per phase (`SCAN` if the
/// certificate fails).
/// Selected keys up to which a `HASH` index is built by one task.
pub const SERIAL_KEYS: u64 = 0x8000;

pub fn hash_index(keys: &'static [i64], n: usize, sel: Vec<u64>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Arc<KeyIndex>, WorkerFailure>)
    requires keys@.len() == n, sel@.len() * 64 >= n, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(ix) ==> index_ok(*ix) && (*ix).keys == keys && (*ix).n == n && (*ix).sel@ == sel@ && (*ix).mode != GUESS,
{
    if (n as u64) >= 0x4000_0000_0000_0000u64 {
        // rows beyond what a stored row number holds: the linear search answers
        return Ok(Arc::new(KeyIndex { keys, n, rmax: Vec::new(), mode: SCAN, base: 0, top: 0, slope: 0, dir: Vec::new(), nparts: 1, mask: 0,
            parts: Vec::new(), sel: Ghost(sel@) }));
    }
    let ghost selv = sel@;
    let sel = Arc::new(sel);
    let cnt = sel_count(&*sel, n);
    // a small selection is built on the calling thread (starting tasks would cost more than the inserts)
    let workers = if cnt <= SERIAL_KEYS { 1 } else { workers };
    let np = workers;
    // one round when there is one task, or the selection is so small that every task can walk all of it (with more
    // tasks and a larger selection, the redundant walks cost more than the rounds they save)
    proof {
        assert((cnt as u128) * (np as u128) <= 0xffff_ffff_ffff_ffffu128 * 64) by (nonlinear_arith)
            requires cnt <= 0xffff_ffff_ffff_ffffu64, np <= 64;
    }
    if np == 1 || (cnt as u128) * (np as u128) <= 0x10_0000 {
        match hash_index1(keys, n, sel.clone(), cnt, np, dispatch) {
            Ok(Some(ix)) => { return Ok(Arc::new(ix)); },
            Ok(None) => {},
            Err(e) => { return Err(e); },
        }
    }
    // phase 1: counts per task and partition
    let mut tasks: Vec<CountTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            keys@.len() == n, n < 0x4000_0000_0000_0000, 1 <= workers <= MAX_WORKERS, np == workers, k <= workers,
            (*sel)@ == selv, selv.len() * 64 >= n,
            tasks@.len() == k, lo == split_at(n as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].np == np,
        decreases workers - k,
    {
        let hi = range_end(n, workers, k, lo);
        tasks.push(CountTask { keys, n, sel: sel.clone(), lo, hi, np });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks1 = tasks@;
    let counts = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|t: int| 0 <= t < workers implies (#[trigger] counts@[t])@.len() == np by {
            assert(tasks1[t].post(counts@[t]));
        }
    }
    // the largest partition sizes the tables (load at most one half)
    let mut maxc: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant np == workers, counts@.len() == workers, p <= np,
            forall|t: int| 0 <= t < workers ==> (#[trigger] counts@[t])@.len() == np,
        decreases np - p,
    {
        let mut tot: usize = 0;
        let mut t: usize = 0;
        while t < workers
            invariant np == workers, counts@.len() == workers, p < np, t <= workers,
                forall|u: int| 0 <= u < workers ==> (#[trigger] counts@[u])@.len() == np,
            decreases workers - t,
        {
            let c = counts[t][p];
            tot = if usize::MAX - tot >= c { tot + c } else { usize::MAX };
            t = t + 1;
        }
        if tot > maxc { maxc = tot; }
        p = p + 1;
    }
    let mut cap: u64 = 16;
    while (cap as u128) < 2 * (maxc as u128) && cap < 0x8000_0000_0000
        invariant 16 <= cap <= 0x1_0000_0000_0000,
        decreases 0x1_0000_0000_0000 - cap,
    {
        cap = cap * 2;
    }
    if (cap as u128) * 2 > usize::MAX as u128 {
        // tables this large cannot be addressed: the linear search answers
        return Ok(Arc::new(KeyIndex { keys, n, rmax: Vec::new(), mode: SCAN, base: 0, top: 0, slope: 0, dir: Vec::new(), nparts: 1, mask: 0,
            parts: Vec::new(), sel: Ghost(selv) }));
    }
    let mask = cap - 1;
    // phase 2: each task's selected rows grouped by partition
    let mut tasks: Vec<ScatterTask> = Vec::new();
    let mut starts: Vec<Vec<usize>> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            keys@.len() == n, n < 0x4000_0000_0000_0000, 1 <= workers <= MAX_WORKERS, np == workers, k <= workers,
            (*sel)@ == selv, selv.len() * 64 >= n, counts@.len() == workers,
            forall|t: int| 0 <= t < workers ==> (#[trigger] counts@[t])@.len() == np,
            tasks@.len() == k, lo == split_at(n as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre(),
        decreases workers - k,
    {
        let hi = range_end(n, workers, k, lo);
        let mut st: Vec<usize> = Vec::new();
        let mut acc: usize = 0;
        let mut q: usize = 0;
        while q < np
            invariant np == workers, counts@.len() == workers, k < workers, q <= np, st@.len() == q,
                forall|t: int| 0 <= t < workers ==> (#[trigger] counts@[t])@.len() == np,
            decreases np - q,
        {
            st.push(acc);
            let c = counts[k][q];
            acc = if usize::MAX - acc >= c { acc + c } else { usize::MAX };
            q = q + 1;
        }
        st.push(acc);
        let mut cur: Vec<usize> = Vec::new();
        let mut end: Vec<usize> = Vec::new();
        let mut q: usize = 0;
        while q < np
            invariant np == workers, q <= np, st@.len() == np + 1, cur@.len() == q, end@.len() == q,
            decreases np - q,
        {
            cur.push(st[q]);
            end.push(st[q + 1]);
            q = q + 1;
        }
        let total = if acc <= n { acc } else { n };
        tasks.push(ScatterTask { keys, n, sel: sel.clone(), lo, hi, np, cur, end, total });
        starts.push(st);
        lo = hi;
        k = k + 1;
    }
    let bufs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    // phase 3: one table per partition
    let bufs = Arc::new(bufs);
    let starts = Arc::new(starts);
    let mut tasks: Vec<BuildTask> = Vec::new();
    let mut q: usize = 0;
    while q < np
        invariant
            keys@.len() == n, n < 0x4000_0000_0000_0000, mask < 0x1_0000_0000_0000, q <= np, np == workers,
            1 <= workers <= MAX_WORKERS, tasks@.len() == q, mask == cap - 1, (cap as u128) * 2 <= usize::MAX as u128,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && tasks@[t].mask == mask && tasks@[t].keys == keys
                && tasks@[t].n == n,
        decreases np - q,
    {
        tasks.push(BuildTask { keys, n, p: q, bufs: bufs.clone(), starts: starts.clone(), mask });
        q = q + 1;
    }
    let ghost tasks3 = tasks@;
    let parts = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ix = KeyIndex { keys, n, rmax: Vec::new(), mode: HASH, base: 0, top: 0, slope: 0, dir: Vec::new(), nparts: np, mask, parts, sel: Ghost(selv) };
    proof {
        assert forall|q: int| 0 <= q < np implies (#[trigger] ix.parts@[q])@.len() == 2 * (mask + 1)
            && tsound(ix.parts@[q]@, keys@, n as int) by {
            assert(tasks3[q].post(ix.parts@[q]));
        }
    }
    // the certificate
    let ix = Arc::new(ix);
    let mut tasks: Vec<CertTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            hwf(*ix), hsound(*ix), (*ix).keys@.len() == (*ix).n, (*ix).n == n, (*ix).sel@ == selv, (*sel)@ == selv,
            selv.len() * 64 >= n, 1 <= workers <= MAX_WORKERS, k <= workers,
            tasks@.len() == k, lo == split_at(n as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].ix == *ix
                && tasks@[t].lo == split_at(n as int, workers as int, t)
                && tasks@[t].hi == split_at(n as int, workers as int, t + 1),
        decreases workers - k,
    {
        let hi = range_end(n, workers, k, lo);
        tasks.push(CertTask { ix: ix.clone(), sel: sel.clone(), lo, hi });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks4 = tasks@;
    let oks = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let mut all = true;
    let mut t: usize = 0;
    while t < workers
        invariant
            oks@.len() == workers, tasks4.len() == workers, t <= workers, 1 <= workers,
            forall|u: int| 0 <= u < workers ==> tasks4[u].post(#[trigger] oks@[u]) && *tasks4[u].ix == *ix
                && tasks4[u].lo == split_at(n as int, workers as int, u)
                && tasks4[u].hi == split_at(n as int, workers as int, u + 1),
            all ==> forall|r: int| 0 <= r < split_at(n as int, workers as int, t as int) && #[trigger] word_bit((*ix).sel@, r)
                ==> hfind(*ix, (*ix).keys@[r]) is Some,
        decreases workers - t,
    {
        proof { lemma_split(n as int, workers as int, t as int); }
        proof {
            if all && oks@[t as int] {
                assert forall|r: int| 0 <= r < split_at(n as int, workers as int, t + 1) && #[trigger] word_bit((*ix).sel@, r)
                    implies hfind(*ix, (*ix).keys@[r]) is Some by {
                    if r >= split_at(n as int, workers as int, t as int) {
                        assert(tasks4[t as int].post(oks@[t as int]));
                    }
                }
            }
        }
        all = all && oks[t];
        t = t + 1;
    }
    proof { lemma_split(n as int, workers as int, (workers - 1) as int); }
    if all {
        return Ok(ix);
    }
    Ok(Arc::new(KeyIndex { keys, n, rmax: Vec::new(), mode: SCAN, base: 0, top: 0, slope: 0, dir: Vec::new(), nparts: 1, mask: 0, parts: Vec::new(), sel: Ghost(selv) }))
}

} // verus!

verus! {

// ------------------------------------------------------------------------------------------------ bitmaps in parts

/// Words `w_lo..w_hi` of a bitmap whose bit `r` is `want[r]` (rows below `n`).
pub open spec fn words_ok(words: Seq<u64>, want: Seq<bool>, n: int, w_lo: int, w_hi: int) -> bool {
    &&& words.len() == w_hi - w_lo
    &&& forall|r: int| 64 * w_lo <= r < 64 * w_hi && r < n ==> #[trigger] bit(words[r / 64 - w_lo], (r % 64) as u64) == want[r]
}

/// The bitmap of `n` rows from the words of `workers` ranges (`split_at` of `nw` words), in range order.
pub fn concat_words(outs: Vec<Vec<u64>>, n: usize, nw: usize, workers: usize, Ghost(want): Ghost<Seq<bool>>) -> (bits: Vec<u64>)
    requires
        1 <= workers, outs@.len() == workers, want.len() == n, nw * 64 >= n,
        forall|u: int| 0 <= u < workers ==> words_ok(#[trigger] outs@[u]@, want, n as int,
            split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)),
    ensures
        64 * bits@.len() >= n,
        forall|r: int| 0 <= r < n ==> #[trigger] word_bit(bits@, r) == want[r],
{
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut bits: Vec<u64> = Vec::new();
    let mut t: usize = 0;
    proof { lemma_split(nw as int, workers as int, 0); }
    while t < workers
        invariant
            1 <= workers, t <= workers, outs0.len() == workers, want.len() == n, nw * 64 >= n,
            outs@ == outs0.subrange(t as int, workers as int),
            bits@.len() == split_at(nw as int, workers as int, t as int),
            forall|u: int| 0 <= u < workers ==> words_ok(#[trigger] outs0[u]@, want, n as int,
                split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)),
            forall|r: int| 0 <= r < 64 * split_at(nw as int, workers as int, t as int) && r < n ==>
                #[trigger] word_bit(bits@, r) == want[r],
        decreases workers - t,
    {
        proof { lemma_split(nw as int, workers as int, t as int); }
        let ghost (wl, wh) = (split_at(nw as int, workers as int, t as int), split_at(nw as int, workers as int, t + 1));
        let mut w = outs.remove(0);
        let ghost bits0 = bits@;
        let ghost w0 = w@;
        assert(w0 == outs0[t as int]@);
        bits.append(&mut w);
        proof {
            assert(bits@ == bits0 + w0);
            assert forall|r: int| 0 <= r < 64 * wh && r < n implies #[trigger] word_bit(bits@, r) == want[r] by {
                if r < 64 * wl {
                    assert(word_bit(bits0, r) == want[r]);
                    assert(r / 64 < wl);
                    assert(bits@[r / 64] == bits0[r / 64]);
                } else {
                    assert(r / 64 >= wl);
                    assert(bits@[r / 64] == w0[r / 64 - wl]);
                }
            }
            assert(outs@ == outs0.subrange(t + 1, workers as int));
        }
        t = t + 1;
    }
    proof {
        lemma_split(nw as int, workers as int, (workers - 1) as int);
        assert forall|r: int| 0 <= r < n implies #[trigger] word_bit(bits@, r) == want[r] by {
            assert(r < 64 * nw);
        }
    }
    bits
}

} // verus!
