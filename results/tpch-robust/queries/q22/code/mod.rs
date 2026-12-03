//! TPC-H Q22 (global sales opportunity) over the flat `orders` and `customer` storages: per country code (the first
//! two characters of `c_phone`) among the seven parameters, the number and balance sum of the customers with a
//! balance above the average positive balance of those codes and without orders, ordered by code.
//!
//! Plan of a call (`query`); every phase runs as tasks on the worker pool, even with one task (the calling thread
//! stays light, so the kernel gives it no preferred NUMA node that later calls' threads would inherit):
//! 1. read `o_custkey`, `c_custkey`, `c_phone` and `c_acctbal` as whole parts (`cols`), and build the group-id
//!    table of all two-byte ASCII codes (`codes::build_lut`);
//! 2. the customer scan (`cscan`, one task per customer range): exact group ids, the AVG population's partial
//!    count and sum, and the count and key range of the rows whose code hits; on the calling thread the AVG
//!    totals and the integer threshold equivalent to `c_acctbal > AVG` (`threshold`, `common::avg_threshold`);
//!    without an AVG population the answer is empty;
//! 3. the slot map of the candidate keys (`slots`), chosen from the data: dense (key minus the least hit key) when
//!    the hit keys lie in a narrow range (`dense_fits`); else a hash table of the candidate keys (`slots::ListTask`,
//!    `slots::PartTask`) with a dense window over the core of the keys when a sample finds one (`choose_window`);
//! 4. the orders marks: one private bit set of slots per orders range (`omark::MarkTask`), merged by word ranges
//!    (`omark::MergeTask`); or, for a dense bit set beyond the caches, the orders slots split by slot range and one
//!    bit set per range (`dmark`); or, for a large hash table, the orders keys split by table part and one bit set
//!    per part (`hmark`);
//! 5. the count (`count`, one task per customer range): the qualifying rows per group id; then the per-slot
//!    totals (`totals`), one row per non-empty slot (`build_rows`), sorted by the code (`finish`).
//!
//! The proof: `tables`/`normal`/`ast`/`rowsem`/`subq`/`body` give the statement's meaning as the per-slot totals of
//! `normal`; the phases compute those totals over their ranges (`codes_ok`, `gparts_ok`), the range sums add up
//! over the even splits (`common::split`, `common::rsum`), and `answer` turns the sorted rows into the fixed claim.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::spec::numeric::pow10;
use crate::gendb_entry::{Answer, answer_meets, stores_ready};
use crate::gendb_entry::stores::{Stores, StoresView};
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask, fork_join};
use crate::gendb_entry::runtime::QueryError;
use crate::gendb_params::Params;
use crate::query::param_domain;
use crate::exec::value::EVal;
use crate::exec::ast::EOrderKey;
use crate::exec::relational::order::{sort_rows_exec, view_keys};
use crate::exec::fns::div::div_scale_exec;
use crate::link::query::view_rows;
use crate::bridge::fns::div::lemma_div_scale_range;
use crate::agent::common::rsum::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::avg_threshold::*;
use crate::agent::common::keytab::*;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::ast::order_keys;
use crate::agent::cols::*;
use crate::agent::codes::*;
use crate::agent::cscan::*;
use crate::agent::slots::*;
use crate::agent::omark::*;
use crate::agent::count::*;
use crate::agent::hmark::*;
use crate::agent::dmark::*;
use crate::agent::rank::*;
use crate::agent::rmap::*;
use crate::agent::answer::*;

pub mod common;
pub mod tables;
pub mod ast;
pub mod normal;
pub mod rowsem;
pub mod subq;
pub mod body;
pub mod answer;
pub mod cols;
pub mod codes;
pub mod cscan;
pub mod slots;
pub mod omark;
pub mod count;
pub mod hmark;
pub mod dmark;
pub mod rank;
pub mod rmap;

verus! {

/// Most orders tasks with large private bit sets: more make each task's set miss the caches (measured).
pub const MAX_TASKS: usize = 24;
/// Most tasks of one phase (the proofs' bound on the task counts).
pub const MAX_NT: usize = 1024;
/// Tasks per worker of a phase whose tasks hold no large private state: idle workers take the next task, so a slow
/// worker (a shared core, a remote memory node) delays the phase by one small task, not by a whole share.
pub const TASKS_PER_WORKER: usize = 4;
/// Fewest rows per task when a phase has more tasks than workers.
pub const TASK_ROWS: usize = 65536;
/// Slot slices of the chunked marking of the serial path (`common::slice_marks`).
pub const NSLICE: usize = 16;
/// Orders rows per chunk of the chunked marking.
pub const CHUNK: usize = 1048576;
/// Slots per slice group of the chunked marking: twice a chunk's even share, plus 32 slots so that the groups'
/// write streams do not start a power of two apart (they would map to the same cache sets).
pub const SLICE_CAP: usize = 2 * CHUNK / NSLICE + 32;
/// A dense map is chosen when its slots are at most this many per hit key (plus `DENSE_SLACK`): a bit set of the
/// key range then takes at most as many bytes as a filter of 8 bits per key, and marking it costs less per orders
/// row than a hash probe (measured: about 3 ns against 6 to 20 ns).
pub const DENSE_SLOTS_PER_KEY: u64 = 64;
/// Slots a dense map may have beyond `DENSE_SLOTS_PER_KEY` per hit key (a bit set of 128 KiB), and bit-set words
/// beyond the rows that the merge may read.
pub const DENSE_SLACK: u64 = 1048576;
/// Words of a private bit set small enough (256 KiB) that every worker may hold one.
pub const SMALL_SET_WORDS: u64 = 32768;
/// Slots of a hashed table (8 bytes each) from which the table no longer fits the caches (16 MiB): its probes
/// then run part by part.
pub const PARTITION_SLOTS: u64 = 2097152;
/// Hit keys per part of a hashed map (a part's table of about 32 KiB to 128 KiB fits a core's cache).
pub const PART_KEYS: u64 = 8192;
/// Log2 of the most parts of a hashed map (the scatter writes one stream per part).
pub const MAX_LP: u64 = 9;
/// Log2 of the fewest offsets of a range of the ranked map's build (64 words).
pub const RANK_RANGE_LOG: u64 = 12;
/// A ranked map is chosen when the candidate keys are at most this share of its range (measured, 150M orders rows,
/// 15M-key range, 32 and 64 threads: the shared bit set and rank sets cost 45 to 60 ms against 60 to 90 ms for
/// private bit sets of the range at 6% to 20% candidates; about the same at 30%; 1.6 times more at 45%). The rank
/// sets must also be small (`SMALL_SET_WORDS`, several orders tasks per worker): with 3.45M candidates (430 KB
/// sets, at most `MAX_TASKS` tasks) the ranked map took 59 to 71 ms against 46 ms for private sets.
pub const RANK_MAX_SHARE: u64 = 4;
/// Most words of a ranked map's bit set (its prefix counts fit 32 bits).
pub const RANK_MAX_WORDS: usize = 0x200_0000;
/// Words of a dense map's bit set (4 MiB) from which the orders are marked range by range rather than in private bit
/// sets per orders task: at 32 workers both cost about the same with 1.9 MB sets (150M orders rows: private sets
/// about 65 to 100 ms, split and range marks about 75 ms), and the range marks cost a third with 22 MB sets.
pub const DPART_MIN_WORDS: u64 = 524288;
/// Log2 of the fewest and most slots of a range of the range-by-range dense marking (bit sets of 4 KiB to 1 MiB).
pub const RANGE_MIN_LOG: u64 = 15;
pub const RANGE_MAX_LOG: u64 = 23;
/// Most slots of a dense map: each orders task's bit set stays within 32 MiB.
pub const DENSE_MAX_SLOTS: u64 = 268435456;

/// Tasks of a phase over `n` rows: one with one worker, else `workers` to `TASKS_PER_WORKER * workers` tasks of at
/// least `TASK_ROWS` rows.
fn task_count(n: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= MAX_NT, workers == 1 ==> nt == 1,
{
    if workers == 1 {
        return 1;
    }
    let want = n / TASK_ROWS;
    let most = TASKS_PER_WORKER * workers;
    if want <= workers { workers } else if want >= most { most } else { want }
}

/// Rows sampled (evenly spaced) for the dense window of a hashed map.
pub const SAMPLE_ROWS: usize = 8192;
/// Fewest sampled candidate keys from which a dense window is chosen.
pub const WINDOW_MIN_SAMPLES: usize = 64;

/// Whether a dense map of `span` slots suits `nkeys` hit keys: at most `DENSE_SLOTS_PER_KEY` slots per key (plus
/// `DENSE_SLACK`), at most `DENSE_MAX_SLOTS`, and, when the orders tasks mark private bit sets (a hybrid map's
/// window, sets of at most `DPART_MIN_WORDS`, or one task), the `ntw` sets have no more words than the input rows
/// (plus `DENSE_SLACK`). `ranged`: a pure dense map, whose larger sets are marked range by range.
fn dense_fits(span: i128, nkeys: u64, ntw: usize, no: usize, nc: usize, ranged: bool) -> (r: bool)
    requires 1 <= ntw <= 64,
    ensures r ==> 1 <= span <= DENSE_MAX_SLOTS,
{
    if span < 1 || span > DENSE_MAX_SLOTS as i128 {
        return false;
    }
    let words = (span / 64 + 1) as u64;
    proof {
        assert((DENSE_SLOTS_PER_KEY as u128) * (nkeys as u128) <= 64 * 0xffff_ffff_ffff_ffffu128) by (nonlinear_arith)
            requires nkeys <= 0xffff_ffff_ffff_ffffu64;
        assert((ntw as u128) * (words as u128) <= 64 * 0x1_0000_0000u128) by (nonlinear_arith)
            requires ntw <= 64, words <= 0x1_0000_0000;
    }
    (span as u128) <= (DENSE_SLOTS_PER_KEY as u128) * (nkeys as u128) + DENSE_SLACK as u128
        && ((ranged && ntw > 1 && words > DPART_MIN_WORDS)
            || (ntw as u128) * (words as u128) <= (no as u128) + (nc as u128) + DENSE_SLACK as u128)
}

/// The candidate keys (code hits, balance above `thr`) of about `SAMPLE_ROWS` evenly spaced customer rows; `codes`
/// holds the group ids of consecutive row ranges.
fn sample_keys(c: &Cols, codes: &Vec<Vec<u8>>, thr: i128) -> (r: Vec<i64>)
{
    let nc = c.cck.len();
    let stride = nc / SAMPLE_ROWS + 1;
    let nt = codes.len();
    let mut out: Vec<i64> = Vec::new();
    let mut t: usize = 0;
    let mut lo: usize = 0;
    let mut i: usize = 0;
    while t < nt && i < nc
        invariant t <= nt, i <= nc, nc == c.cck@.len(), nt == codes@.len(), stride >= 1,
        decreases (nt - t) + (nc - i),
    {
        let len = codes[t].len();
        if i >= lo && i - lo < len {
            let g = codes[t][i - lo];
            if g < 7 && i < c.bal.len() && c.bal[i] > thr {
                out.push(c.cck[i]);
            }
            i = if nc - i > stride { i + stride } else { nc };
        } else {
            if len > usize::MAX - lo {
                break;
            }
            lo = lo + len;
            t = t + 1;
        }
    }
    out
}

/// Restores the heap order below `root` within `v[..end)`.
fn sift_down(v: &mut Vec<i64>, start: usize, end: usize)
    requires end <= old(v)@.len(),
    ensures final(v)@.len() == old(v)@.len(),
{
    let mut root = start;
    while root < end
        invariant end <= v@.len(), v@.len() == old(v)@.len(),
        decreases end - root,
    {
        if end - root <= root {
            break;
        }
        let child = 2 * root + 1;
        if child >= end {
            break;
        }
        let mut sw = root;
        if v[sw] < v[child] {
            sw = child;
        }
        if child + 1 < end && v[sw] < v[child + 1] {
            sw = child + 1;
        }
        if sw == root {
            break;
        }
        let a = v[root];
        let b = v[sw];
        v.set(root, b);
        v.set(sw, a);
        root = sw;
    }
}

/// Sorts `v` (heap sort; the order is not part of any proof).
fn sort_keys(v: &mut Vec<i64>)
    ensures final(v)@.len() == old(v)@.len(),
{
    let n = v.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0
        invariant n == v@.len(), start <= n,
        decreases start,
    {
        start = start - 1;
        sift_down(v, start, n);
    }
    let mut end = n;
    while end > 1
        invariant n == v@.len(), end <= n,
        decreases end,
    {
        end = end - 1;
        let a = v[0];
        let b = v[end];
        v.set(0, b);
        v.set(end, a);
        sift_down(v, 0, end);
    }
}

/// The narrowest range of `l` consecutive sorted keys: the index of its first key.
fn narrowest(keys: &Vec<i64>, l: usize) -> (r: usize)
    requires 1 <= l <= keys@.len(), keys@.len() <= 0x100_0000,
    ensures r + l <= keys@.len(),
{
    let m = keys.len();
    let mut best_a: usize = 0;
    let mut best: i128 = (keys[l - 1] as i128) - (keys[0] as i128);
    let mut a: usize = 1;
    while a + l <= m
        invariant 1 <= l <= m, m == keys@.len(), m <= 0x100_0000, 1 <= a <= m, best_a + l <= m,
        decreases m - a,
    {
        let w = (keys[a + l - 1] as i128) - (keys[a] as i128);
        if w < best {
            best = w;
            best_a = a;
        }
        a = a + 1;
    }
    best_a
}

/// The hit keys of `cnt` of `m` sampled keys: `nhit * cnt / m`.
fn share(nhit: u64, cnt: usize, m: usize) -> (r: u64)
    requires 1 <= m, cnt <= m, m <= 0x100_0000,
    ensures r <= nhit,
{
    proof {
        assert((nhit as int) * (cnt as int) <= 0xffff_ffff_ffff_ffff * 0x100_0000) by (nonlinear_arith)
            requires nhit <= 0xffff_ffff_ffff_ffffu64, cnt <= 0x100_0000;
    }
    let prod = (nhit as u128) * (cnt as u128);
    let q = prod / (m as u128);
    proof {
        let (a, b, mm) = (nhit as int, cnt as int, m as int);
        assert(a * b / mm <= a) by (nonlinear_arith) requires b <= mm, mm >= 1, a >= 0;
    }
    q as u64
}

/// The dense window `base..base + nd` of a hashed map, from the sorted sample `keys` of the candidate keys (distinct):
/// the narrowest range of half the sample, when it suits a dense map for its share of the `nhit` hit keys, extended
/// one sampled key at a time (the nearer side first) while the range still suits one; `nd == 0` when even the half
/// does not. Also the hit keys estimated outside the window.
fn choose_window(keys: &Vec<i64>, nhit: u64, ntw: usize, no: usize, nc: usize) -> (r: (i64, u64, u64))
    requires 1 <= ntw <= 64,
    ensures r.1 <= DENSE_MAX_SLOTS,
{
    let m = keys.len();
    if m < WINDOW_MIN_SAMPLES || m > 0x100_0000 {
        return (0, 0, nhit);
    }
    let l = m / 2;
    let a = narrowest(keys, l);
    let mut lo = a;
    let mut hi = a + l - 1;
    let mut w: i128 = (keys[hi] as i128) - (keys[lo] as i128) + 1;
    if !dense_fits(w, share(nhit, l, m), ntw, no, nc, false) {
        return (0, 0, nhit);
    }
    loop
        invariant
            lo <= hi < m, m == keys@.len(), WINDOW_MIN_SAMPLES <= m <= 0x100_0000, 1 <= ntw <= 64,
            1 <= w <= DENSE_MAX_SLOTS,
        decreases lo + (m - hi),
    {
        let cnt = hi - lo + 2;
        let wl: i128 = if lo > 0 { (keys[hi] as i128) - (keys[lo - 1] as i128) + 1 } else { 0 };
        let wr: i128 = if hi + 1 < m { (keys[hi + 1] as i128) - (keys[lo] as i128) + 1 } else { 0 };
        let fl = lo > 0 && dense_fits(wl, share(nhit, cnt, m), ntw, no, nc, false);
        let fr = hi + 1 < m && dense_fits(wr, share(nhit, cnt, m), ntw, no, nc, false);
        if fl && (!fr || wl <= wr) {
            lo = lo - 1;
            w = wl;
        } else if fr {
            hi = hi + 1;
            w = wr;
        } else {
            break;
        }
    }
    (keys[lo], w as u64, nhit - share(nhit, hi - lo + 1, m))
}

/// `10^k` for `k <= 19`.
#[verifier::spinoff_prover]
fn pow10_u128(k: u32) -> (r: u128)
    requires k <= 19,
    ensures r as int == pow10(k as nat),
{
    let mut r: u128 = 1;
    let mut i: u32 = 0;
    while i < k
        invariant i <= k, k <= 19, r as int == pow10(i as nat), r <= 10_000_000_000_000_000_000,
        decreases k - i,
    {
        proof {
            crate::spec::numeric::lemma_pow10_monotone((i + 1) as nat, 19);
            assert(pow10(19) == 10_000_000_000_000_000_000) by (compute);
            assert(pow10((i + 1) as nat) == 10 * pow10(i as nat));
        }
        r = r * 10;
        i = i + 1;
    }
    r
}

/// The integer threshold `avg_thr(s, 2, n)`: a balance exceeds the AVG exactly when it exceeds this.
#[verifier::spinoff_prover]
fn threshold(s: i128, n: u64) -> (thr: i128)
    requires 1 <= n, 0 <= s <= 999_999_999_999_999 * (n as int), n <= 0x1fff_ffff_ffff_ffff,
    ensures thr as int == avg_thr(s as int, 2, n as int),
{
    let r = div_scale_exec(s, 2, n as i128, 0);
    proof { lemma_div_scale_range(s as int, 2, n as int, 0); }
    let k: u32 = r - 2;
    let ghost p = pow10(k as nat);
    proof {
        assert(k as nat == avg_shift(s as int, 2, n as int));
        crate::spec::numeric::lemma_pow10_positive(k as nat);
    }
    let half: u128 = if k >= 20 {
        proof { lemma_thr_large_shift(n as int, k as nat); }
        0
    } else {
        let p10 = pow10_u128(k);
        proof {
            crate::spec::numeric::lemma_pow10_monotone(k as nat, 19);
            assert(pow10(19) == 10_000_000_000_000_000_000) by (compute);
            assert(2 * p10 <= 20_000_000_000_000_000_000u128);
        }
        (n as u128) / (2 * p10)
    };
    proof {
        assert(half as int == (n as int) / (2 * p));
        assert(half <= n as u128) by (nonlinear_arith) requires half as int == (n as int) / (2 * p), p >= 1, n >= 1;
        assert(999_999_999_999_999 * (n as int) < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
            requires n as int <= 0x1fff_ffff_ffff_ffff;
    }
    let q: u128 = ((s as u128) + half) / (n as u128);
    proof {
        let (qq, xx, nn) = (q as int, (s as u128 + half) as int, n as int);
        assert(qq <= xx) by (nonlinear_arith) requires qq == xx / nn, nn >= 1, xx >= 0;
    }
    q as i128
}

/// What the scan task `t` of `nt` gives.
pub open spec fn scan_ok(o: ScanOut, c: Cols, sv: StoresView, ps: Seq<Literal>, nt: int, t: int) -> bool {
    &&& codes_ok(o.codes@, sv, ps, split(c.nc as int, nt, t), split(c.nc as int, nt, t + 1))
    &&& avg_part_ok(o.sum as int, o.cnt as int, sv, ps, split(c.nc as int, nt, t), split(c.nc as int, nt, t + 1))
}

/// The customer scan: one task per customer range.
#[verifier::spinoff_prover]
fn scan(c: &Cols, lut: &Arc<Vec<u8>>, texts: Texts7, nt: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Vec<ScanOut>, QueryError>)
    requires cols_ok(*c, sv), lut_ok((**lut)@, ps), texts_ok(texts, ps), 1 <= nt <= MAX_NT,
    ensures
        r matches Ok(outs) ==> outs@.len() == nt && forall|t: int| 0 <= t < nt ==> #[trigger] scan_ok(outs@[t], *c, sv, ps, nt as int, t),
        r matches Err(e) ==> e is WorkerFailed,
{
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), lut_ok((**lut)@, ps), texts_ok(texts, ps), tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].c == *c && tasks@[k].sv@ == sv
                && tasks@[k].ps@ == ps && tasks@[k].clo == split(c.nc as int, nt as int, k)
                && tasks@[k].chi == split(c.nc as int, nt as int, k + 1),
        decreases nt - t,
    {
        proof {
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
        }
        let clo = split_exec(c.nc, nt, t);
        let chi = split_exec(c.nc, nt, t + 1);
        tasks.push(ScanTask { c: *c, lut: lut.clone(), texts, sv: Ghost(sv), ps: Ghost(ps), clo, chi });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] scan_ok(outs@[k], *c, sv, ps, nt as int, k) by {
            assert(tv[k].post(outs@[k]));
        }
    }
    Ok(outs)
}

/// Hit-row statistics of the scan: count, least and greatest key.
pub struct HitStats {
    pub nhit: u64,
    pub kmin: i64,
    pub kmax: i64,
}

/// The scan outputs, separated: the group ids per customer range, the AVG totals, and the hit rows' statistics.
#[verifier::spinoff_prover]
fn gather(c: &Cols, outs: Vec<ScanOut>, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<Vec<u8>>, i128, u64, HitStats))
    requires
        cols_ok(*c, sv), 1 <= nt <= MAX_NT, outs@.len() == nt,
        forall|t: int| 0 <= t < nt ==> #[trigger] scan_ok(outs@[t], *c, sv, ps, nt as int, t),
    ensures
        r.0@.len() == nt,
        forall|t: int| 0 <= t < nt ==> #[trigger] codes_ok(r.0@[t]@, sv, ps, split(c.nc as int, nt as int, t),
            split(c.nc as int, nt as int, t + 1)),
        r.1 as int == avg_s(sv, ps),
        r.2 as int == avg_n(sv, ps),
{
    let ghost orig = outs@;
    let mut outs = outs;
    let mut codes_v: Vec<Vec<u8>> = Vec::new();
    let mut sum: i128 = 0;
    let mut cnt: u64 = 0;
    let mut st = HitStats { nhit: 0, kmin: i64::MAX, kmax: i64::MIN };
    let mut t: usize = 0;
    proof { lemma_split(c.nc as int, nt as int, 0, nt as int); }
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv),
            orig.len() == nt,
            forall|k: int| 0 <= k < nt ==> #[trigger] scan_ok(orig[k], *c, sv, ps, nt as int, k),
            outs@ == orig.subrange(t as int, nt as int),
            codes_v@.len() == t,
            forall|k: int| 0 <= k < t ==> #[trigger] codes_ok(codes_v@[k]@, sv, ps, split(c.nc as int, nt as int, k),
                split(c.nc as int, nt as int, k + 1)),
            avg_part_ok(sum as int, cnt as int, sv, ps, 0, split(c.nc as int, nt as int, t as int)),
        decreases nt - t,
    {
        let o = outs.remove(0);
        proof {
            assert(o == orig[t as int]);
            assert(scan_ok(o, *c, sv, ps, nt as int, t as int));
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
            assert(outs@ =~= orig.subrange(t + 1, nt as int));
        }
        let ScanOut { codes, sum: s1, cnt: n1, nhit: h1, kmin: lo, kmax: hi } = o;
        proof {
            let (lo0, mid, hi0) = (0int, split(c.nc as int, nt as int, t as int), split(c.nc as int, nt as int, t + 1));
            lemma_range_sum_split(lo0, mid, hi0, avg_sum_term(sv, ps));
            lemma_range_sum_split(lo0, mid, hi0, avg_cnt_term(sv, ps));
            let (s0, c0, sa, ca) = (sum as int, cnt as int, s1 as int, n1 as int);
            assert(s0 + sa <= 999_999_999_999_999 * (c0 + ca)) by (nonlinear_arith)
                requires s0 <= 999_999_999_999_999 * c0, sa <= 999_999_999_999_999 * ca;
            assert(c0 + ca <= hi0);
            assert(hi0 <= 0x1fff_ffff_ffff_ffff);
            assert(999_999_999_999_999 * (c0 + ca) < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
                requires c0 + ca <= 0x1fff_ffff_ffff_ffff;
        }
        sum = sum + s1;
        cnt = cnt + n1;
        st.nhit = if h1 < u64::MAX - st.nhit { st.nhit + h1 } else { u64::MAX };
        if lo < st.kmin { st.kmin = lo; }
        if hi > st.kmax { st.kmax = hi; }
        codes_v.push(codes);
        t = t + 1;
    }
    (codes_v, sum, cnt, st)
}

/// The ranked slot map over the `nbits` offsets from `base`: the bit set of the candidate keys (code hits, balance
/// above `thr`), built range by range from lists of the candidates' offsets, and its prefix counts.
#[verifier::spinoff_prover]
fn ranked_map(c: &Cols, codes: &Arc<Vec<Vec<u8>>>, nt: usize, thr: i128, base: i64, nbits: u64, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<SlotMap, QueryError>)
    requires
        cols_ok(*c, sv), 1 <= nt <= MAX_NT, (**codes)@.len() == nt, 1 <= workers <= MAX_WORKERS,
        1 <= nbits <= DENSE_MAX_SLOTS,
        forall|t: int| 0 <= t < nt ==> #[trigger] codes_ok((**codes)@[t]@, sv, ps, split(c.nc as int, nt as int, t),
            split(c.nc as int, nt as int, t + 1)),
    ensures
        r matches Ok(m) ==> map_wf(m),
        r matches Err(e) ==> e is WorkerFailed,
{
    // ranges of `2^qs` offsets (at least 64 words): about `TASKS_PER_WORKER` per worker
    let want = (TASKS_PER_WORKER * workers) as u64;
    let mut qs: u64 = RANK_RANGE_LOG;
    while qs < 28 && (nbits >> qs) >= want
        invariant RANK_RANGE_LOG <= qs <= 28,
        decreases 28 - qs,
    {
        qs = qs + 1;
    }
    proof {
        vstd::bits::lemma_u64_shr_is_div(nbits, qs);
        vstd::arithmetic::power2::lemma_pow2_pos(qs as nat);
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(nbits as int, 1,
            vstd::arithmetic::power2::pow2(qs as nat) as int);
    }
    let nq = ((nbits >> qs) + 1) as usize;
    let nwq = 1usize << ((qs - 6) as usize);
    let mut tasks: Vec<RListTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), (**codes)@.len() == nt, RANK_RANGE_LOG <= qs <= 28,
            forall|k: int| 0 <= k < nt ==> #[trigger] codes_ok((**codes)@[k]@, sv, ps, split(c.nc as int, nt as int, k),
                split(c.nc as int, nt as int, k + 1)),
            tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].nq == nq,
        decreases nt - t,
    {
        proof {
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
            assert(codes_ok((**codes)@[t as int]@, sv, ps, split(c.nc as int, nt as int, t as int), split(c.nc as int, nt as int, t + 1)));
        }
        let clo = split_exec(c.nc, nt, t);
        let chi = split_exec(c.nc, nt, t + 1);
        tasks.push(RListTask { keys: c.cck, codes: codes.clone(), t, bal: c.bal, clo, chi, thr, base, nbits, qs, nq });
        t = t + 1;
    }
    let lists = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    let lists = Arc::new(lists);
    let mut ftasks: Vec<FTask> = Vec::new();
    let mut q: usize = 0;
    while q < nq
        invariant q <= nq, ftasks@.len() == q, forall|k: int| 0 <= k < q ==> (#[trigger] ftasks@[k]).nwq == nwq,
        decreases nq - q,
    {
        ftasks.push(FTask { lists: lists.clone(), q, nwq });
        q = q + 1;
    }
    let ghost fv = ftasks@;
    let words = match fork_join(dispatch, ftasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    // the bit set and its prefix counts
    let lut = pc_lut();
    let mut fw: Vec<u64> = Vec::new();
    let mut fr: Vec<u32> = Vec::new();
    fr.push(0u32);
    let mut acc: u64 = 0;
    let mut q: usize = 0;
    while q < nq
        invariant
            q <= nq, words@.len() == nq, pc_lut_ok(lut@),
            fr@.len() == fw@.len() + 1, fr@[0] == 0, fr@[fw@.len() as int] == acc,
            forall|w: int| 0 <= w < fw@.len() ==> #[trigger] fr@[w + 1] as int == fr@[w] as int + pcnt(fw@[w] as nat),
            acc <= 64 * fw@.len(), fw@.len() <= RANK_MAX_WORDS,
        decreases nq - q,
    {
        let ws = &words[q];
        let n = ws.len();
        if n > RANK_MAX_WORDS - fw.len() {
            return Ok(empty_map());
        }
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n, n == ws@.len(), pc_lut_ok(lut@), fw@.len() + (n - i) <= RANK_MAX_WORDS,
                fr@.len() == fw@.len() + 1, fr@[0] == 0, fr@[fw@.len() as int] == acc,
                forall|w: int| 0 <= w < fw@.len() ==> #[trigger] fr@[w + 1] as int == fr@[w] as int + pcnt(fw@[w] as nat),
                acc <= 64 * fw@.len(),
            decreases n - i,
        {
            let x = ws[i];
            let p = popcnt(&lut, x);
            proof {
                vstd::arithmetic::power2::lemma2_to64();
                vstd::arithmetic::power2::lemma2_to64_rest();
                lemma_pcnt_bound(x as nat, 64);
            }
            let ghost (fw0, fr0) = (fw@, fr@);
            fw.push(x);
            acc = acc + p;
            fr.push(acc as u32);
            proof {
                assert forall|w: int| 0 <= w < fw@.len() implies #[trigger] fr@[w + 1] as int == fr@[w] as int + pcnt(fw@[w] as nat) by {
                    if w < fw0.len() {
                        assert(fr@[w + 1] == fr0[w + 1] && fr@[w] == fr0[w] && fw@[w] == fw0[w]);
                    }
                }
            }
            i = i + 1;
        }
        q = q + 1;
    }
    let nw = fw.len();
    let m = SlotMap { dense: false, ranked: true, base, nslots: acc, nd: 0, lp: 0, parts: Arc::new(Vec::new()),
        starts: Arc::new(Vec::new()), nbits: (nw as u64) * 64, fw: Arc::new(fw), fr: Arc::new(fr), lut: Arc::new(lut) };
    Ok(m)
}

/// A map without slots (every key decided by a scan): the fallback when a table is too large to address.
fn empty_map() -> (m: SlotMap)
    ensures map_wf(m),
{
    SlotMap { dense: true, ranked: false, base: 0, nslots: 0, nd: 0, lp: 0, parts: Arc::new(Vec::new()), starts: Arc::new(Vec::new()),
        nbits: 0, fw: Arc::new(Vec::new()), fr: Arc::new(Vec::new()), lut: Arc::new(Vec::new()) }
}

/// A copy of a slot map (sharing its table).
fn copy_map(m: &SlotMap) -> (r: SlotMap)
    ensures map_eq(r, *m),
{
    SlotMap { dense: m.dense, ranked: m.ranked, base: m.base, nslots: m.nslots, nd: m.nd, lp: m.lp, parts: m.parts.clone(),
        starts: m.starts.clone(), nbits: m.nbits, fw: m.fw.clone(), fr: m.fr.clone(), lut: m.lut.clone() }
}

/// The hashed slot map of the candidate keys (code hits, balance above `thr`): the window `base..base + nd`, and a
/// hash table of the other candidate keys (about `nhit` hit keys).
#[verifier::spinoff_prover]
fn hashed_map(c: &Cols, codes: &Arc<Vec<Vec<u8>>>, nt: usize, thr: i128, nhit: u64, base: i64, nd: u64,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<SlotMap, QueryError>)
    requires
        cols_ok(*c, sv), 1 <= nt <= MAX_NT, (**codes)@.len() == nt, nd <= DENSE_MAX_SLOTS,
        forall|t: int| 0 <= t < nt ==> #[trigger] codes_ok((**codes)@[t]@, sv, ps, split(c.nc as int, nt as int, t),
            split(c.nc as int, nt as int, t + 1)),
    ensures
        r matches Ok(m) ==> map_wf(m),
        r matches Err(e) ==> e is WorkerFailed,
{
    // parts of about `PART_KEYS` hit keys (a part's table stays in a core's cache while its keys are probed), at
    // least one per task
    let want = if nhit / PART_KEYS > nt as u64 { nhit / PART_KEYS } else { nt as u64 };
    let (lp, np) = pow2_ceil(want, 1, MAX_LP);
    let mut tasks: Vec<ListTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), (**codes)@.len() == nt, 1 <= lp <= 16,
            forall|k: int| 0 <= k < nt ==> #[trigger] codes_ok((**codes)@[k]@, sv, ps, split(c.nc as int, nt as int, k),
                split(c.nc as int, nt as int, k + 1)),
            tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].lp == lp,
        decreases nt - t,
    {
        proof {
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
            assert(codes_ok((**codes)@[t as int]@, sv, ps, split(c.nc as int, nt as int, t as int), split(c.nc as int, nt as int, t + 1)));
        }
        let clo = split_exec(c.nc, nt, t);
        let chi = split_exec(c.nc, nt, t + 1);
        tasks.push(ListTask { keys: c.cck, codes: codes.clone(), t, bal: c.bal, clo, chi, thr, lp, base, nd });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let lists = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|i: int| 0 <= i < lists@.len() implies (#[trigger] lists@[i])@.len() == np by {
            assert(tv[i].post(lists@[i]));
        }
    }
    let lists = Arc::new(lists);
    let mut ptasks: Vec<PartTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np as int == pow2n(lp), 1 <= lp <= 16, ptasks@.len() == p,
            forall|i: int| 0 <= i < (*lists)@.len() ==> (#[trigger] (*lists)@[i])@.len() == np,
            forall|k: int| 0 <= k < p ==> (#[trigger] ptasks@[k]).pre(),
        decreases np - p,
    {
        proof {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(lp as nat, 17);
            vstd::arithmetic::power2::lemma2_to64();
        }
        ptasks.push(PartTask { lists: lists.clone(), p, lp });
        p = p + 1;
    }
    let ghost pv = ptasks@;
    let parts = match fork_join(dispatch, ptasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    // the part starts; a table beyond the address range of the bit sets is not used
    proof {
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(lp as nat, 17);
        vstd::arithmetic::power2::lemma2_to64();
    }
    let mut starts: Vec<u64> = Vec::with_capacity(np + 1);
    let mut s: u64 = nd;
    starts.push(nd);
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, parts@.len() == np, np as int == pow2n(lp), starts@.len() == p + 1, starts@[0] == nd,
            starts@[p as int] == s, s < 0x8000_0000_0000_0000u64,
            forall|k: int| 0 <= k < np ==> #[trigger] pv[k].post(parts@[k]),
            forall|k: int| 0 <= k < p ==> #[trigger] starts@[k + 1] == starts@[k] + parts@[k].keys@.len(),
        decreases np - p,
    {
        let n = parts[p].keys.len() as u64;
        if n >= 0x8000_0000_0000_0000u64 - s {
            return Ok(empty_map());
        }
        s = s + n;
        starts.push(s);
        p = p + 1;
    }
    if s / 64 + 1 > usize::MAX as u64 {
        return Ok(empty_map());
    }
    let m = SlotMap { dense: false, ranked: false, base, nslots: s, nd, lp, parts: Arc::new(parts), starts: Arc::new(starts),
        nbits: 0, fw: Arc::new(Vec::new()), fr: Arc::new(Vec::new()), lut: Arc::new(Vec::new()) };
    proof {
        assert forall|k: int| 0 <= k < pow2n(m.lp) implies #[trigger] part_wf((*m.parts)@[k])
            && (*m.starts)@[k + 1] == (*m.starts)@[k] + (*m.parts)@[k].keys@.len() by {
            assert(pv[k].post(parts@[k]));
        }
    }
    Ok(m)
}

/// The orders marks: one private bit set per orders range.
#[verifier::spinoff_prover]
fn mark(c: &Cols, map: &SlotMap, nt: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Vec<u64>>, QueryError>)
    requires cols_ok(*c, sv), map_wf(*map), 1 <= nt <= MAX_NT,
    ensures
        r matches Ok(sets) ==> sets_ok(sets@, *map, sv, nt as int)
            && forall|t: int| 0 <= t < nt ==> (#[trigger] sets@[t])@.len() == nwords(map.nslots as int),
        r matches Err(e) ==> e is WorkerFailed,
{
    let serial = nt == 1 && map.dense;
    let mut shift: u64 = 6;
    while shift < 40 && (map.nslots >> shift) >= NSLICE as u64
        invariant 6 <= shift <= 40,
        decreases 40 - shift,
    {
        shift = shift + 1;
    }
    let np: usize = if serial { NSLICE } else { 0 };
    let cap: usize = if serial { SLICE_CAP } else { 0 };
    let chunk: usize = if serial { CHUNK } else { 0 };
    let mut tasks: Vec<MarkTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), map_wf(*map), tasks@.len() == t, shift < 64,
            np <= 0x100, cap <= 0x10_0000,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && map_eq(tasks@[k].map, *map) && tasks@[k].keys@ == ock(sv)
                && tasks@[k].olo == split(c.no as int, nt as int, k) && tasks@[k].ohi == split(c.no as int, nt as int, k + 1),
        decreases nt - t,
    {
        proof {
            lemma_split(c.no as int, nt as int, t as int, t + 1);
            lemma_split(c.no as int, nt as int, t + 1, nt as int);
        }
        let olo = split_exec(c.no, nt, t);
        let ohi = split_exec(c.no, nt, t + 1);
        let m = copy_map(map);
        proof { lemma_map_eq_wf(*map, m); }
        tasks.push(MarkTask { keys: c.ock, map: m, olo, ohi, shift, np, cap, chunk });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let sets = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] slots_marked(sets@[k]@, *map, ock(sv),
            split(n_o(sv) as int, nt as int, k), split(n_o(sv) as int, nt as int, k + 1)) by {
            assert(tv[k].post(sets@[k]));
            lemma_marked_eq(sets@[k]@, tv[k].map, *map, ock(sv), split(n_o(sv) as int, nt as int, k), split(n_o(sv) as int, nt as int, k + 1));
        }
        assert forall|k: int| 0 <= k < nt implies (#[trigger] sets@[k])@.len() == nwords(map.nslots as int) by {
            assert(tv[k].post(sets@[k]));
            assert(map_eq(tv[k].map, *map));
        }
    }
    Ok(sets)
}

/// Word `w` lies in part `w / wpp`, at `w % wpp`, inside that part's word range `[q * wpp, min((q + 1) * wpp, nw))`.
proof fn lemma_part_of_word(w: int, wpp: int, nq: int, nw: int) -> (q: int)
    requires 0 <= w < nw <= nq * wpp, wpp >= 1,
    ensures
        q == w / wpp, 0 <= q < nq, q * wpp <= w, w - q * wpp == w % wpp,
        w < (if (q + 1) * wpp < nw { (q + 1) * wpp } else { nw }),
{
    let q = w / wpp;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, wpp);
    vstd::arithmetic::div_mod::lemma_mod_bound(w, wpp);
    assert(0 <= q) by (nonlinear_arith) requires w >= 0, wpp >= 1, q == w / wpp;
    assert(q * wpp == wpp * q) by (nonlinear_arith);
    assert((q + 1) * wpp == q * wpp + wpp) by (nonlinear_arith);
    assert(q < nq) by (nonlinear_arith) requires w < nq * wpp, w == wpp * q + w % wpp, 0 <= w % wpp, wpp >= 1;
    q
}

/// The orders keys split by hash part: one task per orders range.
#[verifier::spinoff_prover]
fn scatter(c: &Cols, lp: u64, nt: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Vec<Vec<i64>>>, QueryError>)
    requires cols_ok(*c, sv), 1 <= lp <= 16, 1 <= nt <= MAX_NT,
    ensures
        r matches Ok(ol) ==> scatters_ok(ol@, sv, nt as int, lp),
        r matches Err(e) ==> e is WorkerFailed,
{
    let mut tasks: Vec<ScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), 1 <= lp <= 16, tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].keys@ == ock(sv) && tasks@[k].lp == lp
                && tasks@[k].olo == split(c.no as int, nt as int, k) && tasks@[k].ohi == split(c.no as int, nt as int, k + 1),
        decreases nt - t,
    {
        proof {
            lemma_split(c.no as int, nt as int, t as int, t + 1);
            lemma_split(c.no as int, nt as int, t + 1, nt as int);
        }
        let olo = split_exec(c.no, nt, t);
        let ohi = split_exec(c.no, nt, t + 1);
        tasks.push(ScatterTask { keys: c.ock, olo, ohi, lp });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let ol = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] scattered(ol@[k]@, ock(sv), split(n_o(sv) as int, nt as int, k),
            split(n_o(sv) as int, nt as int, k + 1), lp) by {
            assert(tv[k].post(ol@[k]));
        }
    }
    Ok(ol)
}

/// Scattered slots under one map are scattered slots under an equal map.
pub proof fn lemma_dscattered_eq(l: Seq<Vec<u32>>, a: SlotMap, b: SlotMap, keys: Seq<i64>, lo: int, hi: int, ps: int)
    requires map_eq(a, b), dscattered(l, a, keys, lo, hi, ps),
    ensures dscattered(l, b, keys, lo, hi, ps),
{
    assert forall|k: i64| slot_of(a, k) == slot_of(b, k) by {}
    assert forall|p: int, x: int| 0 <= p < l.len() && 0 <= x < l[p]@.len() implies
        slot_in(b, keys, #[trigger] l[p]@[x] as int, lo, hi) by {
        let s = l[p]@[x] as int;
        assert(slot_in(a, keys, s, lo, hi));
        let j = choose|j: int| lo <= j < hi && slot_of(a, #[trigger] keys[j]) == Some(s);
        assert(slot_of(b, keys[j]) == Some(s));
    }
}

/// The orders keys' slots of a dense map split by range of `2^shift` slots: one task per orders range.
#[verifier::spinoff_prover]
fn dscatter(c: &Cols, map: &SlotMap, shift: u64, np: usize, nt: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Vec<Vec<Vec<u32>>>, QueryError>)
    requires
        cols_ok(*c, sv), map_wf(*map), map.dense, map.nslots <= 0x1_0000_0000, 1 <= shift <= 30,
        np as int == nranges(*map, pow2n(shift)), 1 <= nt <= MAX_NT,
    ensures
        r matches Ok(dl) ==> dscatters_ok(dl@, *map, sv, nt as int, pow2n(shift)),
        r matches Err(e) ==> e is WorkerFailed,
{
    let mut tasks: Vec<DScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), map_wf(*map), map.dense, map.nslots <= 0x1_0000_0000,
            1 <= shift <= 30, np as int == nranges(*map, pow2n(shift)), tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> (#[trigger] tasks@[k]).pre() && tasks@[k].keys@ == ock(sv) && map_eq(tasks@[k].map, *map)
                && tasks@[k].shift == shift
                && tasks@[k].olo == split(c.no as int, nt as int, k) && tasks@[k].ohi == split(c.no as int, nt as int, k + 1),
        decreases nt - t,
    {
        proof {
            lemma_split(c.no as int, nt as int, t as int, t + 1);
            lemma_split(c.no as int, nt as int, t + 1, nt as int);
        }
        let olo = split_exec(c.no, nt, t);
        let ohi = split_exec(c.no, nt, t + 1);
        let m = copy_map(map);
        proof { lemma_map_eq_wf(*map, m); }
        tasks.push(DScatterTask { keys: c.ock, map: m, olo, ohi, shift, np });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let dl = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] dscattered(dl@[k]@, *map, ock(sv), split(n_o(sv) as int, nt as int, k),
            split(n_o(sv) as int, nt as int, k + 1), pow2n(shift)) by {
            assert(tv[k].post(dl@[k]));
            assert(map_eq(tv[k].map, *map));
            lemma_dscattered_eq(dl@[k]@, tv[k].map, *map, ock(sv), split(n_o(sv) as int, nt as int, k),
                split(n_o(sv) as int, nt as int, k + 1), pow2n(shift));
        }
    }
    Ok(dl)
}

/// The range bit sets of a dense map: one task per range of `2^shift` slots.
#[verifier::spinoff_prover]
fn dpart_marks(map: &SlotMap, dl: &Arc<Vec<Vec<Vec<u32>>>>, shift: u64, np: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(nto): Ghost<int>) -> (r: Result<Vec<Vec<u64>>, QueryError>)
    requires
        map_wf(*map), map.nslots <= 0x1_0000_0000, 1 <= shift <= 30, np as int == nranges(*map, pow2n(shift)),
        dscatters_ok((**dl)@, *map, sv, nto, pow2n(shift)),
    ensures
        r matches Ok(hits) ==> dhits_ok(hits@, (**dl)@, *map, pow2n(shift)),
        r matches Err(e) ==> e is WorkerFailed,
{
    proof {
        vstd::arithmetic::power2::lemma_pow2_pos(shift as nat);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(0, shift as nat);
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(map.nslots as int, 1, pow2n(shift));
    }
    let mut tasks: Vec<DPartMarkTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np as int == nranges(*map, pow2n(shift)), np <= 0x1_0000_0001, 1 <= shift <= 30,
            dscatters_ok((**dl)@, *map, sv, nto, pow2n(shift)),
            tasks@.len() == p,
            forall|k: int| 0 <= k < p ==> (#[trigger] tasks@[k]).pre() && (*tasks@[k].dlists)@ == (**dl)@
                && tasks@[k].p == k && tasks@[k].shift == shift,
        decreases np - p,
    {
        proof {
            assert forall|t: int| 0 <= t < (**dl)@.len() implies p < (#[trigger] (**dl)@[t])@.len() by {
                assert(dscattered((**dl)@[t]@, *map, ock(sv), split(n_o(sv) as int, nto, t), split(n_o(sv) as int, nto, t + 1),
                    pow2n(shift)));
            }
        }
        tasks.push(DPartMarkTask { dlists: dl.clone(), p, shift });
        p = p + 1;
    }
    let ghost tv = tasks@;
    let hits = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < hits@.len() implies #[trigger] dpart_marked(hits@[k]@, (**dl)@, k, pow2n(shift)) by {
            assert(tv[k].post(hits@[k]));
        }
    }
    Ok(hits)
}

/// The part bit sets of a hashed map: one task per part.
#[verifier::spinoff_prover]
fn part_marks(map: &SlotMap, olists: &Arc<Vec<Vec<Vec<i64>>>>, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(nto): Ghost<int>) -> (r: Result<Vec<Vec<u64>>, QueryError>)
    requires map_wf(*map), !map.dense, !map.ranked, scatters_ok((**olists)@, sv, nto, map.lp),
    ensures
        r matches Ok(hits) ==> hits_ok(hits@, (**olists)@, *map),
        r matches Err(e) ==> e is WorkerFailed,
{
    let np = map.parts.len();
    let mut tasks: Vec<PartMarkTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            p <= np, np == (*map.parts)@.len(), map_wf(*map), !map.dense, !map.ranked, scatters_ok((**olists)@, sv, nto, map.lp),
            tasks@.len() == p,
            forall|k: int| 0 <= k < p ==> (#[trigger] tasks@[k]).pre() && (*tasks@[k].olists)@ == (**olists)@
                && (*tasks@[k].parts)@ == (*map.parts)@ && tasks@[k].p == k && tasks@[k].lp == map.lp,
        decreases np - p,
    {
        proof {
            assert(part_wf((*map.parts)@[p as int]));
            assert forall|t: int| 0 <= t < (**olists)@.len() implies p < (#[trigger] (**olists)@[t])@.len() by {
                assert(scattered((**olists)@[t]@, ock(sv), split(n_o(sv) as int, nto, t), split(n_o(sv) as int, nto, t + 1), map.lp));
            }
        }
        tasks.push(PartMarkTask { olists: olists.clone(), parts: map.parts.clone(), p, lp: map.lp });
        p = p + 1;
    }
    let ghost tv = tasks@;
    let hits = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < hits@.len() implies #[trigger] part_marked(hits@[k]@, (**olists)@, (*map.parts)@[k], k, map.lp) by {
            assert(tv[k].post(hits@[k]));
        }
    }
    Ok(hits)
}

/// The merged marks as parts of `wpp` words.
#[verifier::spinoff_prover]
fn merge(sets: Vec<Vec<u64>>, nw: usize, dispatch: &mut Dispatch) -> (r: Result<(Vec<Vec<u64>>, u64, usize), QueryError>)
    requires
        1 <= sets@.len(), 1 <= nw,
        forall|t: int| 0 <= t < sets@.len() ==> (#[trigger] sets@[t])@.len() == nw,
    ensures
        r matches Ok(pw) ==> parts_ok(pw.0@, pw.2 as int, nw as int, sets@) && pw.1 < 64 && pw.2 as int == pow2n(pw.1),
        r matches Err(e) ==> e is WorkerFailed,
{
    let ghost sv0 = sets@;
    let nt = sets.len();
    // one set: it is the merged set, as one part
    let (lw1, wpp1) = pow2_ceil(nw as u64, 0, 30);
    if nt == 1 && wpp1 >= nw {
        let wpp = wpp1;
        proof {
            assert forall|w: int| 0 <= w < nw implies #[trigger] (w / wpp as int) < sets@.len() && w % (wpp as int) < sets@[w / wpp as int]@.len() by {
                vstd::arithmetic::div_mod::lemma_small_mod(w as nat, wpp as nat);
                assert(w / (wpp as int) == 0) by (nonlinear_arith) requires 0 <= w < wpp;
            }
            assert forall|w: int, b: int| 0 <= w < nw && 0 <= b < 64 implies
                (#[trigger] wbit(sets@[w / wpp as int]@[w % (wpp as int)], b) == any_word(sets@, sets@.len() as int, w, b)) by {
                vstd::arithmetic::div_mod::lemma_small_mod(w as nat, wpp as nat);
                assert(w / (wpp as int) == 0) by (nonlinear_arith) requires 0 <= w < wpp;
                if any_word(sets@, 1, w, b) {
                    let s = choose|s: int| 0 <= s < 1 && #[trigger] wbit(sets@[s]@[w], b);
                    assert(s == 0);
                }
                if wbit(sets@[0]@[w], b) { assert(any_word(sets@, 1, w, b)); }
            }
        }
        return Ok((sets, lw1, wpp));
    }
    // parts of a power-of-two word count, about one per set
    let per = (nw / nt) as u64;
    let (lw, wpp) = pow2_ceil(if per < u64::MAX { per + 1 } else { per }, 0, 30);
    proof { vstd::arithmetic::power2::lemma_pow2_pos(lw as nat); }
    let sets = Arc::new(sets);
    let mut tasks: Vec<MergeTask> = Vec::new();
    let mut w0: usize = 0;
    proof { assert(tasks@.len() * wpp == 0) by (nonlinear_arith) requires tasks@.len() == 0; }
    while w0 < nw
        invariant
            w0 <= nw, wpp >= 1, (*sets)@ == sv0,
            w0 as int == if tasks@.len() * wpp < nw { tasks@.len() * wpp } else { nw as int },
            forall|t: int| 0 <= t < sv0.len() ==> (#[trigger] sv0[t])@.len() == nw,
            forall|q: int| 0 <= q < tasks@.len() ==> (#[trigger] tasks@[q]).pre() && (*tasks@[q].sets)@ == sv0
                && tasks@[q].w0 == q * wpp && tasks@[q].w1 == if (q + 1) * wpp < nw { (q + 1) * wpp } else { nw as int },
        decreases nw - w0,
    {
        let w1 = if nw - w0 > wpp { w0 + wpp } else { nw };
        proof {
            let q = tasks@.len() as int;
            assert((q + 1) * wpp == q * wpp + wpp) by (nonlinear_arith);
            assert(w0 as int == q * wpp);
        }
        tasks.push(MergeTask { sets: sets.clone(), nw, w0, w1 });
        w0 = w1;
    }
    let ghost tv = tasks@;
    let nq = tasks.len();
    let parts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert(nw as int <= nq * wpp);
        assert forall|w: int| 0 <= w < nw implies #[trigger] (w / wpp as int) < parts@.len() && w % (wpp as int) < parts@[w / wpp as int]@.len() by {
            let q = lemma_part_of_word(w, wpp as int, nq as int, nw as int);
            assert(tv[q].post(parts@[q]));
        }
        assert forall|w: int, b: int| 0 <= w < nw && 0 <= b < 64 implies
            (#[trigger] wbit(parts@[w / wpp as int]@[w % (wpp as int)], b) == any_word(sv0, sv0.len() as int, w, b)) by {
            let q = lemma_part_of_word(w, wpp as int, nq as int, nw as int);
            assert(tv[q].post(parts@[q]));
            assert(merged_ok(parts@[q]@, sv0, sv0.len() as int, tv[q].w0 as int, tv[q].w1 as int));
            assert(tv[q].w0 as int <= w < tv[q].w1 as int);
            assert(wbit(parts@[q]@[w - tv[q].w0 as int], b) == any_word(sv0, sv0.len() as int, w, b));
        }
    }
    Ok((parts, lw, wpp))
}

/// The marks under one map are the marks under an equal map.
pub proof fn lemma_sets_eq(sets: Seq<Vec<u64>>, a: SlotMap, b: SlotMap, sv: StoresView, nsets: int)
    requires map_eq(a, b), sets_ok(sets, a, sv, nsets),
    ensures sets_ok(sets, b, sv, nsets),
{
    let n = n_o(sv) as int;
    assert forall|t: int| 0 <= t < nsets implies #[trigger] slots_marked(sets[t]@, b, ock(sv), split(n, nsets, t), split(n, nsets, t + 1)) by {
        lemma_marked_eq(sets[t]@, a, b, ock(sv), split(n, nsets, t), split(n, nsets, t + 1));
    }
}

/// The marks under one map are the marks under an equal map.
pub proof fn lemma_marks_eq(parted: bool, dparted: bool, a: SlotMap, b: SlotMap, sv: StoresView, sets: Seq<Vec<u64>>, nsets: int,
    merged: Seq<Vec<u64>>, lw: u64, wpp: usize, olists: Seq<Vec<Vec<i64>>>, nto: int, hits: Seq<Vec<u64>>, dl: Seq<Vec<Vec<u32>>>)
    requires map_eq(a, b), marks_ok(parted, dparted, a, sv, sets, nsets, merged, lw, wpp, olists, nto, hits, dl),
    ensures marks_ok(parted, dparted, b, sv, sets, nsets, merged, lw, wpp, olists, nto, hits, dl),
{
    if dparted {
        let n = n_o(sv) as int;
        assert forall|t: int| 0 <= t < nto implies
            #[trigger] dscattered(dl[t]@, b, ock(sv), split(n, nto, t), split(n, nto, t + 1), pow2n(lw)) by {
            lemma_dscattered_eq(dl[t]@, a, b, ock(sv), split(n, nto, t), split(n, nto, t + 1), pow2n(lw));
        }
    } else if !parted {
        lemma_sets_eq(sets, a, b, sv, nsets);
    } else {
        assert forall|p: int| 0 <= p < hits.len() implies #[trigger] part_marked(hits[p]@, olists, (*b.parts)@[p], p, b.lp) by {
            assert(part_marked(hits[p]@, olists, (*a.parts)@[p], p, a.lp));
        }
    }
}

/// What the count task `k` of `nt` carries.
pub open spec fn count_task_ok(task: CountTask, c: Cols, sv: StoresView, ps: Seq<Literal>, nt: int, k: int) -> bool {
    &&& task.pre()
    &&& task.sv@ == sv && task.ps@ == ps
    &&& task.clo == split(c.nc as int, nt, k) && task.chi == split(c.nc as int, nt, k + 1)
}

/// The count: one task per customer range.
#[verifier::spinoff_prover]
fn count(c: &Cols, parted: bool, dparted: bool, map: &SlotMap, merged: &Arc<Vec<Vec<u64>>>, lw: u64, wpp: usize,
    hits: &Arc<Vec<Vec<u64>>>, codes: &Arc<Vec<Vec<u8>>>, nt: usize, thr: i128, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>, Ghost(sets): Ghost<Seq<Vec<u64>>>, Ghost(nsets): Ghost<int>,
    Ghost(olists): Ghost<Seq<Vec<Vec<i64>>>>, Ghost(nto): Ghost<int>, Ghost(dl): Ghost<Seq<Vec<Vec<u32>>>>)
    -> (r: Result<Vec<CountOut>, QueryError>)
    requires
        cols_ok(*c, sv), 1 <= nt <= MAX_NT, map_wf(*map),
        marks_ok(parted, dparted, *map, sv, sets, nsets, (**merged)@, lw, wpp, olists, nto, (**hits)@, dl),
        (**codes)@.len() == nt,
        forall|t: int| 0 <= t < nt ==> #[trigger] codes_ok((**codes)@[t]@, sv, ps, split(c.nc as int, nt as int, t),
            split(c.nc as int, nt as int, t + 1)),
        avg_n(sv, ps) > 0, thr as int == crate::agent::normal::thr(sv, ps),
    ensures
        r matches Ok(outs) ==> outs@.len() == nt && forall|t: int| 0 <= t < nt ==> #[trigger] p2_ok(outs@[t], *c, sv, ps, nt as int, t),
        r matches Err(e) ==> e is WorkerFailed,
{
    let mut tasks: Vec<CountTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), map_wf(*map),
            marks_ok(parted, dparted, *map, sv, sets, nsets, (**merged)@, lw, wpp, olists, nto, (**hits)@, dl),
            (**codes)@.len() == nt,
            forall|k: int| 0 <= k < nt ==> #[trigger] codes_ok((**codes)@[k]@, sv, ps, split(c.nc as int, nt as int, k),
                split(c.nc as int, nt as int, k + 1)),
            avg_n(sv, ps) > 0, thr as int == crate::agent::normal::thr(sv, ps),
            tasks@.len() == t,
            forall|k: int| 0 <= k < t ==> #[trigger] count_task_ok(tasks@[k], *c, sv, ps, nt as int, k),
        decreases nt - t,
    {
        proof {
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
        }
        let clo = split_exec(c.nc, nt, t);
        let chi = split_exec(c.nc, nt, t + 1);
        let m = copy_map(map);
        proof {
            lemma_marks_eq(parted, dparted, *map, m, sv, sets, nsets, (**merged)@, lw, wpp, olists, nto, (**hits)@, dl);
            lemma_map_eq_wf(*map, m);
        }
        let task = CountTask { c: *c, sv: Ghost(sv), ps: Ghost(ps), map: m, sets: Ghost(sets), nsets: Ghost(nsets),
            merged: merged.clone(), lw, wpp, olists: Ghost(olists), nto: Ghost(nto), hits: hits.clone(), parted, dparted,
            dlists: Ghost(dl), codes: codes.clone(), t, clo, chi, thr };
        assert(count_task_ok(task, *c, sv, ps, nt as int, t as int));
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] tasks@[k].pre() by {
            assert(count_task_ok(tasks@[k], *c, sv, ps, nt as int, k));
        }
    }
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(QueryError::WorkerFailed(e)); },
    };
    proof {
        assert forall|k: int| 0 <= k < nt implies #[trigger] p2_ok(outs@[k], *c, sv, ps, nt as int, k) by {
            assert(count_task_ok(tv[k], *c, sv, ps, nt as int, k));
            assert(tv[k].post(outs@[k]));
        }
    }
    Ok(outs)
}

/// What the count gives for task `t` of `nt`.
pub open spec fn p2_ok(o: CountOut, c: Cols, sv: StoresView, ps: Seq<Literal>, nt: int, t: int) -> bool {
    gparts_ok(o.cnts@, o.sums@, sv, ps, split(c.nc as int, nt, t), split(c.nc as int, nt, t + 1))
}

/// The per-slot totals over all customer rows.
#[verifier::spinoff_prover]
fn totals(c: &Cols, outs: &Vec<CountOut>, nt: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (Vec<u64>, Vec<i128>))
    requires
        cols_ok(*c, sv), 1 <= nt <= MAX_NT, outs@.len() == nt,
        forall|t: int| 0 <= t < nt ==> #[trigger] p2_ok(outs@[t], *c, sv, ps, nt as int, t),
    ensures gparts_ok(r.0@, r.1@, sv, ps, 0, c.nc as int),
{
    let mut cnts = zeros_u64(7);
    let mut sums = zeros_i128(7);
    let mut t: usize = 0;
    proof { lemma_split(c.nc as int, nt as int, 0, nt as int); }
    while t < nt
        invariant
            t <= nt, 1 <= nt <= MAX_NT, cols_ok(*c, sv), outs@.len() == nt,
            forall|k: int| 0 <= k < nt ==> #[trigger] p2_ok(outs@[k], *c, sv, ps, nt as int, k),
            gparts_ok(cnts@, sums@, sv, ps, 0, split(c.nc as int, nt as int, t as int)),
        decreases nt - t,
    {
        proof {
            lemma_split(c.nc as int, nt as int, t as int, t + 1);
            lemma_split(c.nc as int, nt as int, t + 1, nt as int);
            assert(p2_ok(outs@[t as int], *c, sv, ps, nt as int, t as int));
        }
        let ghost mid = split(c.nc as int, nt as int, t as int);
        let ghost hi = split(c.nc as int, nt as int, t + 1);
        let o = &outs[t];
        let ghost (c0, s0) = (cnts@, sums@);
        let mut g: usize = 0;
        while g < 7
            invariant
                g <= 7, cnts@.len() == 7, sums@.len() == 7, 0 <= mid <= hi <= c.nc, c.nc as int == n_c(sv), sizes_ok(sv),
                gparts_ok(c0, s0, sv, ps, 0, mid),
                gparts_ok(o.cnts@, o.sums@, sv, ps, mid, hi),
                forall|g2: int| 0 <= g2 < g ==> #[trigger] cnts@[g2] as int == c0[g2] + o.cnts@[g2]
                    && sums@[g2] as int == s0[g2] + o.sums@[g2],
                forall|g2: int| g <= g2 < 7 ==> #[trigger] cnts@[g2] == c0[g2] && sums@[g2] == s0[g2],
            decreases 7 - g,
        {
            proof {
                let (ca, cb, sa, sb) = (c0[g as int] as int, o.cnts@[g as int] as int, s0[g as int] as int, o.sums@[g as int] as int);
                assert(ca <= mid && cb <= hi - mid);
                assert(sa + sb <= 999_999_999_999_999 * (ca + cb)) by (nonlinear_arith)
                    requires sa <= 999_999_999_999_999 * ca, sb <= 999_999_999_999_999 * cb;
                assert(sa + sb >= -999_999_999_999_999 * (ca + cb)) by (nonlinear_arith)
                    requires sa >= -999_999_999_999_999 * ca, sb >= -999_999_999_999_999 * cb;
                assert(999_999_999_999_999 * (ca + cb) < 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff) by (nonlinear_arith)
                    requires ca + cb <= 0x1fff_ffff_ffff_ffff;
            }
            cnts[g] = cnts[g] + o.cnts[g];
            sums[g] = sums[g] + o.sums[g];
            g = g + 1;
        }
        proof {
            assert forall|g2: int| 0 <= g2 < 7 implies #[trigger] cnts@[g2] as int == range_sum(0, hi, gcnt_term(sv, ps, g2))
                && sums@[g2] as int == range_sum(0, hi, gsum_term(sv, ps, g2))
                && cnts@[g2] <= hi - 0
                && -999_999_999_999_999 * (cnts@[g2] as int) <= sums@[g2] as int <= 999_999_999_999_999 * (cnts@[g2] as int) by {
                lemma_range_sum_split(0, mid, hi, gcnt_term(sv, ps, g2));
                lemma_range_sum_split(0, mid, hi, gsum_term(sv, ps, g2));
                let (ca, cb, sa, sb) = (c0[g2] as int, o.cnts@[g2] as int, s0[g2] as int, o.sums@[g2] as int);
                assert(ca == range_sum(0, mid, gcnt_term(sv, ps, g2)) && sa == range_sum(0, mid, gsum_term(sv, ps, g2))
                    && ca <= mid && -999_999_999_999_999 * ca <= sa <= 999_999_999_999_999 * ca);
                assert(cb == range_sum(mid, hi, gcnt_term(sv, ps, g2)) && sb == range_sum(mid, hi, gsum_term(sv, ps, g2))
                    && cb <= hi - mid && -999_999_999_999_999 * cb <= sb <= 999_999_999_999_999 * cb);
                assert(cnts@[g2] as int == c0[g2] + o.cnts@[g2]);
                assert(sums@[g2] as int == s0[g2] + o.sums@[g2]);
                assert(sa + sb <= 999_999_999_999_999 * (ca + cb)) by (nonlinear_arith)
                    requires sa <= 999_999_999_999_999 * ca, sb <= 999_999_999_999_999 * cb;
                assert(sa + sb >= -999_999_999_999_999 * (ca + cb)) by (nonlinear_arith)
                    requires sa >= -999_999_999_999_999 * ca, sb >= -999_999_999_999_999 * cb;
            }
        }
        t = t + 1;
    }
    (cnts, sums)
}

/// Copies a byte string.
#[verifier::spinoff_prover]
fn copy_bytes(p: &[u8]) -> (v: Vec<u8>)
    ensures v@ == p@,
{
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < p.len()
        invariant i <= p@.len(), v@ == p@.subrange(0, i as int),
        decreases p@.len() - i,
    {
        v.push(p[i]);
        i = i + 1;
        proof { assert(v@ =~= p@.subrange(0, i as int)); }
    }
    proof { assert(v@ =~= p@); }
    v
}

/// One answer row per non-empty slot, in slot order.
#[verifier::spinoff_prover]
fn build_rows(c: &Cols, params: &Params, cnts: &Vec<u64>, sums: &Vec<i128>, Ghost(sv): Ghost<StoresView>)
    -> (rows: Vec<Vec<EVal>>)
    requires cols_ok(*c, sv), gparts_ok(cnts@, sums@, sv, params@, 0, c.nc as int),
    ensures view_rows(rows@) == slot_rows(sv, params@, 7),
{
    let ghost ps = params@;
    let mut rows: Vec<Vec<EVal>> = Vec::new();
    let mut g: usize = 0;
    while g < 7
        invariant
            g <= 7, cols_ok(*c, sv), ps == params@, gparts_ok(cnts@, sums@, sv, ps, 0, c.nc as int),
            view_rows(rows@) == slot_rows(sv, ps, g as int),
        decreases 7 - g,
    {
        proof {
            assert(cnts@[g as int] as int == gcnt(sv, ps, g as int));
            assert(sums@[g as int] as int == gsm(sv, ps, g as int));
        }
        if cnts[g] > 0 {
            let p = param_at(params, g);
            let mut row: Vec<EVal> = Vec::new();
            row.push(EVal::Text(copy_bytes(p)));
            row.push(EVal::Int(cnts[g] as i64));
            row.push(EVal::Num { coeff: sums[g], scale: 2 });
            proof {
                assert(crate::exec::value::view_row(row@) =~= slot_row(sv, ps, g as int));
                assert(view_rows(rows@.push(row)) =~= view_rows(rows@).push(crate::exec::value::view_row(row@)));
            }
            rows.push(row);
        }
        g = g + 1;
    }
    rows
}

/// The answer from the per-slot rows: sorted by the code.
#[verifier::spinoff_prover]
fn finish(c: &Cols, params: &Params, rows: Vec<Vec<EVal>>, Ghost(sv): Ghost<StoresView>) -> (r: Result<Answer, QueryError>)
    requires cols_ok(*c, sv), view_rows(rows@) == slot_rows(sv, params@, 7),
    ensures answer_meets(sv, params@, r),
{
    let ghost ps = params@;
    let mut keys: Vec<EOrderKey> = Vec::new();
    keys.push(EOrderKey { col: 0, desc: false, nulls_first: false });
    proof {
        assert(view_keys(keys@) =~= order_keys());
    }
    let ghost rv = rows@;
    let sorted = sort_rows_exec(&keys, rows);
    proof {
        assert(crate::exec::relational::schema::view_rows(rv) =~= view_rows(rv));
        assert(crate::exec::relational::schema::view_rows(sorted@) =~= view_rows(sorted@));
        let out = view_rows(sorted@);
        lemma_answer(sv, ps, out);
        assert(ps_ok(ps));
        lemma_outcome(sv, ps, out);
    }
    Ok(Answer::Rows(sorted))
}

/// Without an AVG population the answer has no row.
#[verifier::spinoff_prover]
proof fn lemma_slot_rows_empty(sv: StoresView, ps: Seq<Literal>, g: int)
    requires avg_n(sv, ps) == 0, 0 <= g <= 7,
    ensures slot_rows(sv, ps, g) == Seq::<Row>::empty(),
    decreases g,
{
    if g > 0 {
        lemma_slot_rows_empty(sv, ps, g - 1);
        lemma_no_population(sv, ps, g - 1);
    }
}

#[verifier::spinoff_prover]
pub fn query(stores: &mut Stores, params: &Params, workers: usize, dispatch: &mut Dispatch) -> (r: Result<Answer, QueryError>)
    requires
        stores_ready(old(stores)@),
        param_domain(params@),
        1 <= workers <= MAX_WORKERS,
    ensures
        answer_meets(old(stores)@, params@, r),
{
    let ghost sv = stores@;
    let ghost ps = params@;
    let c = read_cols(stores, Ghost(sv));
    let lut = Arc::new(build_lut(params));
    let texts = texts_of(params);
    // customer-side phases: several tasks per worker (`task_count`)
    let nt = task_count(c.nc, workers);
    // orders tasks with large private bit sets: at most `MAX_TASKS`
    let ntw = if workers < MAX_TASKS { workers } else { MAX_TASKS };
    let outs = match scan(&c, &lut, texts, nt, dispatch, Ghost(sv), Ghost(ps)) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let (codes_v, s, n, st) = gather(&c, outs, nt, Ghost(sv), Ghost(ps));
    if n == 0 {
        let rows: Vec<Vec<EVal>> = Vec::new();
        proof {
            lemma_slot_rows_empty(sv, ps, 7);
            assert(view_rows(rows@) =~= Seq::<Row>::empty());
        }
        return finish(&c, params, rows, Ghost(sv));
    }
    proof {
        crate::agent::subq::lemma_avg_totals(sv, ps);
    }
    let thr = threshold(s, n);
    let codes = Arc::new(codes_v);
    // the slot map: dense over the hit keys' range when it is narrow (its bit sets cost about what a table of the
    // keys would), else a dense window over the core of the candidate keys (from a sample) when there is one, and a
    // hash table of the other candidate keys
    let span: i128 = (st.kmax as i128) - (st.kmin as i128) + 1;
    let dense = st.kmin <= st.kmax && dense_fits(span, st.nhit, ntw, c.no, c.nc, true);
    // a dense map whose private bit sets are not small is ranked when several workers mark and the candidate keys
    // (estimated from a sample) are at most `1 / RANK_MAX_SHARE` of its range and few enough for small rank sets: its
    // bit set of the candidate keys is shared and read only, and the private bit sets have a bit per candidate key
    let words = (span / 64 + 1) as u64;
    let ranked = if dense && workers > 1 && words > SMALL_SET_WORDS && words <= DPART_MIN_WORDS {
        let sample = sample_keys(&c, &*codes, thr);
        let stride = (c.nc / SAMPLE_ROWS + 1) as u64;
        let ns = sample.len() as u64;
        proof {
            assert((ns as u128) * (stride as u128) <= 0xffff_ffff_ffff_ffffu128 * 0xffff_ffff_ffff_ffffu128)
                by (nonlinear_arith) requires ns <= 0xffff_ffff_ffff_ffffu64, stride <= 0xffff_ffff_ffff_ffffu64;
        }
        let est: u128 = (ns as u128) * (stride as u128);
        if est <= (SMALL_SET_WORDS as u128) * 64 {
            let e = est as i128;
            let share = RANK_MAX_SHARE as i128;
            proof { assert(0 <= e <= 0x20_0000 && share == 4); }
            e * share <= span
        } else {
            false
        }
    } else {
        false
    };
    let map = if ranked {
        match ranked_map(&c, &codes, nt, thr, st.kmin, span as u64, workers, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(m) => m,
            Err(e) => { return Err(e); },
        }
    } else if dense {
        SlotMap { dense: true, ranked: false, base: st.kmin, nslots: span as u64, nd: 0, lp: 0, parts: Arc::new(Vec::new()),
            starts: Arc::new(Vec::new()), nbits: 0, fw: Arc::new(Vec::new()), fr: Arc::new(Vec::new()), lut: Arc::new(Vec::new()) }
    } else {
        let mut sample = sample_keys(&c, &*codes, thr);
        sort_keys(&mut sample);
        let (base, nd, nrest) = choose_window(&sample, st.nhit, ntw, c.no, c.nc);
        match hashed_map(&c, &codes, nt, thr, nrest, base, nd, dispatch, Ghost(sv), Ghost(ps)) {
            Ok(m) => m,
            Err(e) => { return Err(e); },
        }
    };
    // orders tasks: several per worker when their private bit sets are small, else at most `MAX_TASKS`
    let set_words = map.nslots / 64 + 1;
    let ntm = if set_words <= SMALL_SET_WORDS { task_count(c.no, workers) } else { ntw };
    // a hashed table beyond the caches is probed part by part, after the orders keys are split by part
    let partitioned = !map.dense && !map.ranked && map.nd == 0 && ntw >= 2 && map.nslots >= PARTITION_SLOTS;
    // a dense map whose private bit sets are large is marked range by range, after the orders keys' slots are split
    // by range
    let dparted = map.dense && workers > 1 && set_words > DPART_MIN_WORDS && map.nslots <= 0x1_0000_0000;
    let outs2 = if dparted {
        // ranges of 2^shift slots: about `TASKS_PER_WORKER` per worker, each bit set within a core's cache
        let want = (TASKS_PER_WORKER * workers) as u64;
        let mut shift: u64 = RANGE_MIN_LOG;
        while shift < RANGE_MAX_LOG && (map.nslots >> shift) >= want
            invariant RANGE_MIN_LOG <= shift <= RANGE_MAX_LOG,
            decreases RANGE_MAX_LOG - shift,
        {
            shift = shift + 1;
        }
        proof {
            vstd::bits::lemma_u64_shr_is_div(map.nslots, shift);
            vstd::arithmetic::power2::lemma_pow2_pos(shift as nat);
            vstd::arithmetic::power2::lemma2_to64();
            if shift > 15 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(15, shift as nat);
            }
            assert(pow2n(shift) >= 32768);
            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(map.nslots as int, 32768, pow2n(shift));
            assert((map.nslots as int) / 32768 <= 131072);
        }
        let np = ((map.nslots >> shift) + 1) as usize;
        let nts = task_count(c.no, workers);
        let dl = match dscatter(&c, &map, shift, np, nts, dispatch, Ghost(sv)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let dl = Arc::new(dl);
        let hits = match dpart_marks(&map, &dl, shift, np, dispatch, Ghost(sv), Ghost(nts as int)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let ghost dl_v = (*dl)@;
        let hits = Arc::new(hits);
        let merged: Arc<Vec<Vec<u64>>> = Arc::new(Vec::new());
        match count(&c, false, true, &map, &merged, shift, 1, &hits, &codes, nt, thr, dispatch, Ghost(sv), Ghost(ps),
            Ghost(Seq::empty()), Ghost(1), Ghost(Seq::empty()), Ghost(nts as int), Ghost(dl_v)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    } else if !partitioned {
        let sets = match mark(&c, &map, ntm, dispatch, Ghost(sv)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let ghost sets_v = sets@;
        let nw = (map.nslots / 64 + 1) as usize;
        let (merged, lw, wpp) = match merge(sets, nw, dispatch) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let merged = Arc::new(merged);
        let hits: Arc<Vec<Vec<u64>>> = Arc::new(Vec::new());
        match count(&c, false, false, &map, &merged, lw, wpp, &hits, &codes, nt, thr, dispatch, Ghost(sv), Ghost(ps), Ghost(sets_v),
            Ghost(ntm as int), Ghost(Seq::empty()), Ghost(0), Ghost(Seq::empty())) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    } else {
        // the orders keys split by hash part, then one task per part of the table
        let olists = match scatter(&c, map.lp, ntw, dispatch, Ghost(sv)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let olists = Arc::new(olists);
        let hits = match part_marks(&map, &olists, dispatch, Ghost(sv), Ghost(ntw as int)) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let ghost olists_v = (*olists)@;
        let hits = Arc::new(hits);
        let merged: Arc<Vec<Vec<u64>>> = Arc::new(Vec::new());
        match count(&c, true, false, &map, &merged, 0, 1, &hits, &codes, nt, thr, dispatch, Ghost(sv), Ghost(ps), Ghost(Seq::empty()),
            Ghost(1), Ghost(olists_v), Ghost(ntw as int), Ghost(Seq::empty())) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        }
    };
    let (cnts, sums) = totals(&c, &outs2, nt, Ghost(sv), Ghost(ps));
    let rows = build_rows(&c, params, &cnts, &sums, Ghost(sv));
    finish(&c, params, rows, Ghost(sv))
}

} // verus!
