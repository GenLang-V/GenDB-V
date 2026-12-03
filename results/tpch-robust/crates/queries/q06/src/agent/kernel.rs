//! The scan of a row range `[lo, hi)` of the four columns, in blocks (`scan_range`). Each block takes one of three
//! kernels:
//! - sparse (`select_ship`, then `block_sparse`): stage 1 compacts the rows whose shipdate is in range into `sel`
//!   (offsets from the block start; only the 4-byte shipdate column is read for every row, 16-row groups without
//!   such a row are skipped after one test); stage 2 compacts those that pass the second test into `sel2`; stage 3
//!   (`accumulate`, `accumulate_wide` on one thread) applies the third test and sums the exact products
//!   `price * discount` of the survivors;
//! - dense select (`block_select`): stages 1 and 2 in one branch-free pass that reads the second test's column for
//!   every row of each group with a shipdate in range (`dense_select`, full groups by `select_group`), then stage 3
//!   on the list;
//! - fused dense: one branch-free pass over all four columns of each such group with all three tests
//!   (`dense_block_fast`, full groups by `fused_group`; `dense_block` when the test order is due for a probe, as it
//!   also counts the rows that pass each test).
//! Every kernel skips the 16-row groups without a shipdate in range; their "hit rows" are the rows of the other
//! groups. The kernel follows the density of the block before, per hit row (`DENSE_DIV`, `FUSED_DIV_ONE`,
//! `FUSED_DIV_MANY`): dense kernels after a dense block; otherwise stage 1 first, whose exact count picks the kernel
//! of its own block. A wrong guess costs at most one block in another kernel.
//!
//! The second and third tests are the discount test and the quantity test, both closed ranges of an `i128` column
//! (`p_in`), in the order that passes fewer rows first: a probe (`probe_qty_first`) counts both on a sample of a
//! sparse block's stage-1 rows; `dense_block` counts both exactly. The order is renewed every `PROBE_BLOCKS` blocks
//! (a due probe of a sparse block that samples fewer than `PROBE_MIN_ROWS` rows stays due), so it follows
//! distributions that drift along the table. Both orders sum the same terms (`lemma_block_sum`).
//!
//! The three numeric columns are numeric(15,2) (coefficients below `10^15` in absolute value, `cols_wf`), so the
//! dense kernels and the strided stages test the low 64 bits of a value against bounds clamped to `[-10^15, 10^15]`
//! (`in_range64`, `narrow_ok`) and multiply the low 64 bits of price and discount into an exact `i128` (`mul64`).
//! The fused loop carries only the sums and the count from row to row: per-row test counters spilled to the stack
//! and made the loop compute bound on one thread.
//!
//! Every kernel sums a block exactly in `i128` (at most `STRIDED_BLOCK_ROWS` products below `10^30`), and the block
//! sums enter the call's saturating accumulator once per block (`accum::acc_merge`).
//!
//! On one thread (blocks of `BLOCK_ROWS`) a cache-warming pass (`common::touch`) reads the column of the next sparse
//! test for the listed rows before that test: it keeps many more misses in flight than the test loops do. Its
//! checksum picks the next block length (`TOUCH_SENTINEL`), which keeps the reads in the compiled code and is
//! correct for every value. With many workers (`strided`, blocks of `STRIDED_BLOCK_ROWS`) the sparse stage 2 visits
//! the stage-1 list column by column (`LANES` columns, `common::strided`), so consecutive reads fall in different
//! 4 KiB pages and the stream prefetcher does not fetch the unselected lines between them; stage 3 follows the same
//! order. The sums do not depend on the visiting order (`lemma_strided_sum`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::numeric::abs;
use crate::link::query::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::common::selection::*;
use crate::agent::common::strided::*;
use crate::agent::common::touch::*;
use crate::agent::columns::*;
use crate::agent::normal::*;
use crate::agent::accum::*;

verus! {

/// Rows per block of `scan_range` with cache-warming passes (offsets in a block fit `u32`).
pub const BLOCK_ROWS: usize = 4096;

/// The cache-warming checksum value at which `scan_range` takes a one-row block instead (`common::touch`): every
/// block length is correct, and testing the checksum keeps the warming reads in the compiled code.
pub const TOUCH_SENTINEL: u64 = 0x9E37_79B9_7F4A_7C15;

/// Rows per block of `scan_range` with `strided`; also the scratch buffer length of a task and the most rows of a
/// block.
pub const STRIDED_BLOCK_ROWS: usize = 8192;

/// Columns of the strided stage-2 visit.
pub const LANES: usize = 32;

/// The WHERE bounds as stored values: shipdate in `[ship_lo, ship_hi)` (days since 1970-01-01), discount coefficient
/// in `[disc_lo, disc_hi]`, quantity coefficient below `qty_lim`.
#[derive(Clone, Copy)]
pub struct Bounds {
    pub ship_lo: i32,
    pub ship_hi: i32,
    /// `ship_lo + 2^31` and the range length `ship_hi - ship_lo` (0 for an empty range): the stage-1 test is the
    /// one unsigned comparison `(d + 2^31) - ship_base < ship_span` (wrapping).
    pub ship_base: u32,
    pub ship_span: u32,
    pub disc_lo: i128,
    pub disc_hi: i128,
    pub qty_lim: i128,
    /// `qty_lim - 1`: the quantity test as the closed range `[i128::MIN, qty_max]`.
    pub qty_max: i128,
    /// `disc_lo`, `disc_hi` and `qty_max` clamped to `[-10^15, 10^15]` (`clamp15`): the bounds of the same tests on
    /// the low 64 bits of a numeric(15,2) coefficient (`in_range64`).
    pub disc_lo64: i64,
    pub disc_hi64: i64,
    pub qty_max64: i64,
}

/// The precomputed fields agree with the bounds.
pub open spec fn bounds_wf(b: Bounds) -> bool {
    &&& b.ship_base as int == b.ship_lo as int + 0x8000_0000
    &&& b.ship_span as int == if b.ship_hi > b.ship_lo { b.ship_hi as int - b.ship_lo as int } else { 0 }
    &&& b.qty_max as int == b.qty_lim as int - 1
    &&& narrow_ok(b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64)
    &&& narrow_ok(i128::MIN, b.qty_max, NUM_LO64, b.qty_max64)
}

/// `v` clamped to the range `[-10^15, 10^15]` of numeric(15,2) coefficients and its two ends.
pub open spec fn clamp15(v: int) -> int {
    if v < -coeff_bound() { -coeff_bound() } else if v > coeff_bound() { coeff_bound() } else { v }
}

/// `clamp15(i128::MIN)`: the lower bound of the quantity test on 64 bits.
pub const NUM_LO64: i64 = -1_000_000_000_000_000;

/// The closed range `[lo, hi]` as clamped 64-bit bounds.
pub open spec fn narrow_ok(lo: i128, hi: i128, lo64: i64, hi64: i64) -> bool {
    &&& lo64 as int == clamp15(lo as int)
    &&& hi64 as int == clamp15(hi as int)
}

/// Every value of the column is a numeric(15,2) coefficient.
pub open spec fn num_col(v: Seq<i128>) -> bool {
    forall|r: int| 0 <= r < v.len() ==> coeff_ok(#[trigger] v[r])
}

/// `clamp15` of an `i128`.
pub fn clamp64(v: i128) -> (r: i64)
    ensures r as int == clamp15(v as int),
    no_unwind
{
    if v < -1_000_000_000_000_000i128 {
        -1_000_000_000_000_000i64
    } else if v > 1_000_000_000_000_000i128 {
        1_000_000_000_000_000i64
    } else {
        v as i64
    }
}

/// A numeric(15,2) coefficient is its low 64 bits.
pub proof fn lemma_low64(x: i128)
    requires coeff_ok(x),
    ensures (x as i64) as int == x as int,
{
}

/// The test `lo <= x <= hi` of a numeric(15,2) coefficient `x` as 1 or 0, on its low 64 bits against the clamped
/// bounds: a coefficient lies strictly inside `[-10^15, 10^15]`, so clamping a bound does not change the test.
#[inline(always)]
pub fn in_range64(x: i128, lo64: i64, hi64: i64, Ghost(lo): Ghost<i128>, Ghost(hi): Ghost<i128>) -> (t: usize)
    requires coeff_ok(x), narrow_ok(lo, hi, lo64, hi64),
    ensures t == if lo <= x && x <= hi { 1usize } else { 0usize },
    no_unwind
{
    let v = x as i64;
    proof {
        lemma_low64(x);
    }
    let above: usize = if v >= lo64 { 1 } else { 0 };
    if v <= hi64 { above } else { 0 }
}

/// Bounds with the precomputed fields.
pub fn make_bounds(ship_lo: i32, ship_hi: i32, disc_lo: i128, disc_hi: i128, qty_lim: i128) -> (b: Bounds)
    requires qty_lim > i128::MIN,
    ensures
        bounds_wf(b),
        b.ship_lo == ship_lo && b.ship_hi == ship_hi && b.disc_lo == disc_lo && b.disc_hi == disc_hi && b.qty_lim == qty_lim,
{
    let ship_base = (ship_lo as i64 + 0x8000_0000i64) as u32;
    let ship_span: u32 = if ship_hi > ship_lo { (ship_hi as i64 - ship_lo as i64) as u32 } else { 0 };
    let qty_max = qty_lim - 1;
    Bounds {
        ship_lo, ship_hi, ship_base, ship_span, disc_lo, disc_hi, qty_lim, qty_max,
        disc_lo64: clamp64(disc_lo), disc_hi64: clamp64(disc_hi), qty_max64: clamp64(qty_max),
    }
}

/// The normal form's bounds (days since 2000-01-01).
pub open spec fn qb_of(b: Bounds) -> QBounds {
    QBounds {
        plo: b.ship_lo as int - 10957,
        phi: b.ship_hi as int - 10957,
        dlo: b.disc_lo as int,
        dhi: b.disc_hi as int,
        qlim: b.qty_lim as int,
    }
}

/// The normal form under the bounds `b`.
pub open spec fn g_of(b: Bounds) -> QuerySpec {
    q6_spec(qb_of(b))
}

/// Stage 1 condition: the shipdate of row `r` is in range.
pub open spec fn p_ship(c: Cols, b: Bounds) -> spec_fn(int) -> bool {
    |r: int| b.ship_lo <= c.ship@[r] && c.ship@[r] < b.ship_hi
}

/// Row `r`'s value of the column `v` is in the closed range `[lo, hi]`.
pub open spec fn p_in(v: Seq<i128>, lo: i128, hi: i128) -> spec_fn(int) -> bool {
    |r: int| lo <= v[r] && v[r] <= hi
}

/// The discount of row `r` is in range.
pub open spec fn p_disc(c: Cols, b: Bounds) -> spec_fn(int) -> bool {
    p_in(c.disc@, b.disc_lo, b.disc_hi)
}

/// The quantity of row `r` is below the limit, as a closed range.
pub open spec fn p_qty(c: Cols, b: Bounds) -> spec_fn(int) -> bool {
    p_in(c.qty@, i128::MIN, b.qty_max)
}

/// The test of stage 2 and of stage 3 in the order `qty_first`.
pub open spec fn p_second(c: Cols, b: Bounds, qty_first: bool) -> spec_fn(int) -> bool {
    if qty_first { p_qty(c, b) } else { p_disc(c, b) }
}

pub open spec fn p_third(c: Cols, b: Bounds, qty_first: bool) -> spec_fn(int) -> bool {
    if qty_first { p_disc(c, b) } else { p_qty(c, b) }
}

/// Rows passing stages 1 and 2.
pub open spec fn p_ship_disc(c: Cols, b: Bounds) -> spec_fn(int) -> bool {
    and_pred(p_ship(c, b), p_disc(c, b))
}

/// The summed product of row `r` (scale 4).
pub open spec fn revenue(c: Cols, r: int) -> int {
    c.price@[r] as int * c.disc@[r] as int
}

/// The summed product, its absolute value (stage-3 terms before the third test).
pub open spec fn rev_fn(c: Cols) -> spec_fn(int) -> int {
    |r: int| revenue(c, r)
}

pub open spec fn abs_rev_fn(c: Cols) -> spec_fn(int) -> int {
    |r: int| abs(revenue(c, r))
}

/// The normal form's terms: the product, its absolute value, and 1, where the quantity is below the limit (else 0).
pub open spec fn f_sum(c: Cols, b: Bounds) -> spec_fn(int) -> int {
    |r: int| if c.qty@[r] < b.qty_lim { revenue(c, r) } else { 0 }
}

pub open spec fn f_abs(c: Cols, b: Bounds) -> spec_fn(int) -> int {
    |r: int| if c.qty@[r] < b.qty_lim { abs(revenue(c, r)) } else { 0 }
}

pub open spec fn f_cnt(c: Cols, b: Bounds) -> spec_fn(int) -> int {
    |r: int| if c.qty@[r] < b.qty_lim { 1int } else { 0int }
}

/// The normal form's accumulators over the rows `[lo, hi)`: exact sum, absolute mass, count.
pub open spec fn gs(c: Cols, b: Bounds, lo: int, hi: int) -> int {
    gsum(g_of(b), crows(c).subrange(lo, hi), Seq::<Val>::empty(), 0)
}

pub open spec fn ga(c: Cols, b: Bounds, lo: int, hi: int) -> int {
    gabs(g_of(b), crows(c).subrange(lo, hi), Seq::<Val>::empty(), 0)
}

pub open spec fn gc(c: Cols, b: Bounds, lo: int, hi: int) -> int {
    gcount(g_of(b), crows(c).subrange(lo, hi), Seq::<Val>::empty()) as int
}

/// `acc` holds the SUM over the rows `[lo, hi)`.
pub open spec fn range_acc(c: Cols, b: Bounds, lo: int, hi: int, acc: Acc) -> bool {
    acc_ok(acc, gs(c, b, lo, hi), ga(c, b, lo, hi), gc(c, b, lo, hi))
}

/// The normal form's accumulators over a range are the range sums of the guarded stage-3 terms.
pub proof fn lemma_range_gsum(c: Cols, b: Bounds, lo: int, hi: int)
    requires 0 <= lo <= hi <= c.n,
    ensures
        gs(c, b, lo, hi) == range_sum(lo, hi, guard(p_ship_disc(c, b), f_sum(c, b))),
        ga(c, b, lo, hi) == range_sum(lo, hi, guard(p_ship_disc(c, b), f_abs(c, b))),
        gc(c, b, lo, hi) == range_sum(lo, hi, guard(p_ship_disc(c, b), f_cnt(c, b))),
    decreases hi - lo,
{
    let g = g_of(b);
    let e = Seq::<Val>::empty();
    if hi == lo {
        lemma_empty(g, crows(c), lo, e, 0);
    } else {
        lemma_range_gsum(c, b, lo, hi - 1);
        lemma_range_step(g, crows(c), lo, hi - 1, e, 0);
        let r = hi - 1;
        assert(crows(c)[r] == crow(c, r));
        // The normal form's condition on row `r` is the conjunction of the three stage conditions.
        assert(hit(g, crow(c, r), e) == (p_ship_disc(c, b)(r) && c.qty@[r] < b.qty_lim));
        assert((g.arg)(0, crow(c, r)) == revenue(c, r));
    }
}

/// Rows of a stage-1 group: a group of rows without a shipdate in range is skipped after one branch-free test
/// (`group_any`), so blocks far from the shipdate range cost one pass of comparisons.
pub const GROUP_ROWS: usize = 16;

/// `STRIDED_BLOCK_ROWS - 1`: offsets into the scratch buffers are written at `k & BUF_MASK` (equal to `k`, as
/// `k < STRIDED_BLOCK_ROWS`), so the compiler sees them in bounds.
pub const BUF_MASK: usize = 8191;

/// The shipdate test on a stored date: `lo <= d < hi` as the one unsigned comparison
/// `(d + 2^31) - (lo + 2^31) < hi - lo` (wrapping), as `hi - d < 2^32` for 32-bit dates.
#[inline(always)]
pub fn ship_in(b: &Bounds, d: i32) -> (keep: bool)
    requires bounds_wf(*b),
    ensures keep == (b.ship_lo <= d && d < b.ship_hi),
    no_unwind
{
    let biased = (d as i64 + 0x8000_0000i64) as u32;
    biased.wrapping_sub(b.ship_base) < b.ship_span
}

/// Whether one of the `GROUP_ROWS` dates `blk[from..from + GROUP_ROWS]` is in the shipdate range.
#[inline(always)]
pub fn group_any(blk: &[i32], from: usize, b: &Bounds) -> (any: bool)
    requires bounds_wf(*b), from + GROUP_ROWS <= blk@.len() <= STRIDED_BLOCK_ROWS,
    ensures !any ==> forall|t: int| from <= t < from + GROUP_ROWS ==> !(b.ship_lo <= #[trigger] blk@[t] && blk@[t] < b.ship_hi),
    no_unwind
{
    // The group as a slice of exactly `GROUP_ROWS` dates: its constant indices need no bounds checks.
    let (_, rest) = blk.split_at(from);
    let (grp, _) = rest.split_at(GROUP_ROWS);
    let mut any = false;
    let mut t: usize = 0;
    while t < GROUP_ROWS
        invariant
            bounds_wf(*b),
            from + GROUP_ROWS <= blk@.len() <= STRIDED_BLOCK_ROWS,
            grp@ == blk@.subrange(from as int, from + GROUP_ROWS),
            t <= GROUP_ROWS,
            !any ==> forall|u: int| from <= u < from + t ==> !(b.ship_lo <= #[trigger] blk@[u] && blk@[u] < b.ship_hi),
        decreases GROUP_ROWS - t,
    {
        let d = grp[t];
        proof {
            assert(d == blk@[from + t]);
        }
        let keep = ship_in(b, d);
        any = if keep { true } else { any };
        t = t + 1;
    }
    any
}

/// The number of the `GROUP_ROWS` dates `blk[from..from + GROUP_ROWS]` in the shipdate range (0 only when none is).
#[inline(always)]
pub fn group_count(blk: &[i32], from: usize, b: &Bounds) -> (cnt: usize)
    requires bounds_wf(*b), from + GROUP_ROWS <= blk@.len() <= STRIDED_BLOCK_ROWS,
    ensures
        cnt <= GROUP_ROWS,
        cnt == 0 ==> forall|t: int| from <= t < from + GROUP_ROWS ==> !(b.ship_lo <= #[trigger] blk@[t] && blk@[t] < b.ship_hi),
    no_unwind
{
    // The group as a slice of exactly `GROUP_ROWS` dates: its constant indices need no bounds checks.
    let (_, rest) = blk.split_at(from);
    let (grp, _) = rest.split_at(GROUP_ROWS);
    let mut cnt: usize = 0;
    let mut t: usize = 0;
    while t < GROUP_ROWS
        invariant
            bounds_wf(*b),
            from + GROUP_ROWS <= blk@.len() <= STRIDED_BLOCK_ROWS,
            grp@ == blk@.subrange(from as int, from + GROUP_ROWS),
            t <= GROUP_ROWS,
            cnt <= t,
            cnt == 0 ==> forall|u: int| from <= u < from + t ==> !(b.ship_lo <= #[trigger] blk@[u] && blk@[u] < b.ship_hi),
        decreases GROUP_ROWS - t,
    {
        let d = grp[t];
        proof {
            assert(d == blk@[from + t]);
        }
        cnt = cnt + if ship_in(b, d) { 1usize } else { 0usize };
        t = t + 1;
    }
    cnt
}

/// Rows of a range that all fail a condition add nothing to its range filter.
pub proof fn lemma_range_filter_none(lo: int, a: int, z: int, p: spec_fn(int) -> bool)
    requires lo <= a <= z, forall|r: int| a <= r < z ==> !#[trigger] p(r),
    ensures range_filter(lo, z, p) == range_filter(lo, a, p),
    decreases z - a,
{
    if z > a {
        lemma_range_filter_none(lo, a, z - 1, p);
    }
}

/// Stage 1: the rows of `[base, end)` whose shipdate is in range, as offsets from `base` in `sel` (`r.0` of them),
/// and the rows of the 16-row groups that were not skipped (`r.1`, the "hit rows": the rows in range lie among them).
#[inline(never)]
pub fn select_ship(c: &Cols, b: &Bounds, base: usize, end: usize, sel: &mut Vec<u32>) -> (r: (usize, usize))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        old(sel)@.len() >= STRIDED_BLOCK_ROWS,
    ensures
        final(sel)@.len() == old(sel)@.len(),
        r.0 <= r.1 <= end - base,
        sel_matches(final(sel)@, r.0 as int, base as int, range_filter(base as int, end as int, p_ship(*c, *b))),
    no_unwind
{
    let ghost p = p_ship(*c, *b);
    // The block as a slice of its own: its indices are in bounds by the loop conditions.
    let (_, rest) = c.ship.split_at(base);
    let (blk, _) = rest.split_at(end - base);
    let len = end - base;
    // Reading the buffer's last offset tells the compiler that every masked offset is in bounds.
    let _last = sel[BUF_MASK];
    let mut k: usize = 0;
    let mut hit: usize = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            len == end - base,
            len <= STRIDED_BLOCK_ROWS,
            blk@ == c.ship@.subrange(base as int, end as int),
            i <= len,
            k <= hit <= i,
            sel@.len() == old(sel)@.len(),
            sel@.len() >= STRIDED_BLOCK_ROWS,
            p == p_ship(*c, *b),
            sel_matches(sel@, k as int, base as int, range_filter(base as int, base + i, p)),
        decreases len - i,
    {
        // A full group without a row in range is skipped; the rows of any other group are compacted one by one.
        if len - i >= GROUP_ROWS && !group_any(blk, i, b) {
            proof {
                assert forall|r: int| base + i <= r < base + i + GROUP_ROWS implies !#[trigger] p(r) by {
                    assert(blk@[r - base] == c.ship@[r]);
                }
                lemma_range_filter_none(base as int, base + i, base + i + GROUP_ROWS, p);
            }
            i = i + GROUP_ROWS;
        } else {
            let group_end = if len - i >= GROUP_ROWS { i + GROUP_ROWS } else { len };
            k = compact_ship(c, b, blk, base, end, i, group_end, sel, k);
            hit = hit + (group_end - i);
            i = group_end;
        }
    }
    (k, hit)
}

/// Stage-1 compaction of the rows `[base + i, base + group_end)` (dates `blk[i..group_end]`): appends the offsets
/// of those in the shipdate range to the `k` offsets in `sel`.
#[inline(always)]
pub fn compact_ship(c: &Cols, b: &Bounds, blk: &[i32], base: usize, end: usize, i: usize, group_end: usize,
    sel: &mut Vec<u32>, k: usize) -> (k2: usize)
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        blk@ == c.ship@.subrange(base as int, end as int),
        i <= group_end <= end - base,
        k <= i,
        old(sel)@.len() >= STRIDED_BLOCK_ROWS,
        sel_matches(old(sel)@, k as int, base as int, range_filter(base as int, base + i, p_ship(*c, *b))),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        k2 <= group_end,
        k2 - k <= group_end - i,
        sel_matches(final(sel)@, k2 as int, base as int, range_filter(base as int, base + group_end, p_ship(*c, *b))),
    no_unwind
{
    let ghost p = p_ship(*c, *b);
    let ghost (k0, i0) = (k, i);
    let mut k = k;
    let mut i = i;
    while i < group_end
        invariant
            i0 <= i,
            k0 <= k,
            k - k0 <= i - i0,
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            end - base <= STRIDED_BLOCK_ROWS,
            blk@ == c.ship@.subrange(base as int, end as int),
            group_end <= end - base,
            i <= group_end,
            k <= i,
            sel@.len() == old(sel)@.len(),
            sel@.len() >= STRIDED_BLOCK_ROWS,
            p == p_ship(*c, *b),
            sel_matches(sel@, k as int, base as int, range_filter(base as int, base + i, p)),
        decreases group_end - i,
    {
        let d = blk[i];
        let keep = ship_in(b, d);
        proof {
            assert(d == c.ship@[base + i]);
            assert(k & BUF_MASK == k) by (bit_vector) requires k < 8192usize;
            lemma_sel_write(sel@, k as int, base as int, range_filter(base as int, base + i, p), i as u32, keep);
            assert(range_filter(base as int, base + i + 1, p)
                == if p(base + i) { range_filter(base as int, base + i, p).push(base + i) } else { range_filter(base as int, base + i, p) });
        }
        sel[k & BUF_MASK] = i as u32;
        k = k + if keep { 1usize } else { 0usize };
        i = i + 1;
    }
    k
}

/// Both orders of the tests sum the normal form's terms of the block: the terms guarded by the shipdate and the
/// second test, each times the third test, are the terms guarded by all three.
pub proof fn lemma_block_sum(c: Cols, b: Bounds, qty_first: bool, base: int, end: int)
    requires bounds_wf(b),
    ensures
        range_sum(base, end, guard(and_pred(p_ship(c, b), p_second(c, b, qty_first)), guard(p_third(c, b, qty_first), rev_fn(c))))
            == range_sum(base, end, guard(p_ship_disc(c, b), f_sum(c, b))),
        range_sum(base, end, guard(and_pred(p_ship(c, b), p_second(c, b, qty_first)), guard(p_third(c, b, qty_first), abs_rev_fn(c))))
            == range_sum(base, end, guard(p_ship_disc(c, b), f_abs(c, b))),
        range_sum(base, end, guard(and_pred(p_ship(c, b), p_second(c, b, qty_first)), guard(p_third(c, b, qty_first), one())))
            == range_sum(base, end, guard(p_ship_disc(c, b), f_cnt(c, b))),
{
    let p12 = and_pred(p_ship(c, b), p_second(c, b, qty_first));
    let p3 = p_third(c, b, qty_first);
    // The quantity test as a closed range is `qty < qty_lim` (`qty_max = qty_lim - 1`).
    assert forall|r: int| #[trigger] p_qty(c, b)(r) == (c.qty@[r] < b.qty_lim) by {}
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, guard(p3, rev_fn(c)))(r)
        == guard(p_ship_disc(c, b), f_sum(c, b))(r) by {
        assert(p_qty(c, b)(r) == (c.qty@[r] < b.qty_lim));
    }
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, guard(p3, abs_rev_fn(c)))(r)
        == guard(p_ship_disc(c, b), f_abs(c, b))(r) by {
        assert(p_qty(c, b)(r) == (c.qty@[r] < b.qty_lim));
    }
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, guard(p3, one()))(r)
        == guard(p_ship_disc(c, b), f_cnt(c, b))(r) by {
        assert(p_qty(c, b)(r) == (c.qty@[r] < b.qty_lim));
    }
    lemma_range_sum_ext(base, end, guard(p12, guard(p3, rev_fn(c))), guard(p_ship_disc(c, b), f_sum(c, b)));
    lemma_range_sum_ext(base, end, guard(p12, guard(p3, abs_rev_fn(c))), guard(p_ship_disc(c, b), f_abs(c, b)));
    lemma_range_sum_ext(base, end, guard(p12, guard(p3, one())), guard(p_ship_disc(c, b), f_cnt(c, b)));
}

/// Stage 2: the rows of the list `s1` (offsets in `sel`) whose value of `vals` is in `[lo, hi]`, as offsets in `sel2`.
pub fn select_in(vals: &[i128], n: usize, lo: i128, hi: i128, lo64: i64, hi64: i64, base: usize, k: usize, sel: &Vec<u32>,
    sel2: &mut Vec<u32>, Ghost(s1): Ghost<Seq<int>>) -> (k2: usize)
    requires
        vals@.len() == n,
        num_col(vals@),
        narrow_ok(lo, hi, lo64, hi64),
        sel_matches(sel@, k as int, base as int, s1),
        forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < n,
        k <= old(sel2)@.len(),
        k <= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        sel_matches(final(sel2)@, k2 as int, base as int, seq_filter(s1, p_in(vals@, lo, hi))),
    no_unwind
{
    let ghost q = p_in(vals@, lo, hi);
    let mut k2: usize = 0;
    let mut j: usize = 0;
    while j < k
        invariant
            vals@.len() == n,
            num_col(vals@),
            narrow_ok(lo, hi, lo64, hi64),
            sel_matches(sel@, k as int, base as int, s1),
            forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < n,
            k <= sel2@.len(),
            k <= STRIDED_BLOCK_ROWS,
            sel2@.len() == old(sel2)@.len(),
            j <= k,
            k2 <= j,
            q == p_in(vals@, lo, hi),
            sel_matches(sel2@, k2 as int, base as int, seq_filter(s1.take(j as int), q)),
        decreases k - j,
    {
        let off = sel[j];
        proof {
            assert(base + off as int == s1[j as int]);
        }
        let r = base + off as usize;
        // The test as a 0/1 value (no branch on the data).
        let t = in_range64(vals[r], lo64, hi64, Ghost(lo), Ghost(hi));
        let keep = t == 1;
        proof {
            lemma_take_step(s1, j as int);
            lemma_seq_filter_push(s1.take(j as int), s1[j as int], q);
            lemma_sel_write(sel2@, k2 as int, base as int, seq_filter(s1.take(j as int), q), off, keep);
        }
        proof {
            assert(k2 & BUF_MASK == k2) by (bit_vector) requires k2 < 8192usize;
        }
        sel2[k2 & BUF_MASK] = off;
        k2 = k2 + t;
        j = j + 1;
    }
    proof {
        assert(s1.take(k as int) =~= s1);
    }
    k2
}

/// Exclusive bound of the absolute value of one summed product: both factors are numeric(15,2) coefficients
/// (below `10^15`), so `|price * discount| < 10^30`. A block of at most `STRIDED_BLOCK_ROWS` rows sums below
/// `2^113`, so the block sums are exact `i128` values without a saturation test per row.
pub open spec fn prod_bound() -> int {
    1_000_000_000_000_000_000_000_000_000_000
}

/// The product of row `r` is below `prod_bound()` in absolute value.
pub proof fn lemma_revenue_bound(c: Cols, r: int)
    requires cols_wf(c), 0 <= r < c.n,
    ensures -prod_bound() < revenue(c, r) < prod_bound(),
{
    let pr = c.price@[r];
    let d = c.disc@[r];
    assert(coeff_ok(pr) && coeff_ok(d));
    assert(-1_000_000_000_000_000_000_000_000_000_000 < (pr as int) * (d as int) < 1_000_000_000_000_000_000_000_000_000_000)
        by (nonlinear_arith)
        requires -1_000_000_000_000_000 < (pr as int) < 1_000_000_000_000_000,
            -1_000_000_000_000_000 < (d as int) < 1_000_000_000_000_000;
}

/// The product of two numeric(15,2) coefficients as one 64 x 64 -> 128-bit multiplication of their low 64 bits.
#[inline(always)]
pub fn mul64(x: i128, y: i128) -> (p: i128)
    requires coeff_ok(x), coeff_ok(y),
    ensures p as int == x as int * y as int,
    no_unwind
{
    proof {
        lemma_low64(x);
        lemma_low64(y);
        assert(-1_000_000_000_000_000_000_000_000_000_000 < (x as int) * (y as int) < 1_000_000_000_000_000_000_000_000_000_000)
            by (nonlinear_arith)
            requires -1_000_000_000_000_000 < (x as int) < 1_000_000_000_000_000,
                -1_000_000_000_000_000 < (y as int) < 1_000_000_000_000_000;
    }
    (x as i64) as i128 * (y as i64) as i128
}

/// The accumulator of exact block sums: sum `sum`, absolute mass `mass` (below `2^127`), `cnt` terms.
pub fn block_acc(sum: i128, mass: i128, cnt: usize, Ghost(ts): Ghost<int>, Ghost(ta): Ghost<int>, Ghost(tc): Ghost<int>) -> (a: Acc)
    requires sum == ts, mass == ta, cnt == tc, 0 <= ta, -ta <= ts <= ta,
    ensures acc_ok(a, ts, ta, tc),
    no_unwind
{
    Acc { sum, mass: mass as u128, any: cnt > 0 }
}

/// Stage 3: the products of the rows of the list `s` (offsets in `sel2`, at most `STRIDED_BLOCK_ROWS`) whose value
/// of `vals` is in `[lo, hi]`, as an accumulator of exact block sums, and the number of those rows. The price and discount are read only for the
/// rows that pass.
pub fn accumulate(c: &Cols, vals: &[i128], lo: i128, hi: i128, lo64: i64, hi64: i64, base: usize, k2: usize, sel2: &Vec<u32>,
    Ghost(s): Ghost<Seq<int>>) -> (r: (Acc, usize))
    requires
        cols_wf(*c),
        vals@.len() == c.n,
        num_col(vals@),
        narrow_ok(lo, hi, lo64, hi64),
        sel_matches(sel2@, k2 as int, base as int, s),
        k2 <= STRIDED_BLOCK_ROWS,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < c.n,
    ensures
        r.1 <= k2,
        acc_ok(r.0,
            seq_sum(s, guard(p_in(vals@, lo, hi), rev_fn(*c))),
            seq_sum(s, guard(p_in(vals@, lo, hi), abs_rev_fn(*c))),
            seq_sum(s, guard(p_in(vals@, lo, hi), one()))),
    no_unwind
{
    let ghost q = p_in(vals@, lo, hi);
    let ghost (fs, fa, fc) = (guard(q, rev_fn(*c)), guard(q, abs_rev_fn(*c)), guard(q, one()));
    let mut sum: i128 = 0;
    let mut mass: i128 = 0;
    let mut cnt: usize = 0;
    let mut t: usize = 0;
    while t < k2
        invariant
            cols_wf(*c),
            vals@.len() == c.n,
            num_col(vals@),
            narrow_ok(lo, hi, lo64, hi64),
            sel_matches(sel2@, k2 as int, base as int, s),
            k2 <= STRIDED_BLOCK_ROWS,
            forall|u: int| 0 <= u < s.len() ==> 0 <= #[trigger] s[u] < c.n,
            t <= k2,
            q == p_in(vals@, lo, hi),
            fs == guard(q, rev_fn(*c)),
            fa == guard(q, abs_rev_fn(*c)),
            fc == guard(q, one()),
            sum == seq_sum(s.take(t as int), fs),
            mass == seq_sum(s.take(t as int), fa),
            cnt == seq_sum(s.take(t as int), fc),
            0 <= mass <= t * prod_bound(),
            -mass <= sum <= mass,
            cnt <= t,
        decreases k2 - t,
    {
        let off = sel2[t];
        let ghost x = s[t as int];
        proof {
            assert(base + off as int == x);
            lemma_take_step(s, t as int);
            lemma_seq_sum_push(s.take(t as int), x, fs);
            lemma_seq_sum_push(s.take(t as int), x, fa);
            lemma_seq_sum_push(s.take(t as int), x, fc);
        }
        let r = base + off as usize;
        if in_range64(vals[r], lo64, hi64, Ghost(lo), Ghost(hi)) == 1 {
            proof {
                lemma_revenue_bound(*c, r as int);
            }
            let p = mul64(c.price[r], c.disc[r]);
            sum = sum + p;
            mass = mass + if p < 0 { -p } else { p };
            cnt = cnt + 1;
        }
        t = t + 1;
    }
    proof {
        assert(s.take(k2 as int) =~= s);
    }
    (block_acc(sum, mass, cnt, Ghost(seq_sum(s, fs)), Ghost(seq_sum(s, fa)), Ghost(seq_sum(s, fc))), cnt)
}

/// Stage 3 as `accumulate`, with the tests and the product on the whole `i128` values (the cache-warmed
/// one-thread path, where it measured faster than the 64-bit form). The products of the rows of the list `s` (offsets in `sel2`, at most `STRIDED_BLOCK_ROWS`) whose value
/// of `vals` is in `[lo, hi]`, as an accumulator of exact block sums, and the number of those rows. The price and discount are read only for the
/// rows that pass.
pub fn accumulate_wide(c: &Cols, vals: &[i128], lo: i128, hi: i128, base: usize, k2: usize, sel2: &Vec<u32>,
    Ghost(s): Ghost<Seq<int>>) -> (r: (Acc, usize))
    requires
        cols_wf(*c),
        vals@.len() == c.n,
        sel_matches(sel2@, k2 as int, base as int, s),
        k2 <= STRIDED_BLOCK_ROWS,
        forall|t: int| 0 <= t < s.len() ==> 0 <= #[trigger] s[t] < c.n,
    ensures
        r.1 <= k2,
        acc_ok(r.0,
            seq_sum(s, guard(p_in(vals@, lo, hi), rev_fn(*c))),
            seq_sum(s, guard(p_in(vals@, lo, hi), abs_rev_fn(*c))),
            seq_sum(s, guard(p_in(vals@, lo, hi), one()))),
    no_unwind
{
    let ghost q = p_in(vals@, lo, hi);
    let ghost (fs, fa, fc) = (guard(q, rev_fn(*c)), guard(q, abs_rev_fn(*c)), guard(q, one()));
    let mut sum: i128 = 0;
    let mut mass: i128 = 0;
    let mut cnt: usize = 0;
    let mut t: usize = 0;
    while t < k2
        invariant
            cols_wf(*c),
            vals@.len() == c.n,
            sel_matches(sel2@, k2 as int, base as int, s),
            k2 <= STRIDED_BLOCK_ROWS,
            forall|u: int| 0 <= u < s.len() ==> 0 <= #[trigger] s[u] < c.n,
            t <= k2,
            q == p_in(vals@, lo, hi),
            fs == guard(q, rev_fn(*c)),
            fa == guard(q, abs_rev_fn(*c)),
            fc == guard(q, one()),
            sum == seq_sum(s.take(t as int), fs),
            mass == seq_sum(s.take(t as int), fa),
            cnt == seq_sum(s.take(t as int), fc),
            0 <= mass <= t * prod_bound(),
            -mass <= sum <= mass,
            cnt <= t,
        decreases k2 - t,
    {
        let off = sel2[t];
        let ghost x = s[t as int];
        proof {
            assert(base + off as int == x);
            lemma_take_step(s, t as int);
            lemma_seq_sum_push(s.take(t as int), x, fs);
            lemma_seq_sum_push(s.take(t as int), x, fa);
            lemma_seq_sum_push(s.take(t as int), x, fc);
        }
        let r = base + off as usize;
        let v = vals[r];
        if lo <= v && v <= hi {
            proof {
                lemma_revenue_bound(*c, r as int);
            }
            let p = c.price[r] * c.disc[r];
            sum = sum + p;
            mass = mass + if p < 0 { -p } else { p };
            cnt = cnt + 1;
        }
        t = t + 1;
    }
    proof {
        assert(s.take(k2 as int) =~= s);
    }
    (block_acc(sum, mass, cnt, Ghost(seq_sum(s, fs)), Ghost(seq_sum(s, fa)), Ghost(seq_sum(s, fc))), cnt)
}

/// Exact sums of a fused dense pass so far: sum, absolute mass and count of the summed terms, the rows that passed
/// the shipdate test (`k1`), it and the discount test (`kd`), it and the quantity test (`kq`), and the rows of the
/// groups that were not skipped (`hit`).
#[derive(Clone, Copy)]
pub struct DenseSums {
    pub sum: i128,
    pub mass: i128,
    pub cnt: usize,
    pub k1: usize,
    pub kd: usize,
    pub kq: usize,
    pub hit: usize,
}

/// `d` holds the fused dense pass over the rows `[base, base + i)`.
pub open spec fn dense_sums_ok(c: Cols, b: Bounds, base: int, i: int, d: DenseSums) -> bool {
    &&& d.sum == range_sum(base, base + i, guard(p_ship_disc(c, b), f_sum(c, b)))
    &&& d.mass == range_sum(base, base + i, guard(p_ship_disc(c, b), f_abs(c, b)))
    &&& d.cnt == range_sum(base, base + i, guard(p_ship_disc(c, b), f_cnt(c, b)))
    &&& 0 <= d.mass <= i * prod_bound()
    &&& -d.mass <= d.sum <= d.mass
    &&& d.cnt <= d.hit
    &&& d.k1 <= d.hit && d.kd <= d.hit && d.kq <= d.hit && d.hit <= i
}

/// The fused dense pass over the rows `[base + i, base + group_end)` of a block (the block's columns as slices
/// `sh`, `di`, `qt`, `pr`): all three tests branch-free, the product summed under the combined mask.
#[inline(always)]
pub fn dense_rows(c: &Cols, b: &Bounds, sh: &[i32], di: &[i128], qt: &[i128], pr: &[i128], base: usize, end: usize,
    i: usize, group_end: usize, d: DenseSums) -> (r: DenseSums)
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        sh@ == c.ship@.subrange(base as int, end as int),
        di@ == c.disc@.subrange(base as int, end as int),
        qt@ == c.qty@.subrange(base as int, end as int),
        pr@ == c.price@.subrange(base as int, end as int),
        i <= group_end <= end - base,
        dense_sums_ok(*c, *b, base as int, i as int, d),
    ensures
        dense_sums_ok(*c, *b, base as int, group_end as int, r),
        r.hit == d.hit + (group_end - i),
    no_unwind
{
    let ghost p12 = p_ship_disc(*c, *b);
    let ghost (fs, fa, fc) = (guard(p12, f_sum(*c, *b)), guard(p12, f_abs(*c, *b)), guard(p12, f_cnt(*c, *b)));
    let mut sum = d.sum;
    let mut mass = d.mass;
    let mut cnt = d.cnt;
    let mut k1 = d.k1;
    let mut kd = d.kd;
    let mut kq = d.kq;
    let mut hit = d.hit;
    let mut j = i;
    while j < group_end
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            end - base <= STRIDED_BLOCK_ROWS,
            sh@ == c.ship@.subrange(base as int, end as int),
            di@ == c.disc@.subrange(base as int, end as int),
            qt@ == c.qty@.subrange(base as int, end as int),
            pr@ == c.price@.subrange(base as int, end as int),
            i <= j <= group_end <= end - base,
            p12 == p_ship_disc(*c, *b),
            fs == guard(p12, f_sum(*c, *b)),
            fa == guard(p12, f_abs(*c, *b)),
            fc == guard(p12, f_cnt(*c, *b)),
            hit == d.hit + (j - i),
            dense_sums_ok(*c, *b, base as int, j as int, DenseSums { sum, mass, cnt, k1, kd, kq, hit }),
        decreases group_end - j,
    {
        let dt = sh[j];
        let x = di[j];
        let q = qt[j];
        let pv = pr[j];
        let ghost row = base + j;
        proof {
            assert(dt == c.ship@[row] && x == c.disc@[row] && q == c.qty@[row] && pv == c.price@[row]);
            lemma_revenue_bound(*c, row);
        }
        // The three tests as 0/1 values (no branch on the data).
        let t1: usize = if ship_in(b, dt) { 1 } else { 0 };
        let pd = in_range64(x, b.disc_lo64, b.disc_hi64, Ghost(b.disc_lo), Ghost(b.disc_hi));
        let pq = in_range64(q, NUM_LO64, b.qty_max64, Ghost(i128::MIN), Ghost(b.qty_max));
        let td: usize = if pd == 1 { t1 } else { 0 };
        let tq: usize = if pq == 1 { t1 } else { 0 };
        let keep: usize = if pq == 1 { td } else { 0 };
        // The discount of a row that fails a test is taken as 0: the product is always computed (no branch).
        let xk: i128 = if keep == 1 { x } else { 0 };
        let term = mul64(pv, xk);
        sum = sum + term;
        mass = mass + if term < 0 { -term } else { term };
        cnt = cnt + keep;
        k1 = k1 + t1;
        kd = kd + td;
        kq = kq + tq;
        hit = hit + 1;
        j = j + 1;
    }
    DenseSums { sum, mass, cnt, k1, kd, kq, hit }
}

/// The fused dense kernel over the rows `[base, end)`: in each 16-row group with a shipdate in range every column is
/// read for every row, all three tests are branch-free and the products are summed under the combined mask, into an
/// accumulator of exact block sums; groups without such a row are skipped after one test. Also counts the rows that
/// pass the shipdate test (`r.1`), it and the discount test (`r.2`), it and the quantity test (`r.3`), all three
/// (`r.4`), and the rows of the groups not skipped (`r.5`): the exact densities that choose the kernel and the test
/// order of the next block.
#[inline(never)]
pub fn dense_block(c: &Cols, b: &Bounds, base: usize, end: usize) -> (r: (Acc, usize, usize, usize, usize, usize))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
    ensures
        range_acc(*c, *b, base as int, end as int, r.0),
        r.1 <= r.5,
        r.2 <= r.5,
        r.3 <= r.5,
        r.4 <= r.5,
        r.5 <= end - base,
    no_unwind
{
    let ghost p12 = p_ship_disc(*c, *b);
    let ghost (fs, fa, fc) = (guard(p12, f_sum(*c, *b)), guard(p12, f_abs(*c, *b)), guard(p12, f_cnt(*c, *b)));
    let len = end - base;
    // The block of each column as a slice of its own: its indices are in bounds by the loop condition.
    let (_, r) = c.ship.split_at(base);
    let (sh, _) = r.split_at(len);
    let (_, r) = c.disc.split_at(base);
    let (di, _) = r.split_at(len);
    let (_, r) = c.qty.split_at(base);
    let (qt, _) = r.split_at(len);
    let (_, r) = c.price.split_at(base);
    let (pr, _) = r.split_at(len);
    let mut d = DenseSums { sum: 0, mass: 0, cnt: 0, k1: 0, kd: 0, kq: 0, hit: 0 };
    let mut i: usize = 0;
    while i < len
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            len == end - base,
            len <= STRIDED_BLOCK_ROWS,
            sh@ == c.ship@.subrange(base as int, end as int),
            di@ == c.disc@.subrange(base as int, end as int),
            qt@ == c.qty@.subrange(base as int, end as int),
            pr@ == c.price@.subrange(base as int, end as int),
            i <= len,
            p12 == p_ship_disc(*c, *b),
            fs == guard(p12, f_sum(*c, *b)),
            fa == guard(p12, f_abs(*c, *b)),
            fc == guard(p12, f_cnt(*c, *b)),
            dense_sums_ok(*c, *b, base as int, i as int, d),
        decreases len - i,
    {
        if len - i >= GROUP_ROWS && !group_any(sh, i, b) {
            // No row of the group passes the shipdate test: its terms are 0.
            proof {
                let (g0, g1) = (base + i, base + i + GROUP_ROWS);
                assert forall|r: int| g0 <= r < g1 implies !#[trigger] p_ship(*c, *b)(r) by {
                    assert(sh@[r - base] == c.ship@[r]);
                }
                assert forall|r: int| g0 <= r < g1 implies #[trigger] fs(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                assert forall|r: int| g0 <= r < g1 implies #[trigger] fa(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                assert forall|r: int| g0 <= r < g1 implies #[trigger] fc(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                lemma_range_sum_split(base as int, g0, g1, fs);
                lemma_range_sum_split(base as int, g0, g1, fa);
                lemma_range_sum_split(base as int, g0, g1, fc);
                lemma_range_sum_zero(g0, g1, fs);
                lemma_range_sum_zero(g0, g1, fa);
                lemma_range_sum_zero(g0, g1, fc);
            }
            i = i + GROUP_ROWS;
        } else {
            let group_end = if len - i >= GROUP_ROWS { i + GROUP_ROWS } else { len };
            d = dense_rows(c, b, sh, di, qt, pr, base, end, i, group_end, d);
            i = group_end;
        }
    }
    proof {
        lemma_range_gsum(*c, *b, base as int, end as int);
    }
    let a = block_acc(d.sum, d.mass, d.cnt, Ghost(gs(*c, *b, base as int, end as int)), Ghost(ga(*c, *b, base as int, end as int)),
        Ghost(gc(*c, *b, base as int, end as int)));
    (a, d.k1, d.kd, d.kq, d.cnt, d.hit)
}

/// `sum`, `mass`, `cnt` are the exact sums of the normal form's terms over the rows `[base, base + i)`.
pub open spec fn fused_ok(c: Cols, b: Bounds, base: int, i: int, sum: i128, mass: i128, cnt: usize) -> bool {
    &&& sum == range_sum(base, base + i, guard(p_ship_disc(c, b), f_sum(c, b)))
    &&& mass == range_sum(base, base + i, guard(p_ship_disc(c, b), f_abs(c, b)))
    &&& cnt == range_sum(base, base + i, guard(p_ship_disc(c, b), f_cnt(c, b)))
    &&& 0 <= mass <= i * prod_bound()
    &&& -mass <= sum <= mass
}

/// The fused dense pass over the full 16-row group `[base + i, base + i + GROUP_ROWS)` of a block (the block's
/// columns as slices `sh`, `di`, `qt`, `pr`): each column's group as a slice of exactly `GROUP_ROWS` values, so the
/// loop has constant bounds and no bounds checks; all three tests branch-free and the product summed under the
/// combined mask. Only the sums and the count are carried from row to row.
#[inline(always)]
pub fn fused_group(c: &Cols, b: &Bounds, sh: &[i32], di: &[i128], qt: &[i128], pr: &[i128], base: usize, end: usize,
    i: usize, sum: i128, mass: i128, cnt: usize) -> (r: (i128, i128, usize))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        sh@ == c.ship@.subrange(base as int, end as int),
        di@ == c.disc@.subrange(base as int, end as int),
        qt@ == c.qty@.subrange(base as int, end as int),
        pr@ == c.price@.subrange(base as int, end as int),
        i + GROUP_ROWS <= end - base,
        cnt <= i,
        fused_ok(*c, *b, base as int, i as int, sum, mass, cnt),
    ensures
        fused_ok(*c, *b, base as int, i + GROUP_ROWS, r.0, r.1, r.2),
        r.2 <= cnt + GROUP_ROWS,
    no_unwind
{
    let ghost p12 = p_ship_disc(*c, *b);
    let ghost (fs, fa, fc) = (guard(p12, f_sum(*c, *b)), guard(p12, f_abs(*c, *b)), guard(p12, f_cnt(*c, *b)));
    let (_, r) = sh.split_at(i);
    let (gs, _) = r.split_at(GROUP_ROWS);
    let (_, r) = di.split_at(i);
    let (gd, _) = r.split_at(GROUP_ROWS);
    let (_, r) = qt.split_at(i);
    let (gq, _) = r.split_at(GROUP_ROWS);
    let (_, r) = pr.split_at(i);
    let (gp, _) = r.split_at(GROUP_ROWS);
    let ghost c0 = cnt;
    let mut sum = sum;
    let mut mass = mass;
    let mut cnt = cnt;
    let mut t: usize = 0;
    while t < GROUP_ROWS
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            end - base <= STRIDED_BLOCK_ROWS,
            i + GROUP_ROWS <= end - base,
            gs@ == c.ship@.subrange(base + i, base + i + GROUP_ROWS),
            gd@ == c.disc@.subrange(base + i, base + i + GROUP_ROWS),
            gq@ == c.qty@.subrange(base + i, base + i + GROUP_ROWS),
            gp@ == c.price@.subrange(base + i, base + i + GROUP_ROWS),
            t <= GROUP_ROWS,
            p12 == p_ship_disc(*c, *b),
            fs == guard(p12, f_sum(*c, *b)),
            fa == guard(p12, f_abs(*c, *b)),
            fc == guard(p12, f_cnt(*c, *b)),
            c0 <= i,
            cnt <= c0 + t,
            fused_ok(*c, *b, base as int, i + t, sum, mass, cnt),
        decreases GROUP_ROWS - t,
    {
        let dt = gs[t];
        let x = gd[t];
        let q = gq[t];
        let pv = gp[t];
        let ghost row = base + i + t;
        proof {
            assert(dt == c.ship@[row] && x == c.disc@[row] && q == c.qty@[row] && pv == c.price@[row]);
            lemma_revenue_bound(*c, row);
        }
        // The three tests as 0/1 values (no branch on the data).
        let t1: usize = if ship_in(b, dt) { 1 } else { 0 };
        let pd = in_range64(x, b.disc_lo64, b.disc_hi64, Ghost(b.disc_lo), Ghost(b.disc_hi));
        let pq = in_range64(q, NUM_LO64, b.qty_max64, Ghost(i128::MIN), Ghost(b.qty_max));
        let td: usize = if pd == 1 { t1 } else { 0 };
        let keep: usize = if pq == 1 { td } else { 0 };
        // The discount of a row that fails a test is taken as 0: the product is always computed (no branch).
        let xk: i128 = if keep == 1 { x } else { 0 };
        let term = mul64(pv, xk);
        proof {
            assert((i + t) * prod_bound() + prod_bound() == (i + t + 1) * prod_bound()) by (nonlinear_arith);
        }
        sum = sum + term;
        mass = mass + if term < 0 { -term } else { term };
        cnt = cnt + keep;
        t = t + 1;
    }
    (sum, mass, cnt)
}

/// The fused dense kernel without the counts of the discount and quantity tests: as `dense_block`, but each 16-row
/// group is tested by the number of its shipdates in range (`group_count`, which gives `r.1`) and its rows are
/// summed by `fused_group` (the last partial group by `dense_rows`). `r.2`: the rows that pass all three tests;
/// `r.3`: the rows of the groups not skipped.
#[inline(never)]
pub fn dense_block_fast(c: &Cols, b: &Bounds, base: usize, end: usize) -> (r: (Acc, usize, usize, usize))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
    ensures
        range_acc(*c, *b, base as int, end as int, r.0),
        r.1 <= r.3,
        r.2 <= r.3,
        r.3 <= end - base,
    no_unwind
{
    let ghost p12 = p_ship_disc(*c, *b);
    let ghost (fs, fa, fc) = (guard(p12, f_sum(*c, *b)), guard(p12, f_abs(*c, *b)), guard(p12, f_cnt(*c, *b)));
    let len = end - base;
    // The block of each column as a slice of its own.
    let (_, r) = c.ship.split_at(base);
    let (sh, _) = r.split_at(len);
    let (_, r) = c.disc.split_at(base);
    let (di, _) = r.split_at(len);
    let (_, r) = c.qty.split_at(base);
    let (qt, _) = r.split_at(len);
    let (_, r) = c.price.split_at(base);
    let (pr, _) = r.split_at(len);
    let mut sum: i128 = 0;
    let mut mass: i128 = 0;
    let mut cnt: usize = 0;
    let mut k1: usize = 0;
    let mut hit: usize = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            base <= end <= c.n,
            len == end - base,
            len <= STRIDED_BLOCK_ROWS,
            sh@ == c.ship@.subrange(base as int, end as int),
            di@ == c.disc@.subrange(base as int, end as int),
            qt@ == c.qty@.subrange(base as int, end as int),
            pr@ == c.price@.subrange(base as int, end as int),
            i <= len,
            p12 == p_ship_disc(*c, *b),
            fs == guard(p12, f_sum(*c, *b)),
            fa == guard(p12, f_abs(*c, *b)),
            fc == guard(p12, f_cnt(*c, *b)),
            fused_ok(*c, *b, base as int, i as int, sum, mass, cnt),
            k1 <= hit,
            cnt <= hit,
            hit <= i,
        decreases len - i,
    {
        if len - i >= GROUP_ROWS {
            let g = group_count(sh, i, b);
            if g == 0 {
                // No row of the group passes the shipdate test: its terms are 0.
                proof {
                    let (g0, g1) = (base + i, base + i + GROUP_ROWS);
                    assert forall|r: int| g0 <= r < g1 implies !#[trigger] p_ship(*c, *b)(r) by {
                        assert(sh@[r - base] == c.ship@[r]);
                    }
                    assert forall|r: int| g0 <= r < g1 implies #[trigger] fs(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                    assert forall|r: int| g0 <= r < g1 implies #[trigger] fa(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                    assert forall|r: int| g0 <= r < g1 implies #[trigger] fc(r) == 0 by { assert(!p_ship(*c, *b)(r)); }
                    lemma_range_sum_split(base as int, g0, g1, fs);
                    lemma_range_sum_split(base as int, g0, g1, fa);
                    lemma_range_sum_split(base as int, g0, g1, fc);
                    lemma_range_sum_zero(g0, g1, fs);
                    lemma_range_sum_zero(g0, g1, fa);
                    lemma_range_sum_zero(g0, g1, fc);
                    assert(i * prod_bound() <= (i + GROUP_ROWS) * prod_bound()) by (nonlinear_arith);
                }
            } else {
                let (s2, m2, c2) = fused_group(c, b, sh, di, qt, pr, base, end, i, sum, mass, cnt);
                sum = s2;
                mass = m2;
                cnt = c2;
                k1 = k1 + g;
                hit = hit + GROUP_ROWS;
            }
            i = i + GROUP_ROWS;
        } else {
            let d = dense_rows(c, b, sh, di, qt, pr, base, end, i, len,
                DenseSums { sum, mass, cnt, k1, kd: 0, kq: 0, hit });
            sum = d.sum;
            mass = d.mass;
            cnt = d.cnt;
            k1 = d.k1;
            hit = d.hit;
            i = len;
        }
    }
    proof {
        lemma_range_gsum(*c, *b, base as int, end as int);
    }
    let a = block_acc(sum, mass, cnt, Ghost(gs(*c, *b, base as int, end as int)), Ghost(ga(*c, *b, base as int, end as int)),
        Ghost(gc(*c, *b, base as int, end as int)));
    (a, k1, cnt, hit)
}

/// Stages 1 and 2 of `dense_select` on the full 16-row group `[base + i, base + i + GROUP_ROWS)` (the block's
/// columns as slices `sh`, `vs`): appends the offsets of the rows that pass both tests to the `k` offsets in `sel2`.
/// Each column's group is a slice of exactly `GROUP_ROWS` values (constant loop bounds, no bounds checks), and only
/// the list length is carried from row to row.
#[inline(always)]
pub fn select_group(c: &Cols, b: &Bounds, vals: &[i128], lo: i128, hi: i128, lo64: i64, hi64: i64, sh: &[i32],
    vs: &[i128], base: usize, end: usize, i: usize, sel2: &mut Vec<u32>, k: usize) -> (k2: usize)
    requires
        cols_wf(*c),
        bounds_wf(*b),
        vals@.len() == c.n,
        num_col(vals@),
        narrow_ok(lo, hi, lo64, hi64),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        sh@ == c.ship@.subrange(base as int, end as int),
        vs@ == vals@.subrange(base as int, end as int),
        i + GROUP_ROWS <= end - base,
        k <= i,
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
        sel_matches(old(sel2)@, k as int, base as int,
            range_filter(base as int, base + i, and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)))),
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        k <= k2 <= k + GROUP_ROWS,
        sel_matches(final(sel2)@, k2 as int, base as int,
            range_filter(base as int, base + i + GROUP_ROWS, and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)))),
    no_unwind
{
    let ghost p = and_pred(p_ship(*c, *b), p_in(vals@, lo, hi));
    let (_, r1) = sh.split_at(i);
    let (gs, _) = r1.split_at(GROUP_ROWS);
    let (_, r2) = vs.split_at(i);
    let (gv, _) = r2.split_at(GROUP_ROWS);
    let ghost k0 = k;
    let mut k = k;
    let mut t: usize = 0;
    while t < GROUP_ROWS
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            vals@.len() == c.n,
            num_col(vals@),
            narrow_ok(lo, hi, lo64, hi64),
            base <= end <= c.n,
            end - base <= STRIDED_BLOCK_ROWS,
            i + GROUP_ROWS <= end - base,
            gs@ == c.ship@.subrange(base + i, base + i + GROUP_ROWS),
            gv@ == vals@.subrange(base + i, base + i + GROUP_ROWS),
            t <= GROUP_ROWS,
            k0 <= i,
            k0 <= k <= k0 + t,
            sel2@.len() == old(sel2)@.len(),
            sel2@.len() >= STRIDED_BLOCK_ROWS,
            p == and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)),
            sel_matches(sel2@, k as int, base as int, range_filter(base as int, base + i + t, p)),
        decreases GROUP_ROWS - t,
    {
        let d = gs[t];
        let x = gv[t];
        let ghost row = base + i + t;
        proof {
            assert(d == c.ship@[row] && x == vals@[row]);
        }
        let t1: usize = if ship_in(b, d) { 1 } else { 0 };
        let t2: usize = if in_range64(x, lo64, hi64, Ghost(lo), Ghost(hi)) == 1 { t1 } else { 0 };
        let keep = t2 == 1;
        let off = i + t;
        proof {
            assert(k & BUF_MASK == k) by (bit_vector) requires k < 8192usize;
            lemma_sel_write(sel2@, k as int, base as int, range_filter(base as int, row, p), off as u32, keep);
            assert(range_filter(base as int, row + 1, p)
                == if p(row) { range_filter(base as int, row, p).push(row) } else { range_filter(base as int, row, p) });
        }
        sel2[k & BUF_MASK] = off as u32;
        k = k + t2;
        t = t + 1;
    }
    k
}

/// Stage 1 and 2 fused, dense: the rows of `[base, end)` whose shipdate is in range and whose value of `vals` is in
/// `[lo, hi]`, as offsets from `base` in `sel2` (`r.1` of them); `vals` is read for every row of each 16-row group
/// with a shipdate in range, and groups without one are skipped after one test. Also counts the rows that pass the
/// shipdate test (`r.0`) and the rows of the groups not skipped (`r.2`).
pub fn dense_select(c: &Cols, b: &Bounds, vals: &[i128], lo: i128, hi: i128, lo64: i64, hi64: i64, base: usize, end: usize,
    sel2: &mut Vec<u32>) -> (r: (usize, usize, usize))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        vals@.len() == c.n,
        num_col(vals@),
        narrow_ok(lo, hi, lo64, hi64),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        r.0 <= r.2,
        r.1 <= r.2,
        r.2 <= end - base,
        sel_matches(final(sel2)@, r.1 as int, base as int,
            range_filter(base as int, end as int, and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)))),
    no_unwind
{
    let ghost p = and_pred(p_ship(*c, *b), p_in(vals@, lo, hi));
    let len = end - base;
    let (_, r) = c.ship.split_at(base);
    let (sh, _) = r.split_at(len);
    let (_, r) = vals.split_at(base);
    let (vs, _) = r.split_at(len);
    // Reading the buffer's last offset tells the compiler that every masked offset is in bounds.
    let _last = sel2[BUF_MASK];
    let mut k1: usize = 0;
    let mut k: usize = 0;
    let mut hit: usize = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            vals@.len() == c.n,
            num_col(vals@),
            narrow_ok(lo, hi, lo64, hi64),
            base <= end <= c.n,
            len == end - base,
            len <= STRIDED_BLOCK_ROWS,
            sh@ == c.ship@.subrange(base as int, end as int),
            vs@ == vals@.subrange(base as int, end as int),
            i <= len,
            k <= hit,
            k1 <= hit,
            hit <= i,
            sel2@.len() == old(sel2)@.len(),
            sel2@.len() >= STRIDED_BLOCK_ROWS,
            p == and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)),
            sel_matches(sel2@, k as int, base as int, range_filter(base as int, base + i, p)),
        decreases len - i,
    {
        if len - i >= GROUP_ROWS {
            let g = group_count(sh, i, b);
            if g == 0 {
                proof {
                    assert forall|r: int| base + i <= r < base + i + GROUP_ROWS implies !#[trigger] p(r) by {
                        assert(sh@[r - base] == c.ship@[r]);
                    }
                    lemma_range_filter_none(base as int, base + i, base + i + GROUP_ROWS, p);
                }
            } else {
                k = select_group(c, b, vals, lo, hi, lo64, hi64, sh, vs, base, end, i, sel2, k);
                k1 = k1 + g;
                hit = hit + GROUP_ROWS;
            }
            i = i + GROUP_ROWS;
        } else {
            let group_end = if len - i >= GROUP_ROWS { i + GROUP_ROWS } else { len };
            let start = i;
            let ghost h0 = hit;
            while i < group_end
                invariant
                    cols_wf(*c),
                    bounds_wf(*b),
                    vals@.len() == c.n,
                    num_col(vals@),
                    narrow_ok(lo, hi, lo64, hi64),
                    base <= end <= c.n,
                    len == end - base,
                    len <= STRIDED_BLOCK_ROWS,
                    sh@ == c.ship@.subrange(base as int, end as int),
                    vs@ == vals@.subrange(base as int, end as int),
                    start <= i <= group_end <= len,
                    k <= h0 + (i - start),
                    k1 <= h0 + (i - start),
                    h0 <= start,
                    hit == h0,
                    sel2@.len() == old(sel2)@.len(),
                    sel2@.len() >= STRIDED_BLOCK_ROWS,
                    p == and_pred(p_ship(*c, *b), p_in(vals@, lo, hi)),
                    sel_matches(sel2@, k as int, base as int, range_filter(base as int, base + i, p)),
                decreases group_end - i,
            {
                let d = sh[i];
                let x = vs[i];
                proof {
                    assert(x == vals@[base + i]);
                }
                let t1: usize = if ship_in(b, d) { 1 } else { 0 };
                let t2: usize = if in_range64(x, lo64, hi64, Ghost(lo), Ghost(hi)) == 1 { t1 } else { 0 };
                let keep = t2 == 1;
                proof {
                    assert(d == c.ship@[base + i] && x == vals@[base + i]);
                    assert(k & BUF_MASK == k) by (bit_vector) requires k < 8192usize;
                    lemma_sel_write(sel2@, k as int, base as int, range_filter(base as int, base + i, p), i as u32, keep);
                    assert(range_filter(base as int, base + i + 1, p)
                        == if p(base + i) { range_filter(base as int, base + i, p).push(base + i) } else { range_filter(base as int, base + i, p) });
                }
                sel2[k & BUF_MASK] = i as u32;
                k = k + t2;
                k1 = k1 + t1;
                i = i + 1;
            }
            hit = hit + (group_end - start);
        }
    }
    (k1, k, hit)
}

/// Entries of a stage-1 list that a probe tests (every `PROBE_STEP`-th).
pub const PROBE_STEP: usize = 4;

/// Blocks between two probes of the order.
pub const PROBE_BLOCKS: usize = 64;

/// Probed rows below which a probe is repeated at the next block.
pub const PROBE_MIN_ROWS: usize = 16;

/// The order of the second and third tests that reads less: `true` (quantity first) when fewer of the probed
/// stage-1 rows (every `PROBE_STEP`-th of the list in `sel`) pass the quantity test than the discount test; and the
/// number of probed rows. Any answer is correct; it only decides which column is read for every stage-1 row.
pub fn probe_qty_first(c: &Cols, b: &Bounds, base: usize, k: usize, sel: &Vec<u32>) -> (r: (bool, usize))
    requires
        cols_wf(*c),
        k <= sel@.len(),
        k <= STRIDED_BLOCK_ROWS,
        forall|j: int| 0 <= j < k ==> (base + (#[trigger] sel@[j]) as int) < c.n,
    no_unwind
{
    let mut pass_disc: usize = 0;
    let mut pass_qty: usize = 0;
    let mut probed: usize = 0;
    let mut j: usize = 0;
    while j < k
        invariant
            cols_wf(*c),
            k <= sel@.len(),
            k <= STRIDED_BLOCK_ROWS,
            forall|j: int| 0 <= j < k ==> (base + (#[trigger] sel@[j]) as int) < c.n,
            pass_disc <= j,
            pass_qty <= j,
            probed <= j,
        decreases if j < k { k - j } else { 0 },
    {
        let r = base + sel[j] as usize;
        let d = c.disc[r];
        let q = c.qty[r];
        pass_disc = pass_disc + if b.disc_lo <= d && d <= b.disc_hi { 1usize } else { 0usize };
        pass_qty = pass_qty + if q < b.qty_lim { 1usize } else { 0usize };
        probed = probed + 1;
        j = j + PROBE_STEP;
    }
    (pass_qty < pass_disc, probed)
}

/// Stage 2 in strided order: the rows of the list `s1` (offsets in `sel`) whose value of `vals` is in `[lo, hi]`,
/// visited column by column (`visit(s1, LANES, LANES)`), as offsets in `sel2`.
pub fn select_in_strided(vals: &[i128], n: usize, lo: i128, hi: i128, lo64: i64, hi64: i64, base: usize, k: usize, sel: &Vec<u32>,
    sel2: &mut Vec<u32>, Ghost(s1): Ghost<Seq<int>>) -> (k2: usize)
    requires
        vals@.len() == n,
        num_col(vals@),
        narrow_ok(lo, hi, lo64, hi64),
        sel_matches(sel@, k as int, base as int, s1),
        forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < n,
        k <= old(sel2)@.len(),
        k <= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        sel_matches(final(sel2)@, k2 as int, base as int, seq_filter(visit(s1, LANES as int, LANES as int), p_in(vals@, lo, hi))),
        forall|t: int| 0 <= t < k2 ==> base + final(sel2)@[t] < n,
    no_unwind
{
    let ghost q = p_in(vals@, lo, hi);
    let ghost l = LANES as int;
    proof {
        lemma_visit_len(s1, l);
    }
    let mut k2: usize = 0;
    let mut lane: usize = 0;
    while lane < LANES
        invariant
            vals@.len() == n,
            num_col(vals@),
            narrow_ok(lo, hi, lo64, hi64),
            sel_matches(sel@, k as int, base as int, s1),
            forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < n,
            k <= sel2@.len(),
            sel2@.len() == old(sel2)@.len(),
            k <= STRIDED_BLOCK_ROWS,
            lane <= LANES,
            q == p_in(vals@, lo, hi),
            l == LANES as int,
            visit(s1, l, l).len() == k,
            sel_matches(sel2@, k2 as int, base as int, seq_filter(visit(s1, l, lane as int), q)),
            forall|t: int| 0 <= t < k2 ==> base + sel2@[t] < n,
        decreases LANES - lane,
    {
        // `done`: the elements of column `lane` visited so far; the rest of the column is `col(s1, l, j)`.
        let ghost mut done: Seq<int> = Seq::empty();
        let ghost v = visit(s1, l, lane as int);
        proof {
            assert(col(s1, l, lane as int) =~= done + col(s1, l, lane as int));
            assert(v + done =~= v);
            lemma_visit_mono(s1, l, lane + 1, l);
        }
        let mut j: usize = lane;
        while j < k
            invariant
                vals@.len() == n,
                num_col(vals@),
                narrow_ok(lo, hi, lo64, hi64),
                sel_matches(sel@, k as int, base as int, s1),
                forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < n,
                k <= sel2@.len(),
                sel2@.len() == old(sel2)@.len(),
                k <= STRIDED_BLOCK_ROWS,
                lane < LANES,
                lane <= j,
                q == p_in(vals@, lo, hi),
                l == LANES as int,
                v == visit(s1, l, lane as int),
                visit(s1, l, lane + 1).len() <= k,
                col(s1, l, lane as int) == done + col(s1, l, j as int),
                sel_matches(sel2@, k2 as int, base as int, seq_filter(v + done, q)),
                forall|t: int| 0 <= t < k2 ==> base + sel2@[t] < n,
            decreases if j < k { k - j } else { 0 },
        {
            let off = sel[j];
            let ghost x = s1[j as int];
            proof {
                assert(base + off as int == x);
                // The column from `j` is `x` followed by the column from `j + l`.
                assert(col(s1, l, j as int) == seq![x] + col(s1, l, j + l));
                assert(visit(s1, l, lane + 1) == v + col(s1, l, lane as int));
                assert((v + done).len() + 1 <= visit(s1, l, lane + 1).len());
                lemma_filter_len(v + done, q);
            }
            let r = base + off as usize;
            let t = in_range64(vals[r], lo64, hi64, Ghost(lo), Ghost(hi));
            let keep = t == 1;
            proof {
                lemma_seq_filter_push(v + done, x, q);
                assert((v + done).push(x) =~= v + done.push(x));
                lemma_sel_write(sel2@, k2 as int, base as int, seq_filter(v + done, q), off, keep);
            }
            proof {
                assert(k2 & BUF_MASK == k2) by (bit_vector) requires k2 < 8192usize;
            }
            sel2[k2 & BUF_MASK] = off;
            k2 = k2 + t;
            proof {
                assert(done + (seq![x] + col(s1, l, j + l)) =~= done.push(x) + col(s1, l, j + l));
                done = done.push(x);
            }
            j = j + LANES;
        }
        proof {
            assert(col(s1, l, j as int) =~= Seq::<int>::empty());
            assert(done =~= col(s1, l, lane as int));
            assert(visit(s1, l, lane + 1) == v + col(s1, l, lane as int));
        }
        lane = lane + 1;
    }
    k2
}

/// A sum over the strided filter (by `q`) of the stage-1 list is the range sum of the terms guarded by both
/// conditions.
pub proof fn lemma_strided_sum(c: Cols, b: Bounds, q: spec_fn(int) -> bool, base: int, end: int, f: spec_fn(int) -> int)
    ensures
        seq_sum(seq_filter(visit(range_filter(base, end, p_ship(c, b)), LANES as int, LANES as int), q), f)
            == range_sum(base, end, guard(and_pred(p_ship(c, b), q), f)),
{
    let s1 = range_filter(base, end, p_ship(c, b));
    let v = visit(s1, LANES as int, LANES as int);
    lemma_filter_sum(v, q, f);
    lemma_visit_sum(s1, LANES as int, guard(q, f));
    lemma_filter_sum(s1, q, f);
    lemma_filter_range_filter(base, end, p_ship(c, b), q);
    lemma_sum_range_filter(base, end, and_pred(p_ship(c, b), q), f);
}

/// The "dense select" kernel over the block `[base, end)`: stages 1 and 2 fused and dense (`dense_select`, the
/// column of the second test read for every row), stage 3 on the listed rows (`accumulate`). With `!strided` the
/// column of the third test is first brought in for the listed rows (`common::touch`; `r.3` is its checksum).
/// `r.1`, `r.2`: the rows that pass the shipdate test, and all three tests; `r.3`: the rows of the 16-row groups
/// with a shipdate in range.
pub fn block_select(c: &Cols, b: &Bounds, qty_first: bool, strided: bool, base: usize, end: usize,
    sel2: &mut Vec<u32>) -> (r: (Acc, usize, usize, usize, u64))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        range_acc(*c, *b, base as int, end as int, r.0),
        r.1 <= r.3,
        r.2 <= r.3,
        r.3 <= end - base,
    no_unwind
{
    let ghost p1 = p_ship(*c, *b);
    let ghost p2 = p_second(*c, *b, qty_first);
    let ghost p3 = p_third(*c, *b, qty_first);
    let (k1, k2, hit) = if qty_first {
        dense_select(c, b, c.qty, i128::MIN, b.qty_max, NUM_LO64, b.qty_max64, base, end, sel2)
    } else {
        dense_select(c, b, c.disc, b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64, base, end, sel2)
    };
    let ghost s12 = range_filter(base as int, end as int, and_pred(p1, p2));
    proof {
        lemma_range_filter_bounds(base as int, end as int, and_pred(p1, p2));
        assert forall|t: int| 0 <= t < s12.len() implies 0 <= #[trigger] s12[t] < c.n by {}
        assert forall|j: int| 0 <= j < k2 implies (base + (#[trigger] sel2@[j]) as int) < c.n by {
            assert(base + sel2@[j] as int == s12[j]);
        }
    }
    let mut tt: u64 = 0;
    let (blk, k3) = if qty_first {
        if !strided {
            tt = touch_i128(c.disc, c.n, base, k2, sel2);
            accumulate_wide(c, c.disc, b.disc_lo, b.disc_hi, base, k2, sel2, Ghost(s12))
        } else {
            accumulate(c, c.disc, b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64, base, k2, sel2, Ghost(s12))
        }
    } else {
        if !strided {
            tt = touch_i128(c.qty, c.n, base, k2, sel2);
            accumulate_wide(c, c.qty, i128::MIN, b.qty_max, base, k2, sel2, Ghost(s12))
        } else {
            accumulate(c, c.qty, i128::MIN, b.qty_max, NUM_LO64, b.qty_max64, base, k2, sel2, Ghost(s12))
        }
    };
    proof {
        lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, rev_fn(*c)));
        lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, abs_rev_fn(*c)));
        lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, one()));
        lemma_block_sum(*c, *b, qty_first, base as int, end as int);
        lemma_range_gsum(*c, *b, base as int, end as int);
    }
    (blk, k1, k3, hit, tt)
}

/// The sparse kernel over the block `[base, end)` after stage 1 (the `k1` rows of the block that pass the shipdate
/// test, offsets in `sel`): stage 2 on those rows, then stage 3 on its survivors. With `strided` stage 2 visits the
/// list column by column (`select_in_strided`); otherwise the column of each test is first brought in for the
/// listed rows (`common::touch`; `r.2` is the checksum). `r.1`: the rows that pass all three tests.
pub fn block_sparse(c: &Cols, b: &Bounds, qty_first: bool, strided: bool, base: usize, end: usize, k1: usize,
    sel: &Vec<u32>, sel2: &mut Vec<u32>) -> (r: (Acc, usize, u64))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        k1 <= end - base,
        sel_matches(sel@, k1 as int, base as int, range_filter(base as int, end as int, p_ship(*c, *b))),
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        range_acc(*c, *b, base as int, end as int, r.0),
        r.1 <= k1,
    no_unwind
{
    let ghost p1 = p_ship(*c, *b);
    let ghost p2 = p_second(*c, *b, qty_first);
    let ghost p3 = p_third(*c, *b, qty_first);
    let ghost s1 = range_filter(base as int, end as int, p1);
    proof {
        lemma_range_filter_bounds(base as int, end as int, p1);
        assert forall|t: int| 0 <= t < s1.len() implies 0 <= #[trigger] s1[t] < c.n by {}
        assert forall|j: int| 0 <= j < k1 implies (base + (#[trigger] sel@[j]) as int) < c.n by {
            assert(base + sel@[j] as int == s1[j]);
        }
    }
    let mut tt: u64 = 0;
    // Stage 2; `s12` is the list of its survivors, in the order of the visit.
    let k2 = if strided {
        if qty_first {
            select_in_strided(c.qty, c.n, i128::MIN, b.qty_max, NUM_LO64, b.qty_max64, base, k1, sel, sel2, Ghost(s1))
        } else {
            select_in_strided(c.disc, c.n, b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64, base, k1, sel, sel2, Ghost(s1))
        }
    } else if qty_first {
        tt = touch_i128(c.qty, c.n, base, k1, sel);
        select_in(c.qty, c.n, i128::MIN, b.qty_max, NUM_LO64, b.qty_max64, base, k1, sel, sel2, Ghost(s1))
    } else {
        tt = touch_i128(c.disc, c.n, base, k1, sel);
        select_in(c.disc, c.n, b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64, base, k1, sel, sel2, Ghost(s1))
    };
    let ghost s12 = if strided { seq_filter(visit(s1, LANES as int, LANES as int), p2) } else { seq_filter(s1, p2) };
    proof {
        lemma_visit_len(s1, LANES as int);
        lemma_filter_len(visit(s1, LANES as int, LANES as int), p2);
        lemma_filter_len(s1, p2);
        if strided {
            assert forall|t: int| 0 <= t < s12.len() implies 0 <= #[trigger] s12[t] < c.n by {
                assert(base + sel2@[t] == s12[t]);
            }
        } else {
            lemma_filter_range_filter(base as int, end as int, p1, p2);
            lemma_range_filter_bounds(base as int, end as int, and_pred(p1, p2));
            assert forall|t: int| 0 <= t < s12.len() implies 0 <= #[trigger] s12[t] < c.n by {}
        }
        assert forall|j: int| 0 <= j < k2 implies (base + (#[trigger] sel2@[j]) as int) < c.n by {
            assert(base + sel2@[j] as int == s12[j]);
        }
    }
    let (blk, k3) = if qty_first {
        if !strided {
            tt = tt.wrapping_add(touch_i128(c.disc, c.n, base, k2, sel2));
            accumulate_wide(c, c.disc, b.disc_lo, b.disc_hi, base, k2, sel2, Ghost(s12))
        } else {
            accumulate(c, c.disc, b.disc_lo, b.disc_hi, b.disc_lo64, b.disc_hi64, base, k2, sel2, Ghost(s12))
        }
    } else {
        if !strided {
            tt = tt.wrapping_add(touch_i128(c.qty, c.n, base, k2, sel2));
            accumulate_wide(c, c.qty, i128::MIN, b.qty_max, base, k2, sel2, Ghost(s12))
        } else {
            accumulate(c, c.qty, i128::MIN, b.qty_max, NUM_LO64, b.qty_max64, base, k2, sel2, Ghost(s12))
        }
    };
    proof {
        if strided {
            lemma_strided_sum(*c, *b, p2, base as int, end as int, guard(p3, rev_fn(*c)));
            lemma_strided_sum(*c, *b, p2, base as int, end as int, guard(p3, abs_rev_fn(*c)));
            lemma_strided_sum(*c, *b, p2, base as int, end as int, guard(p3, one()));
        } else {
            lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, rev_fn(*c)));
            lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, abs_rev_fn(*c)));
            lemma_sum_range_filter(base as int, end as int, and_pred(p1, p2), guard(p3, one()));
        }
        lemma_block_sum(*c, *b, qty_first, base as int, end as int);
        lemma_range_gsum(*c, *b, base as int, end as int);
    }
    (blk, k3, tt)
}

/// A block takes a dense kernel when at least one in `DENSE_DIV` of its hit rows (the rows of its 16-row groups with
/// a shipdate in range) passes the shipdate test (the fused one: `FUSED_DIV_ONE`, `FUSED_DIV_MANY`). The dense
/// kernels read every line of a hit group; the sparse gathers only the lines (4 rows of a 16-byte column) that hold
/// a listed row. Rows in range often come in short runs (the lines of one order ship together), which fill a third
/// of their groups and leave many of the groups' lines unread by the gathers: a threshold of one in 4 there made
/// the dense kernels read 1.4 to 1.8 times the bytes of the sparse one.
pub const DENSE_DIV: usize = 2;

/// A dense block takes the fused kernel (all four columns of every hit row) rather than the dense select (the
/// second test's column for every hit row, the others gathered for the rows that pass it) when at least one in
/// `FUSED_DIV_*` of its hit rows passed all three tests in the block before. On one thread a stream is cheaper per
/// byte than gathers, which fetch whole 64-byte lines (4 rows): from about one row in 8 the select gathers most
/// lines anyway. Measured on one thread, fused against select: 0.86 of its time at one row in 5, but 1.06 to 1.08
/// at one in 4 on a 1.5M-row table: the crossover is not one density.
/// Many workers are bound by the bytes moved, where the select stays cheaper up to one row in 2 (fused at one in 4
/// measured 1.17 to 1.28 times slower).
pub const FUSED_DIV_ONE: usize = 8;
pub const FUSED_DIV_MANY: usize = 2;

/// A range filter without elements: no row of the range satisfies the condition.
pub proof fn lemma_range_filter_empty(lo: int, hi: int, p: spec_fn(int) -> bool)
    requires range_filter(lo, hi, p).len() == 0,
    ensures forall|r: int| lo <= r < hi ==> !#[trigger] p(r),
    decreases hi - lo,
{
    if hi > lo {
        lemma_range_filter_empty(lo, hi - 1, p);
    }
}

/// A block without a row in the shipdate range adds nothing.
pub proof fn lemma_block_empty(c: Cols, b: Bounds, base: int, end: int)
    requires
        0 <= base <= end <= c.n,
        range_filter(base, end, p_ship(c, b)).len() == 0,
    ensures range_acc(c, b, base, end, Acc { sum: 0, mass: 0, any: false }),
{
    let p12 = p_ship_disc(c, b);
    lemma_range_filter_empty(base, end, p_ship(c, b));
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, f_sum(c, b))(r) == 0 by {
        assert(!p_ship(c, b)(r));
    }
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, f_abs(c, b))(r) == 0 by {
        assert(!p_ship(c, b)(r));
    }
    assert forall|r: int| base <= r < end implies #[trigger] guard(p12, f_cnt(c, b))(r) == 0 by {
        assert(!p_ship(c, b)(r));
    }
    lemma_range_sum_zero(base, end, guard(p12, f_sum(c, b)));
    lemma_range_sum_zero(base, end, guard(p12, f_abs(c, b)));
    lemma_range_sum_zero(base, end, guard(p12, f_cnt(c, b)));
    lemma_range_gsum(c, b, base, end);
}

/// The dense kernels for a block with many rows in the shipdate range: `dense_block` when the probe is due or when
/// `dense3` (the block before had many rows passing all three tests: the gathers of stage 3 would read nearly every
/// line of the third test's column and the price anyway), else `block_select`. Returns the block's accumulator, its
/// rows that pass the shipdate test (`r.1`) and all three tests (`r.2`), the rows of its 16-row groups with a shipdate
/// in range (`r.3`), the test order for the next blocks (`r.4`), and the cache-warming checksum (`r.5`).
pub fn block_dense(c: &Cols, b: &Bounds, qty_first: bool, strided: bool, probe_due: bool, dense3: bool,
    base: usize, end: usize, sel2: &mut Vec<u32>) -> (r: (Acc, usize, usize, usize, bool, u64))
    requires
        cols_wf(*c),
        bounds_wf(*b),
        base <= end <= c.n,
        end - base <= STRIDED_BLOCK_ROWS,
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
    ensures
        final(sel2)@.len() == old(sel2)@.len(),
        range_acc(*c, *b, base as int, end as int, r.0),
        r.1 <= r.3,
        r.2 <= r.3,
        r.3 <= end - base,
    no_unwind
{
    if probe_due {
        let (blk, k1, kd, kq, k3, hit) = dense_block(c, b, base, end);
        (blk, k1, k3, hit, kq < kd, 0)
    } else if dense3 {
        let (blk, k1, k3, hit) = dense_block_fast(c, b, base, end);
        (blk, k1, k3, hit, qty_first, 0)
    } else {
        let (blk, k1, k3, hit, t) = block_select(c, b, qty_first, strided, base, end, sel2);
        (blk, k1, k3, hit, qty_first, t)
    }
}

/// The SUM over the rows `[lo, hi)`, in blocks of `BLOCK_ROWS` (with cache-warming passes) or `STRIDED_BLOCK_ROWS`
/// (`strided`) rows (`sel`, `sel2`: scratch buffers of at least `STRIDED_BLOCK_ROWS` offsets). The kernel of a block
/// follows the density of the block before: its rows in the shipdate range per row of its 16-row groups that hold
/// such a row ("hit rows"; a stretch of rows in range inside a block counts as dense, rows in range spread thinly
/// over every group as sparse):
/// - after a dense block, `block_dense` (every kernel skips the groups without a row in range, so an empty block
///   costs one test per group);
/// - otherwise (and at the first block) stage 1 (`select_ship`) gives the exact counts: an empty block is done, a
///   dense one takes `block_dense`, a sparse one the probe of the test order when due and `block_sparse`.
/// `block_dense` also takes the density of rows passing all tests from the block before. A wrong guess costs at most one
/// block in another kernel: a sparse block after a dense one reads its hit groups densely.
pub fn scan_range(c: &Cols, b: &Bounds, lo: usize, hi: usize, strided: bool, sel: &mut Vec<u32>,
    sel2: &mut Vec<u32>) -> (acc: Acc)
    requires
        cols_wf(*c),
        bounds_wf(*b),
        lo <= hi <= c.n,
        old(sel)@.len() >= STRIDED_BLOCK_ROWS,
        old(sel2)@.len() >= STRIDED_BLOCK_ROWS,
    ensures range_acc(*c, *b, lo as int, hi as int, acc),
    no_unwind
{
    let ghost p1 = p_ship(*c, *b);
    let ghost g = g_of(*b);
    let ghost e = Seq::<Val>::empty();
    let mut acc = acc_new();
    proof {
        lemma_empty(g, crows(*c), lo as int, e, 0);
    }
    let mut base: usize = lo;
    // Cache-warming checksum of the reads so far (`common::touch`).
    let mut tt: u64 = 0;
    let mut qty_first = false;
    let mut since_probe: usize = 0;
    // The block before: its hit rows, its rows that passed the shipdate test, and those that also passed the second
    // test (0, 0, 0 before the first block).
    let mut last_hit: usize = 0;
    let mut last_k1: usize = 0;
    let mut last_k3: usize = 0;
    while base < hi
        invariant
            cols_wf(*c),
            bounds_wf(*b),
            lo <= base <= hi <= c.n,
            sel@.len() >= STRIDED_BLOCK_ROWS,
            sel2@.len() >= STRIDED_BLOCK_ROWS,
            p1 == p_ship(*c, *b),
            g == g_of(*b),
            e == Seq::<Val>::empty(),
            range_acc(*c, *b, lo as int, base as int, acc),
            since_probe < PROBE_BLOCKS,
            last_hit <= STRIDED_BLOCK_ROWS,
            last_k1 <= last_hit,
            last_k3 <= last_hit,
        decreases hi - base,
    {
        let len = if tt == TOUCH_SENTINEL { 1 } else if strided { STRIDED_BLOCK_ROWS } else { BLOCK_ROWS };
        let end = if hi - base > len { base + len } else { hi };
        let dense1 = last_hit > 0 && last_k1 * DENSE_DIV >= last_hit;
        let fused_div = if strided { FUSED_DIV_MANY } else { FUSED_DIV_ONE };
        proof {
            assert(last_k3 * fused_div <= STRIDED_BLOCK_ROWS * FUSED_DIV_ONE) by (nonlinear_arith)
                requires last_k3 <= STRIDED_BLOCK_ROWS, fused_div <= FUSED_DIV_ONE;
        }
        let dense3 = last_hit > 0 && last_k3 * fused_div >= last_hit;
        let (blk, k1, k3, hit) = if dense1 {
            let (blk, k1, k3, hit, qf, t) = block_dense(c, b, qty_first, strided, since_probe == 0, dense3, base, end, sel2);
            since_probe = if dense3 || since_probe == 0 { 1 } else if since_probe + 1 >= PROBE_BLOCKS { 0 } else { since_probe + 1 };
            qty_first = qf;
            tt = tt.wrapping_add(t);
            (blk, k1, k3, hit)
        } else {
            let (k1, hit) = select_ship(c, b, base, end, sel);
            let ghost s1 = range_filter(base as int, end as int, p1);
            if k1 == 0 {
                proof {
                    lemma_block_empty(*c, *b, base as int, end as int);
                }
                (Acc { sum: 0, mass: 0, any: false }, 0, 0, 0)
            } else if k1 * DENSE_DIV >= hit {
                let (blk, k1d, k3, hitd, qf, t) = block_dense(c, b, qty_first, strided, since_probe == 0, dense3, base, end, sel2);
                since_probe = if dense3 || since_probe == 0 { 1 } else if since_probe + 1 >= PROBE_BLOCKS { 0 } else { since_probe + 1 };
                qty_first = qf;
                tt = tt.wrapping_add(t);
                (blk, k1d, k3, hitd)
            } else {
                proof {
                    lemma_range_filter_bounds(base as int, end as int, p1);
                    assert forall|j: int| 0 <= j < k1 implies (base + (#[trigger] sel@[j]) as int) < c.n by {
                        assert(base + sel@[j] as int == s1[j]);
                    }
                }
                if since_probe == 0 {
                    let (qf, probed) = probe_qty_first(c, b, base, k1, sel);
                    if probed > 0 {
                        qty_first = qf;
                    }
                    if probed >= PROBE_MIN_ROWS {
                        since_probe = 1;
                    }
                } else {
                    since_probe = if since_probe + 1 >= PROBE_BLOCKS { 0 } else { since_probe + 1 };
                }
                let (blk, k3, t) = block_sparse(c, b, qty_first, strided, base, end, k1, sel, sel2);
                tt = tt.wrapping_add(t);
                (blk, k1, k3, hit)
            }
        };
        acc = acc_merge(acc, blk,
            Ghost(gs(*c, *b, lo as int, base as int)), Ghost(ga(*c, *b, lo as int, base as int)), Ghost(gc(*c, *b, lo as int, base as int)),
            Ghost(gs(*c, *b, base as int, end as int)), Ghost(ga(*c, *b, base as int, end as int)), Ghost(gc(*c, *b, base as int, end as int)));
        proof {
            lemma_split(g, crows(*c), lo as int, base as int, end as int, e, 0);
        }
        last_hit = hit;
        last_k1 = k1;
        last_k3 = k3;
        base = end;
    }
    acc
}

/// The scan of rows `[lo, hi)` as a `fork_join` task; it allocates its own scratch buffers.
pub struct ScanTask {
    pub c: Cols,
    pub b: Bounds,
    pub lo: usize,
    pub hi: usize,
    /// Stage 2 of the sparse kernel in strided order (else with cache-warming passes).
    pub strided: bool,
}

impl WorkerTask for ScanTask {
    type Output = Acc;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& bounds_wf(self.b)
        &&& self.lo <= self.hi <= self.c.n
    }

    open spec fn post(&self, out: Acc) -> bool {
        range_acc(self.c, self.b, self.lo as int, self.hi as int, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Acc) {
        let ScanTask { c, b, lo, hi, strided } = self;
        let mut sel: Vec<u32> = vec![0u32; STRIDED_BLOCK_ROWS];
        let mut sel2: Vec<u32> = vec![0u32; STRIDED_BLOCK_ROWS];
        scan_range(&c, &b, lo, hi, strided, &mut sel, &mut sel2)
    }
}

} // verus!
