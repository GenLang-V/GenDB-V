//! The fast path's scan of one `lineitem` row range `[lo, hi)` (`scan_range`, on the thread that calls it: the
//! calling thread or a phase-1 task): a dense table
//! with one two-word SUM (`table`: the low `i64` word, adding with wrap-around; `hi`: the high words, made on the first
//! wrap, so no SUM ever stops the scan and data whose SUMs fit `i64` never touches a second table) and one `seen`
//! flag per supplier row ("slot"); the slot of a lineitem row is the supplier row whose key equals its `l_suppkey`
//! (`keymap::find`).
//!
//! Per block of `BLOCK_ROWS` rows: `select_ship` lists the rows whose shipdate lies in the window (64-row bitmasks
//! whose set bits become offsets in `sel`; only the 4-byte shipdate column is read for every row); then each listed row
//! adds its term `price * (100 - discount)` (any sign) to its slot, in two passes: the gathers of the listed rows'
//! columns into (key, term) entries (`gather_terms`), then the slot lookups and table updates (`add_keyed`). Keeping
//! the table out
//! of the gather loop lets the column loads of many rows overlap. The scan checks, row by row, what it needs: the key
//! has a slot (true of every database meeting the declared foreign keys) and the term fits `i64` (true of every term
//! the reference engine can compute: it multiplies as DECIMAL(18,4)). A row breaking a need stops the scan with
//! `false`; the caller then takes the general path.
//!
//! Meaning: with distinct supplier keys (the primary key), slot `s` of a successful scan (`wv`: low word plus high word
//! times 2^64) is the normal form's SUM of key `keys[s]` over the range (`gs`) and its flag tells whether that group has a row there (`gc`); every
//! qualifying row of the range has a slot and an `i64` term (`range_ok`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::link::query::*;
use crate::agent::common::selection::*;
use crate::agent::common::bitsel::*;
use crate::agent::normal::*;
use crate::agent::cols::*;
use crate::agent::bounds::*;
use crate::agent::keymap::*;

verus! {

/// Rows per block (offsets in a block fit `u32`); also the length of a task's offset buffer.
pub const BLOCK_ROWS: usize = 8192;

/// The shipdate of row `r` lies in the window.
pub open spec fn p_ship(c: Cols, w: DayWindow) -> spec_fn(int) -> bool {
    |r: int| w.lo <= c.ship@[r] && c.ship@[r] < w.hi
}

/// The summed coefficient of row `r` (scale 4).
pub open spec fn rev(c: Cols, r: int) -> int {
    c.price@[r] as int * (100 - c.disc@[r] as int)
}

/// Row `r`'s term for key `k`: its coefficient when its key is `k`, else 0.
pub open spec fn f_key(c: Cols, k: int) -> spec_fn(int) -> int {
    |r: int| if c.supp@[r] as int == k { rev(c, r) } else { 0 }
}

/// The normal form's SUM of key `k` over the rows `[lo, hi)` (opaque: use the `lemma_gs_*` laws).
#[verifier::opaque]
pub open spec fn gs(c: Cols, w: DayWindow, k: int, lo: int, hi: int) -> int {
    gsum(q_spec(qb_of(w)), crows(c).subrange(lo, hi), seq![Val::Int(k)], 0)
}

/// The normal form's row count of key `k` over the rows `[lo, hi)` (the group exists there when positive; opaque).
#[verifier::opaque]
pub open spec fn gc(c: Cols, w: DayWindow, k: int, lo: int, hi: int) -> nat {
    gcount(q_spec(qb_of(w)), crows(c).subrange(lo, hi), seq![Val::Int(k)])
}

/// A key the map gives a slot.
pub open spec fn has_slot(m: KeyMap, k: i64) -> bool {
    exists|s: int| 0 <= s < nslots(m) && #[trigger] slot_key(m, s) == Some(k)
}

/// The term of every qualifying row of `[lo, hi)` fits `i64`.
pub open spec fn terms_ok(c: Cols, w: DayWindow, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi && #[trigger] p_ship(c, w)(r) ==> i64::MIN <= rev(c, r) <= i64::MAX
}

/// The key of every qualifying row of `[lo, hi)` has a slot.
pub open spec fn keyed_ok(c: Cols, w: DayWindow, m: KeyMap, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi && #[trigger] p_ship(c, w)(r) ==> has_slot(m, c.supp@[r])
}

/// High word `j` of a two-word table (an empty `h` stands for all zeros: no SUM has left `i64` yet).
pub open spec fn hv(h: Seq<i64>, j: int) -> int {
    if h.len() == 0 { 0 } else { h[j] as int }
}

/// Slot `j` of a two-word table: `t[j] + h[j] * 2^64`.
pub open spec fn wv(t: Seq<i64>, h: Seq<i64>, j: int) -> int {
    t[j] as int + hv(h, j) * 0x1_0000_0000_0000_0000
}

/// Slots `[a, a + t.len())` of (`t`, `h`, `seen`) over the rows `[lo, hi)`: a slot holding key `k` has the SUM of
/// `k` (low word `t`, high word `h`) and whether `k` has a row there; a slot without a key is zero and unseen.
pub open spec fn table_ok(t: Seq<i64>, h: Seq<i64>, seen: Seq<bool>, c: Cols, w: DayWindow, m: KeyMap, a: int, lo: int, hi: int) -> bool {
    &&& seen.len() == t.len()
    &&& (h.len() == 0 || h.len() == t.len())
    &&& 0 <= a
    &&& a + t.len() <= nslots(m)
    &&& forall|j: int| 0 <= j < t.len() ==> match #[trigger] slot_key(m, a + j) {
            Some(k) => wv(t, h, j) == gs(c, w, k as int, lo, hi) && seen[j] == (gc(c, w, k as int, lo, hi) > 0),
            None => t[j] == 0 && hv(h, j) == 0 && !seen[j],
        }
}

/// `table_ok` of an `i128` table (the merged tables of phase 2: their SUMs never leave `i128`).
pub open spec fn mtable_ok(t: Seq<i128>, seen: Seq<bool>, c: Cols, w: DayWindow, m: KeyMap, a: int, lo: int, hi: int) -> bool {
    &&& seen.len() == t.len()
    &&& 0 <= a
    &&& a + t.len() <= nslots(m)
    &&& forall|j: int| 0 <= j < t.len() ==> match #[trigger] slot_key(m, a + j) {
            Some(k) => t[j] as int == gs(c, w, k as int, lo, hi) && seen[j] == (gc(c, w, k as int, lo, hi) > 0),
            None => t[j] == 0 && !seen[j],
        }
}

/// The empty range has no SUM and no row.
pub proof fn lemma_gs_empty(c: Cols, w: DayWindow, k: int, lo: int)
    requires 0 <= lo <= c.n,
    ensures gs(c, w, k, lo, lo) == 0, gc(c, w, k, lo, lo) == 0,
{
    reveal(gs);
    reveal(gc);
    lemma_empty(q_spec(qb_of(w)), crows(c), lo, seq![Val::Int(k)], 0);
}

/// Adjacent ranges add.
pub proof fn lemma_gs_split(c: Cols, w: DayWindow, k: int, lo: int, mid: int, hi: int)
    requires 0 <= lo <= mid <= hi <= c.n,
    ensures
        gs(c, w, k, lo, hi) == gs(c, w, k, lo, mid) + gs(c, w, k, mid, hi),
        gc(c, w, k, lo, hi) == gc(c, w, k, lo, mid) + gc(c, w, k, mid, hi),
{
    reveal(gs);
    reveal(gc);
    lemma_split(q_spec(qb_of(w)), crows(c), lo, mid, hi, seq![Val::Int(k)], 0);
}

/// Over all rows: the group's SUM and count.
pub proof fn lemma_gs_full(c: Cols, w: DayWindow, k: int)
    ensures
        gs(c, w, k, 0, c.n as int) == gsum(q_spec(qb_of(w)), crows(c), seq![Val::Int(k)], 0),
        gc(c, w, k, 0, c.n as int) == gcount(q_spec(qb_of(w)), crows(c), seq![Val::Int(k)]),
{
    reveal(gs);
    reveal(gc);
    lemma_full_range(crows(c));
}

/// A qualifying row of `[lo, hi)` makes its key's count there positive.
pub proof fn lemma_gc_row(c: Cols, w: DayWindow, r: int, lo: int, hi: int)
    requires 0 <= lo <= r < hi <= c.n, p_ship(c, w)(r),
    ensures gc(c, w, c.supp@[r] as int, lo, hi) > 0,
{
    reveal(gc);
    let g = q_spec(qb_of(w));
    let k = seq![Val::Int(c.supp@[r] as int)];
    lemma_split(g, crows(c), lo, r, hi, k, 0);
    lemma_split(g, crows(c), r, r + 1, hi, k, 0);
    lemma_range_step(g, crows(c), r, r, k, 0);
    lemma_empty(g, crows(c), r, k, 0);
    assert(crows(c)[r] == crow(c, r));
}

/// The stage-1 test values: the shipdate `d` is in the window exactly when `(d + 2^31) - blo < span` (wrapping).
pub open spec fn test_ok(w: DayWindow, blo: u32, span: u32) -> bool {
    &&& blo as int == w.lo as int + 0x8000_0000
    &&& span as int == if w.hi > w.lo { w.hi as int - w.lo as int } else { 0 }
}

/// The stage-1 test values of a window.
pub fn make_test(w: DayWindow) -> (r: (u32, u32))
    ensures test_ok(w, r.0, r.1),
{
    let blo = (w.lo as i64 + 0x8000_0000i64) as u32;
    let span: u32 = if w.hi > w.lo { (w.hi as i64 - w.lo as i64) as u32 } else { 0 };
    (blo, span)
}

/// The normal form's SUM of key `k` over a range is the range sum of the guarded terms.
pub proof fn lemma_gs_range(c: Cols, w: DayWindow, k: int, lo: int, hi: int)
    requires 0 <= lo <= hi <= c.n,
    ensures gs(c, w, k, lo, hi) == range_sum(lo, hi, guard(p_ship(c, w), f_key(c, k))),
    decreases hi - lo,
{
    reveal(gs);
    let g = q_spec(qb_of(w));
    let e = seq![Val::Int(k)];
    if hi == lo {
        lemma_empty(g, crows(c), lo, e, 0);
    } else {
        lemma_gs_range(c, w, k, lo, hi - 1);
        lemma_range_step(g, crows(c), lo, hi - 1, e, 0);
        let r = hi - 1;
        assert(crows(c)[r] == crow(c, r));
        let key = seq![Val::Int(c.supp@[r] as int)];
        assert((g.key)(crow(c, r)) == key);
        if c.supp@[r] as int == k {
            assert(key =~= e);
        } else {
            assert(key[0] != e[0]);
        }
        assert(hit(g, crow(c, r), e) == (p_ship(c, w)(r) && c.supp@[r] as int == k));
        assert((g.arg)(0, crow(c, r)) == rev(c, r));
    }
}

/// The coefficient of a row fits `i128` (both factors are numeric(15,2) coefficients).
pub proof fn lemma_rev_bound(c: Cols, r: int)
    requires cols_wf(c), 0 <= r < c.n,
    ensures
        -1_000_000_000_000_000_100 < 100 - (c.disc@[r] as int),
        100 - (c.disc@[r] as int) < 1_000_000_000_000_000_100,
        -1_000_000_000_000_000_000_000_000_000_000_000 < rev(c, r),
        rev(c, r) < 1_000_000_000_000_000_000_000_000_000_000_000,
{
    let p = c.price@[r] as int;
    let f = 100 - c.disc@[r] as int;
    assert(coeff_ok(c.price@[r]) && coeff_ok(c.disc@[r]));
    assert(-1_000_000_000_000_000_000_000_000_000_000_000 < p * f < 1_000_000_000_000_000_000_000_000_000_000_000)
        by (nonlinear_arith)
        requires -1_000_000_000_000_000 < p < 1_000_000_000_000_000, -1_000_000_000_000_000_100 < f < 1_000_000_000_000_000_100;
}

/// The stage-1 test of the 64-row group from row `q`: bit `j` of the mask is set when row `q + j`'s shipdate lies in
/// the window (a fixed-count loop the compiler turns into vector compares).
pub fn ship_mask(c: &Cols, w: DayWindow, blo: u32, span: u32, q: usize) -> (m: u64)
    requires cols_wf(*c), test_ok(w, blo, span), q + 64 <= c.n,
    ensures mask_of(m, q as int, p_ship(*c, w)),
    no_unwind
{
    // A 64-element view of the group: the compiler drops the per-row bounds checks and unrolls the loop.
    let (_, tail) = c.ship.split_at(q);
    let (g, _) = tail.split_at(64);
    proof {
        assert(g@ =~= c.ship@.subrange(q as int, q + 64));
    }
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|i: int| 0 <= i < 64 implies !#[trigger] bit_set(0u64, i) by {
            let x = i as u64;
            assert((0u64 >> x) & 1u64 == 0u64) by (bit_vector);
        }
    }
    while j < 64
        invariant
            cols_wf(*c),
            test_ok(w, blo, span),
            q + 64 <= c.n,
            g@ == c.ship@.subrange(q as int, q + 64),
            j <= 64,
            forall|i: int| 0 <= i < j ==> #[trigger] bit_set(m, i) == p_ship(*c, w)(q + i),
            forall|i: int| j <= i < 64 ==> !#[trigger] bit_set(m, i),
        decreases 64 - j,
    {
        let d = g[j];
        let biased = (d as i64 + 0x8000_0000i64) as u32;
        let keep = biased.wrapping_sub(blo) < span;
        proof {
            assert(d == c.ship@[q + j]);
            assert(keep == (w.lo <= d && d < w.hi));
        }
        m = mask_set_bit(m, j as u64, keep);
        j = j + 1;
    }
    m
}

/// Stage 1: the rows of `[start, end)` whose shipdate is in the window, as offsets from `start` in `sel`: 64-row
/// groups by mask (`ship_mask`, `append_mask`), the last `< 64` rows one by one.
pub fn select_ship(c: &Cols, w: DayWindow, blo: u32, span: u32, start: usize, end: usize, sel: &mut Vec<u32>) -> (k: usize)
    requires
        cols_wf(*c),
        test_ok(w, blo, span),
        start <= end <= c.n,
        end - start <= BLOCK_ROWS,
        end - start <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        k <= end - start,
        sel_matches(final(sel)@, k as int, start as int, range_filter(start as int, end as int, p_ship(*c, w))),
    no_unwind
{
    let ghost p = p_ship(*c, w);
    let mut k: usize = 0;
    let mut i: usize = start;
    while end - i >= 64
        invariant
            cols_wf(*c),
            start <= i <= end <= c.n,
            end - start <= BLOCK_ROWS,
            end - start <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            p == p_ship(*c, w),
            test_ok(w, blo, span),
            sel_matches(sel@, k as int, start as int, range_filter(start as int, i as int, p)),
        decreases end - i,
    {
        let m = ship_mask(c, w, blo, span, i);
        k = append_mask(m, Ghost(p), Ghost(start as int), (i - start) as u32, sel, k);
        i = i + 64;
    }
    proof {
        lemma_range_filter_len(start as int, i as int, p);
    }
    while i < end
        invariant
            cols_wf(*c),
            start <= i <= end <= c.n,
            end - start <= BLOCK_ROWS,
            end - start <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            k <= i - start,
            p == p_ship(*c, w),
            test_ok(w, blo, span),
            sel_matches(sel@, k as int, start as int, range_filter(start as int, i as int, p)),
        decreases end - i,
    {
        let d = c.ship[i];
        let biased = (d as i64 + 0x8000_0000i64) as u32;
        let keep = biased.wrapping_sub(blo) < span;
        proof {
            assert(keep == (w.lo <= d && d < w.hi));
        }
        let off = (i - start) as u32;
        proof {
            lemma_sel_write(sel@, k as int, start as int, range_filter(start as int, i as int, p), off, keep);
            assert(range_filter(start as int, i + 1, p)
                == if p(i as int) { range_filter(start as int, i as int, p).push(i as int) } else { range_filter(start as int, i as int, p) });
        }
        sel[k] = off;
        k = k + if keep { 1usize } else { 0usize };
        i = i + 1;
    }
    proof {
        lemma_range_filter_len(start as int, end as int, p);
    }
    k
}

/// Row `r`'s indicator for key `k`: 1 when its key is `k`.
pub open spec fn f_one(c: Cols, k: int) -> spec_fn(int) -> int {
    |r: int| if c.supp@[r] as int == k { 1int } else { 0int }
}

/// The normal form's count of key `k` over a range is the range sum of the guarded indicators.
pub proof fn lemma_gc_range(c: Cols, w: DayWindow, k: int, lo: int, hi: int)
    requires 0 <= lo <= hi <= c.n,
    ensures gc(c, w, k, lo, hi) == range_sum(lo, hi, guard(p_ship(c, w), f_one(c, k))),
    decreases hi - lo,
{
    reveal(gc);
    let g = q_spec(qb_of(w));
    let e = seq![Val::Int(k)];
    if hi == lo {
        lemma_empty(g, crows(c), lo, e, 0);
    } else {
        lemma_gc_range(c, w, k, lo, hi - 1);
        lemma_range_step(g, crows(c), lo, hi - 1, e, 0);
        let r = hi - 1;
        assert(crows(c)[r] == crow(c, r));
        let key = seq![Val::Int(c.supp@[r] as int)];
        assert((g.key)(crow(c, r)) == key);
        if c.supp@[r] as int == k {
            assert(key =~= e);
        } else {
            assert(key[0] != e[0]);
        }
        assert(hit(g, crow(c, r), e) == (p_ship(c, w)(r) && c.supp@[r] as int == k));
    }
}

/// Listed row `r` became the entry (`slot`, `term`): the slot holds its key and `term` is its coefficient.
pub open spec fn entry_ok(c: Cols, m: KeyMap, r: int, slot: usize, term: i64) -> bool {
    &&& slot < nslots(m)
    &&& slot_key(m, slot as int) == Some(c.supp@[r])
    &&& term as int == rev(c, r)
}

/// The terms of key `k` among the rows of `l` (0 for a slot without a key).
pub open spec fn slot_sum(m: KeyMap, s: int, c: Cols, l: Seq<int>) -> int {
    match slot_key(m, s) {
        Some(k) => seq_sum(l, f_key(c, k as int)),
        None => 0,
    }
}

/// The rows of key `k` among the rows of `l` (0 for a slot without a key).
pub open spec fn slot_cnt(m: KeyMap, s: int, c: Cols, l: Seq<int>) -> int {
    match slot_key(m, s) {
        Some(k) => seq_sum(l, f_one(c, k as int)),
        None => 0,
    }
}

/// Indicator sums are not negative.
pub proof fn lemma_one_nonneg(c: Cols, k: int, l: Seq<int>)
    ensures seq_sum(l, f_one(c, k)) >= 0,
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_one_nonneg(c, k, l.drop_last());
    }
}

/// Most interleaved passes of `gather_terms` over one block's listed rows.
pub const MAX_STRIDE: usize = 8;

/// The passes over a block's `k` listed rows of `len` rows. One pass in row order when the listed rows are dense (one
/// in 8 rows or more: every 128-byte pair of lines of a 16-byte column holds a listed row, so every line is needed and
/// the hardware's stream prefetch helps) or far apart (fewer than one in 128 rows). Between, `256 * k / len` passes
/// (at most `MAX_STRIDE`): the loads of one pass then lie about 256 rows (4 KiB of a 16-byte column) apart, so the
/// stream prefetch does not fetch the many lines between listed rows; the later passes find the lines that one pass
/// brought in still cached.
pub fn pass_count(k: usize, len: usize) -> (s: usize)
    requires k <= len <= BLOCK_ROWS,
    ensures 1 <= s <= MAX_STRIDE,
    no_unwind
{
    if len == 0 || k * 8 >= len {
        return 1;
    }
    let s = k * 256 / len;
    if s < 2 { 1 } else if s > MAX_STRIDE { MAX_STRIDE } else { s }
}

/// Listed row `s1[t]` became `keys[t]` (its key) and `terms[t]` (its coefficient).
pub open spec fn kt_ok(c: Cols, s1: Seq<int>, keys: Seq<i64>, terms: Seq<i64>, t: int) -> bool {
    &&& keys[t] == c.supp@[s1[t]]
    &&& terms[t] as int == rev(c, s1[t])
}

/// Two indices of one residue class less than `s` apart are equal.
pub proof fn lemma_same_phase(t: int, j: int, s: int)
    requires s >= 1, 0 <= j <= t < j + s, t % s == j % s,
    ensures t == j,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, s);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j, s);
    let d = t / s - j / s;
    assert(t - j == s * d) by (nonlinear_arith)
        requires t == s * (t / s) + t % s, j == s * (j / s) + j % s, t % s == j % s, d == t / s - j / s;
    if d >= 1 {
        assert(s * d >= s) by (nonlinear_arith) requires d >= 1, s >= 1;
    }
    if d <= -1 {
        assert(s * d <= -s) by (nonlinear_arith) requires d <= -1, s >= 1;
    }
}

/// Stage 2a of one block: the key and the term of every listed row (offsets `sel[..k]` from `start`, the list `s1`)
/// into `keys[..k]` and `terms[..k]`, in `stride` interleaved passes (pass `ph` takes the entries `ph, ph + stride,
/// ...`). Only column loads: the slot table is not touched here, so the loads of many rows overlap. `false` when a
/// term leaves `i64`.
pub fn gather_terms(c: &Cols, start: usize, k: usize, sel: &Vec<u32>, Ghost(s1): Ghost<Seq<int>>, stride: usize,
    keys: &mut Vec<i64>, terms: &mut Vec<i64>) -> (ok: bool)
    requires
        cols_wf(*c),
        sel_matches(sel@, k as int, start as int, s1),
        forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < c.n,
        k <= BLOCK_ROWS,
        1 <= stride <= MAX_STRIDE,
        k <= old(keys)@.len(),
        k <= old(terms)@.len(),
    ensures
        final(keys)@.len() == old(keys)@.len(),
        final(terms)@.len() == old(terms)@.len(),
        ok ==> forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(*c, s1, final(keys)@, final(terms)@, t),
    no_unwind
{
    let ghost sd = stride as int;
    let mut ph: usize = 0;
    while ph < stride
        invariant
            cols_wf(*c),
            sel_matches(sel@, k as int, start as int, s1),
            forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < c.n,
            k <= BLOCK_ROWS,
            1 <= stride <= MAX_STRIDE,
            sd == stride as int,
            k <= keys@.len(),
            k <= terms@.len(),
            keys@.len() == old(keys)@.len(),
            terms@.len() == old(terms)@.len(),
            ph <= stride,
            forall|t: int| 0 <= t < k && t % sd < ph ==> #[trigger] kt_ok(*c, s1, keys@, terms@, t),
        decreases stride - ph,
    {
        let mut j: usize = ph;
        proof {
            vstd::arithmetic::div_mod::lemma_small_mod(ph as nat, stride as nat);
            assert forall|t: int| 0 <= t < k && (t % sd < ph || (t % sd == ph && t < j))
                implies #[trigger] kt_ok(*c, s1, keys@, terms@, t) by {
                if t < j {
                    vstd::arithmetic::div_mod::lemma_small_mod(t as nat, stride as nat);
                }
            }
        }
        while j < k
            invariant
                cols_wf(*c),
                sel_matches(sel@, k as int, start as int, s1),
                forall|t: int| 0 <= t < s1.len() ==> 0 <= #[trigger] s1[t] < c.n,
                k <= BLOCK_ROWS,
                1 <= stride <= MAX_STRIDE,
                sd == stride as int,
                k <= keys@.len(),
                k <= terms@.len(),
                keys@.len() == old(keys)@.len(),
                terms@.len() == old(terms)@.len(),
                ph < stride,
                j < k + stride,
                (j as int) % sd == ph as int,
                forall|t: int| 0 <= t < k && (t % sd < ph || (t % sd == ph && t < j))
                    ==> #[trigger] kt_ok(*c, s1, keys@, terms@, t),
            decreases k + stride - j,
        {
            let off = sel[j];
            let ghost r = s1[j as int];
            proof {
                assert(start + off as int == r);
                lemma_rev_bound(*c, r);
            }
            let row = start + off as usize;
            let t = c.price[row] * (100 - c.disc[row]);
            if t < i64::MIN as i128 || t > i64::MAX as i128 {
                return false;
            }
            let ghost k0 = keys@;
            let ghost t0 = terms@;
            keys[j] = c.supp[row];
            terms[j] = t as i64;
            proof {
                assert forall|u: int| 0 <= u < k && (u % sd < ph || (u % sd == ph && u < j + stride))
                    implies #[trigger] kt_ok(*c, s1, keys@, terms@, u) by {
                    if u == j as int {
                    } else {
                        if u % sd == ph && u >= j {
                            lemma_same_phase(u, j as int, sd);
                        }
                        assert(kt_ok(*c, s1, k0, t0, u));
                    }
                }
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(j as int, sd);
                assert((j + stride) as int == sd + j as int);
            }
            j = j + stride;
        }
        ph = ph + 1;
    }
    proof {
        assert forall|t: int| 0 <= t < k implies #[trigger] kt_ok(*c, s1, keys@, terms@, t) by {
            vstd::arithmetic::div_mod::lemma_mod_bound(t, sd);
        }
    }
    true
}

/// `n` zeros (the high words of a table, made when a SUM first leaves `i64`).
pub fn high_words(n: usize) -> (v: Vec<i64>)
    ensures v@.len() == n, forall|i: int| 0 <= i < n ==> #[trigger] v@[i] == 0i64,
{
    let v = vec![0i64; n];
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0i64 by {
            assert(vstd::pervasive::cloned(0i64, v@[i]));
        }
    }
    v
}

/// Stage 2b of one block: adds the gathered entries (`kb[t]`, `tb[t]`) of the listed rows `s1` to the two-word slot
/// table (`table[s] + hi[s] * 2^64`: slot `s`; the slot of a key is `key - base` for `Ident` keys, else `find`) and
/// sets their flags. The low word adds with wrap-around; a wrap moves one unit to the high word (`hi` is made on the
/// first wrap, so it stays empty while every SUM fits `i64`). `false` when a key has no slot (or a high word would
/// leave `i64`, which takes more than 2^63 wraps).
pub fn add_keyed(Ghost(c): Ghost<Cols>, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>, k: usize, kb: &Vec<i64>,
    tb: &Vec<i64>, Ghost(s1): Ghost<Seq<int>>, table: &mut Vec<i64>, hi: &mut Vec<i64>, seen: &mut Vec<bool>,
    Ghost(t0): Ghost<Seq<i64>>, Ghost(h0): Ghost<Seq<i64>>, Ghost(f0): Ghost<Seq<bool>>) -> (ok: bool)
    requires
        map_wf(*m, keys),
        k == s1.len(),
        k <= kb@.len(),
        k <= tb@.len(),
        forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
        old(table)@ == t0,
        old(hi)@ == h0,
        old(seen)@ == f0,
        t0.len() == nslots(*m),
        h0.len() == 0 || h0.len() == nslots(*m),
        f0.len() == nslots(*m),
    ensures
        final(table)@.len() == nslots(*m),
        final(hi)@.len() == 0 || final(hi)@.len() == nslots(*m),
        final(seen)@.len() == nslots(*m),
        ok ==> forall|s: int| 0 <= s < nslots(*m) ==> #[trigger] wv(final(table)@, final(hi)@, s) == wv(t0, h0, s) + slot_sum(*m, s, c, s1),
        ok ==> forall|s: int| 0 <= s < nslots(*m) ==> (#[trigger] final(seen)@[s]) == (f0[s] || slot_cnt(*m, s, c, s1) > 0),
        ok ==> forall|s: int| 0 <= s < nslots(*m) && (#[trigger] slot_key(*m, s)) is None
            ==> final(table)@[s] == t0[s] && hv(final(hi)@, s) == hv(h0, s),
        ok ==> forall|t: int| 0 <= t < k ==> has_slot(*m, c.supp@[#[trigger] s1[t]]),
{
    let ghost mm = *m;
    let ghost ns = nslots(mm);
    proof {
        lemma_slots(mm, keys);
    }
    let mut j: usize = 0;
    proof {
        assert(s1.take(0) =~= Seq::<int>::empty());
    }
    while j < k
        invariant
            map_wf(mm, keys),
            mm == *m,
            ns == nslots(mm),
            k == s1.len(),
            k <= kb@.len(),
            k <= tb@.len(),
            forall|t: int| 0 <= t < k ==> #[trigger] kt_ok(c, s1, kb@, tb@, t),
            t0.len() == ns,
            h0.len() == 0 || h0.len() == ns,
            f0.len() == ns,
            table@.len() == ns,
            hi@.len() == 0 || hi@.len() == ns,
            seen@.len() == ns,
            j <= k,
            forall|s: int, t: int| 0 <= s < nslots(mm) && 0 <= t < nslots(mm) && (#[trigger] slot_key(mm, s)) is Some
                && #[trigger] slot_key(mm, t) == slot_key(mm, s) ==> s == t,
            forall|s: int| 0 <= s < ns ==> #[trigger] wv(table@, hi@, s) == wv(t0, h0, s) + slot_sum(mm, s, c, s1.take(j as int)),
            forall|s: int| 0 <= s < ns ==> (#[trigger] seen@[s]) == (f0[s] || slot_cnt(mm, s, c, s1.take(j as int)) > 0),
            forall|s: int| 0 <= s < ns && (#[trigger] slot_key(mm, s)) is None ==> table@[s] == t0[s] && hv(hi@, s) == hv(h0, s),
            forall|t: int| 0 <= t < j ==> has_slot(mm, c.supp@[#[trigger] s1[t]]),
        decreases k - j,
    {
        let key = kb[j];
        let t = tb[j];
        let ghost r = s1[j as int];
        proof {
            assert(kt_ok(c, s1, kb@, tb@, j as int));
        }
        let s: usize = match m {
            KeyMap::Ident { base, ns } => {
                let d = key as i128 - *base as i128;
                if d < 0 || d >= *ns as i128 {
                    return false;
                }
                proof {
                    assert(keys[d as int] as int == *base as int + d);
                    assert(slot_key(mm, d as int) == Some(key));
                }
                d as usize
            },
            _ => match find(m, key, Ghost(keys)) {
                Some(s) => s,
                None => return false,
            },
        };
        proof {
            assert(entry_ok(c, mm, r, s, t));
        }
        let ghost tb0 = table@;
        let ghost hb0 = hi@;
        let ghost fb = seen@;
        let cur = table[s];
        let nv = cur.wrapping_add(t);
        // `carry`: the wrap of the low word, moved to the high word
        let up = t > 0 && cur > i64::MAX - t;
        let down = t < 0 && cur < i64::MIN - t;
        if up || down {
            if hi.len() == 0 {
                *hi = high_words(table.len());
            }
            let h = hi[s];
            if (up && h == i64::MAX) || (down && h == i64::MIN) {
                return false;
            }
            hi[s] = if up { h + 1 } else { h - 1 };
        }
        table[s] = nv;
        seen[s] = true;
        proof {
            lemma_take_step(s1, j as int);
            // the two words of slot `s` gained `t`
            if up {
                assert(nv as int == cur as int + t as int - 0x1_0000_0000_0000_0000);
                assert(hv(hi@, s as int) == hv(hb0, s as int) + 1);
            } else if down {
                assert(nv as int == cur as int + t as int + 0x1_0000_0000_0000_0000);
                assert(hv(hi@, s as int) == hv(hb0, s as int) - 1);
            } else {
                assert(nv as int == cur as int + t as int);
                assert(hv(hi@, s as int) == hv(hb0, s as int));
            }
            assert(wv(table@, hi@, s as int) == wv(tb0, hb0, s as int) + t as int);
            assert forall|s2: int| 0 <= s2 < ns && s2 != s as int implies
                #[trigger] table@[s2] == tb0[s2] && hv(hi@, s2) == hv(hb0, s2) && seen@[s2] == fb[s2] by {
            }
            assert forall|s2: int| #![trigger wv(table@, hi@, s2)] #![trigger seen@[s2]] 0 <= s2 < ns implies {
                &&& wv(table@, hi@, s2) == wv(t0, h0, s2) + slot_sum(mm, s2, c, s1.take(j + 1))
                &&& seen@[s2] == (f0[s2] || slot_cnt(mm, s2, c, s1.take(j + 1)) > 0)
            } by {
                match slot_key(mm, s2) {
                    Some(k2) => {
                        lemma_seq_sum_push(s1.take(j as int), r, f_key(c, k2 as int));
                        lemma_seq_sum_push(s1.take(j as int), r, f_one(c, k2 as int));
                        lemma_one_nonneg(c, k2 as int, s1.take(j as int));
                        assert(s1.take(j + 1) == s1.take(j as int).push(r));
                        if s2 == s as int {
                            assert(c.supp@[r] == k2);
                            assert(f_one(c, k2 as int)(r) == 1);
                            assert(slot_cnt(mm, s2, c, s1.take(j + 1)) == slot_cnt(mm, s2, c, s1.take(j as int)) + 1);
                        }
                        if s2 != s as int {
                            assert(slot_key(mm, s2) != slot_key(mm, s as int));
                            assert(c.supp@[r] != k2);
                            assert(table@[s2] == tb0[s2]);
                            assert(wv(table@, hi@, s2) == wv(tb0, hb0, s2));
                            assert(seen@[s2] == fb[s2]);
                        }
                    },
                    None => {
                        assert(s2 != s as int);
                        assert(wv(table@, hi@, s2) == wv(tb0, hb0, s2));
                        assert(seen@[s2] == fb[s2]);
                    },
                }
            }
            assert forall|s2: int| 0 <= s2 < ns && (#[trigger] slot_key(mm, s2)) is None implies
                table@[s2] == t0[s2] && hv(hi@, s2) == hv(h0, s2) by {
                assert(s2 != s as int);
            }
            assert(slot_key(mm, s as int) == Some(c.supp@[r]));
            assert(has_slot(mm, c.supp@[s1[j as int]]));
        }
        j = j + 1;
    }
    proof {
        assert(s1.take(k as int) =~= s1);
    }
    true
}

/// The scan of the rows `[lo, hi)` into the two-word table (`table`, `hw`) and `seen` (one entry per slot, all zero /
/// false on entry, `hw` empty; `sel`,
/// `slots`, `terms`: scratch of at least `BLOCK_ROWS` entries). On success the table holds the range's SUM and
/// presence of every slot, and every qualifying row of the range has a slot and an `i64` term.
pub fn scan_range(c: &Cols, w: DayWindow, blo: u32, span: u32, m: &KeyMap, Ghost(keys): Ghost<Seq<i64>>,
    lo: usize, hi: usize, table: &mut Vec<i64>, hw: &mut Vec<i64>, seen: &mut Vec<bool>, sel: &mut Vec<u32>, kb: &mut Vec<i64>,
    terms: &mut Vec<i64>) -> (ok: bool)
    requires
        cols_wf(*c),
        test_ok(w, blo, span),
        map_wf(*m, keys),
        lo <= hi <= c.n,
        old(table)@.len() == nslots(*m),
        old(seen)@.len() == nslots(*m),
        old(hw)@.len() == 0,
        forall|s: int| 0 <= s < nslots(*m) ==> #[trigger] old(table)@[s] == 0i64,
        forall|s: int| 0 <= s < nslots(*m) ==> !#[trigger] old(seen)@[s],
        old(sel)@.len() >= BLOCK_ROWS,
        old(kb)@.len() >= BLOCK_ROWS,
        old(terms)@.len() >= BLOCK_ROWS,
    ensures
        final(table)@.len() == nslots(*m),
        final(seen)@.len() == nslots(*m),
        ok ==> table_ok(final(table)@, final(hw)@, final(seen)@, *c, w, *m, 0, lo as int, hi as int),
        ok ==> terms_ok(*c, w, lo as int, hi as int) && keyed_ok(*c, w, *m, lo as int, hi as int),
{
    let ghost p = p_ship(*c, w);
    let ghost g = q_spec(qb_of(w));
    let ghost ns = nslots(*m);
    proof {
        assert forall|s: int| 0 <= s < ns implies match #[trigger] slot_key(*m, 0 + s) {
            Some(k) => wv(table@, hw@, s) == gs(*c, w, k as int, lo as int, lo as int) && seen@[s] == (gc(*c, w, k as int, lo as int, lo as int) > 0),
            None => table@[s] == 0 && hv(hw@, s) == 0 && !seen@[s],
        } by {
            if let Some(k) = slot_key(*m, 0 + s) {
                lemma_gs_empty(*c, w, k as int, lo as int);
            }
        }
    }
    let mut start: usize = lo;
    while start < hi
        invariant
            cols_wf(*c),
            test_ok(w, blo, span),
            map_wf(*m, keys),
            ns == nslots(*m),
            lo <= start <= hi <= c.n,
            sel@.len() >= BLOCK_ROWS,
            kb@.len() >= BLOCK_ROWS,
            terms@.len() >= BLOCK_ROWS,
            p == p_ship(*c, w),
            g == q_spec(qb_of(w)),
            table@.len() == ns,
            table_ok(table@, hw@, seen@, *c, w, *m, 0, lo as int, start as int),
            terms_ok(*c, w, lo as int, start as int),
            keyed_ok(*c, w, *m, lo as int, start as int),
        decreases hi - start,
    {
        let end = if hi - start > BLOCK_ROWS { start + BLOCK_ROWS } else { hi };
        let k = select_ship(c, w, blo, span, start, end, sel);
        let ghost s1 = range_filter(start as int, end as int, p);
        proof {
            lemma_range_filter_bounds(start as int, end as int, p);
            assert forall|t: int| 0 <= t < s1.len() implies 0 <= #[trigger] s1[t] < c.n && p(s1[t]) by {
                lemma_range_filter_members(start as int, end as int, p, t);
            }
        }
        let stride = pass_count(k, end - start);
        if !gather_terms(c, start, k, sel, Ghost(s1), stride, kb, terms) {
            return false;
        }

        let ghost t0 = table@;
        let ghost h0 = hw@;
        let ghost f0 = seen@;
        if !add_keyed(Ghost(*c), m, Ghost(keys), k, kb, terms, Ghost(s1), table, hw, seen, Ghost(t0), Ghost(h0), Ghost(f0)) {
            return false;
        }
        proof {
            assert forall|s: int| 0 <= s < ns implies match #[trigger] slot_key(*m, 0 + s) {
                Some(kk) => wv(table@, hw@, s) == gs(*c, w, kk as int, lo as int, end as int) && seen@[s] == (gc(*c, w, kk as int, lo as int, end as int) > 0),
                None => table@[s] == 0 && hv(hw@, s) == 0 && !seen@[s],
            } by {
                assert(0 + s == s);
                assert(wv(table@, hw@, s) == wv(t0, h0, s) + slot_sum(*m, s, *c, s1));
                if let Some(kk) = slot_key(*m, s) {
                    let ki = kk as int;
                    lemma_sum_range_filter(start as int, end as int, p, f_key(*c, ki));
                    lemma_sum_range_filter(start as int, end as int, p, f_one(*c, ki));
                    lemma_gs_range(*c, w, ki, start as int, end as int);
                    lemma_gc_range(*c, w, ki, start as int, end as int);
                    lemma_gs_split(*c, w, ki, lo as int, start as int, end as int);
                }
            }
            assert forall|r: int| lo <= r < end && #[trigger] p(r) implies i64::MIN <= rev(*c, r) <= i64::MAX
                && has_slot(*m, c.supp@[r]) by {
                if r >= start {
                    lemma_range_filter_has(start as int, end as int, p, r);
                    let t = choose|t: int| 0 <= t < s1.len() && s1[t] == r;
                    assert(kt_ok(*c, s1, kb@, terms@, t));
                    assert(has_slot(*m, c.supp@[s1[t]]));
                }
            }
        }
        start = end;
    }
    true
}

} // verus!
