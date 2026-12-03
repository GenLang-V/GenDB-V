//! The lineitem scan of one row range (`scan_range`, run by `ScanTask`), in blocks of `BLOCK` rows:
//! 1. `select`: per 64-row word a branch-free window mask of the ship dates (`mask64`, vectorized over the 64
//!    stored days), then its set bits in order (`common::tz`); the rows of the block inside the window are listed in
//!    `sel` (offsets from the block start), which is `range_filter(b, e, pwin)` (`common::selection`);
//! 2. `gather_block`: for the listed rows, in three passes: the part keys, the volumes, then the sums, probing the
//!    part key map (`common::keymap`: whether the key has a part row, and that row's promotion bit).
//! Rows outside the window contribute nothing, so the listed rows' contributions are the block's totals
//! (`lemma_tlist_window`).
//!
//! The accumulator (`Acc`) holds the exact counts and, while the absolute volume mass stays below `2^127`
//! (`MASS_CAP`), the exact sums; beyond it the mass sticks at `MASS_CAP` (the SUM leaves `i128`: the statement is
//! outside its capacity domain). `acc_ok(a, t)` relates it to the totals `t` it stands for.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::bounds::*;
use crate::agent::common::keymap::{KeyMap, map_ok, probe, has_key, src_flag, passes};
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array};
use crate::agent::common::selection::*;

verus! {

/// Rows per block of `scan_range` (offsets in a block fit `u32`); also the length of a task's `sel` buffer.
pub const BLOCK: usize = 2048;

/// `2^127 = i128::MAX + 1`: the saturation value of the absolute mass.
pub const MASS_CAP: u128 = 0x8000_0000_0000_0000_0000_0000_0000_0000;

// ------------------------------------------------------------------------------------------------ columns

/// The columns the scan reads.
#[derive(Clone, Copy)]
pub struct ScanCols {
    pub ship: &'static [i32],
    pub pkey: &'static [i64],
    pub price: &'static [i128],
    pub disc: &'static [i128],
    pub nl: usize,
    pub part_key: &'static [i64],
    pub np: usize,
}

/// The slices are the stored columns; the model's facts the scan relies on hold.
pub open spec fn scan_cols_ok(c: ScanCols, sv: StoresView) -> bool {
    &&& c.ship@ == l_ship(sv) && c.pkey@ == l_pkey(sv) && c.price@ == l_price(sv) && c.disc@ == l_disc(sv)
    &&& c.nl == n_l(sv)
    &&& l_ship(sv).len() == n_l(sv) && l_pkey(sv).len() == n_l(sv) && l_price(sv).len() == n_l(sv)
    &&& l_disc(sv).len() == n_l(sv)
    &&& c.part_key@ == p_key(sv) && c.np == n_p(sv)
    &&& domains_ok(sv)
    &&& keys_unique(p_key(sv))
}

/// The window test of row `l`.
pub open spec fn pwin(sv: StoresView, w: Win) -> spec_fn(int) -> bool { |l: int| in_win(sv, w, l) }

// ------------------------------------------------------------------------------------------------ totals of row lists

/// The contribution of row `l` to the totals.
pub open spec fn tot1(sv: StoresView, w: Win, l: int) -> Tot {
    Tot {
        cnt: (f_cnt(sv, w))(l),
        s_all: (f_all(sv, w))(l),
        a_all: (f_abs(sv, w))(l),
        n_pr: (f_npr(sv, w))(l),
        s_pr: (f_pr(sv, w))(l),
        a_pr: (f_apr(sv, w))(l),
    }
}

pub open spec fn tot_zero() -> Tot { Tot { cnt: 0, s_all: 0, a_all: 0, n_pr: 0, s_pr: 0, a_pr: 0 } }

/// The totals of the rows listed in `s`.
pub open spec fn tlist(sv: StoresView, w: Win, s: Seq<int>) -> Tot
    decreases s.len(),
{
    if s.len() == 0 { tot_zero() } else { tot_plus(tlist(sv, w, s.drop_last()), tot1(sv, w, s.last())) }
}

/// One more listed row.
pub proof fn lemma_tlist_push(sv: StoresView, w: Win, s: Seq<int>, x: int)
    ensures tlist(sv, w, s.push(x)) == tot_plus(tlist(sv, w, s), tot1(sv, w, x)),
{
    assert(s.push(x).drop_last() =~= s);
}

/// One more row of a range.
pub proof fn lemma_tot_step(sv: StoresView, w: Win, lo: int, hi: int)
    requires lo <= hi,
    ensures tot(sv, w, lo, hi + 1) == tot_plus(tot(sv, w, lo, hi), tot1(sv, w, hi)),
{
}

/// The totals of the window rows of a range listed in order are the range's totals.
pub proof fn lemma_tlist_window(sv: StoresView, w: Win, b: int, e: int)
    requires b <= e,
    ensures tlist(sv, w, range_filter(b, e, pwin(sv, w))) == tot(sv, w, b, e),
    decreases e - b,
{
    let p = pwin(sv, w);
    if e > b {
        lemma_tlist_window(sv, w, b, e - 1);
        lemma_tot_step(sv, w, b, e - 1);
        let s = range_filter(b, e - 1, p);
        if p(e - 1) {
            lemma_tlist_push(sv, w, s, e - 1);
        } else {
            assert(tot1(sv, w, e - 1) == tot_zero());
        }
    } else {
        assert(range_filter(b, e, p) =~= Seq::<int>::empty());
    }
}

/// Totals with the bounds of real ones: non-negative counts and masses bounding the sums.
pub open spec fn tot_sane(t: Tot) -> bool {
    &&& 0 <= t.n_pr <= t.cnt
    &&& 0 <= t.a_pr <= t.a_all
    &&& -t.a_all <= t.s_all <= t.a_all
    &&& -t.a_pr <= t.s_pr <= t.a_pr
}

// ------------------------------------------------------------------------------------------------ the accumulator

/// Running totals (see the module header).
#[derive(Clone, Copy)]
pub struct Acc {
    pub cnt: u64,
    pub n_pr: u64,
    pub s_all: i128,
    pub s_pr: i128,
    pub mass: u128,
}

/// `a` stands for the totals `t`.
pub open spec fn acc_ok(a: Acc, t: Tot) -> bool {
    &&& tot_sane(t)
    &&& a.cnt as int == t.cnt
    &&& a.n_pr as int == t.n_pr
    &&& a.mass as int == if t.a_all < MASS_CAP as int { t.a_all } else { MASS_CAP as int }
    &&& t.a_all < MASS_CAP as int ==> a.s_all as int == t.s_all && a.s_pr as int == t.s_pr
}

/// The accumulator of no rows.
pub fn acc_new() -> (a: Acc)
    ensures acc_ok(a, tot_zero()),
    no_unwind
{
    Acc { cnt: 0, n_pr: 0, s_all: 0, s_pr: 0, mass: 0 }
}

/// Merges the accumulators of two disjoint row sets.
pub fn acc_merge(x: Acc, y: Acc, Ghost(t1): Ghost<Tot>, Ghost(t2): Ghost<Tot>) -> (r: Acc)
    requires acc_ok(x, t1), acc_ok(y, t2), t1.cnt + t2.cnt <= 0xffff_ffff_ffff_ffff,
    ensures acc_ok(r, tot_plus(t1, t2)),
    no_unwind
{
    let cnt = x.cnt + y.cnt;
    let n_pr = x.n_pr + y.n_pr;
    if x.mass >= MASS_CAP - y.mass {
        Acc { cnt, n_pr, s_all: 0, s_pr: 0, mass: MASS_CAP }
    } else {
        Acc { cnt, n_pr, s_all: x.s_all + y.s_all, s_pr: x.s_pr + y.s_pr, mass: x.mass + y.mass }
    }
}

// ------------------------------------------------------------------------------------------------ selection

/// The window test of 64 consecutive stored days as a mask: bit `u` is day `ch[u]` (branch-free; the compiler
/// vectorizes it since the slice length is known).
fn mask64(ch: &[i32], x: &Window) -> (m: u64)
    requires ch@.len() == 64, window_wf(*x),
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == in_window(*x, ch@[u as int]),
    no_unwind
{
    let mut m: u64 = 0;
    let mut u: usize = 0;
    proof {
        assert forall|v: u64| v < 64 implies !#[trigger] bit(0u64, v) by { lemma_bit_zero(v); }
    }
    while u < 64
        invariant
            ch@.len() == 64, u <= 64, window_wf(*x),
            forall|v: u64| v < 64 ==> #[trigger] bit(m, v) == (v < u && in_window(*x, ch@[v as int])),
        decreases 64 - u,
    {
        let keep = day_in(x, ch[u]);
        let b: u64 = if keep { 1 } else { 0 };
        let ghost m0 = m;
        m = m | (b << (u as u64));
        proof {
            assert forall|v: u64| v < 64 implies #[trigger] bit(m, v) == (v < u + 1 && in_window(*x, ch@[v as int])) by {
                lemma_bit_set(m0, b, u as u64, v);
            }
        }
        u = u + 1;
    }
    m
}

/// The window mask of the rows `w..we` (at most 64): bit `u` is row `w + u`.
fn word_mask(c: &ScanCols, x: &Window, w: usize, we: usize, Ghost(sv): Ghost<StoresView>) -> (m: u64)
    requires scan_cols_ok(*c, sv), window_wf(*x), w < we <= c.nl, we - w <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < we - w && in_win(sv, win_of(*x), w + u)),
    no_unwind
{
    if we - w == 64 {
        let (_, tail) = c.ship.split_at(w);
        let (ch, _) = tail.split_at(64);
        let m = mask64(ch, x);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (u < we - w && in_win(sv, win_of(*x), w + u)) by {
                assert(ch@[u as int] == tail@[u as int]);
                assert(tail@[u as int] == l_ship(sv)[w + u]);
            }
        }
        m
    } else {
        let mut m: u64 = 0;
        let mut j = w;
        proof {
            assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
        }
        while j < we
            invariant
                scan_cols_ok(*c, sv), window_wf(*x), w <= j <= we <= c.nl, we - w <= 64,
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < j - w && in_win(sv, win_of(*x), w + u)),
            decreases we - j,
        {
            let keep = day_in(x, c.ship[j]);
            let b: u64 = if keep { 1 } else { 0 };
            let t = (j - w) as u64;
            let ghost m0 = m;
            m = m | (b << t);
            proof {
                assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (u < j + 1 - w && in_win(sv, win_of(*x), w + u)) by {
                    lemma_bit_set(m0, b, t, u);
                }
            }
            j = j + 1;
        }
        m
    }
}

/// A range filter does not grow over rows that fail the condition.
proof fn lemma_rf_skip(b: int, x: int, y: int, p: spec_fn(int) -> bool)
    requires b <= x <= y, forall|l: int| x <= l < y ==> !#[trigger] p(l),
    ensures range_filter(b, y, p) == range_filter(b, x, p),
    decreases y - x,
{
    if y > x {
        lemma_rf_skip(b, x, y - 1, p);
    }
}

/// A range filter lists at most the rows of its range.
proof fn lemma_rf_len(b: int, e: int, p: spec_fn(int) -> bool)
    requires b <= e,
    ensures range_filter(b, e, p).len() <= e - b,
    decreases e - b,
{
    if e > b {
        lemma_rf_len(b, e - 1, p);
    }
}

// ------------------------------------------------------------------------------------------------ one range

/// `|vol| < 10^31` for every lineitem row (numeric(15,2) factors).
pub open spec fn vol_bound() -> int { 10_000_000_000_000_000_000_000_000_000_000 }

proof fn lemma_vol_bound(sv: StoresView, l: int)
    requires domains_ok(sv), 0 <= l < n_l(sv),
    ensures -vol_bound() < vol(sv, l) < vol_bound(),
{
    let pr = l_price(sv)[l] as int;
    let dc = l_disc(sv)[l] as int;
    assert(num15(l_price(sv)[l]) && num15(l_disc(sv)[l]));
    assert(-10_000_000_000_000_000_000_000_000_000_000 < pr * (100 - dc) < 10_000_000_000_000_000_000_000_000_000_000)
        by (nonlinear_arith)
        requires -1_000_000_000_000_000 < pr < 1_000_000_000_000_000, -1_000_000_000_000_000 < dc < 1_000_000_000_000_000;
}

/// The part key map of the lineitem pass: it answers for the part key column, its flags are the promotion bits,
/// and its filter passes the part key of every lineitem row inside the window.
pub open spec fn map_for(m: KeyMap, sv: StoresView, w: Win) -> bool {
    &&& map_ok(m, p_key(sv))
    &&& forall|a: int| 0 <= a < n_p(sv) ==> #[trigger] src_flag(m.src, a) == promo(sv, a)
    &&& forall|r: int| 0 <= r < n_l(sv) && in_win(sv, w, r) ==> passes(*m.filt, #[trigger] l_pkey(sv)[r])
}

/// The totals of the listed rows (inside the window, at most `BLOCK` of them), exactly (their absolute mass stays
/// far below `2^127`), in three branch-light passes over the list: the part keys, the volumes, then the sums with
/// the probes of the part key map.
fn gather_block(c: &ScanCols, m: &KeyMap, b: usize, k: usize, sel: &Vec<u32>, pkb: &mut Vec<i64>, vb: &mut Vec<i128>,
    Ghost(sv): Ghost<StoresView>, Ghost(w): Ghost<Win>, Ghost(s): Ghost<Seq<int>>) -> (r: Acc)
    requires
        scan_cols_ok(*c, sv), map_for(*m, sv, w),
        sel_matches(sel@, k as int, b as int, s),
        forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < c.nl && in_win(sv, w, s[i]),
        k <= BLOCK, old(pkb)@.len() == BLOCK, old(vb)@.len() == BLOCK,
    ensures
        acc_ok(r, tlist(sv, w, s)),
        final(pkb)@.len() == BLOCK, final(vb)@.len() == BLOCK,
    no_unwind
{
    // pass 1: the part keys of the listed rows
    let mut t: usize = 0;
    while t < k
        invariant
            scan_cols_ok(*c, sv), sel_matches(sel@, k as int, b as int, s), k <= BLOCK, pkb@.len() == BLOCK, t <= k,
            forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < c.nl,
            forall|i: int| 0 <= i < t ==> #[trigger] pkb@[i] == l_pkey(sv)[s[i]],
        decreases k - t,
    {
        let off = sel[t];
        proof { assert(b + off as int == s[t as int]); }
        let r = b + off as usize;
        pkb[t] = c.pkey[r];
        t = t + 1;
    }
    // pass 2: their volumes
    let mut t: usize = 0;
    while t < k
        invariant
            scan_cols_ok(*c, sv), sel_matches(sel@, k as int, b as int, s), k <= BLOCK, vb@.len() == BLOCK, t <= k,
            forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < c.nl,
            forall|i: int| 0 <= i < t ==> #[trigger] vb@[i] as int == vol(sv, s[i]),
        decreases k - t,
    {
        let off = sel[t];
        proof { assert(b + off as int == s[t as int]); }
        let r = b + off as usize;
        let pr = c.price[r];
        let dc = c.disc[r];
        proof {
            assert(num15(l_price(sv)[r as int]) && num15(l_disc(sv)[r as int]));
            assert(-10_000_000_000_000_000_000_000_000_000_000 < (pr as int) * (100 - dc as int)
                < 10_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
                requires -1_000_000_000_000_000 < (pr as int) < 1_000_000_000_000_000,
                    -1_000_000_000_000_000 < (dc as int) < 1_000_000_000_000_000;
        }
        vb[t] = pr * (100 - dc);
        t = t + 1;
    }
    // pass 3: the sums
    let mut cnt: u64 = 0;
    let mut npr: u64 = 0;
    let mut sa: i128 = 0;
    let mut sp: i128 = 0;
    let mut ma: u128 = 0;
    let mut t: usize = 0;
    proof { assert(s.take(0) =~= Seq::<int>::empty()); }
    while t < k
        invariant
            scan_cols_ok(*c, sv), map_for(*m, sv, w),
            sel_matches(sel@, k as int, b as int, s), k <= BLOCK, t <= k,
            pkb@.len() == BLOCK, vb@.len() == BLOCK,
            forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < c.nl && in_win(sv, w, s[i]),
            forall|i: int| 0 <= i < k ==> #[trigger] pkb@[i] == l_pkey(sv)[s[i]],
            forall|i: int| 0 <= i < k ==> #[trigger] vb@[i] as int == vol(sv, s[i]),
            acc_ok(Acc { cnt, n_pr: npr, s_all: sa, s_pr: sp, mass: ma }, tlist(sv, w, s.take(t as int))),
            tlist(sv, w, s.take(t as int)).a_all <= t * vol_bound(),
            tlist(sv, w, s.take(t as int)).cnt <= t,
        decreases k - t,
    {
        let ghost l = s[t as int];
        let ghost t0 = tlist(sv, w, s.take(t as int));
        proof {
            lemma_take_step(s, t as int);
            lemma_tlist_push(sv, w, s.take(t as int), l);
            lemma_vol_bound(sv, l);
            assert(t * vol_bound() + vol_bound() <= BLOCK * vol_bound()) by (nonlinear_arith)
                requires t < k, k <= BLOCK;
        }
        proof { assert(passes(*m.filt, l_pkey(sv)[l])); }
        let (found, fpr) = probe(m, pkb[t], Ghost(p_key(sv)));
        let promo = found && fpr;
        let v: i128 = if found { vb[t] } else { 0 };
        let pv: i128 = if promo { v } else { 0 };
        let av: u128 = if v < 0 { (-v) as u128 } else { v as u128 };
        proof {
            if found {
                assert(has_key(p_key(sv), l_pkey(sv)[l]));
                let a = choose|a: int| 0 <= a < p_key(sv).len() && #[trigger] p_key(sv)[a] == l_pkey(sv)[l];
                lemma_part_is(sv, l, a);
                assert(src_flag(m.src, a) == fpr);
                assert(crate::agent::line::promo(sv, a) == fpr);
            } else {
                assert forall|q: int| 0 <= q < n_p(sv) implies #[trigger] p_key(sv)[q] != l_pkey(sv)[l] by {
                    if p_key(sv)[q] == l_pkey(sv)[l] { assert(has_key(p_key(sv), l_pkey(sv)[l])); }
                }
                lemma_no_part(sv, l);
            }
            assert(tot1(sv, w, l).cnt == if found { 1int } else { 0int });
            assert(tot1(sv, w, l).s_all == v as int);
            assert(tot1(sv, w, l).a_all == av as int);
            assert(tot1(sv, w, l).s_pr == pv as int);
        }
        cnt = cnt + if found { 1u64 } else { 0u64 };
        npr = npr + if promo { 1u64 } else { 0u64 };
        sa = sa + v;
        sp = sp + pv;
        ma = ma + av;
        t = t + 1;
    }
    proof { assert(s.take(k as int) =~= s); }
    Acc { cnt, n_pr: npr, s_all: sa, s_pr: sp, mass: ma }
}

/// The scan inputs of a task: the columns, the window, and the part key map.
pub open spec fn scan_inputs_ok(c: ScanCols, x: Window, m: KeyMap, sv: StoresView) -> bool {
    &&& scan_cols_ok(c, sv)
    &&& window_wf(x)
    &&& map_for(m, sv, win_of(x))
}

/// The elements of a range filter satisfy the condition.
proof fn lemma_range_filter_members(lo: int, hi: int, p: spec_fn(int) -> bool, i: int)
    requires 0 <= i < range_filter(lo, hi, p).len(),
    ensures p(range_filter(lo, hi, p)[i]),
    decreases hi - lo,
{
    if hi > lo {
        let s = range_filter(lo, hi - 1, p);
        if i < s.len() {
            lemma_range_filter_members(lo, hi - 1, p, i);
            if p(hi - 1) {
                assert(range_filter(lo, hi, p)[i] == s[i]);
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ fused scan (eager)

/// The rows of `[b, e)` inside the window, as offsets from `b` in `sel`.
fn select(c: &ScanCols, x: &Window, table: &[u8; 64], b: usize, e: usize, sel: &mut Vec<u32>, Ghost(sv): Ghost<StoresView>)
    -> (k: usize)
    requires
        scan_cols_ok(*c, sv), window_wf(*x), table@.len() == 64,
        b <= e <= c.nl, e - b <= BLOCK, old(sel)@.len() == BLOCK,
    ensures
        final(sel)@.len() == BLOCK,
        sel_matches(final(sel)@, k as int, b as int, range_filter(b as int, e as int, pwin(sv, win_of(*x)))),
    no_unwind
{
    let ghost p = pwin(sv, win_of(*x));
    let mut k: usize = 0;
    let mut w = b;
    while w < e
        invariant
            scan_cols_ok(*c, sv), window_wf(*x), table@.len() == 64,
            b <= w <= e <= c.nl, e - b <= BLOCK, sel@.len() == BLOCK,
            p == pwin(sv, win_of(*x)),
            sel_matches(sel@, k as int, b as int, range_filter(b as int, w as int, p)),
        decreases e - w,
    {
        let we = if e - w > 64 { w + 64 } else { e };
        let mut m = word_mask(c, x, w, we, Ghost(sv));
        let ghost mut q: int = 0;
        while m != 0
            invariant
                scan_cols_ok(*c, sv), window_wf(*x), table@.len() == 64,
                b <= w < we <= e <= c.nl, we - w <= 64, e - b <= BLOCK, sel@.len() == BLOCK,
                p == pwin(sv, win_of(*x)),
                0 <= q <= we - w,
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (q <= u < we - w && in_win(sv, win_of(*x), w + u)),
                sel_matches(sel@, k as int, b as int, range_filter(b as int, w + q, p)),
            decreases we - w - q,
        {
            proof { lemma_first_bit(m); }
            let t = tz64(m, table) as u64;
            proof {
                assert(bit(m, t));
                assert forall|l: int| w + q <= l < w + t implies !#[trigger] p(l) by {
                    let u = (l - w) as u64;
                    assert(!bit(m, u));
                }
                lemma_rf_skip(b as int, w + q, w + t, p);
                lemma_rf_len(b as int, w + t, p);
            }
            let ghost m1 = m;
            m = m & (m - 1);
            proof {
                assert(m1 - 1 == sub(m1, 1));
                assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u < we - w && in_win(sv, win_of(*x), w + u)) by {
                    lemma_clear_lowest(m1, t, u);
                }
            }
            let off = (w + t as usize - b) as u32;
            proof {
                lemma_sel_write(sel@, k as int, b as int, range_filter(b as int, w + t, p), off, true);
                assert(range_filter(b as int, w + t + 1, p) == range_filter(b as int, w + t, p).push(w + t));
            }
            sel[k] = off;
            k = k + 1;
            proof { q = t + 1; }
        }
        proof {
            assert forall|l: int| w + q <= l < we implies !#[trigger] p(l) by {
                let u = (l - w) as u64;
                lemma_bit_zero(u);
                assert(!bit(m, u));
            }
            lemma_rf_skip(b as int, w + q, we as int, p);
        }
        w = we;
    }
    k
}

/// The totals of the rows `[lo, hi)`.
pub fn scan_range(c: &ScanCols, x: &Window, m: &KeyMap, lo: usize, hi: usize, sel: &mut Vec<u32>,
    pkb: &mut Vec<i64>, vb: &mut Vec<i128>, Ghost(sv): Ghost<StoresView>) -> (acc: Acc)
    requires
        scan_inputs_ok(*c, *x, *m, sv),
        lo <= hi <= c.nl, old(sel)@.len() == BLOCK, old(pkb)@.len() == BLOCK, old(vb)@.len() == BLOCK,
    ensures
        final(sel)@.len() == BLOCK, final(pkb)@.len() == BLOCK, final(vb)@.len() == BLOCK,
        acc_ok(acc, tot(sv, win_of(*x), lo as int, hi as int)),
    no_unwind
{
    let ghost w = win_of(*x);
    let ghost p = pwin(sv, w);
    let table = tz_table_array();
    let mut acc = acc_new();
    let mut b = lo;
    proof { lemma_tot_empty(sv, w, lo as int); }
    while b < hi
        invariant
            scan_inputs_ok(*c, *x, *m, sv), table@.len() == 64,
            lo <= b <= hi <= c.nl, sel@.len() == BLOCK, pkb@.len() == BLOCK, vb@.len() == BLOCK,
            w == win_of(*x), p == pwin(sv, w),
            acc_ok(acc, tot(sv, w, lo as int, b as int)),
        decreases hi - b,
    {
        let e = if hi - b > BLOCK { b + BLOCK } else { hi };
        let k = select(c, x, &table, b, e, sel, Ghost(sv));
        let ghost s = range_filter(b as int, e as int, p);
        proof {
            lemma_range_filter_bounds(b as int, e as int, p);
            assert forall|i: int| 0 <= i < s.len() implies 0 <= #[trigger] s[i] < c.nl && in_win(sv, w, s[i]) by {
                lemma_range_filter_members(b as int, e as int, p, i);
            }
            lemma_tot_bounds(sv, w, lo as int, b as int);
            lemma_rf_len(b as int, e as int, p);
        }
        proof {
            lemma_tlist_window(sv, w, b as int, e as int);
            lemma_tot_split(sv, w, lo as int, b as int, e as int);
            lemma_tot_bounds(sv, w, b as int, e as int);
        }
        let ba = gather_block(c, m, b, k, sel, pkb, vb, Ghost(sv), Ghost(w), Ghost(s));
        acc = acc_merge(acc, ba, Ghost(tot(sv, w, lo as int, b as int)), Ghost(tlist(sv, w, s)));
        b = e;
    }
    acc
}

/// One scan task: the rows `lo..hi`, window test and gather fused per block (its block buffers are allocated inside
/// the task).
pub struct ScanTask {
    pub cols: ScanCols,
    pub win: Window,
    pub map: Arc<KeyMap>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for ScanTask {
    type Output = Acc;

    open spec fn pre(&self) -> bool {
        &&& scan_inputs_ok(self.cols, self.win, *self.map, self.sv@)
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: Acc) -> bool {
        acc_ok(out, tot(self.sv@, win_of(self.win), self.lo as int, self.hi as int))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Acc) {
        let ScanTask { cols, win, map, lo, hi, sv } = self;
        let mut sel: Vec<u32> = vec![0u32; BLOCK];
        let mut pkb: Vec<i64> = vec![0i64; BLOCK];
        let mut vb: Vec<i128> = vec![0i128; BLOCK];
        scan_range(&cols, &win, &*map, lo, hi, &mut sel, &mut pkb, &mut vb, sv)
    }
}

// ------------------------------------------------------------------------------------------------ window masks

/// Rows per chunk: the unit of the mask pass and of the gather and filter cuts (a multiple of `BLOCK`; small enough
/// that a chunk full of window rows does not dominate a task).
pub const CHUNK: usize = 16_384;

/// Start row of chunk `j` (the last chunk ends at `nl`).
pub open spec fn crow(j: int, nl: int) -> int { if j * CHUNK < nl { j * CHUNK } else { nl } }

/// The chunks of `nl` rows.
pub open spec fn nchunks(nl: int) -> int { nl / (CHUNK as int) + if nl % (CHUNK as int) != 0 { 1int } else { 0int } }

/// Chunk `j` starts at `j * CHUNK` and ends at the next chunk's start or at `nl`; past the last chunk is `nl`.
pub proof fn lemma_chunk(j: int, nl: int)
    requires 0 <= nl, 0 <= j <= nchunks(nl),
    ensures
        j < nchunks(nl) ==> j * CHUNK < nl && crow(j, nl) == j * CHUNK
            && crow(j + 1, nl) == (if nl - j * CHUNK > CHUNK { j * CHUNK + CHUNK } else { nl }),
        j == nchunks(nl) ==> crow(j, nl) == nl,
        0 <= crow(j, nl) <= nl, crow(0, nl) == 0,
{
    let q = nl / 16384;
    let r = nl % 16384;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nl, 16384);
    assert(nl == 16384 * q + r && 0 <= r < 16384);
    assert(0 <= q);
    if j < nchunks(nl) {
        assert(j * 16384 < nl) by (nonlinear_arith)
            requires nl == 16384 * q + r, 0 <= r < 16384, 0 <= j, j < q + (if r != 0 { 1int } else { 0int }), 0 <= q;
        assert((j + 1) * 16384 == j * 16384 + 16384) by (nonlinear_arith);
    } else {
        assert(j * 16384 >= nl) by (nonlinear_arith)
            requires nl == 16384 * q + r, 0 <= r < 16384, j == q + (if r != 0 { 1int } else { 0int }), 0 <= q;
    }
    assert(0 <= j * 16384) by (nonlinear_arith) requires 0 <= j;
}

/// The window masks of the rows `lo..hi`: bit `u` of the words (64 rows per word) is row `lo + u`'s window test;
/// bits from `hi - lo` on are clear.
pub open spec fn masks_ok(m: Seq<u64>, sv: StoresView, w: Win, lo: int, hi: int) -> bool {
    &&& 64 * m.len() >= hi - lo
    &&& forall|u: int| 0 <= u < 64 * m.len() ==> #[trigger] word_bit(m, u) == (u < hi - lo && in_win(sv, w, lo + u))
}

/// No row of `lo..hi` is inside the window.
pub open spec fn no_hit(sv: StoresView, w: Win, lo: int, hi: int) -> bool {
    forall|r: int| lo <= r < hi ==> !#[trigger] in_win(sv, w, r)
}

/// The mask pass's result of one chunk: its masks, their set-bit count, whether any bit is set.
pub type Chunk = (Vec<u64>, u64, bool);

/// The chunks: chunk `j` covers `crow(j)..crow(j + 1)`; its flag is false only without a window row.
pub open spec fn chunks_ok(ch: Seq<Chunk>, sv: StoresView, w: Win, nl: int) -> bool {
    &&& ch.len() == nchunks(nl)
    &&& forall|j: int| 0 <= j < ch.len() ==> masks_ok((#[trigger] ch[j]).0@, sv, w, crow(j, nl), crow(j + 1, nl))
    &&& forall|j: int| 0 <= j < ch.len() && !(#[trigger] ch[j]).2 ==> no_hit(sv, w, crow(j, nl), crow(j + 1, nl))
}

/// Row `lo + 64 q + u` is bit `u` of word `q`.
pub proof fn lemma_word_pos(q: int, u: int)
    requires 0 <= q, 0 <= u < 64,
    ensures (64 * q + u) / 64 == q, (64 * q + u) % 64 == u,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(64 * q + u, 64, q, u);
}

/// A multiple of 64 plus a multiple of 64.
pub proof fn lemma_mod64_add(x: int, y: int)
    requires x % 64 == 0, y % 64 == 0, 0 <= x, 0 <= y,
    ensures (x + y) % 64 == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y, 64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x + y, 64, x / 64 + y / 64, 0);
}

/// The number of set bits of a word (for cost decisions only; no proof relies on it).
#[inline(always)]
fn popcount(m: u64) -> (r: u64)
    no_unwind
{
    let a = m.wrapping_sub((m >> 1u64) & 0x5555_5555_5555_5555u64);
    let b = (a & 0x3333_3333_3333_3333u64).wrapping_add((a >> 2u64) & 0x3333_3333_3333_3333u64);
    let c = (b.wrapping_add(b >> 4u64)) & 0x0f0f_0f0f_0f0f_0f0fu64;
    c.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64
}

/// One mask task: the window masks of the rows `lo..hi`, their set-bit count, and whether any is set.
pub struct MaskTask {
    pub cols: ScanCols,
    pub win: Window,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for MaskTask {
    type Output = (Vec<u64>, u64, bool);

    open spec fn pre(&self) -> bool {
        &&& scan_cols_ok(self.cols, self.sv@)
        &&& window_wf(self.win)
        &&& self.lo <= self.hi <= self.cols.nl
    }

    open spec fn post(&self, out: (Vec<u64>, u64, bool)) -> bool {
        &&& masks_ok(out.0@, self.sv@, win_of(self.win), self.lo as int, self.hi as int)
        &&& !out.2 ==> no_hit(self.sv@, win_of(self.win), self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<u64>, u64, bool)) {
        let MaskTask { cols, win, lo, hi, sv } = self;
        let ghost sv = sv@;
        let ghost w = win_of(win);
        let nw = (hi - lo) / 64 + if (hi - lo) % 64 != 0 { 1 } else { 0 };
        let mut masks: Vec<u64> = vec![0u64; nw];
        let mut hits: u64 = 0;
        let mut any = false;
        let mut q: usize = 0;
        while q < nw
            invariant
                scan_cols_ok(cols, sv), window_wf(win), w == win_of(win), lo <= hi <= cols.nl,
                nw == (hi - lo) / 64 + if (hi - lo) % 64 != 0 { 1int } else { 0int },
                masks@.len() == nw, q <= nw,
                forall|u: int| 0 <= u < 64 * q ==> #[trigger] word_bit(masks@, u) == (u < hi - lo && in_win(sv, w, lo + u)),
                !any ==> forall|u: int| 0 <= u < 64 * q && u < hi - lo ==> !in_win(sv, w, #[trigger] (lo + u)),
            decreases nw - q,
        {
            let ws = lo + 64 * q;
            let we = if hi - ws > 64 { ws + 64 } else { hi };
            let m = word_mask(&cols, &win, ws, we, Ghost(sv));
            let ghost m0 = masks@;
            masks[q] = m;
            proof {
                assert forall|u: int| 0 <= u < 64 * (q + 1) implies #[trigger] word_bit(masks@, u) == (u < hi - lo && in_win(sv, w, lo + u)) by {
                    let qq = u / 64;
                    let uu = u % 64;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u, 64);
                    if qq < q {
                        assert(masks@[qq] == m0[qq]);
                        assert(word_bit(masks@, u) == word_bit(m0, u));
                    } else {
                        assert(qq == q);
                        assert(bit(m, uu as u64) == (uu < we - ws && in_win(sv, w, ws + uu)));
                    }
                }
                if !any && m == 0 {
                    assert forall|u: int| 0 <= u < 64 * (q + 1) && u < hi - lo implies !in_win(sv, w, #[trigger] (lo + u)) by {
                        if u >= 64 * q {
                            let uu = (u - 64 * q) as u64;
                            lemma_bit_zero(uu);
                            assert(!bit(m, uu));
                        }
                    }
                }
            }
            hits = hits.wrapping_add(popcount(m));
            any = any || m != 0;
            q = q + 1;
        }
        proof {
            if !any {
                assert forall|r: int| lo <= r < hi implies !#[trigger] in_win(sv, w, r) by {
                    assert(!in_win(sv, w, lo + (r - lo)));
                }
            }
        }
        (masks, hits, any)
    }
}

// ------------------------------------------------------------------------------------------------ selection from masks

/// The rows of `[b, e)` inside the window, as offsets from `b` in `sel`, read from the masks `m` of `lo..hi`
/// (`b - lo` a multiple of 64; `e - lo` too unless `e == hi`).
fn select_m(c: &ScanCols, m: &Vec<u64>, lo: usize, hi: usize, table: &[u8; 64], b: usize, e: usize, sel: &mut Vec<u32>,
    Ghost(sv): Ghost<StoresView>, Ghost(w): Ghost<Win>) -> (k: usize)
    requires
        scan_cols_ok(*c, sv), table@.len() == 64, masks_ok(m@, sv, w, lo as int, hi as int),
        lo <= b <= e <= hi <= c.nl, (b - lo) % 64 == 0, e == hi || (e - lo) % 64 == 0,
        e - b <= BLOCK, old(sel)@.len() == BLOCK,
    ensures
        final(sel)@.len() == BLOCK,
        sel_matches(final(sel)@, k as int, b as int, range_filter(b as int, e as int, pwin(sv, w))),
    no_unwind
{
    let ghost p = pwin(sv, w);
    let mut k: usize = 0;
    let mut ws = b;
    while ws < e
        invariant
            scan_cols_ok(*c, sv), table@.len() == 64, masks_ok(m@, sv, w, lo as int, hi as int),
            lo <= b <= ws <= e <= hi <= c.nl, ws == e || (ws - lo) % 64 == 0, e == hi || (e - lo) % 64 == 0,
            e - b <= BLOCK, sel@.len() == BLOCK,
            p == pwin(sv, w),
            sel_matches(sel@, k as int, b as int, range_filter(b as int, ws as int, p)),
        decreases e - ws,
    {
        let we = if e - ws > 64 { ws + 64 } else { e };
        let qi = (ws - lo) / 64;
        proof {
            assert(64 * m@.len() >= hi - lo);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod((ws - lo) as int, 64);
            assert(64 * qi == ws - lo);
            assert(qi < m@.len());
        }
        let mut mw = m[qi];
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(mw, u) == (u < we - ws && in_win(sv, w, ws + u)) by {
                lemma_word_pos(qi as int, u as int);
                assert(word_bit(m@, 64 * qi + u) == ((64 * qi + u) < hi - lo && in_win(sv, w, lo + (64 * qi + u))));
                assert(word_bit(m@, 64 * qi + u) == bit(mw, u));
                // a bit inside the word is a row before hi; before e unless e == hi (e - lo is then a multiple of 64)
                if e < hi && ws + u < hi {
                    assert(ws + 64 <= e) by {
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((e - lo) as int, 64);
                        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((ws - lo) as int, 64);
                        assert((e - lo) / 64 > (ws - lo) / 64);
                    }
                }
            }
        }
        let ghost mut q: int = 0;
        while mw != 0
            invariant
                scan_cols_ok(*c, sv), table@.len() == 64,
                b <= ws < we <= e <= c.nl, we - ws <= 64, e - b <= BLOCK, sel@.len() == BLOCK,
                p == pwin(sv, w),
                0 <= q <= we - ws,
                forall|u: u64| u < 64 ==> #[trigger] bit(mw, u) == (q <= u < we - ws && in_win(sv, w, ws + u)),
                sel_matches(sel@, k as int, b as int, range_filter(b as int, ws + q, p)),
            decreases we - ws - q,
        {
            proof { lemma_first_bit(mw); }
            let t = tz64(mw, table) as u64;
            proof {
                assert(bit(mw, t));
                assert forall|l: int| ws + q <= l < ws + t implies !#[trigger] p(l) by {
                    let u = (l - ws) as u64;
                    assert(!bit(mw, u));
                }
                lemma_rf_skip(b as int, ws + q, ws + t, p);
                lemma_rf_len(b as int, ws + t, p);
            }
            let ghost m1 = mw;
            mw = mw & (mw - 1);
            proof {
                assert(m1 - 1 == sub(m1, 1));
                assert forall|u: u64| u < 64 implies #[trigger] bit(mw, u) == (t + 1 <= u < we - ws && in_win(sv, w, ws + u)) by {
                    lemma_clear_lowest(m1, t, u);
                }
            }
            let off = (ws + t as usize - b) as u32;
            proof {
                lemma_sel_write(sel@, k as int, b as int, range_filter(b as int, ws + t, p), off, true);
                assert(range_filter(b as int, ws + t + 1, p) == range_filter(b as int, ws + t, p).push(ws + t));
            }
            sel[k] = off;
            k = k + 1;
            proof { q = t + 1; }
        }
        proof {
            assert forall|l: int| ws + q <= l < we implies !#[trigger] p(l) by {
                let u = (l - ws) as u64;
                lemma_bit_zero(u);
                assert(!bit(mw, u));
            }
            lemma_rf_skip(b as int, ws + q, we as int, p);
            if we < e {
                lemma_mod64_add((ws - lo) as int, 64);
            }
        }
        ws = we;
    }
    k
}

// ------------------------------------------------------------------------------------------------ gather tasks

/// A range without window rows has no totals.
pub proof fn lemma_tot_no_hit(sv: StoresView, w: Win, lo: int, hi: int)
    requires lo <= hi, no_hit(sv, w, lo, hi),
    ensures tot(sv, w, lo, hi) == tot_zero(),
    decreases hi - lo,
{
    if hi > lo {
        lemma_tot_no_hit(sv, w, lo, hi - 1);
        lemma_tot_step(sv, w, lo, hi - 1);
        assert(!in_win(sv, w, hi - 1));
    }
}


// ------------------------------------------------------------------------------------------------ gather units

/// Blocks per chunk: a gather task covers a range of units, a unit being a block of a chunk, so that tasks split
/// chunks dense in window rows.
pub const UPC: usize = 8;

/// The first row of unit `u` (`BLOCK` rows each), cut at `nl`.
pub open spec fn urow(u: int, nl: int) -> int { if u * (BLOCK as int) < nl { u * (BLOCK as int) } else { nl } }

/// Unit `u` lies in chunk `u / UPC`; its rows are `urow(u)..urow(u + 1)`.
pub proof fn lemma_unit(u: int, nl: int)
    requires 0 <= u, 0 <= nl,
    ensures
        0 <= urow(u, nl) <= urow(u + 1, nl) <= nl,
        u * (BLOCK as int) < nl ==> {
            let j = u / (UPC as int);
            &&& 0 <= j < nchunks(nl)
            &&& crow(j, nl) == j * CHUNK
            &&& urow(u, nl) == u * (BLOCK as int)
            &&& u * (BLOCK as int) - j * CHUNK == (u % (UPC as int)) * (BLOCK as int)
            &&& crow(j, nl) <= urow(u, nl) < crow(j + 1, nl)
            &&& urow(u + 1, nl) == if u * (BLOCK as int) + (BLOCK as int) < crow(j + 1, nl) { u * (BLOCK as int) + (BLOCK as int) } else { crow(j + 1, nl) }
        },
{
    let j = u / 8;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u, 8);
    assert(u * 2048 == j * 16384 + (u % 8) * 2048) by (nonlinear_arith) requires u == 8 * j + u % 8;
    assert(u * 2048 + 2048 == (u + 1) * 2048) by (nonlinear_arith);
    if u * 2048 < nl {
        assert(0 <= u % 8 < 8);
        assert(j >= 0) by (nonlinear_arith) requires u >= 0, u == 8 * j + u % 8, 0 <= u % 8 < 8;
        assert(j * 16384 <= u * 2048);
        assert(u * 2048 + 2048 <= (j + 1) * 16384) by (nonlinear_arith) requires u * 2048 == j * 16384 + (u % 8) * 2048, u % 8 < 8;
        lemma_chunk_of(j, nl);
    }
}

/// A chunk that holds a row lies among the chunks.
proof fn lemma_chunk_of(j: int, nl: int)
    requires 0 <= j, j * CHUNK < nl,
    ensures j < nchunks(nl), crow(j, nl) == j * CHUNK,
        crow(j + 1, nl) == if (j + 1) * CHUNK < nl { (j + 1) * CHUNK } else { nl },
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nl, 16384);
    if j >= nchunks(nl) {
        assert(j * 16384 >= nl) by (nonlinear_arith)
            requires j >= nl / 16384 + if nl % 16384 != 0 { 1int } else { 0int }, nl == 16384 * (nl / 16384) + nl % 16384,
                0 <= nl % 16384 < 16384;
    }
}

/// The units' rows: from 0, ending at `nl` after `UPC` units per chunk.
pub proof fn lemma_units_end(nch: int, nl: int)
    requires 0 <= nl, nch == nchunks(nl),
    ensures urow(0, nl) == 0, urow(nch * (UPC as int), nl) == nl,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(nl, 16384);
    assert(nch * 8 * 2048 >= nl) by (nonlinear_arith)
        requires nch == nl / 16384 + if nl % 16384 != 0 { 1int } else { 0int }, nl == 16384 * (nl / 16384) + nl % 16384,
            0 <= nl % 16384 < 16384;
}

/// Units in order have rows in order.
pub proof fn lemma_urow_mono(a: int, b: int, nl: int)
    requires 0 <= a <= b, 0 <= nl,
    ensures urow(a, nl) <= urow(b, nl),
{
    assert(a * 2048 <= b * 2048) by (nonlinear_arith) requires a <= b;
}

/// The totals of the units `u_lo..u_hi`.
pub fn gather_units(c: &ScanCols, x: &Window, m: &KeyMap, ch: &Vec<Chunk>, u_lo: usize, u_hi: usize,
    Ghost(sv): Ghost<StoresView>) -> (acc: Acc)
    requires
        scan_inputs_ok(*c, *x, *m, sv),
        chunks_ok(ch@, sv, win_of(*x), c.nl as int),
        u_lo <= u_hi <= UPC * ch@.len(),
    ensures acc_ok(acc, tot(sv, win_of(*x), urow(u_lo as int, c.nl as int), urow(u_hi as int, c.nl as int))),
{
    let ghost w = win_of(*x);
    let ghost p = pwin(sv, w);
    let ghost nl = c.nl as int;
    let table = tz_table_array();
    let mut sel: Vec<u32> = vec![0u32; BLOCK];
    let mut pkb: Vec<i64> = vec![0i64; BLOCK];
    let mut vb: Vec<i128> = vec![0i128; BLOCK];
    let mut acc = acc_new();
    proof { lemma_unit(u_lo as int, nl); lemma_tot_empty(sv, w, urow(u_lo as int, nl)); }
    let mut u = u_lo;
    while u < u_hi
        invariant
            scan_inputs_ok(*c, *x, *m, sv), chunks_ok(ch@, sv, w, nl), nl == c.nl,
            u_lo <= u <= u_hi <= UPC * ch@.len(), table@.len() == 64,
            sel@.len() == BLOCK, pkb@.len() == BLOCK, vb@.len() == BLOCK,
            w == win_of(*x), p == pwin(sv, w),
            acc_ok(acc, tot(sv, w, urow(u_lo as int, nl), urow(u as int, nl))),
            urow(u_lo as int, nl) <= urow(u as int, nl),
        decreases u_hi - u,
    {
        proof {
            lemma_unit(u as int, nl);
            lemma_urow_mono(u_lo as int, u as int, nl);
            lemma_tot_split(sv, w, urow(u_lo as int, nl), urow(u as int, nl), urow(u + 1, nl));
        }
        if u < c.nl / BLOCK + 1 && u * BLOCK < c.nl {
            let b = u * BLOCK;
            let j = u / UPC;
            proof { lemma_chunk(j as int, nl); }
            let lo = j * CHUNK;
            let hi = if c.nl - lo > CHUNK { lo + CHUNK } else { c.nl };
            let e = if hi - b > BLOCK { b + BLOCK } else { hi };
            proof {
                assert(lo as int == crow(j as int, nl));
                assert(hi as int == crow(j + 1, nl));
                assert(b as int == urow(u as int, nl));
                assert(e as int == urow(u + 1, nl));
                assert(chunks_ok(ch@, sv, w, nl));
            }
            if !ch[j].2 {
                proof {
                    assert(no_hit(sv, w, lo as int, hi as int));
                    lemma_tot_no_hit(sv, w, b as int, e as int);
                    assert(tot(sv, w, b as int, e as int) == tot_zero());
                }
            } else {
                let cm = &ch[j].0;
                proof {
                    assert(masks_ok(cm@, sv, w, lo as int, hi as int));
                    assert((b - lo) as int == (u as int % (UPC as int)) * (BLOCK as int));
                    assert((b - lo) % 64 == 0) by (nonlinear_arith) requires (b - lo) as int == (u as int % 8) * 2048;
                    if e < hi {
                        assert((e - lo) % 64 == 0) by (nonlinear_arith) requires (b - lo) % 64 == 0, e == b + 2048;
                    }
                }
                let k = select_m(c, cm, lo, hi, &table, b, e, &mut sel, Ghost(sv), Ghost(w));
                let ghost s = range_filter(b as int, e as int, p);
                proof {
                    lemma_range_filter_bounds(b as int, e as int, p);
                    assert forall|i: int| 0 <= i < s.len() implies 0 <= #[trigger] s[i] < c.nl && in_win(sv, w, s[i]) by {
                        lemma_range_filter_members(b as int, e as int, p, i);
                    }
                    lemma_rf_len(b as int, e as int, p);
                    lemma_tlist_window(sv, w, b as int, e as int);
                    lemma_tot_bounds(sv, w, b as int, e as int);
                    lemma_tot_bounds(sv, w, urow(u_lo as int, nl), b as int);
                }
                let ba = gather_block(c, m, b, k, &sel, &mut pkb, &mut vb, Ghost(sv), Ghost(w), Ghost(s));
                proof { lemma_tot_bounds(sv, w, urow(u_lo as int, nl), e as int); }
                acc = acc_merge(acc, ba, Ghost(tot(sv, w, urow(u_lo as int, nl), b as int)), Ghost(tlist(sv, w, s)));
            }
        } else {
            proof {
                assert(urow(u as int, nl) == nl && urow(u + 1, nl) == nl) by (nonlinear_arith)
                    requires u as int * 2048 >= nl || u as int >= nl / 2048 + 1, nl >= 0;
                lemma_tot_empty(sv, w, nl);
            }
        }
        u = u + 1;
    }
    acc
}

/// One gather task: the units `u_lo..u_hi`.
pub struct GatherTask {
    pub cols: ScanCols,
    pub win: Window,
    pub map: Arc<KeyMap>,
    pub chunks: Arc<Vec<Chunk>>,
    pub u_lo: usize,
    pub u_hi: usize,
    pub sv: Ghost<StoresView>,
}

impl WorkerTask for GatherTask {
    type Output = Acc;

    open spec fn pre(&self) -> bool {
        &&& scan_inputs_ok(self.cols, self.win, *self.map, self.sv@)
        &&& chunks_ok((*self.chunks)@, self.sv@, win_of(self.win), self.cols.nl as int)
        &&& self.u_lo <= self.u_hi <= UPC * (*self.chunks)@.len()
    }

    open spec fn post(&self, out: Acc) -> bool {
        acc_ok(out, tot(self.sv@, win_of(self.win), urow(self.u_lo as int, self.cols.nl as int), urow(self.u_hi as int, self.cols.nl as int)))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.u_lo as u64, self.u_hi as u64)
    }

    fn run(self) -> (out: Acc) {
        let GatherTask { cols, win, map, chunks, u_lo, u_hi, sv } = self;
        gather_units(&cols, &win, &*map, &*chunks, u_lo, u_hi, sv)
    }
}

} // verus!
