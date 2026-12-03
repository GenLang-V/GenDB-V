//! The Q1 scan of a row range `[lo, hi)`: the WHERE filter, the group lookup and the accumulation of every
//! qualifying row into a growable group table (`table::Table`), inside the task that owns the range.
//!
//! Group table: `slots[0..ng)` holds one `Acc` per group key met so far, identified by a representative row
//! (`rep`); keys are pairwise distinct and every qualifying row of `[lo, i)` has its key in the table
//! (`table_ok`). Keys of one-byte returnflag and linestatus are found through `idx`, a direct table of 65536
//! entries indexed by `256 * rf + ls` holding `slot + 1` (0 = absent) (`idx_ok`); other keys through hash chains
//! (`table::chains_ok`). A new key appends a slot. The cost per row does not grow with the number of groups while
//! the hash chains stay short; their length is not bounded.
//!
//! The scan stops early when the table reaches the caller's slot cap (`Full`: the caller grows or flushes the
//! table and resumes, `task::scan_range`), when a qualifying row's charge product leaves `i128` (`RowOverflow`:
//! outside the capacity domain) or, in small mode, when a product leaves 64 bits (`NeedExact`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::numeric::abs;
use crate::link::query::*;
use crate::link::expr::{i128_max, fits_i128, ival};
use crate::gendb_entry::work::text_eq;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::table::*;
use crate::agent::hash::*;

verus! {

/// Entries of the one-byte key index.
pub const IDX_LEN: usize = 65536;

/// Why a scan stopped.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Stop {
    /// Every row of the range was scanned.
    Done,
    /// The row at the stop position qualifies and its charge product overflows `i128`.
    RowOverflow,
    /// The row at the stop position has a product outside 64 bits: the small mode does not apply.
    NeedExact,
    /// The table reached its slot cap after the row before the stop position.
    Full,
}

/// Every used slot is in mode `small`.
pub open spec fn mode_ok(slots: Seq<Acc>, ng: int, small: bool) -> bool {
    forall|s: int| 0 <= s < ng ==> (#[trigger] slots[s]).small == small
}

/// A product inside 64 bits (exec).
#[inline(always)]
pub fn fits64(v: i128) -> (b: bool)
    ensures b == fits_i64(v as int),
    no_unwind
{
    -0x8000_0000_0000_0000i128 <= v && v <= 0x7fff_ffff_ffff_ffffi128
}

/// Returnflag and linestatus of row `r` are one byte each.
pub open spec fn short_key(c: Cols, r: int) -> bool {
    text_at(rf_view(c), r).len() == 1 && text_at(ls_view(c), r).len() == 1
}

/// Index code `256 * rf + ls` of a short key.
pub open spec fn row_code(c: Cols, r: int) -> int {
    text_at(rf_view(c), r)[0] as int * 256 + text_at(ls_view(c), r)[0] as int
}

/// The key of a slot.
pub open spec fn slot_key(c: Cols, a: Acc) -> Row {
    key_of(c, a.rep as int)
}

/// Rows `[lo, i)` of the normal form.
pub open spec fn range_rows(c: Cols, lo: int, i: int) -> Seq<Row> {
    crows(c).subrange(lo, i)
}

/// The group table after scanning `[lo, i)`.
pub open spec fn table_ok(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int) -> bool {
    &&& 0 <= ng <= slots.len()
    &&& forall|s: int| 0 <= s < ng ==> lo <= (#[trigger] slots[s]).rep < i && q1_qual(pd, crow(c, slots[s].rep as int))
    &&& forall|s: int| 0 <= s < ng ==> acc_ok(pd, range_rows(c, lo, i), slot_key(c, #[trigger] slots[s]), slots[s])
    &&& forall|s: int| 0 <= s < ng ==> (#[trigger] slots[s]).cnt <= i - lo
    &&& forall|s: int, t: int| 0 <= s < ng && 0 <= t < ng && s != t ==> slot_key(c, #[trigger] slots[s]) != slot_key(c, #[trigger] slots[t])
    &&& forall|r: int| lo <= r < i && q1_qual(pd, #[trigger] crow(c, r)) ==>
            exists|s: int| 0 <= s < ng && key_of(c, r) == slot_key(c, #[trigger] slots[s])
}

/// The one-byte key index of the table.
pub open spec fn idx_ok(c: Cols, slots: Seq<Acc>, ng: int, idx: Seq<usize>) -> bool {
    &&& idx.len() == IDX_LEN
    &&& forall|code: int| 0 <= code < IDX_LEN && #[trigger] idx[code] != 0 ==>
            idx[code] - 1 < ng && short_key(c, slots[idx[code] - 1].rep as int) && row_code(c, slots[idx[code] - 1].rep as int) == code
    &&& forall|s: int| 0 <= s < ng && short_key(c, (#[trigger] slots[s]).rep as int) ==> idx[row_code(c, slots[s].rep as int)] == s + 1
}

/// Short keys are equal exactly when their codes are.
pub proof fn lemma_short_keys(c: Cols, r1: int, r2: int)
    requires short_key(c, r1), short_key(c, r2),
    ensures (key_of(c, r1) == key_of(c, r2)) == (row_code(c, r1) == row_code(c, r2)),
{
    lemma_crow(c, r1);
    lemma_crow(c, r2);
    let (a1, b1) = (text_at(rf_view(c), r1), text_at(ls_view(c), r1));
    let (a2, b2) = (text_at(rf_view(c), r2), text_at(ls_view(c), r2));
    if row_code(c, r1) == row_code(c, r2) {
        assert(a1[0] == a2[0] && b1[0] == b2[0]) by (nonlinear_arith)
            requires
                a1[0] as int * 256 + b1[0] as int == a2[0] as int * 256 + b2[0] as int,
                0 <= a1[0] < 256, 0 <= a2[0] < 256, 0 <= b1[0] < 256, 0 <= b2[0] < 256;
        assert(a1 =~= a2);
        assert(b1 =~= b2);
    }
    if key_of(c, r1) == key_of(c, r2) {
        assert(key_of(c, r1)[0] == key_of(c, r2)[0]);
        assert(key_of(c, r1)[1] == key_of(c, r2)[1]);
        assert(a1 == a2);
        assert(b1 == b2);
    }
}

/// A key with the same text lengths as a short key is short.
pub proof fn lemma_short_same_key(c: Cols, r1: int, r2: int)
    requires key_of(c, r1) == key_of(c, r2),
    ensures short_key(c, r1) == short_key(c, r2), short_key(c, r1) ==> row_code(c, r1) == row_code(c, r2),
{
    lemma_crow(c, r1);
    lemma_crow(c, r2);
    assert(key_of(c, r1)[0] == key_of(c, r2)[0]);
    assert(key_of(c, r1)[1] == key_of(c, r2)[1]);
}

/// Indexing the scanned rows.
pub proof fn lemma_range_rows(c: Cols, lo: int, i: int)
    requires 0 <= lo <= i < c.n,
    ensures
        range_rows(c, lo, i + 1) == range_rows(c, lo, i).push(crow(c, i)),
        range_rows(c, lo, i).len() == i - lo,
        forall|j: int| 0 <= j < i - lo ==> #[trigger] range_rows(c, lo, i)[j] == crow(c, lo + j),
{
    lemma_crows(c);
    assert(range_rows(c, lo, i + 1) =~= range_rows(c, lo, i).push(crow(c, i)));
}

/// No row of `[lo, i)` belongs to group `k`: its accumulators are zero.
pub proof fn lemma_acc_absent(pd: int, c: Cols, lo: int, i: int, k: Row, rep: usize, small: bool)
    requires
        0 <= lo <= i <= c.n,
        forall|r: int| lo <= r < i ==> !hit(q1_spec(pd), #[trigger] crow(c, r), k),
    ensures acc_ok(pd, range_rows(c, lo, i), k, acc_zero(rep, small)),
    decreases i - lo,
{
    lemma_crows(c);
    if i == lo {
        assert(range_rows(c, lo, i) =~= Seq::<Row>::empty());
        lemma_acc_empty(pd, k, rep, small);
    } else {
        lemma_acc_absent(pd, c, lo, i - 1, k, rep, small);
        lemma_range_rows(c, lo, i - 1);
        lemma_acc_miss(pd, range_rows(c, lo, i - 1), crow(c, i - 1), k, acc_zero(rep, small));
    }
}

/// The empty table before any row.
pub proof fn lemma_table_init(pd: int, c: Cols, lo: int, slots: Seq<Acc>, idx: Seq<usize>)
    requires idx.len() == IDX_LEN, forall|code: int| 0 <= code < IDX_LEN ==> #[trigger] idx[code] == 0,
    ensures table_ok(pd, c, lo, lo, slots, 0), idx_ok(c, slots, 0, idx),
{
}

/// A row that does not qualify leaves the table unchanged.
pub proof fn lemma_table_skip(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int)
    requires
        0 <= lo <= i < c.n,
        table_ok(pd, c, lo, i, slots, ng),
        !q1_qual(pd, crow(c, i)),
    ensures table_ok(pd, c, lo, i + 1, slots, ng),
{
    lemma_range_rows(c, lo, i);
    let g = q1_spec(pd);
    assert forall|s: int| 0 <= s < ng implies acc_ok(pd, range_rows(c, lo, i + 1), slot_key(c, #[trigger] slots[s]), slots[s]) by {
        lemma_acc_miss(pd, range_rows(c, lo, i), crow(c, i), slot_key(c, slots[s]), slots[s]);
    }
}

/// The accumulator a qualifying row of key `key_of(c, i)` starts from: its slot's, or zero for a new key.
pub proof fn lemma_table_hit(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int, s0: int, b: Acc, ng2: int, small: bool)
    requires
        0 <= lo <= i < c.n,
        table_ok(pd, c, lo, i, slots, ng),
        q1_qual(pd, crow(c, i)),
        0 <= s0 < slots.len(),
        (s0 < ng && ng2 == ng && slot_key(c, slots[s0]) == key_of(c, i))
            || (s0 == ng && ng2 == ng + 1 && forall|t: int| 0 <= t < ng ==> slot_key(c, #[trigger] slots[t]) != key_of(c, i)),
        b.rep == (if s0 < ng { slots[s0].rep } else { i as usize }),
        acc_step(if s0 < ng { slots[s0] } else { acc_zero(i as usize, small) }, b,
            q1_arg(0, crow(c, i)), q1_arg(1, crow(c, i)), q1_arg(6, crow(c, i)), q1_arg(2, crow(c, i)), q1_arg(3, crow(c, i))),
    ensures table_ok(pd, c, lo, i + 1, slots.update(s0, b), ng2),
{
    let g = q1_spec(pd);
    let rs = range_rows(c, lo, i);
    let x = crow(c, i);
    let k = key_of(c, i);
    let s2 = slots.update(s0, b);
    lemma_range_rows(c, lo, i);
    lemma_crows(c);
    assert(slot_key(c, b) == k);
    let a0 = if s0 < ng { slots[s0] } else { acc_zero(i as usize, small) };
    if s0 == ng {
        assert forall|r: int| lo <= r < i implies !hit(g, #[trigger] crow(c, r), k) by {
            if hit(g, crow(c, r), k) {
                let t = choose|t: int| 0 <= t < ng && key_of(c, r) == slot_key(c, #[trigger] slots[t]);
                assert(slot_key(c, slots[t]) != k);
            }
        }
        lemma_acc_absent(pd, c, lo, i, k, i as usize, small);
    }
    assert(acc_ok(pd, rs, k, a0));
    assert(hit(g, x, k));
    lemma_acc_hit(pd, rs, x, k, a0, b);
    assert forall|s: int| 0 <= s < ng2 implies acc_ok(pd, range_rows(c, lo, i + 1), slot_key(c, #[trigger] s2[s]), s2[s]) by {
        if s != s0 {
            assert(s2[s] == slots[s]);
            assert(slot_key(c, slots[s]) != k);
            lemma_acc_miss(pd, rs, x, slot_key(c, slots[s]), slots[s]);
        }
    }
    assert forall|s: int| 0 <= s < ng2 implies (#[trigger] s2[s]).cnt <= i + 1 - lo by {
        if s != s0 {
            assert(s2[s] == slots[s]);
        }
    }
    assert forall|s: int, t: int| 0 <= s < ng2 && 0 <= t < ng2 && s != t implies
        slot_key(c, #[trigger] s2[s]) != slot_key(c, #[trigger] s2[t]) by {
        if s == s0 {
            assert(s2[t] == slots[t]);
        } else if t == s0 {
            assert(s2[s] == slots[s]);
        } else {
            assert(s2[s] == slots[s] && s2[t] == slots[t]);
        }
    }
    assert forall|r: int| lo <= r < i + 1 && q1_qual(pd, #[trigger] crow(c, r)) implies
        exists|s: int| 0 <= s < ng2 && key_of(c, r) == slot_key(c, #[trigger] s2[s]) by {
        if r == i {
            assert(key_of(c, r) == slot_key(c, s2[s0]));
        } else {
            let t = choose|t: int| 0 <= t < ng && key_of(c, r) == slot_key(c, #[trigger] slots[t]);
            if t == s0 {
                assert(slot_key(c, s2[s0]) == slot_key(c, slots[s0]));
            } else {
                assert(s2[t] == slots[t]);
            }
        }
    }
    assert forall|s: int| 0 <= s < ng2 implies lo <= (#[trigger] s2[s]).rep < i + 1 && q1_qual(pd, crow(c, s2[s].rep as int)) by {
        if s != s0 {
            assert(s2[s] == slots[s]);
        }
    }
}

/// One slot of the table: its accumulators, its count bound and its representative.
pub proof fn lemma_table_slot(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int, s: int)
    requires table_ok(pd, c, lo, i, slots, ng), 0 <= s < ng,
    ensures
        acc_ok(pd, range_rows(c, lo, i), slot_key(c, slots[s]), slots[s]),
        slots[s].cnt <= i - lo,
        lo <= slots[s].rep < i,
        ng <= slots.len(),
{
}

/// The index after an update of slot `s0` (an existing slot keeps its key; a new slot of a short key is entered).
pub proof fn lemma_idx_hit(c: Cols, slots: Seq<Acc>, ng: int, idx: Seq<usize>, s0: int, b: Acc, ng2: int, idx2: Seq<usize>)
    requires
        idx_ok(c, slots, ng, idx),
        0 <= s0 < slots.len(),
        0 <= ng <= slots.len(),
        (s0 < ng && ng2 == ng && slot_key(c, b) == slot_key(c, slots[s0]) && b.rep == slots[s0].rep && idx2 == idx)
            || (s0 == ng && ng2 == ng + 1 && forall|t: int| 0 <= t < ng ==> slot_key(c, #[trigger] slots[t]) != slot_key(c, b)),
        s0 == ng ==> (if short_key(c, b.rep as int) {
            0 <= row_code(c, b.rep as int) < IDX_LEN && idx2 == idx.update(row_code(c, b.rep as int), (s0 + 1) as usize)
        } else {
            idx2 == idx
        }),
        ng2 <= usize::MAX,
    ensures idx_ok(c, slots.update(s0, b), ng2, idx2),
{
    let s2 = slots.update(s0, b);
    if s0 < ng {
        assert forall|code: int| 0 <= code < IDX_LEN && #[trigger] idx2[code] != 0 implies
            idx2[code] - 1 < ng2 && short_key(c, s2[idx2[code] - 1].rep as int) && row_code(c, s2[idx2[code] - 1].rep as int) == code by {
            let t = idx[code] - 1;
            if t != s0 {
                assert(s2[t] == slots[t]);
            }
        }
        assert forall|s: int| 0 <= s < ng2 && short_key(c, (#[trigger] s2[s]).rep as int) implies idx2[row_code(c, s2[s].rep as int)] == s + 1 by {
            if s != s0 {
                assert(s2[s] == slots[s]);
            }
        }
    } else {
        let r = b.rep as int;
        assert forall|code: int| 0 <= code < IDX_LEN && #[trigger] idx2[code] != 0 implies
            idx2[code] - 1 < ng2 && short_key(c, s2[idx2[code] - 1].rep as int) && row_code(c, s2[idx2[code] - 1].rep as int) == code by {
            if short_key(c, r) && code == row_code(c, r) {
                assert(idx2[code] == s0 + 1);
            } else {
                assert(idx2[code] == idx[code]);
                let t = idx[code] - 1;
                assert(t < ng);
                assert(s2[t] == slots[t]);
            }
        }
        assert forall|s: int| 0 <= s < ng2 && short_key(c, (#[trigger] s2[s]).rep as int) implies idx2[row_code(c, s2[s].rep as int)] == s + 1 by {
            if s != s0 {
                assert(s2[s] == slots[s]);
                let rt = slots[s].rep as int;
                if short_key(c, r) {
                    if row_code(c, rt) == row_code(c, r) {
                        lemma_short_keys(c, rt, r);
                        assert(slot_key(c, slots[s]) == slot_key(c, b));
                    }
                }
            }
        }
    }
}

/// The two numeric(15,2) products of one row: `dp = e * (100 - d)` always fits `i128`.
pub proof fn lemma_dp_bound(e: int, d: int)
    requires coeff_ok_int(e), coeff_ok_int(d),
    ensures
        -0x7fff_ffff_ffff_ffff <= e <= 0x7fff_ffff_ffff_ffff,
        -0x7fff_ffff_ffff_ffff <= 100 - d <= 0x7fff_ffff_ffff_ffff,
        -0x4000_0000_0000_0000_0000_0000_0000_0000 < e * (100 - d) < 0x4000_0000_0000_0000_0000_0000_0000_0000,
{
    let m = 100 - d;
    assert(-1_000_000_000_000_100 < m < 1_000_000_000_000_100);
    assert(-1_000_000_000_000_100 * 1_000_000_000_000_100 < e * m < 1_000_000_000_000_100 * 1_000_000_000_000_100) by (nonlinear_arith)
        requires -1_000_000_000_000_000 < e < 1_000_000_000_000_000, -1_000_000_000_000_100 < m < 1_000_000_000_000_100;
}

/// A product of a 64-bit value and a value below 2^62 in absolute value fits `i128`.
pub proof fn lemma_small_product(a: int, b: int)
    requires
        -0x8000_0000_0000_0000 <= a <= 0x7fff_ffff_ffff_ffff,
        -0x4000_0000_0000_0000 <= b <= 0x4000_0000_0000_0000,
    ensures -0x2000_0000_0000_0000_0000_0000_0000_0000 <= a * b <= 0x2000_0000_0000_0000_0000_0000_0000_0000,
{
    assert(-0x2000_0000_0000_0000_0000_0000_0000_0000 <= a * b <= 0x2000_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires -0x8000_0000_0000_0000 <= a <= 0x8000_0000_0000_0000, -0x4000_0000_0000_0000 <= b <= 0x4000_0000_0000_0000;
}

/// Row `i`'s normal-form arguments are its column coefficients and products.
pub proof fn lemma_row_args(c: Cols, i: int)
    ensures
        q1_arg(0, crow(c, i)) == c.qty@[i] as int,
        q1_arg(1, crow(c, i)) == c.price@[i] as int,
        q1_arg(6, crow(c, i)) == c.disc@[i] as int,
        q1_arg(2, crow(c, i)) == c.price@[i] as int * (100 - c.disc@[i] as int),
        q1_arg(3, crow(c, i)) == c.price@[i] as int * (100 - c.disc@[i] as int) * (100 + c.tax@[i] as int),
        charge(crow(c, i)) == q1_arg(3, crow(c, i)),
        q1_qual(0, crow(c, i)) == (day_of(c.ship@[i]) <= 0),
{
    lemma_crow(c, i);
}

/// The two products of a row from its numeric(15,2) coefficients: `dp = e * (100 - d)` (always in `i128`) and
/// `ch = dp * (100 + t)`, or `None` when `ch` leaves `i128`.
#[inline(always)]
fn products(e: i64, d: i64, t: i64) -> (r: Option<(i128, i128)>)
    requires coeff_ok_int(e as int), coeff_ok_int(d as int), coeff_ok_int(t as int),
    ensures
        r matches Some(v) ==> v.0 as int == e as int * (100 - d as int) && v.1 as int == e as int * (100 - d as int) * (100 + t as int)
            && v.0 != i128::MIN,
        r is None ==> !fits_i128(e as int * (100 - d as int) * (100 + t as int)),
    no_unwind
{
    proof {
        lemma_dp_bound(e as int, d as int);
    }
    // e * (100 - d): both factors fit 64 bits (|e| < 10^15), so this is one widening multiply.
    let dp: i128 = (e as i128) * ((100 - d) as i128);
    let w: i64 = 100 + t;
    if -0x8000_0000_0000_0000i128 <= dp && dp <= 0x7fff_ffff_ffff_ffffi128 {
        proof {
            lemma_small_product(dp as int, w as int);
        }
        Some((dp, (dp as i64 as i128) * (w as i128)))
    } else {
        match dp.checked_mul(w as i128) {
            Some(v) => Some((dp, v)),
            None => None,
        }
    }
}

/// A numeric(15,2) coefficient as a 64-bit value.
#[inline(always)]
pub fn c64(x: i128) -> (r: i64)
    requires coeff_ok(x),
    ensures r as int == x as int, coeff_ok_int(r as int),
    no_unwind
{
    x as i64
}


/// The numeric columns and the shipdate of rows `[lo, hi)` as sub-slices: index `j` is row `lo + j`. Indexing
/// sub-slices of the loop's length lets the compiler drop bounds checks.
#[derive(Clone, Copy)]
pub struct Span {
    pub qty: &'static [i128],
    pub price: &'static [i128],
    pub disc: &'static [i128],
    pub tax: &'static [i128],
    pub ship: &'static [i32],
}

pub open spec fn span_ok(c: Cols, lo: int, hi: int, sp: Span) -> bool {
    &&& sp.qty@ == c.qty@.subrange(lo, hi)
    &&& sp.price@ == c.price@.subrange(lo, hi)
    &&& sp.disc@ == c.disc@.subrange(lo, hi)
    &&& sp.tax@ == c.tax@.subrange(lo, hi)
    &&& sp.ship@ == c.ship@.subrange(lo, hi)
}

/// Elements `[lo, hi)` of a slice.
#[inline(always)]
pub fn sub<T>(s: &'static [T], lo: usize, hi: usize) -> (r: &'static [T])
    requires lo <= hi <= s@.len(),
    ensures r@ == s@.subrange(lo as int, hi as int),
    no_unwind
{
    let (_, t) = s.split_at(lo);
    let (r, _) = t.split_at(hi - lo);
    proof {
        assert(r@ =~= s@.subrange(lo as int, hi as int));
    }
    r
}

/// The span of rows `[lo, hi)`.
#[inline(always)]
pub fn span_of(c: &Cols, lo: usize, hi: usize) -> (sp: Span)
    requires cols_wf(*c), lo <= hi <= c.n,
    ensures span_ok(*c, lo as int, hi as int, sp),
    no_unwind
{
    Span {
        qty: sub(c.qty, lo, hi),
        price: sub(c.price, lo, hi),
        disc: sub(c.disc, lo, hi),
        tax: sub(c.tax, lo, hi),
        ship: sub(c.ship, lo, hi),
    }
}

/// The table after scanning `[lo, i)`: its groups, its indexes and its accumulator mode.
pub open spec fn tab_ok(pd: int, c: Cols, lo: int, i: int, t: Table, small: bool) -> bool {
    &&& table_ok(pd, c, lo, i, t.g.slots@, t.g.slots@.len() as int)
    &&& index_ok(c, t)
    &&& mode_ok(t.g.slots@, t.g.slots@.len() as int, small)
}

/// Row `i`'s texts are the stored byte ranges of its offsets.
pub proof fn lemma_row_texts(c: Cols, i: int)
    requires cols_wf(c), 0 <= i < c.n,
    ensures
        0 <= c.rf_offsets@[i] <= c.rf_offsets@[i + 1] <= c.rf_bytes@.len(),
        0 <= c.ls_offsets@[i] <= c.ls_offsets@[i + 1] <= c.ls_bytes@.len(),
        text_at(rf_view(c), i) == c.rf_bytes@.subrange(c.rf_offsets@[i] as int, c.rf_offsets@[i + 1] as int),
        text_at(ls_view(c), i) == c.ls_bytes@.subrange(c.ls_offsets@[i] as int, c.ls_offsets@[i + 1] as int),
        key_of(c, i) == mk_key(text_at(rf_view(c), i), text_at(ls_view(c), i)),
        row_hash(c, i) == key_hash(text_at(rf_view(c), i), text_at(ls_view(c), i)),
{
    assert(0 <= rf_view(c).offsets[i] <= rf_view(c).offsets[i + 1] <= rf_view(c).bytes.len());
    assert(0 <= ls_view(c).offsets[i] <= ls_view(c).offsets[i + 1] <= ls_view(c).bytes.len());
    lemma_key_of(c, i);
}

/// Adds row `i` to the existing slot `s` of its key.
#[inline(always)]
fn add_to_slot(c: &Cols, lo: usize, i: usize, Ghost(pd): Ghost<int>, small: bool, t: &mut Table, s: usize,
    q: i64, e: i64, d: i64, dp: i128, ch: i128)
    requires
        cols_wf(*c),
        lo <= i < c.n,
        q1_qual(pd, crow(*c, i as int)),
        tab_ok(pd, *c, lo as int, i as int, *old(t), small),
        s < old(t).g.slots@.len(),
        slot_key(*c, old(t).g.slots@[s as int]) == key_of(*c, i as int),
        q as int == q1_arg(0, crow(*c, i as int)), e as int == q1_arg(1, crow(*c, i as int)), d as int == q1_arg(6, crow(*c, i as int)),
        dp as int == q1_arg(2, crow(*c, i as int)), ch as int == q1_arg(3, crow(*c, i as int)),
        coeff_ok_int(q as int), coeff_ok_int(e as int), coeff_ok_int(d as int),
        dp != i128::MIN,
        small ==> fits_i64(dp as int) && fits_i64(ch as int),
    ensures
        tab_ok(pd, *c, lo as int, i + 1, *final(t), small),
{
    let ghost t0 = *t;
    let ghost ng = t.g.slots@.len() as int;
    proof {
        lemma_acc_inv(pd, range_rows(*c, lo as int, i as int), slot_key(*c, t.g.slots@[s as int]), t.g.slots@[s as int]);
        assert(t.g.slots@[s as int].cnt <= i - lo);
        assert(t.g.slots@[s as int].small == small);
    }
    add_row_at(&mut t.g.slots, s, q, e, d, dp, ch);
    proof {
        let b = t.g.slots@[s as int];
        lemma_table_hit(pd, *c, lo as int, i as int, t0.g.slots@, ng, s as int, b, ng, small);
        lemma_index_update(*c, t0, *t, s as int);
        assert forall|u: int| 0 <= u < ng implies (#[trigger] t.g.slots@[u]).small == small by {
            if u != s { assert(t.g.slots@[u] == t0.g.slots@[u]); }
        }
    }
}

/// Adds row `i`, whose key no slot has, as a new slot.
#[inline(always)]
fn add_new_slot(c: &Cols, lo: usize, i: usize, Ghost(pd): Ghost<int>, small: bool, t: &mut Table,
    a0: usize, a1: usize, b0: usize, b1: usize, q: i64, e: i64, d: i64, dp: i128, ch: i128)
    requires
        cols_wf(*c),
        lo <= i < c.n,
        q1_qual(pd, crow(*c, i as int)),
        tab_ok(pd, *c, lo as int, i as int, *old(t), small),
        a0 == c.rf_offsets@[i as int], a1 == c.rf_offsets@[i + 1], b0 == c.ls_offsets@[i as int], b1 == c.ls_offsets@[i + 1],
        forall|s: int| 0 <= s < old(t).g.slots@.len() ==> slot_key(*c, #[trigger] old(t).g.slots@[s]) != key_of(*c, i as int),
        q as int == q1_arg(0, crow(*c, i as int)), e as int == q1_arg(1, crow(*c, i as int)), d as int == q1_arg(6, crow(*c, i as int)),
        dp as int == q1_arg(2, crow(*c, i as int)), ch as int == q1_arg(3, crow(*c, i as int)),
        coeff_ok_int(q as int), coeff_ok_int(e as int), coeff_ok_int(d as int),
        dp != i128::MIN,
        small ==> fits_i64(dp as int) && fits_i64(ch as int),
    ensures
        tab_ok(pd, *c, lo as int, i + 1, *final(t), small),
{
    let ghost t0 = *t;
    let ghost ng = t.g.slots@.len() as int;
    proof {
        lemma_row_texts(*c, i as int);
        lemma_slots_reps(pd, *c, lo as int, i as int, t.g.slots@, ng);
        vstd::slice::axiom_spec_len(c.rf_offsets);
    }
    let h = hash_key(c.rf_bytes, a0, a1, c.ls_bytes, b0, b1);
    let a = new_acc(i, small);
    insert(c, t, a, c.rf_bytes, a0, a1, c.ls_bytes, b0, b1, h);
    let ghost t1 = *t;
    let s0 = t.g.slots.len() - 1;
    proof {
        assert(s0 == ng);
        lemma_table_grow0(pd, *c, lo as int, i as int, t0.g.slots@, ng, a);
        assert(acc_inv(a));
    }
    add_row_at(&mut t.g.slots, s0, q, e, d, dp, ch);
    proof {
        let b = t.g.slots@[s0 as int];
        lemma_table_hit(pd, *c, lo as int, i as int, t1.g.slots@, ng, s0 as int, b, ng + 1, small);
        lemma_index_update(*c, t1, *t, s0 as int);
        assert forall|u: int| 0 <= u < ng + 1 implies (#[trigger] t.g.slots@[u]).small == small by {
            if u != s0 { assert(t.g.slots@[u] == t0.g.slots@[u]); }
        }
    }
}

/// Accumulates qualifying row `i` (coefficients `q, e, d`, products `dp, ch`) into its group, creating the group
/// when its key is new.
#[inline(always)]
fn add_row(c: &Cols, lo: usize, i: usize, Ghost(pd): Ghost<int>, small: bool, t: &mut Table, q: i64, e: i64, d: i64, dp: i128, ch: i128)
    requires
        cols_wf(*c),
        lo <= i < c.n,
        q1_qual(pd, crow(*c, i as int)),
        tab_ok(pd, *c, lo as int, i as int, *old(t), small),
        q as int == q1_arg(0, crow(*c, i as int)), e as int == q1_arg(1, crow(*c, i as int)), d as int == q1_arg(6, crow(*c, i as int)),
        dp as int == q1_arg(2, crow(*c, i as int)), ch as int == q1_arg(3, crow(*c, i as int)),
        coeff_ok_int(q as int), coeff_ok_int(e as int), coeff_ok_int(d as int),
        dp != i128::MIN,
        small ==> fits_i64(dp as int) && fits_i64(ch as int),
    ensures
        tab_ok(pd, *c, lo as int, i + 1, *final(t), small),
{
    hide(tab_ok);
    proof {
        lemma_row_texts(*c, i as int);
    }
    let a0 = c.rf_offsets[i] as usize;
    let a1 = c.rf_offsets[i + 1] as usize;
    let b0 = c.ls_offsets[i] as usize;
    let b1 = c.ls_offsets[i + 1] as usize;
    proof {
        vstd::slice::axiom_spec_len(c.rf_bytes);
        vstd::slice::axiom_spec_len(c.ls_bytes);
        assert(a0 as int == c.rf_offsets@[i as int] && a1 as int == c.rf_offsets@[i + 1]);
        assert(b0 as int == c.ls_offsets@[i as int] && b1 as int == c.ls_offsets@[i + 1]);
        assert(index_ok(*c, *t)) by { reveal(tab_ok); }
    }
    if a1 - a0 == 1 && b1 - b0 == 1 {
        let (found, _code) = find_short(c, t, c.rf_bytes, a0, c.ls_bytes, b0);
        match found {
            Some(s) => add_to_slot(c, lo, i, Ghost(pd), small, t, s, q, e, d, dp, ch),
            None => add_new_slot(c, lo, i, Ghost(pd), small, t, a0, a1, b0, b1, q, e, d, dp, ch),
        }
    } else {
        let h = hash_key(c.rf_bytes, a0, a1, c.ls_bytes, b0, b1);
        match find_long(c, t, c.rf_bytes, a0, a1, c.ls_bytes, b0, b1, h) {
            Some(s) => add_to_slot(c, lo, i, Ghost(pd), small, t, s, q, e, d, dp, ch),
            None => add_new_slot(c, lo, i, Ghost(pd), small, t, a0, a1, b0, b1, q, e, d, dp, ch),
        }
    }
}

/// Pushing an unused slot keeps the table (the slot is beyond `ng`).
pub proof fn lemma_table_grow0(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int, extra: Acc)
    requires table_ok(pd, c, lo, i, slots, ng),
    ensures table_ok(pd, c, lo, i, slots.push(extra), ng),
{
    let s2 = slots.push(extra);
    assert forall|s: int| 0 <= s < ng implies #[trigger] s2[s] == slots[s] by {}
    assert forall|r: int| lo <= r < i && q1_qual(pd, #[trigger] crow(c, r)) implies
        exists|s: int| 0 <= s < ng && key_of(c, r) == slot_key(c, #[trigger] s2[s]) by {
        let s = choose|s: int| 0 <= s < ng && key_of(c, r) == slot_key(c, #[trigger] slots[s]);
        assert(s2[s] == slots[s]);
    }
    assert forall|s: int, u: int| 0 <= s < ng && 0 <= u < ng && s != u implies slot_key(c, #[trigger] s2[s]) != slot_key(c, #[trigger] s2[u]) by {
        assert(s2[s] == slots[s] && s2[u] == slots[u]);
    }
}

/// The slots of a table have distinct representatives in `[lo, i)`: at most `i - lo` of them.
pub proof fn lemma_slots_reps(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, ng: int)
    requires table_ok(pd, c, lo, i, slots, ng), lo <= i,
    ensures ng <= i - lo,
{
    let reps = Seq::new(ng as nat, |s: int| slots[s].rep as int);
    assert forall|s: int, u: int| 0 <= s < ng && 0 <= u < ng && s != u implies reps[s] != reps[u] by {
        assert(slot_key(c, slots[s]) != slot_key(c, slots[u]));
    }
    assert forall|a: int| 0 <= a < reps.len() implies lo <= #[trigger] reps[a] < i by {
        assert(lo <= slots[a].rep < i);
    }
    lemma_injective_range(reps, lo, i);
}

/// `n` distinct integers in `[lo, hi)`: `n <= hi - lo`.
pub proof fn lemma_injective_range(s: Seq<int>, lo: int, hi: int)
    requires
        forall|a: int| 0 <= a < s.len() ==> lo <= #[trigger] s[a] < hi,
        forall|a: int, b: int| 0 <= a < s.len() && 0 <= b < s.len() && a != b ==> s[a] != s[b],
    ensures s.len() <= if hi >= lo { hi - lo } else { 0 },
    decreases hi - lo,
{
    if s.len() > 0 {
        let top = hi - 1;
        if exists|a: int| 0 <= a < s.len() && s[a] == top {
            let a = choose|a: int| 0 <= a < s.len() && s[a] == top;
            let t = s.remove(a);
            assert forall|x: int| 0 <= x < t.len() implies lo <= #[trigger] t[x] < top by {
                if x < a { assert(t[x] == s[x]); } else { assert(t[x] == s[x + 1]); }
            }
            assert forall|x: int, y: int| 0 <= x < t.len() && 0 <= y < t.len() && x != y implies t[x] != t[y] by {
                let sx = if x < a { x } else { x + 1 };
                let sy = if y < a { y } else { y + 1 };
                assert(t[x] == s[sx] && t[y] == s[sy]);
            }
            lemma_injective_range(t, lo, top);
        } else {
            assert forall|x: int| 0 <= x < s.len() implies lo <= #[trigger] s[x] < top by {
                assert(s[x] != top);
            }
            assert(lo <= s[0] < top);
            lemma_injective_range(s, lo, top);
        }
    }
}

/// Accumulates rows `[start, hi)` of the range that began at `lo` into the table. Stops at a qualifying row whose
/// charge leaves `i128` (`RowOverflow`) or, in small mode, whose products leave 64 bits (`NeedExact`), or after the
/// row that brings the table to `cap` slots (`Full`).
#[verifier::spinoff_prover]
pub fn scan_rows(c: &Cols, lo: usize, start: usize, hi: usize, limit: i32, Ghost(pd): Ghost<int>, small: bool, cap: usize, t: &mut Table)
    -> (r: (Stop, usize))
    requires
        cols_wf(*c),
        lo <= start <= hi <= c.n,
        limit as int == pd + 10957,
        tab_ok(pd, *c, lo as int, start as int, *old(t), small),
    ensures
        start <= r.1 <= hi,
        tab_ok(pd, *c, lo as int, r.1 as int, *final(t), small),
        r.0 == Stop::NeedExact ==> r.1 < hi && small,
        r.0 == Stop::Done ==> r.1 == hi,
        r.0 == Stop::Full ==> start < r.1 <= hi,
        r.0 == Stop::RowOverflow ==> r.1 < hi && q1_qual(pd, crow(*c, r.1 as int)) && !fits_i128(charge(crow(*c, r.1 as int))),
{
    hide(tab_ok);
    let sp = span_of(c, lo, hi);
    let len = hi - lo;
    let mut j = start - lo;
    while j < len
        invariant
            cols_wf(*c),
            lo <= start <= hi <= c.n,
            len == hi - lo,
            start - lo <= j <= len,
            span_ok(*c, lo as int, hi as int, sp),
            limit as int == pd + 10957,
            tab_ok(pd, *c, lo as int, lo + j, *t, small),
        decreases len - j,
    {
        let ghost i = lo + j;
        proof {
            lemma_crow(*c, i);
            assert(sp.ship@[j as int] == c.ship@[i]);
        }
        if sp.ship[j] > limit {
            proof {
                reveal(tab_ok);
                lemma_table_skip(pd, *c, lo as int, i, t.g.slots@, t.g.slots@.len() as int);
            }
        } else {
            proof {
                lemma_row_args(*c, i);
                assert(sp.qty@[j as int] == c.qty@[i] && sp.price@[j as int] == c.price@[i]);
                assert(sp.disc@[j as int] == c.disc@[i] && sp.tax@[j as int] == c.tax@[i]);
                assert(coeff_ok(c.qty@[i]) && coeff_ok(c.price@[i]) && coeff_ok(c.disc@[i]) && coeff_ok(c.tax@[i]));
            }
            let q = c64(sp.qty[j]);
            let e = c64(sp.price[j]);
            let d = c64(sp.disc[j]);
            let (dp, ch) = match products(e, d, c64(sp.tax[j])) {
                Some(v) => v,
                None => return (Stop::RowOverflow, lo + j),
            };
            if small && !(fits64(dp) && fits64(ch)) {
                return (Stop::NeedExact, lo + j);
            }
            proof {
                reveal(tab_ok);
            }
            add_row(c, lo, lo + j, Ghost(pd), small, t, q, e, d, dp, ch);
            if t.g.slots.len() >= cap {
                return (Stop::Full, lo + j + 1);
            }
        }
        j = j + 1;
    }
    (Stop::Done, hi)
}

} // verus!
