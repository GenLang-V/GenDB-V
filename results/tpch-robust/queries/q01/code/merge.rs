//! Merging group tables of adjacent row ranges, restricted to a range of key partitions.
//!
//! `rtable_ok(pd, c, lo, i, slots, pf, p0, p1)` is a group table over rows `[lo, i)` that holds exactly the keys
//! whose range partition (`key_part`: between two adjacent splitter rows of `pf`) lies in `[p0, p1)`: the whole
//! table is `[0, pnum(pf))`, one partition `[p, p + 1)`. Range partitions follow the key order
//! (`lemma_part_order`), so sorted partitions concatenate into sorted output. `merge_table` merges a worker's table over `[lo, hi)` into the table over `[0, lo)` of
//! the same partitions: each worker slot is looked up through the table's indexes (`table::find_short` /
//! `find_long`, by the worker's key copy and hash); a match combines the accumulators (`combine`), a new key is
//! appended (its rows all lie in `[lo, hi)`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::numeric::abs;
use crate::link::query::*;
use crate::link::expr::i128_max;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::hash::*;
use crate::agent::sort::*;

verus! {

/// Group `k` has no row in `rs`.
pub open spec fn no_hit(pd: int, rs: Seq<Row>, k: Row) -> bool {
    forall|j: int| 0 <= j < rs.len() ==> !hit(q1_spec(pd), #[trigger] rs[j], k)
}

/// No row of `rs` belongs to `k`: its accumulators are zero.
pub proof fn lemma_no_hit_zero(pd: int, rs: Seq<Row>, k: Row)
    requires no_hit(pd, rs, k),
    ensures
        gcount(q1_spec(pd), rs, k) == 0,
        forall|j: int| #[trigger] gsum(q1_spec(pd), rs, k, j) == 0,
        forall|j: int| #[trigger] gabs(q1_spec(pd), rs, k, j) == 0,
    decreases rs.len(),
{
    let g = q1_spec(pd);
    if rs.len() > 0 {
        let d = rs.drop_last();
        assert forall|j: int| 0 <= j < d.len() implies !hit(g, #[trigger] d[j], k) by {
            assert(d[j] == rs[j]);
        }
        lemma_no_hit_zero(pd, d, k);
        assert(!hit(g, rs[rs.len() - 1], k));
    }
    assert forall|j: int| #[trigger] gsum(g, rs, k, j) == 0 by {
        lemma_zero_count(g, rs, k, j);
    }
    assert forall|j: int| #[trigger] gabs(g, rs, k, j) == 0 by {
        lemma_zero_count(g, rs, k, j);
    }
}

/// Accumulators over `rs1` stay those over `rs1 + rs2` when `rs2` has no row of the group, and accumulators over
/// `rs2` are those over `rs1 + rs2` when `rs1` has none.
pub proof fn lemma_acc_extend(pd: int, rs1: Seq<Row>, rs2: Seq<Row>, k: Row, a: Acc)
    ensures
        acc_ok(pd, rs1, k, a) && no_hit(pd, rs2, k) ==> acc_ok(pd, rs1 + rs2, k, a),
        acc_ok(pd, rs2, k, a) && no_hit(pd, rs1, k) ==> acc_ok(pd, rs1 + rs2, k, a),
{
    let g = q1_spec(pd);
    lemma_append(g, rs1, rs2, k, 0);
    lemma_append(g, rs1, rs2, k, 1);
    lemma_append(g, rs1, rs2, k, 2);
    lemma_append(g, rs1, rs2, k, 3);
    lemma_append(g, rs1, rs2, k, 6);
    if no_hit(pd, rs2, k) {
        lemma_no_hit_zero(pd, rs2, k);
    }
    if no_hit(pd, rs1, k) {
        lemma_no_hit_zero(pd, rs1, k);
    }
}

/// A group has at most as many rows as the relation.
pub proof fn lemma_gcount_le(pd: int, rs: Seq<Row>, k: Row)
    ensures gcount(q1_spec(pd), rs, k) <= rs.len(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_gcount_le(pd, rs.drop_last(), k);
    }
}

/// `b` combines `a1` (rows `rs1`) and `a2` (rows `rs2`), both in the same mode.
pub open spec fn combined(a1: Acc, a2: Acc, b: Acc) -> bool {
    &&& b.rep == a1.rep
    &&& b.small == a1.small
    &&& b.cnt as int == a1.cnt as int + a2.cnt as int
    &&& b.sum_qty as int == a1.sum_qty as int + a2.sum_qty as int
    &&& b.sum_price as int == a1.sum_price as int + a2.sum_price as int
    &&& b.sum_disc as int == a1.sum_disc as int + a2.sum_disc as int
    &&& within(b.sum_qty, b.cnt) && within(b.sum_price, b.cnt) && within(b.sum_disc, b.cnt)
    &&& if a1.small {
        &&& !b.over_dp && !b.over_ch
        &&& b.sum_dp as int == a1.sum_dp as int + a2.sum_dp as int
        &&& b.sum_ch as int == a1.sum_ch as int + a2.sum_ch as int
    } else {
        &&& b.over_dp == (a1.over_dp || a2.over_dp || a1.mass_dp as int + a2.mass_dp as int > i128_max())
        &&& (!b.over_dp ==> b.mass_dp as int == a1.mass_dp as int + a2.mass_dp as int && b.sum_dp as int == a1.sum_dp as int + a2.sum_dp as int)
        &&& b.over_ch == (a1.over_ch || a2.over_ch || a1.mass_ch as int + a2.mass_ch as int > i128_max())
        &&& (!b.over_ch ==> b.mass_ch as int == a1.mass_ch as int + a2.mass_ch as int && b.sum_ch as int == a1.sum_ch as int + a2.sum_ch as int)
    }
}

/// Combined accumulators are the accumulators of the concatenated rows.
pub proof fn lemma_combined(pd: int, rs1: Seq<Row>, rs2: Seq<Row>, k: Row, a1: Acc, a2: Acc, b: Acc)
    requires acc_ok(pd, rs1, k, a1), acc_ok(pd, rs2, k, a2), a1.small == a2.small, combined(a1, a2, b),
    ensures acc_ok(pd, rs1 + rs2, k, b),
{
    let g = q1_spec(pd);
    lemma_append(g, rs1, rs2, k, 0);
    lemma_append(g, rs1, rs2, k, 1);
    lemma_append(g, rs1, rs2, k, 2);
    lemma_append(g, rs1, rs2, k, 3);
    lemma_append(g, rs1, rs2, k, 6);
    lemma_abs_bound(g, rs1, k, 2);
    lemma_abs_bound(g, rs1, k, 3);
    lemma_abs_bound(g, rs2, k, 2);
    lemma_abs_bound(g, rs2, k, 3);
    if a1.small {
        assert(small_bound(b.cnt) == small_bound(a1.cnt) + small_bound(a2.cnt)) by (nonlinear_arith)
            requires b.cnt as int == a1.cnt as int + a2.cnt as int;
    }
}

/// Product accumulators of two parts: checked mass, overflow if either part overflowed.
fn prod_combine(o1: bool, s1: i128, m1: i128, o2: bool, s2: i128, m2: i128) -> (r: (bool, i128, i128))
    requires prod_inv(o1, s1, m1), prod_inv(o2, s2, m2),
    ensures
        r.0 == (o1 || o2 || m1 as int + m2 as int > i128_max()),
        !r.0 ==> r.2 as int == m1 as int + m2 as int && r.1 as int == s1 as int + s2 as int,
        prod_inv(r.0, r.1, r.2),
{
    if o1 || o2 {
        return (true, s1, m1);
    }
    match m1.checked_add(m2) {
        Some(m) => (false, s1 + s2, m),
        None => (true, s1, m1),
    }
}

/// Combines the accumulators of two parts of the rows (`a1` keeps its representative).
pub fn combine(a1: Acc, a2: Acc) -> (b: Acc)
    requires acc_inv(a1), acc_inv(a2), a1.small == a2.small, a1.cnt as int + a2.cnt as int <= u64::MAX,
    ensures combined(a1, a2, b), acc_inv(b),
{
    if a1.small {
        proof {
            assert(small_bound((a1.cnt + a2.cnt) as u64) == small_bound(a1.cnt) + small_bound(a2.cnt)) by (nonlinear_arith)
                requires a1.cnt as int + a2.cnt as int <= u64::MAX;
            assert(small_bound((a1.cnt + a2.cnt) as u64) <= 0xffff_ffff_ffff_ffff * p63()) by (nonlinear_arith)
                requires a1.cnt as int + a2.cnt as int <= u64::MAX;
        }
        return Acc {
            rep: a1.rep,
            cnt: a1.cnt + a2.cnt,
            sum_qty: a1.sum_qty + a2.sum_qty,
            sum_price: a1.sum_price + a2.sum_price,
            sum_disc: a1.sum_disc + a2.sum_disc,
            small: true,
            sum_dp: a1.sum_dp + a2.sum_dp,
            mass_dp: 0,
            over_dp: false,
            sum_ch: a1.sum_ch + a2.sum_ch,
            mass_ch: 0,
            over_ch: false,
        };
    }
    let (over_dp, sum_dp, mass_dp) = prod_combine(a1.over_dp, a1.sum_dp, a1.mass_dp, a2.over_dp, a2.sum_dp, a2.mass_dp);
    let (over_ch, sum_ch, mass_ch) = prod_combine(a1.over_ch, a1.sum_ch, a1.mass_ch, a2.over_ch, a2.sum_ch, a2.mass_ch);
    Acc {
        rep: a1.rep,
        cnt: a1.cnt + a2.cnt,
        sum_qty: a1.sum_qty + a2.sum_qty,
        sum_price: a1.sum_price + a2.sum_price,
        sum_disc: a1.sum_disc + a2.sum_disc,
        small: false,
        sum_dp,
        mass_dp,
        over_dp,
        sum_ch,
        mass_ch,
        over_ch,
    }
}

/// The order of the key `(x, y)` against the key of row `r`.
pub open spec fn kcmp_row(c: Cols, x: Seq<u8>, y: Seq<u8>, r: int) -> int {
    kcmp(x, y, text_at(rf_view(c), r), text_at(ls_view(c), r))
}

/// Key `(x, y)` lies in range partition `p` of the splitter rows `pf`: at or above splitter `p - 1`, below splitter
/// `p` (partition 0 has no lower bound, partition `pf.len()` no upper bound).
pub open spec fn in_part(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>, p: int) -> bool {
    &&& 0 <= p <= pf.len()
    &&& (p == 0 || kcmp_row(c, x, y, pf[p - 1] as int) >= 0)
    &&& (p == pf.len() || kcmp_row(c, x, y, pf[p] as int) < 0)
}

/// The range partition of key `(x, y)` (unique when the splitters are sorted: `lemma_kpart`).
pub open spec fn kpart(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>) -> u64 {
    let p = choose|p: int| in_part(c, pf, x, y, p);
    if 0 <= p <= pf.len() && pf.len() < 64 { p as u64 } else { 0 }
}

/// The number of range partitions of the splitter rows `pf`.
pub open spec fn pnum(pf: Seq<usize>) -> u64 {
    (pf.len() + 1) as u64
}

/// The splitter keys are strictly increasing.
#[verifier::opaque]
pub open spec fn pf_sorted(c: Cols, pf: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < j < pf.len() ==> kcmp_row(c, text_at(rf_view(c), #[trigger] pf[i] as int),
        text_at(ls_view(c), pf[i] as int), #[trigger] pf[j] as int) < 0
}

/// Splitter rows: at most 63, rows of the table, keys strictly increasing.
pub open spec fn pf_ok(c: Cols, pf: Seq<usize>) -> bool {
    &&& pf.len() < 64
    &&& forall|i: int| 0 <= i < pf.len() ==> (#[trigger] pf[i]) < c.n
    &&& pf_sorted(c, pf)
}

/// Splitter `i`'s key.
pub open spec fn spl_rf(c: Cols, pf: Seq<usize>, i: int) -> Seq<u8> {
    text_at(rf_view(c), pf[i] as int)
}

pub open spec fn spl_ls(c: Cols, pf: Seq<usize>, i: int) -> Seq<u8> {
    text_at(ls_view(c), pf[i] as int)
}

/// Sorted splitters: splitter `i` is at or below splitter `j` for `i <= j`.
pub proof fn lemma_pf_le(c: Cols, pf: Seq<usize>, i: int, j: int)
    requires pf_ok(c, pf), 0 <= i <= j < pf.len(),
    ensures kcmp(spl_rf(c, pf, i), spl_ls(c, pf, i), spl_rf(c, pf, j), spl_ls(c, pf, j)) <= 0,
{
    lemma_kcmp(spl_rf(c, pf, i), spl_ls(c, pf, i), spl_rf(c, pf, j), spl_ls(c, pf, j));
    reveal(pf_sorted);
    if i < j {
        assert(kcmp_row(c, spl_rf(c, pf, i), spl_ls(c, pf, i), pf[j] as int) < 0);
    }
}

/// With sorted splitters, a key lies in at most one partition.
pub proof fn lemma_in_part_unique(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>, p: int, q: int)
    requires pf_ok(c, pf), in_part(c, pf, x, y, p), in_part(c, pf, x, y, q),
    ensures p == q,
{
    if p != q {
        let (a, b) = if p < q { (p, q) } else { (q, p) };
        assert(in_part(c, pf, x, y, a) && in_part(c, pf, x, y, b));
        // key < splitter a <= splitter b - 1 <= key.
        let (sx, sy) = (spl_rf(c, pf, a), spl_ls(c, pf, a));
        let (tx, ty) = (spl_rf(c, pf, b - 1), spl_ls(c, pf, b - 1));
        assert(kcmp(x, y, sx, sy) < 0);
        assert(kcmp(x, y, tx, ty) >= 0);
        lemma_pf_le(c, pf, a, b - 1);
        lemma_kcmp(x, y, tx, ty);
        lemma_kcmp_trans(x, y, sx, sy, tx, ty);
    }
}

/// The first splitter above key `(x, y)` among splitters `[0, m)`, or `m`.
pub proof fn lemma_first_above(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>, m: int) -> (i: int)
    requires 0 <= m <= pf.len(),
    ensures
        0 <= i <= m,
        forall|j: int| 0 <= j < i ==> kcmp_row(c, x, y, #[trigger] pf[j] as int) >= 0,
        i < m ==> kcmp_row(c, x, y, pf[i] as int) < 0,
    decreases m,
{
    if m == 0 {
        0
    } else {
        let i = lemma_first_above(c, pf, x, y, m - 1);
        if i < m - 1 {
            i
        } else if kcmp_row(c, x, y, pf[m - 1] as int) < 0 {
            m - 1
        } else {
            m
        }
    }
}

/// Every key lies in its partition `kpart`.
pub proof fn lemma_kpart_in(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>)
    requires pf.len() < 64,
    ensures in_part(c, pf, x, y, kpart(c, pf, x, y) as int),
{
    let i = lemma_first_above(c, pf, x, y, pf.len() as int);
    assert(in_part(c, pf, x, y, i));
}

/// With sorted splitters, the partition a key lies in is `kpart`.
pub proof fn lemma_kpart(c: Cols, pf: Seq<usize>, x: Seq<u8>, y: Seq<u8>, p: int)
    requires pf_ok(c, pf), in_part(c, pf, x, y, p),
    ensures kpart(c, pf, x, y) as int == p,
{
    lemma_kpart_in(c, pf, x, y);
    lemma_in_part_unique(c, pf, x, y, p, kpart(c, pf, x, y) as int);
}

/// Keys of a lower partition are below keys of a higher partition.
pub proof fn lemma_part_order(c: Cols, pf: Seq<usize>, x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>)
    requires pf_ok(c, pf), kpart(c, pf, x1, y1) < kpart(c, pf, x2, y2),
    ensures kcmp(x1, y1, x2, y2) < 0,
{
    let p = kpart(c, pf, x1, y1) as int;
    let q = kpart(c, pf, x2, y2) as int;
    lemma_kpart_in(c, pf, x1, y1);
    lemma_kpart_in(c, pf, x2, y2);
    let (sx, sy) = (spl_rf(c, pf, p), spl_ls(c, pf, p));
    let (tx, ty) = (spl_rf(c, pf, q - 1), spl_ls(c, pf, q - 1));
    assert(kcmp(x1, y1, sx, sy) < 0);
    assert(kcmp(x2, y2, tx, ty) >= 0);
    lemma_kcmp(x2, y2, tx, ty);
    lemma_pf_le(c, pf, p, q - 1);
    lemma_kcmp_trans(x1, y1, sx, sy, tx, ty);
    lemma_kcmp_trans(x1, y1, tx, ty, x2, y2);
}

/// The partition of row `r`'s key.
pub open spec fn key_part(c: Cols, r: int, pf: Seq<usize>) -> u64 {
    kpart(c, pf, text_at(rf_view(c), r), text_at(ls_view(c), r))
}

/// A group table over rows `[lo, i)` holding exactly the keys of partitions `[p0, p1)`.
pub open spec fn rtable_ok(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64) -> bool {
    &&& forall|s: int| 0 <= s < slots.len() ==> lo <= (#[trigger] slots[s]).rep < i && q1_qual(pd, crow(c, slots[s].rep as int))
            && p0 <= key_part(c, slots[s].rep as int, pf) < p1
    &&& forall|s: int| 0 <= s < slots.len() ==> acc_ok(pd, range_rows(c, lo, i), slot_key(c, #[trigger] slots[s]), slots[s])
    &&& forall|s: int| 0 <= s < slots.len() ==> (#[trigger] slots[s]).cnt <= i - lo
    &&& forall|s: int, t: int| 0 <= s < slots.len() && 0 <= t < slots.len() && s != t ==> slot_key(c, #[trigger] slots[s]) != slot_key(c, #[trigger] slots[t])
    &&& forall|r: int| lo <= r < i && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p1 ==>
            exists|s: int| 0 <= s < slots.len() && key_of(c, r) == slot_key(c, #[trigger] slots[s])
}

/// Rows with the same key are in the same partition.
pub proof fn lemma_same_part(c: Cols, r1: int, r2: int, pf: Seq<usize>)
    requires key_of(c, r1) == key_of(c, r2),
    ensures key_part(c, r1, pf) == key_part(c, r2, pf),
{
    lemma_key_of(c, r1);
    lemma_key_of(c, r2);
    lemma_mk_key_eq(text_at(rf_view(c), r1), text_at(ls_view(c), r1), text_at(rf_view(c), r2), text_at(ls_view(c), r2));
}

/// A whole table is the table of all `pf` partitions, and back.
pub proof fn lemma_rtable_all(pd: int, c: Cols, lo: int, i: int, slots: Seq<Acc>, pf: Seq<usize>)
    requires pf.len() < 64,
    ensures table_ok(pd, c, lo, i, slots, slots.len() as int) <==> rtable_ok(pd, c, lo, i, slots, pf, 0, pnum(pf)),
{
    assert forall|r: int| #[trigger] key_part(c, r, pf) < pnum(pf) by {}
}

/// A key of the worker's slots `[0, s)`.
pub open spec fn done_key(c: Cols, w: Seq<Acc>, s: int, k: Row) -> bool {
    exists|t: int| 0 <= t < s && slot_key(c, #[trigger] w[t]) == k
}

/// The merge state after the worker slots `[0, s)`: a group already met in them is over `[0, hi)`, any other over
/// `[0, lo)`; the table holds keys of partitions `[p0, p1)` only.
pub open spec fn merge_ok(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, s: int, gt: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64) -> bool {
    &&& forall|g: int| 0 <= g < gt.len() ==> (#[trigger] gt[g]).rep < hi && q1_qual(pd, crow(c, gt[g].rep as int))
            && p0 <= key_part(c, gt[g].rep as int, pf) < p1
    &&& forall|g: int| 0 <= g < gt.len() ==> acc_ok(pd,
            range_rows(c, 0, if done_key(c, w, s, slot_key(c, #[trigger] gt[g])) { hi } else { lo }), slot_key(c, gt[g]), gt[g])
    &&& forall|g: int| 0 <= g < gt.len() ==> (#[trigger] gt[g]).cnt <= hi
    &&& forall|g: int, h: int| 0 <= g < gt.len() && 0 <= h < gt.len() && g != h ==> slot_key(c, #[trigger] gt[g]) != slot_key(c, #[trigger] gt[h])
    &&& forall|r: int| 0 <= r < lo && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p1 ==>
            exists|g: int| 0 <= g < gt.len() && key_of(c, r) == slot_key(c, #[trigger] gt[g])
    &&& forall|t: int| 0 <= t < s ==> exists|g: int| 0 <= g < gt.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] gt[g])
}

/// The rows of `[0, hi)` split at `lo`.
pub proof fn lemma_split_rows(c: Cols, lo: int, hi: int)
    requires 0 <= lo <= hi <= c.n,
    ensures range_rows(c, 0, hi) == range_rows(c, 0, lo) + range_rows(c, lo, hi),
{
    lemma_crows(c);
    assert(range_rows(c, 0, hi) =~= range_rows(c, 0, lo) + range_rows(c, lo, hi));
}

/// A key of partitions `[p0, p1)` (that of row `kr`) that no worker slot has has no qualifying row in the worker's
/// range.
pub proof fn lemma_absent_no_hit(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, k: Row, kr: int, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi <= c.n,
        rtable_ok(pd, c, lo, hi, w, pf, p0, p1),
        forall|t: int| 0 <= t < w.len() ==> slot_key(c, #[trigger] w[t]) != k,
        key_of(c, kr) == k,
        p0 <= key_part(c, kr, pf) < p1,
    ensures no_hit(pd, range_rows(c, lo, hi), k),
{
    lemma_crows(c);
    let rs = range_rows(c, lo, hi);
    assert forall|j: int| 0 <= j < rs.len() implies !hit(q1_spec(pd), #[trigger] rs[j], k) by {
        assert(rs[j] == crow(c, lo + j));
        if hit(q1_spec(pd), rs[j], k) {
            assert(key_of(c, lo + j) == k);
            lemma_same_part(c, lo + j, kr, pf);
            let t = choose|t: int| 0 <= t < w.len() && key_of(c, lo + j) == slot_key(c, #[trigger] w[t]);
        }
    }
}

/// The merge state before any worker slot: the table over `[0, lo)`.
pub proof fn lemma_merge_init(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, gt: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi,
        rtable_ok(pd, c, 0, lo, gt, pf, p0, p1),
    ensures merge_ok(pd, c, lo, hi, w, 0, gt, pf, p0, p1),
{
    assert forall|g: int| 0 <= g < gt.len() implies !done_key(c, w, 0, slot_key(c, #[trigger] gt[g])) by {}
    assert forall|g: int| 0 <= g < gt.len() implies acc_ok(pd,
        range_rows(c, 0, if done_key(c, w, 0, slot_key(c, #[trigger] gt[g])) { hi } else { lo }), slot_key(c, gt[g]), gt[g]) by {}
}

/// A key of partitions `[p0, p1)` absent from the table has no qualifying row in `[0, lo)`.
pub proof fn lemma_merge_absent(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, s: int, gt: Seq<Acc>, k: Row, kr: int, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi <= c.n,
        merge_ok(pd, c, lo, hi, w, s, gt, pf, p0, p1),
        forall|h: int| 0 <= h < gt.len() ==> slot_key(c, #[trigger] gt[h]) != k,
        key_of(c, kr) == k,
        p0 <= key_part(c, kr, pf) < p1,
    ensures no_hit(pd, range_rows(c, 0, lo), k),
{
    lemma_crows(c);
    let rs = range_rows(c, 0, lo);
    assert forall|j: int| 0 <= j < rs.len() implies !hit(q1_spec(pd), #[trigger] rs[j], k) by {
        assert(rs[j] == crow(c, j));
        if hit(q1_spec(pd), rs[j], k) {
            assert(key_of(c, j) == k);
            lemma_same_part(c, j, kr, pf);
            let h = choose|h: int| 0 <= h < gt.len() && key_of(c, j) == slot_key(c, #[trigger] gt[h]);
        }
    }
}

/// Merge step: worker slot `s` combined into slot `g`.
pub proof fn lemma_merge_step_found(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, s: int, gt: Seq<Acc>, g: int, b: Acc, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi <= c.n,
        0 <= s < w.len(),
        merge_ok(pd, c, lo, hi, w, s, gt, pf, p0, p1),
        0 <= g < gt.len(),
        slot_key(c, gt[g]) == slot_key(c, w[s]),
        !done_key(c, w, s, slot_key(c, w[s])),
        b.rep == gt[g].rep,
        b.cnt <= hi,
        acc_ok(pd, range_rows(c, 0, hi), slot_key(c, w[s]), b),
    ensures merge_ok(pd, c, lo, hi, w, s + 1, gt.update(g, b), pf, p0, p1),
{
    let k = slot_key(c, w[s]);
    let g2 = gt.update(g, b);
    assert(done_key(c, w, s + 1, k)) by {
        assert(slot_key(c, w[s]) == k);
    }
    assert forall|h: int| 0 <= h < g2.len() implies acc_ok(pd,
        range_rows(c, 0, if done_key(c, w, s + 1, slot_key(c, #[trigger] g2[h])) { hi } else { lo }), slot_key(c, g2[h]), g2[h]) by {
        if h != g {
            assert(g2[h] == gt[h]);
            let kh = slot_key(c, gt[h]);
            assert(kh != k);
            if done_key(c, w, s + 1, kh) {
                let t = choose|t: int| 0 <= t < s + 1 && slot_key(c, #[trigger] w[t]) == kh;
                assert(done_key(c, w, s, kh));
            }
        }
    }
    assert forall|r: int| 0 <= r < lo && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p1 implies
        exists|h: int| 0 <= h < g2.len() && key_of(c, r) == slot_key(c, #[trigger] g2[h]) by {
        let h = choose|h: int| 0 <= h < gt.len() && key_of(c, r) == slot_key(c, #[trigger] gt[h]);
        assert(slot_key(c, g2[h]) == slot_key(c, gt[h]));
    }
    assert forall|t: int| 0 <= t < s + 1 implies exists|h: int| 0 <= h < g2.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] g2[h]) by {
        if t == s {
            assert(slot_key(c, g2[g]) == k);
        } else {
            let h = choose|h: int| 0 <= h < gt.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] gt[h]);
            assert(slot_key(c, g2[h]) == slot_key(c, gt[h]));
        }
    }
    assert forall|h1: int, h2: int| 0 <= h1 < g2.len() && 0 <= h2 < g2.len() && h1 != h2 implies
        slot_key(c, #[trigger] g2[h1]) != slot_key(c, #[trigger] g2[h2]) by {
        assert(slot_key(c, g2[h1]) == slot_key(c, gt[h1]));
        assert(slot_key(c, g2[h2]) == slot_key(c, gt[h2]));
    }
    assert forall|h: int| 0 <= h < g2.len() implies (#[trigger] g2[h]).rep < hi && q1_qual(pd, crow(c, g2[h].rep as int))
        && p0 <= key_part(c, g2[h].rep as int, pf) < p1 by {
        assert(g2[h].rep == gt[h].rep);
    }
    assert forall|h: int| 0 <= h < g2.len() implies (#[trigger] g2[h]).cnt <= hi by {
        if h != g {
            assert(g2[h] == gt[h]);
        }
    }
}

/// Merge step: worker slot `s` appended as a new slot.
pub proof fn lemma_merge_step_new(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, s: int, gt: Seq<Acc>, ws: Acc, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi <= c.n,
        0 <= s < w.len(),
        ws == w[s],
        rtable_ok(pd, c, lo, hi, w, pf, p0, p1),
        merge_ok(pd, c, lo, hi, w, s, gt, pf, p0, p1),
        forall|h: int| 0 <= h < gt.len() ==> slot_key(c, #[trigger] gt[h]) != slot_key(c, ws),
        acc_ok(pd, range_rows(c, 0, hi), slot_key(c, ws), ws),
    ensures merge_ok(pd, c, lo, hi, w, s + 1, gt.push(ws), pf, p0, p1),
{
    let k = slot_key(c, ws);
    let g2 = gt.push(ws);
    let n0 = gt.len() as int;
    assert(done_key(c, w, s + 1, k)) by {
        assert(slot_key(c, w[s]) == k);
    }
    assert forall|h: int| 0 <= h < g2.len() implies acc_ok(pd,
        range_rows(c, 0, if done_key(c, w, s + 1, slot_key(c, #[trigger] g2[h])) { hi } else { lo }), slot_key(c, g2[h]), g2[h]) by {
        if h != n0 {
            assert(g2[h] == gt[h]);
            let kh = slot_key(c, gt[h]);
            assert(kh != k);
            if done_key(c, w, s + 1, kh) {
                let t = choose|t: int| 0 <= t < s + 1 && slot_key(c, #[trigger] w[t]) == kh;
                assert(done_key(c, w, s, kh));
            }
        }
    }
    assert forall|r: int| 0 <= r < lo && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p1 implies
        exists|h: int| 0 <= h < g2.len() && key_of(c, r) == slot_key(c, #[trigger] g2[h]) by {
        let h = choose|h: int| 0 <= h < gt.len() && key_of(c, r) == slot_key(c, #[trigger] gt[h]);
        assert(g2[h] == gt[h]);
    }
    assert forall|t: int| 0 <= t < s + 1 implies exists|h: int| 0 <= h < g2.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] g2[h]) by {
        if t == s {
            assert(g2[n0] == ws);
        } else {
            let h = choose|h: int| 0 <= h < gt.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] gt[h]);
            assert(g2[h] == gt[h]);
        }
    }
    assert forall|h1: int, h2: int| 0 <= h1 < g2.len() && 0 <= h2 < g2.len() && h1 != h2 implies
        slot_key(c, #[trigger] g2[h1]) != slot_key(c, #[trigger] g2[h2]) by {
        if h1 < n0 && h2 < n0 {
            assert(g2[h1] == gt[h1] && g2[h2] == gt[h2]);
        } else if h1 < n0 {
            assert(g2[h1] == gt[h1]);
        } else {
            assert(g2[h2] == gt[h2]);
        }
    }
    assert forall|h: int| 0 <= h < g2.len() implies (#[trigger] g2[h]).rep < hi && q1_qual(pd, crow(c, g2[h].rep as int))
        && p0 <= key_part(c, g2[h].rep as int, pf) < p1 by {
        if h < n0 {
            assert(g2[h] == gt[h]);
        } else {
            assert(w[s] == ws);
        }
    }
    assert forall|h: int| 0 <= h < g2.len() implies (#[trigger] g2[h]).cnt <= hi by {
        if h < n0 {
            assert(g2[h] == gt[h]);
        }
    }
}

/// After every worker slot: the table over `[0, hi)`.
pub proof fn lemma_merge_done(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, gt: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        0 <= lo <= hi <= c.n,
        rtable_ok(pd, c, lo, hi, w, pf, p0, p1),
        merge_ok(pd, c, lo, hi, w, w.len() as int, gt, pf, p0, p1),
        range_rows(c, 0, hi) == range_rows(c, 0, lo) + range_rows(c, lo, hi),
    ensures rtable_ok(pd, c, 0, hi, gt, pf, p0, p1),
{
    let nw = w.len() as int;
    assert forall|g: int| 0 <= g < gt.len() implies acc_ok(pd, range_rows(c, 0, hi), slot_key(c, #[trigger] gt[g]), gt[g]) by {
        let k = slot_key(c, gt[g]);
        if !done_key(c, w, nw, k) {
            assert forall|t: int| 0 <= t < nw implies slot_key(c, #[trigger] w[t]) != k by {}
            lemma_absent_no_hit(pd, c, lo, hi, w, k, gt[g].rep as int, pf, p0, p1);
            lemma_acc_extend(pd, range_rows(c, 0, lo), range_rows(c, lo, hi), k, gt[g]);
        }
    }
    assert forall|r: int| 0 <= r < hi && q1_qual(pd, #[trigger] crow(c, r)) && p0 <= key_part(c, r, pf) < p1 implies
        exists|g: int| 0 <= g < gt.len() && key_of(c, r) == slot_key(c, #[trigger] gt[g]) by {
        if r >= lo {
            let t = choose|t: int| 0 <= t < nw && key_of(c, r) == slot_key(c, #[trigger] w[t]);
            let g = choose|g: int| 0 <= g < gt.len() && slot_key(c, #[trigger] w[t]) == slot_key(c, #[trigger] gt[g]);
        }
    }
}

/// The slots of a merge state have distinct keys and representatives below `hi`: at most `hi` of them.
pub proof fn lemma_merge_len(pd: int, c: Cols, lo: int, hi: int, w: Seq<Acc>, s: int, gt: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64)
    requires merge_ok(pd, c, lo, hi, w, s, gt, pf, p0, p1), 0 <= hi,
    ensures gt.len() <= hi,
{
    let reps = Seq::new(gt.len(), |g: int| gt[g].rep as int);
    assert forall|g: int, h: int| 0 <= g < gt.len() && 0 <= h < gt.len() && g != h implies reps[g] != reps[h] by {
        assert(slot_key(c, gt[g]) != slot_key(c, gt[h]));
    }
    assert forall|a: int| 0 <= a < reps.len() implies 0 <= #[trigger] reps[a] < hi by {
        assert(gt[a].rep < hi);
    }
    lemma_injective_range(reps, 0, hi);
}

/// The table's mode, kept by an update of slot `g` (or a push) in the same mode.
pub open spec fn tmode(t: Table, small: bool) -> bool {
    mode_ok(t.g.slots@, t.g.slots@.len() as int, small)
}

/// The facts of worker slot `s` that its merge uses.
pub proof fn lemma_merge_pre(pd: int, c: Cols, lo: int, hi: int, w: Groups, s: int, gt: Seq<Acc>, pf: Seq<usize>, p0: u64, p1: u64)
    requires
        cols_wf(c),
        0 <= lo <= hi <= c.n,
        0 <= s < w.slots@.len(),
        groups_ok(c, w),
        rtable_ok(pd, c, lo, hi, w.slots@, pf, p0, p1),
        merge_ok(pd, c, lo, hi, w.slots@, s, gt, pf, p0, p1),
    ensures
        lo <= w.slots@[s].rep < hi,
        !done_key(c, w.slots@, s, slot_key(c, w.slots@[s])),
        acc_ok(pd, range_rows(c, lo, hi), slot_key(c, w.slots@[s]), w.slots@[s]),
        acc_inv(w.slots@[s]),
        w.slots@[s].cnt <= hi - lo,
        gt.len() <= hi,
        p0 <= key_part(c, w.slots@[s].rep as int, pf) < p1,
        group_at(c, w, s),
        slot_key(c, w.slots@[s]) == mk_key(arena_rf(w, s), arena_ls(w, s)),
        w.keys@[s].h == key_hash(arena_rf(w, s), arena_ls(w, s)),
        w.keys@.len() == w.slots@.len(),
{
    let wv = w.slots@;
    let ws = wv[s];
    let k = slot_key(c, ws);
    let r2 = range_rows(c, lo, hi);
    lemma_crows(c);
    assert forall|t: int| 0 <= t < s implies slot_key(c, #[trigger] wv[t]) != k by {
        assert(t != s);
    }
    lemma_acc_inv(pd, r2, k, ws);
    lemma_gcount_le(pd, r2, k);
    lemma_merge_len(pd, c, lo, hi, wv, s, gt, pf, p0, p1);
    assert(group_at(c, w, s));
    lemma_key_of(c, ws.rep as int);
}

/// The merge facts shared by `merge_slot` and its two cases.
pub open spec fn merge_in(pd: int, c: Cols, lo: int, hi: int, small: bool, pf: Seq<usize>, p0: u64, p1: u64, t: Table, w: Groups, s: int) -> bool {
    &&& cols_wf(c)
    &&& 0 <= lo <= hi <= c.n
    &&& 0 <= s < w.slots@.len()
    &&& groups_ok(c, w)
    &&& mode_ok(w.slots@, w.slots@.len() as int, small)
    &&& tmode(t, small)
    &&& index_ok(c, t)
    &&& rtable_ok(pd, c, lo, hi, w.slots@, pf, p0, p1)
    &&& merge_ok(pd, c, lo, hi, w.slots@, s, t.g.slots@, pf, p0, p1)
    &&& range_rows(c, 0, hi) == range_rows(c, 0, lo) + range_rows(c, lo, hi)
}

/// Worker slot `s` combined into slot `g` of the same key.
fn merge_found(c: &Cols, lo: usize, hi: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>,
    Ghost(p0): Ghost<u64>, Ghost(p1): Ghost<u64>, gt: &mut Table, w: &Groups, s: usize, g: usize)
    requires
        merge_in(pd, *c, lo as int, hi as int, small, pf, p0, p1, *old(gt), *w, s as int),
        g < old(gt).g.slots@.len(),
        slot_key(*c, old(gt).g.slots@[g as int]) == slot_key(*c, w.slots@[s as int]),
    ensures
        merge_ok(pd, *c, lo as int, hi as int, w.slots@, s + 1, final(gt).g.slots@, pf, p0, p1),
        tmode(*final(gt), small),
        index_ok(*c, *final(gt)),
{
    hide(index_ok);
    hide(rtable_ok);
    hide(merge_ok);
    hide(groups_ok);
    hide(acc_ok);
    let ghost wv = w.slots@;
    let ghost gt_before = gt.g.slots@;
    let ghost t0 = *gt;
    let ghost r1 = range_rows(*c, 0, lo as int);
    let ghost r2 = range_rows(*c, lo as int, hi as int);
    let ws = w.slots[s];
    let ghost k = slot_key(*c, ws);
    let a = gt.g.slots[g];
    proof {
        lemma_merge_pre(pd, *c, lo as int, hi as int, *w, s as int, gt_before, pf, p0, p1);
        reveal(merge_ok);
        reveal(acc_ok);
        assert(acc_ok(pd, r1, k, a));
        lemma_acc_inv(pd, r1, k, a);
        lemma_gcount_le(pd, r1, k);
        lemma_crows(*c);
        assert(r1.len() == lo);
        assert(a.small == small && ws.small == small);
    }
    let b = combine(a, ws);
    gt.g.slots.set(g, b);
    proof {
        reveal(merge_ok);
        reveal(acc_ok);
        lemma_combined(pd, r1, r2, k, a, ws, b);
        lemma_gcount_le(pd, r1 + r2, k);
        lemma_merge_step_found(pd, *c, lo as int, hi as int, wv, s as int, gt_before, g as int, b, pf, p0, p1);
        reveal(index_ok);
        reveal(groups_ok);
        lemma_index_update(*c, t0, *gt, g as int);
        assert forall|u: int| 0 <= u < gt.g.slots@.len() implies (#[trigger] gt.g.slots@[u]).small == small by {
            if u != g { assert(gt.g.slots@[u] == gt_before[u]); }
        }
    }
}

/// Worker slot `s`, whose key the table lacks, appended.
fn merge_new(c: &Cols, lo: usize, hi: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>,
    Ghost(p0): Ghost<u64>, Ghost(p1): Ghost<u64>, gt: &mut Table, w: &Groups, s: usize)
    requires
        merge_in(pd, *c, lo as int, hi as int, small, pf, p0, p1, *old(gt), *w, s as int),
        forall|u: int| 0 <= u < old(gt).g.slots@.len() ==> slot_key(*c, #[trigger] old(gt).g.slots@[u]) != slot_key(*c, w.slots@[s as int]),
    ensures
        merge_ok(pd, *c, lo as int, hi as int, w.slots@, s + 1, final(gt).g.slots@, pf, p0, p1),
        tmode(*final(gt), small),
        index_ok(*c, *final(gt)),
{
    hide(index_ok);
    hide(rtable_ok);
    hide(merge_ok);
    hide(groups_ok);
    hide(acc_ok);
    let ghost wv = w.slots@;
    let ghost gt_before = gt.g.slots@;
    let ghost r1 = range_rows(*c, 0, lo as int);
    let ghost r2 = range_rows(*c, lo as int, hi as int);
    let ws = w.slots[s];
    let ghost k = slot_key(*c, ws);
    proof {
        lemma_merge_pre(pd, *c, lo as int, hi as int, *w, s as int, gt_before, pf, p0, p1);
        reveal(merge_ok);
        lemma_merge_absent(pd, *c, lo as int, hi as int, wv, s as int, gt_before, k, ws.rep as int, pf, p0, p1);
        reveal(acc_ok);
        lemma_acc_extend(pd, r1, r2, k, ws);
        vstd::slice::axiom_spec_len(c.rf_offsets);
        assert(group_at(*c, *w, s as int));
    }
    let kb = w.kb.as_slice();
    let ka = w.keys[s];
    insert(c, gt, ws, kb, ka.o, ka.m, kb, ka.m, ka.e, ka.h);
    proof {
        reveal(merge_ok);
        reveal(rtable_ok);
        reveal(acc_ok);
        lemma_merge_step_new(pd, *c, lo as int, hi as int, wv, s as int, gt_before, ws, pf, p0, p1);
        assert forall|u: int| 0 <= u < gt.g.slots@.len() implies (#[trigger] gt.g.slots@[u]).small == small by {
            if u < gt_before.len() { assert(gt.g.slots@[u] == gt_before[u]); }
        }
    }
}

/// Merges worker slot `s` (of groups `w`) into the table: combined with the slot of the same key, or appended.
fn merge_slot(c: &Cols, lo: usize, hi: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>, p0: u64, p1: u64,
    gt: &mut Table, w: &Groups, s: usize)
    requires
        merge_in(pd, *c, lo as int, hi as int, small, pf, p0, p1, *old(gt), *w, s as int),
    ensures
        merge_ok(pd, *c, lo as int, hi as int, w.slots@, s + 1, final(gt).g.slots@, pf, p0, p1),
        tmode(*final(gt), small),
        index_ok(*c, *final(gt)),
{
    hide(merge_in);
    let ghost gt_before = gt.g.slots@;
    proof {
        reveal(merge_in);
        lemma_merge_pre(pd, *c, lo as int, hi as int, *w, s as int, gt_before, pf, p0, p1);
    }
    let kb = w.kb.as_slice();
    let ka = w.keys[s];
    let found = if ka.m - ka.o == 1 && ka.e - ka.m == 1 {
        proof { reveal(merge_in); }
        find_short(c, gt, kb, ka.o, kb, ka.m).0
    } else {
        proof { reveal(merge_in); }
        find_long(c, gt, kb, ka.o, ka.m, kb, ka.m, ka.e, ka.h)
    };
    proof {
        assert(kb@.subrange(ka.o as int, ka.m as int) == arena_rf(*w, s as int));
        assert(kb@.subrange(ka.m as int, ka.e as int) == arena_ls(*w, s as int));
    }
    match found {
        Some(g) => merge_found(c, lo, hi, Ghost(pd), Ghost(small), Ghost(pf), Ghost(p0), Ghost(p1), gt, w, s, g),
        None => merge_new(c, lo, hi, Ghost(pd), Ghost(small), Ghost(pf), Ghost(p0), Ghost(p1), gt, w, s),
    }
}

/// Merges the worker groups `w` over `[lo, hi)` into the table over `[0, lo)`, both of partitions `[p0, p1)`.
pub fn merge_table(c: &Cols, lo: usize, hi: usize, Ghost(pd): Ghost<int>, Ghost(small): Ghost<bool>, Ghost(pf): Ghost<Seq<usize>>, p0: u64, p1: u64,
    gt: &mut Table, w: &Groups)
    requires
        cols_wf(*c),
        lo <= hi <= c.n,
        rtable_ok(pd, *c, 0, lo as int, old(gt).g.slots@, pf, p0, p1),
        rtable_ok(pd, *c, lo as int, hi as int, w.slots@, pf, p0, p1),
        groups_ok(*c, *w),
        tmode(*old(gt), small),
        mode_ok(w.slots@, w.slots@.len() as int, small),
        index_ok(*c, *old(gt)),
    ensures
        rtable_ok(pd, *c, 0, hi as int, final(gt).g.slots@, pf, p0, p1),
        tmode(*final(gt), small),
        index_ok(*c, *final(gt)),
{
    proof {
        lemma_split_rows(*c, lo as int, hi as int);
        lemma_merge_init(pd, *c, lo as int, hi as int, w.slots@, gt.g.slots@, pf, p0, p1);
    }
    let nw = w.slots.len();
    let mut s: usize = 0;
    while s < nw
        invariant
            cols_wf(*c),
            lo <= hi <= c.n,
            s <= nw == w.slots@.len(),
            groups_ok(*c, *w),
            rtable_ok(pd, *c, lo as int, hi as int, w.slots@, pf, p0, p1),
            merge_ok(pd, *c, lo as int, hi as int, w.slots@, s as int, gt.g.slots@, pf, p0, p1),
            tmode(*gt, small),
            mode_ok(w.slots@, nw as int, small),
            index_ok(*c, *gt),
            range_rows(*c, 0, hi as int) == range_rows(*c, 0, lo as int) + range_rows(*c, lo as int, hi as int),
        decreases nw - s,
    {
        proof {
            assert(merge_in(pd, *c, lo as int, hi as int, small, pf, p0, p1, *gt, *w, s as int));
        }
        merge_slot(c, lo, hi, Ghost(pd), Ghost(small), Ghost(pf), p0, p1, gt, w, s);
        s = s + 1;
    }
    proof {
        lemma_merge_done(pd, *c, lo as int, hi as int, w.slots@, gt.g.slots@, pf, p0, p1);
    }
}

} // verus!
