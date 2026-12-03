//! The order of the groups: a merge sort of slot indices by their keys (returnflag bytes, then linestatus bytes,
//! bytewise as the `C` collation), O(G log G) comparisons for G groups.
//!
//! `key_cmp_rows(c, r1, r2)` compares the keys of two rows; on a table with distinct keys it is a strict total
//! order of the slots (`key_lt`, transitive by `lemma_key_lt_trans`). `sort_slots` returns every slot index once,
//! with strictly increasing keys (`sorted_slots`).
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::link::query::*;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;

verus! {

/// Key order on (returnflag, linestatus) byte pairs: -1, 0 or 1 (returnflag first, then linestatus, bytewise).
pub open spec fn kcmp(x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>) -> int {
    let a = lex_cmp(x1, x2);
    if a != 0 { a } else { lex_cmp(y1, y2) }
}

/// The order of the keys of rows `r1` and `r2`: -1, 0 or 1.
pub open spec fn key_cmp_rows(c: Cols, r1: int, r2: int) -> int {
    kcmp(text_at(rf_view(c), r1), text_at(ls_view(c), r1), text_at(rf_view(c), r2), text_at(ls_view(c), r2))
}

/// `kcmp` is antisymmetric, in `[-1, 1]`, and zero exactly on equal pairs.
pub proof fn lemma_kcmp(x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>)
    ensures
        kcmp(x1, y1, x2, y2) == -kcmp(x2, y2, x1, y1),
        -1 <= kcmp(x1, y1, x2, y2) <= 1,
        (kcmp(x1, y1, x2, y2) == 0) == (x1 == x2 && y1 == y2),
{
    lemma_lex_cmp_antisym(x1, x2);
    lemma_lex_cmp_antisym(y1, y2);
    lemma_lex_cmp_zero(x1, x2);
    lemma_lex_cmp_zero(y1, y2);
}

/// `kcmp` is transitive, strictly when one step is strict.
pub proof fn lemma_kcmp_trans(x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>, x3: Seq<u8>, y3: Seq<u8>)
    requires kcmp(x1, y1, x2, y2) <= 0, kcmp(x2, y2, x3, y3) <= 0,
    ensures
        kcmp(x1, y1, x3, y3) <= 0,
        kcmp(x1, y1, x2, y2) < 0 || kcmp(x2, y2, x3, y3) < 0 ==> kcmp(x1, y1, x3, y3) < 0,
{
    lemma_kcmp(x1, y1, x2, y2);
    lemma_kcmp(x2, y2, x3, y3);
    lemma_kcmp(x1, y1, x3, y3);
    lemma_lex_cmp_antisym(x1, x2);
    lemma_lex_cmp_antisym(x2, x3);
    lemma_lex_cmp_zero(x1, x2);
    lemma_lex_cmp_zero(x2, x3);
    lemma_lex_cmp_zero(x1, x3);
    lemma_lex_cmp_trans(x1, x2, x3);
    if lex_cmp(x1, x2) == 0 && lex_cmp(x2, x3) == 0 {
        lemma_lex_cmp_trans(y1, y2, y3);
        lemma_lex_cmp_zero(y1, y3);
        lemma_lex_cmp_zero(y1, y2);
        lemma_lex_cmp_zero(y2, y3);
    } else if lex_cmp(x1, x3) == 0 {
        // x1 == x3 with x1 <= x2 <= x3 forces x1 == x2 == x3.
        lemma_lex_cmp_trans(x2, x3, x1);
    }
}



/// Slot `a`'s key is below slot `b`'s.
pub open spec fn key_lt(c: Cols, gt: Seq<Acc>, a: usize, b: usize) -> bool {
    key_cmp_rows(c, gt[a as int].rep as int, gt[b as int].rep as int) < 0
}

/// `ord` lists slot indices of `gt` with strictly increasing keys.
pub open spec fn sorted_slots(c: Cols, gt: Seq<Acc>, ord: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ord.len() ==> key_lt(c, gt, #[trigger] ord[i], #[trigger] ord[j])
}

/// The table's slots have distinct keys and rows as representatives.
pub open spec fn keys_distinct(c: Cols, gt: Seq<Acc>) -> bool {
    &&& forall|s: int| 0 <= s < gt.len() ==> (#[trigger] gt[s]).rep < c.n
    &&& forall|s: int, t: int| 0 <= s < gt.len() && 0 <= t < gt.len() && s != t ==> slot_key(c, #[trigger] gt[s]) != slot_key(c, #[trigger] gt[t])
}

/// Every index of `v` is a slot.
pub open spec fn in_slots(gt: Seq<Acc>, v: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] < gt.len()
}

/// Key order: antisymmetric, zero exactly for equal keys.
pub proof fn lemma_key_cmp_rows(c: Cols, r1: int, r2: int)
    ensures
        key_cmp_rows(c, r1, r2) == -key_cmp_rows(c, r2, r1),
        -1 <= key_cmp_rows(c, r1, r2) <= 1,
        (key_cmp_rows(c, r1, r2) == 0) == (key_of(c, r1) == key_of(c, r2)),
{
    let (a1, a2) = (text_at(rf_view(c), r1), text_at(rf_view(c), r2));
    let (b1, b2) = (text_at(ls_view(c), r1), text_at(ls_view(c), r2));
    lemma_lex_cmp_antisym(a1, a2);
    lemma_lex_cmp_antisym(b1, b2);
    lemma_lex_cmp_zero(a1, a2);
    lemma_lex_cmp_zero(b1, b2);
    lemma_crow(c, r1);
    lemma_crow(c, r2);
    if key_of(c, r1) == key_of(c, r2) {
        assert(key_of(c, r1)[0] == key_of(c, r2)[0]);
        assert(key_of(c, r1)[1] == key_of(c, r2)[1]);
    }
    if a1 == a2 && b1 == b2 {
        assert(key_of(c, r1) =~= key_of(c, r2));
    }
}

/// `lex_cmp(a, b) < 0` and `lex_cmp(b, c) <= 0` (or the reverse) give `lex_cmp(a, c) < 0`.
pub proof fn lemma_lex_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires lex_cmp(a, b) <= 0, lex_cmp(b, c) <= 0, lex_cmp(a, b) < 0 || lex_cmp(b, c) < 0,
    ensures lex_cmp(a, c) < 0,
{
    lemma_lex_cmp_trans(a, b, c);
    lemma_lex_cmp_zero(a, c);
    lemma_lex_cmp_zero(a, b);
    lemma_lex_cmp_zero(b, c);
    lemma_lex_cmp_antisym(a, b);
    lemma_lex_cmp_antisym(b, c);
}

/// Key order on rows is transitive.
pub proof fn lemma_key_cmp_trans(c: Cols, r1: int, r2: int, r3: int)
    requires key_cmp_rows(c, r1, r2) < 0, key_cmp_rows(c, r2, r3) < 0,
    ensures key_cmp_rows(c, r1, r3) < 0,
{
    let (a1, a2, a3) = (text_at(rf_view(c), r1), text_at(rf_view(c), r2), text_at(rf_view(c), r3));
    let (b1, b2, b3) = (text_at(ls_view(c), r1), text_at(ls_view(c), r2), text_at(ls_view(c), r3));
    lemma_lex_cmp_antisym(a1, a2);
    lemma_lex_cmp_antisym(a2, a3);
    lemma_lex_cmp_zero(a1, a2);
    lemma_lex_cmp_zero(a2, a3);
    if lex_cmp(a1, a2) == 0 && lex_cmp(a2, a3) == 0 {
        lemma_lex_lt_trans(b1, b2, b3);
    } else {
        lemma_lex_lt_trans(a1, a2, a3);
    }
}

/// Slot key order is transitive.
pub proof fn lemma_key_lt_trans(c: Cols, gt: Seq<Acc>, a: usize, b: usize, d: usize)
    requires key_lt(c, gt, a, b), key_lt(c, gt, b, d),
    ensures key_lt(c, gt, a, d),
{
    lemma_key_cmp_trans(c, gt[a as int].rep as int, gt[b as int].rep as int, gt[d as int].rep as int);
}

/// Two different slots of a table with distinct keys are ordered one way or the other.
pub proof fn lemma_key_lt_total(c: Cols, gt: Seq<Acc>, a: usize, b: usize)
    requires keys_distinct(c, gt), a < gt.len(), b < gt.len(), a != b,
    ensures key_lt(c, gt, a, b) || key_lt(c, gt, b, a), !(key_lt(c, gt, a, b) && key_lt(c, gt, b, a)),
{
    lemma_key_cmp_rows(c, gt[a as int].rep as int, gt[b as int].rep as int);
    assert(slot_key(c, gt[a as int]) != slot_key(c, gt[b as int]));
}

/// `lex_cmp` of `x[x0..x1)` and `y[y0..y1)`.
fn lex_ranges(x: &[u8], x0: usize, x1: usize, y: &[u8], y0: usize, y1: usize) -> (r: i8)
    requires x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
    ensures r as int == lex_cmp(x@.subrange(x0 as int, x1 as int), y@.subrange(y0 as int, y1 as int)),
{
    let ghost a = x@.subrange(x0 as int, x1 as int);
    let ghost b = y@.subrange(y0 as int, y1 as int);
    let n = x1 - x0;
    let m = y1 - y0;
    let mut i: usize = 0;
    assert(a.subrange(0, a.len() as int) =~= a);
    assert(b.subrange(0, b.len() as int) =~= b);
    while i < n && i < m
        invariant
            x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
            a == x@.subrange(x0 as int, x1 as int), b == y@.subrange(y0 as int, y1 as int),
            n == a.len(), m == b.len(),
            i <= n, i <= m,
            lex_cmp(a.subrange(i as int, n as int), b.subrange(i as int, m as int)) == lex_cmp(a, b),
        decreases n - i,
    {
        let ghost sa = a.subrange(i as int, n as int);
        let ghost sb = b.subrange(i as int, m as int);
        let u = x[x0 + i];
        let v = y[y0 + i];
        assert(u == a[i as int] && v == b[i as int]);
        if u < v {
            return -1;
        } else if u > v {
            return 1;
        }
        assert(sa.drop_first() =~= a.subrange(i + 1, n as int));
        assert(sb.drop_first() =~= b.subrange(i + 1, m as int));
        i = i + 1;
    }
    if i < n { 1 } else if i < m { -1 } else { 0 }
}

/// The order of the keys of slots `a` and `b`, from their key copies.
#[inline(always)]
pub fn cmp_slots(c: &Cols, g: &Groups, a: usize, b: usize) -> (r: i8)
    requires cols_wf(*c), groups_ok(*c, *g), a < g.slots@.len(), b < g.slots@.len(),
    ensures r as int == key_cmp_rows(*c, g.slots@[a as int].rep as int, g.slots@[b as int].rep as int),
{
    proof {
        assert(group_at(*c, *g, a as int));
        assert(group_at(*c, *g, b as int));
        assert(arena_rf(*g, a as int) == text_at(rf_view(*c), g.slots@[a as int].rep as int));
        assert(arena_rf(*g, b as int) == text_at(rf_view(*c), g.slots@[b as int].rep as int));
        assert(arena_ls(*g, a as int) == text_at(ls_view(*c), g.slots@[a as int].rep as int));
        assert(arena_ls(*g, b as int) == text_at(ls_view(*c), g.slots@[b as int].rep as int));
    }
    let kb = g.kb.as_slice();
    let x = lex_ranges(kb, g.keys[a].o, g.keys[a].m, kb, g.keys[b].o, g.keys[b].m);
    if x != 0 {
        return x;
    }
    lex_ranges(kb, g.keys[a].m, g.keys[a].e, kb, g.keys[b].m, g.keys[b].e)
}

/// The order of slot `a` of `x` against slot `b` of `y`, from their key copies.
#[inline(always)]
pub fn cmp_cross(c: &Cols, x: &Groups, a: usize, y: &Groups, b: usize) -> (r: i8)
    requires cols_wf(*c), groups_ok(*c, *x), groups_ok(*c, *y), a < x.slots@.len(), b < y.slots@.len(),
    ensures r as int == key_cmp_rows(*c, x.slots@[a as int].rep as int, y.slots@[b as int].rep as int),
{
    proof {
        assert(group_at(*c, *x, a as int));
        assert(group_at(*c, *y, b as int));
    }
    let xb = x.kb.as_slice();
    let yb = y.kb.as_slice();
    let r = lex_ranges(xb, x.keys[a].o, x.keys[a].m, yb, y.keys[b].o, y.keys[b].m);
    if r != 0 {
        return r;
    }
    lex_ranges(xb, x.keys[a].m, x.keys[a].e, yb, y.keys[b].m, y.keys[b].e)
}

/// Merges two sorted lists of distinct slots into one sorted list of all of them.
fn merge_sorted(c: &Cols, g: &Groups, a: Vec<usize>, b: Vec<usize>) -> (out: Vec<usize>)
    requires
        cols_wf(*c),
        groups_ok(*c, *g),
        keys_distinct(*c, g.slots@),
        in_slots(g.slots@, a@), in_slots(g.slots@, b@),
        sorted_slots(*c, g.slots@, a@), sorted_slots(*c, g.slots@, b@),
        forall|i: int, j: int| 0 <= i < a@.len() && 0 <= j < b@.len() ==> #[trigger] a@[i] != #[trigger] b@[j],
        a@.len() + b@.len() <= usize::MAX,
    ensures
        out@.len() == a@.len() + b@.len(),
        in_slots(g.slots@, out@),
        sorted_slots(*c, g.slots@, out@),
        forall|x: usize| #[trigger] out@.contains(x) <==> (a@.contains(x) || b@.contains(x)),
{
    let n = a.len();
    let m = b.len();
    let mut out: Vec<usize> = Vec::with_capacity(n + m);
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < n || j < m
        invariant
            cols_wf(*c),
            groups_ok(*c, *g),
            keys_distinct(*c, g.slots@),
            n == a@.len(), m == b@.len(),
            in_slots(g.slots@, a@), in_slots(g.slots@, b@),
            sorted_slots(*c, g.slots@, a@), sorted_slots(*c, g.slots@, b@),
            forall|p: int, q: int| 0 <= p < a@.len() && 0 <= q < b@.len() ==> #[trigger] a@[p] != #[trigger] b@[q],
            i <= n, j <= m,
            out@.len() == i + j,
            in_slots(g.slots@, out@),
            sorted_slots(*c, g.slots@, out@),
            // Every listed slot is below every slot still to come.
            forall|k: int, p: int| 0 <= k < out@.len() && i <= p < n ==> key_lt(*c, g.slots@, #[trigger] out@[k], #[trigger] a@[p]),
            forall|k: int, q: int| 0 <= k < out@.len() && j <= q < m ==> key_lt(*c, g.slots@, #[trigger] out@[k], #[trigger] b@[q]),
            forall|x: usize| #[trigger] out@.contains(x) <==> (a@.subrange(0, i as int).contains(x) || b@.subrange(0, j as int).contains(x)),
        decreases n + m - i - j,
    {
        let ghost o0 = out@;
        let take_a = if i < n && j < m {
            proof {
                assert(a@[i as int] < g.slots@.len() && b@[j as int] < g.slots@.len());
                assert(g.slots@[a@[i as int] as int].rep < c.n && g.slots@[b@[j as int] as int].rep < c.n);
            }
            cmp_slots(c, g, a[i], b[j]) < 0
        } else {
            i < n
        };
        if take_a {
            let x = a[i];
            proof {
                if j < m {
                    lemma_key_lt_total(*c, g.slots@, x, b@[j as int]);
                    assert(key_lt(*c, g.slots@, x, b@[j as int]));
                }
                assert forall|q: int| j <= q < m implies key_lt(*c, g.slots@, x, #[trigger] b@[q]) by {
                    if q > j as int {
                        assert(key_lt(*c, g.slots@, b@[j as int], b@[q]));
                        lemma_key_lt_trans(*c, g.slots@, x, b@[j as int], b@[q]);
                    }
                }
                assert forall|p: int| i + 1 <= p < n implies key_lt(*c, g.slots@, x, #[trigger] a@[p]) by {
                    assert(key_lt(*c, g.slots@, a@[i as int], a@[p]));
                }
            }
            out.push(x);
            i = i + 1;
            proof {
                lemma_merge_push(*c, g.slots@, o0, out@, a@, b@, x, i as int, j as int, true);
            }
        } else {
            let x = b[j];
            proof {
                if i < n {
                    lemma_key_lt_total(*c, g.slots@, a@[i as int], x);
                    assert(key_lt(*c, g.slots@, x, a@[i as int]));
                }
                assert forall|p: int| i <= p < n implies key_lt(*c, g.slots@, x, #[trigger] a@[p]) by {
                    if p > i as int {
                        assert(key_lt(*c, g.slots@, a@[i as int], a@[p]));
                        lemma_key_lt_trans(*c, g.slots@, x, a@[i as int], a@[p]);
                    }
                }
                assert forall|q: int| j + 1 <= q < m implies key_lt(*c, g.slots@, x, #[trigger] b@[q]) by {
                    assert(key_lt(*c, g.slots@, b@[j as int], b@[q]));
                }
            }
            out.push(x);
            j = j + 1;
            proof {
                lemma_merge_push(*c, g.slots@, o0, out@, a@, b@, x, i as int, j as int, false);
            }
        }
    }
    proof {
        assert(a@.subrange(0, n as int) =~= a@);
        assert(b@.subrange(0, m as int) =~= b@);
    }
    out
}

/// One merge step: `x`, the smaller head, appended to the merged prefix.
pub proof fn lemma_merge_push(c: Cols, gt: Seq<Acc>, o0: Seq<usize>, o1: Seq<usize>, a: Seq<usize>, b: Seq<usize>, x: usize, i: int, j: int, from_a: bool)
    requires
        o1 == o0.push(x),
        x < gt.len(),
        in_slots(gt, o0),
        sorted_slots(c, gt, o0),
        0 <= i <= a.len(), 0 <= j <= b.len(),
        from_a ==> i >= 1 && a[i - 1] == x,
        !from_a ==> j >= 1 && b[j - 1] == x,
        from_a ==> forall|k: int, p: int| 0 <= k < o0.len() && i - 1 <= p < a.len() ==> key_lt(c, gt, #[trigger] o0[k], #[trigger] a[p]),
        !from_a ==> forall|k: int, q: int| 0 <= k < o0.len() && j - 1 <= q < b.len() ==> key_lt(c, gt, #[trigger] o0[k], #[trigger] b[q]),
        from_a ==> forall|k: int, q: int| 0 <= k < o0.len() && j <= q < b.len() ==> key_lt(c, gt, #[trigger] o0[k], #[trigger] b[q]),
        !from_a ==> forall|k: int, p: int| 0 <= k < o0.len() && i <= p < a.len() ==> key_lt(c, gt, #[trigger] o0[k], #[trigger] a[p]),
        forall|p: int| i <= p < a.len() ==> key_lt(c, gt, x, #[trigger] a[p]),
        forall|q: int| j <= q < b.len() ==> key_lt(c, gt, x, #[trigger] b[q]),
        forall|y: usize| #[trigger] o0.contains(y) <==> (a.subrange(0, if from_a { i - 1 } else { i }).contains(y)
            || b.subrange(0, if from_a { j } else { j - 1 }).contains(y)),
    ensures
        in_slots(gt, o1),
        sorted_slots(c, gt, o1),
        forall|k: int, p: int| 0 <= k < o1.len() && i <= p < a.len() ==> key_lt(c, gt, #[trigger] o1[k], #[trigger] a[p]),
        forall|k: int, q: int| 0 <= k < o1.len() && j <= q < b.len() ==> key_lt(c, gt, #[trigger] o1[k], #[trigger] b[q]),
        forall|y: usize| #[trigger] o1.contains(y) <==> (a.subrange(0, i).contains(y) || b.subrange(0, j).contains(y)),
{
    let n0 = o0.len() as int;
    assert forall|k: int| 0 <= k < o1.len() implies #[trigger] o1[k] < gt.len() by {
        if k < n0 { assert(o1[k] == o0[k]); }
    }
    assert forall|k: int, l: int| 0 <= k < l < o1.len() implies key_lt(c, gt, #[trigger] o1[k], #[trigger] o1[l]) by {
        assert(o1[k] == o0[k]);
        if l < n0 {
            assert(o1[l] == o0[l]);
        } else if from_a {
            assert(key_lt(c, gt, o0[k], a[i - 1]));
        } else {
            assert(key_lt(c, gt, o0[k], b[j - 1]));
        }
    }
    assert forall|k: int, p: int| 0 <= k < o1.len() && i <= p < a.len() implies key_lt(c, gt, #[trigger] o1[k], #[trigger] a[p]) by {
        if k < n0 { assert(o1[k] == o0[k]); } else { assert(o1[k] == x); }
    }
    assert forall|k: int, q: int| 0 <= k < o1.len() && j <= q < b.len() implies key_lt(c, gt, #[trigger] o1[k], #[trigger] b[q]) by {
        if k < n0 { assert(o1[k] == o0[k]); } else { assert(o1[k] == x); }
    }
    let ap = a.subrange(0, if from_a { i - 1 } else { i });
    let bp = b.subrange(0, if from_a { j } else { j - 1 });
    if from_a {
        assert(a.subrange(0, i) =~= ap.push(x));
        assert(b.subrange(0, j) =~= bp);
    } else {
        assert(a.subrange(0, i) =~= ap);
        assert(b.subrange(0, j) =~= bp.push(x));
    }
    assert forall|y: usize| #[trigger] o1.contains(y) <==> (a.subrange(0, i).contains(y) || b.subrange(0, j).contains(y)) by {
        if o1.contains(y) {
            let k = choose|k: int| 0 <= k < o1.len() && o1[k] == y;
            if k < n0 {
                assert(o0[k] == y);
                assert(o0.contains(y));
                if ap.contains(y) {
                    let p = choose|p: int| 0 <= p < ap.len() && ap[p] == y;
                    if from_a { assert(a.subrange(0, i)[p] == y); } else { assert(a.subrange(0, i)[p] == y); }
                } else {
                    let q = choose|q: int| 0 <= q < bp.len() && bp[q] == y;
                    assert(b.subrange(0, j)[q] == y);
                }
            } else {
                assert(y == x);
                if from_a { assert(a.subrange(0, i)[i - 1] == y); } else { assert(b.subrange(0, j)[j - 1] == y); }
            }
        }
        if a.subrange(0, i).contains(y) || b.subrange(0, j).contains(y) {
            if y == x {
                assert(o1[n0] == y);
            } else {
                if a.subrange(0, i).contains(y) {
                    let p = choose|p: int| 0 <= p < i && a.subrange(0, i)[p] == y;
                    if from_a { assert(p < i - 1); assert(ap[p] == y); } else { assert(ap[p] == y); }
                } else {
                    let q = choose|q: int| 0 <= q < j && b.subrange(0, j)[q] == y;
                    if from_a { assert(bp[q] == y); } else { assert(q < j - 1); assert(bp[q] == y); }
                }
                assert(o0.contains(y));
                let k = choose|k: int| 0 <= k < o0.len() && o0[k] == y;
                assert(o1[k] == y);
            }
        }
    }
}

/// Sorts the distinct slot indices `v` by key.
fn msort(c: &Cols, g: &Groups, v: Vec<usize>) -> (out: Vec<usize>)
    requires
        cols_wf(*c),
        groups_ok(*c, *g),
        keys_distinct(*c, g.slots@),
        in_slots(g.slots@, v@),
        v@.no_duplicates(),
    ensures
        out@.len() == v@.len(),
        in_slots(g.slots@, out@),
        sorted_slots(*c, g.slots@, out@),
        forall|x: usize| #[trigger] out@.contains(x) <==> v@.contains(x),
    decreases v@.len(),
{
    let n = v.len();
    if n <= 1 {
        return v;
    }
    let mid = n / 2;
    let mut left: Vec<usize> = Vec::with_capacity(mid);
    let mut right: Vec<usize> = Vec::with_capacity(n - mid);
    let mut k: usize = 0;
    while k < n
        invariant
            n == v@.len(), mid == n / 2, k <= n,
            left@ == v@.subrange(0, if k < mid { k as int } else { mid as int }),
            right@ == v@.subrange(mid as int, if k < mid { mid as int } else { k as int }),
        decreases n - k,
    {
        if k < mid {
            left.push(v[k]);
            proof { assert(left@ =~= v@.subrange(0, k + 1)); }
        } else {
            right.push(v[k]);
            proof { assert(right@ =~= v@.subrange(mid as int, k + 1)); }
        }
        k = k + 1;
    }
    proof {
        assert(in_slots(g.slots@, left@));
        assert(in_slots(g.slots@, right@));
        assert(left@.no_duplicates());
        assert(right@.no_duplicates());
    }
    let l = msort(c, g, left);
    let r = msort(c, g, right);
    proof {
        assert forall|i: int, j: int| 0 <= i < l@.len() && 0 <= j < r@.len() implies #[trigger] l@[i] != #[trigger] r@[j] by {
            assert(l@.contains(l@[i]));
            assert(r@.contains(r@[j]));
            if l@[i] == r@[j] {
                let p = choose|p: int| 0 <= p < left@.len() && left@[p] == l@[i];
                let q = choose|q: int| 0 <= q < right@.len() && right@[q] == r@[j];
                assert(v@[p] == v@[mid + q]);
            }
        }
    }
    let out = merge_sorted(c, g, l, r);
    proof {
        assert forall|x: usize| #[trigger] out@.contains(x) <==> v@.contains(x) by {
            if v@.contains(x) {
                let p = choose|p: int| 0 <= p < v@.len() && v@[p] == x;
                if p < mid { assert(left@[p] == x); } else { assert(right@[p - mid] == x); }
            }
            if left@.contains(x) {
                let p = choose|p: int| 0 <= p < left@.len() && left@[p] == x;
                assert(v@[p] == x);
            }
            if right@.contains(x) {
                let p = choose|p: int| 0 <= p < right@.len() && right@[p] == x;
                assert(v@[mid + p] == x);
            }
        }
    }
    out
}

/// Every slot index of `gt`, once each, in increasing key order.
pub fn sort_slots(c: &Cols, g: &Groups) -> (ord: Vec<usize>)
    requires cols_wf(*c), groups_ok(*c, *g), keys_distinct(*c, g.slots@),
    ensures
        ord@.len() == g.slots@.len(),
        in_slots(g.slots@, ord@),
        sorted_slots(*c, g.slots@, ord@),
        forall|s: int| 0 <= s < g.slots@.len() ==> #[trigger] ord@.contains(s as usize),
{
    let ng = g.slots.len();
    let mut v: Vec<usize> = Vec::new();
    let mut s: usize = 0;
    while s < ng
        invariant
            ng == g.slots@.len(), s <= ng, v@.len() == s,
            forall|k: int| 0 <= k < s ==> #[trigger] v@[k] == k,
        decreases ng - s,
    {
        v.push(s);
        s = s + 1;
    }
    proof {
        assert forall|k: int, l: int| 0 <= k < v@.len() && 0 <= l < v@.len() && k != l implies v@[k] != v@[l] by {}
        assert(in_slots(g.slots@, v@));
    }
    let ord = msort(c, g, v);
    proof {
        assert forall|s: int| 0 <= s < g.slots@.len() implies #[trigger] ord@.contains(s as usize) by {
            assert(v@[s] == s as usize);
            assert(v@.contains(s as usize));
        }
    }
    ord
}

} // verus!
