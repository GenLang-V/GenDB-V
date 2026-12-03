//! Ranks of distinct texts: the rank of text `i` is the number of texts below it in byte order. Distinct texts have
//! distinct ranks below their number, and a smaller text has a smaller rank (`lemma_text_rank_order`), so comparing
//! ranks compares texts. The ranks come from the texts' sorted order, built by merge sort (`text_ranks`:
//! `O(n log n)` comparisons and moves; ranges sorted and runs merged in parallel tasks for many texts).
use vstd::prelude::*;
use std::sync::Arc;
use vstd::set_lib::set_int_range;
use crate::spec::text::lex_cmp;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::agent::common::text_sort::{PAR_SORT_MIN, sort_ord, par_sort_ord};
use crate::gendb_entry::parallel::Dispatch;

verus! {

/// Byte order on two texts as a strict "less than".
pub open spec fn text_lt(a: Seq<u8>, b: Seq<u8>) -> bool { lex_cmp(a, b) < 0 }

/// The positions of the texts below text `i`.
pub open spec fn below_texts(keys: Seq<Seq<u8>>, i: int) -> Set<int> {
    set_int_range(0, keys.len() as int).filter(|j: int| text_lt(keys[j], keys[i]))
}

/// Distinct texts / integers.
pub open spec fn distinct_texts(keys: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < keys.len() && 0 <= j < keys.len() && i != j ==> keys[i] != keys[j]
}

pub open spec fn distinct_ints(vs: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && i != j ==> vs[i] != vs[j]
}

/// `lex_cmp` after a common prefix of `i` bytes.
proof fn lemma_lex_cmp_skip(a: Seq<u8>, b: Seq<u8>, i: int)
    requires 0 <= i <= a.len(), i <= b.len(), forall|k: int| 0 <= k < i ==> a[k] == b[k],
    ensures lex_cmp(a, b) == lex_cmp(a.subrange(i, a.len() as int), b.subrange(i, b.len() as int)),
    decreases i,
{
    if i > 0 {
        let (ta, tb) = (a.drop_first(), b.drop_first());
        assert forall|k: int| 0 <= k < i - 1 implies ta[k] == tb[k] by {
            assert(ta[k] == a[k + 1] && tb[k] == b[k + 1]);
        }
        lemma_lex_cmp_skip(ta, tb, i - 1);
        assert(ta.subrange(i - 1, ta.len() as int) =~= a.subrange(i, a.len() as int));
        assert(tb.subrange(i - 1, tb.len() as int) =~= b.subrange(i, b.len() as int));
        assert(a.len() > 0 && b.len() > 0 && a[0] == b[0]);
    } else {
        assert(a.subrange(0, a.len() as int) =~= a);
        assert(b.subrange(0, b.len() as int) =~= b);
    }
}

/// `lex_cmp` of `a[alo..ahi]` and `b[blo..bhi]`.
pub fn lex_cmp_exec(a: &Vec<u8>, alo: usize, ahi: usize, b: &Vec<u8>, blo: usize, bhi: usize) -> (r: i8)
    requires alo <= ahi <= a@.len(), blo <= bhi <= b@.len(),
    ensures r as int == lex_cmp(a@.subrange(alo as int, ahi as int), b@.subrange(blo as int, bhi as int)),
{
    let ghost sa = a@.subrange(alo as int, ahi as int);
    let ghost sb = b@.subrange(blo as int, bhi as int);
    let na = ahi - alo;
    let nb = bhi - blo;
    let mut i: usize = 0;
    while i < na && i < nb
        invariant
            na == sa.len(), nb == sb.len(), i <= na, i <= nb, alo <= ahi <= a@.len(), blo <= bhi <= b@.len(),
            na == ahi - alo, nb == bhi - blo,
            sa == a@.subrange(alo as int, ahi as int), sb == b@.subrange(blo as int, bhi as int),
            forall|k: int| 0 <= k < i ==> sa[k] == sb[k],
        decreases na - i,
    {
        let x = a[alo + i];
        let y = b[blo + i];
        proof { assert(sa[i as int] == x && sb[i as int] == y); }
        if x != y {
            proof {
                lemma_lex_cmp_skip(sa, sb, i as int);
                let (ra, rb) = (sa.subrange(i as int, na as int), sb.subrange(i as int, nb as int));
                assert(ra[0] == x && rb[0] == y);
            }
            return if x < y { -1 } else { 1 };
        }
        i = i + 1;
    }
    proof {
        lemma_lex_cmp_skip(sa, sb, i as int);
        let (ra, rb) = (sa.subrange(i as int, na as int), sb.subrange(i as int, nb as int));
        assert(ra.len() == 0 || rb.len() == 0);
    }
    if na < nb { -1 } else if na > nb { 1 } else { 0 }
}

/// A strictly smaller text has strictly fewer texts below it, and distinct texts differ in rank.
pub proof fn lemma_text_rank_order(keys: Seq<Seq<u8>>, i: int, j: int)
    requires distinct_texts(keys), 0 <= i < keys.len(), 0 <= j < keys.len(), text_lt(keys[i], keys[j]),
    ensures below_texts(keys, i).len() < below_texts(keys, j).len(),
{
    let (si, sj) = (below_texts(keys, i), below_texts(keys, j));
    vstd::set_lib::lemma_int_range(0, keys.len() as int);
    assert(si.subset_of(sj.remove(i))) by {
        assert forall|z: int| si.contains(z) implies sj.remove(i).contains(z) by {
            assert(text_lt(keys[z], keys[i]));
            lemma_lex_cmp_trans(keys[z], keys[i], keys[j]);
            lemma_lex_cmp_zero(keys[z], keys[j]);
            if keys[z] == keys[j] {
                lemma_lex_cmp_antisym(keys[i], keys[j]);
            }
            if z == i {
                lemma_lex_cmp_zero(keys[i], keys[i]);
            }
        }
    }
    assert(sj.contains(i));
    vstd::set_lib::lemma_len_subset(si, sj.remove(i));
}

/// Distinct texts have distinct ranks; ranks lie below the number of texts.
pub proof fn lemma_text_ranks(keys: Seq<Seq<u8>>, i: int, j: int)
    requires distinct_texts(keys), 0 <= i < keys.len(), 0 <= j < keys.len(),
    ensures
        below_texts(keys, i).len() < keys.len(),
        i != j ==> below_texts(keys, i).len() != below_texts(keys, j).len(),
        (below_texts(keys, i).len() < below_texts(keys, j).len()) == text_lt(keys[i], keys[j]),
{
    vstd::set_lib::lemma_int_range(0, keys.len() as int);
    let si = below_texts(keys, i);
    assert(si.subset_of(set_int_range(0, keys.len() as int).remove(i))) by {
        assert forall|z: int| si.contains(z) implies set_int_range(0, keys.len() as int).remove(i).contains(z) by {
            if z == i { lemma_lex_cmp_zero(keys[i], keys[i]); }
        }
    }
    vstd::set_lib::lemma_len_subset(si, set_int_range(0, keys.len() as int).remove(i));
    lemma_lex_cmp_antisym(keys[i], keys[j]);
    lemma_lex_cmp_zero(keys[i], keys[j]);
    if i != j {
        if text_lt(keys[i], keys[j]) { lemma_text_rank_order(keys, i, j); } else { lemma_text_rank_order(keys, j, i); }
    } else {
        lemma_lex_cmp_zero(keys[i], keys[i]);
    }
}


/// The ranks of byte strings held in `bytes` (key `i` at `bytes[off[i] .. off[i + 1]]`).
/// `ord` lists distinct positions of `keys` in strictly increasing text order.
pub open spec fn sorted_ord(keys: Seq<Seq<u8>>, ord: Seq<usize>) -> bool {
    forall|p: int, q: int| 0 <= p < q < ord.len() ==> text_lt(keys[ord[p] as int], keys[ord[q] as int])
}

/// `ord` lists exactly the positions `0..i`.
pub open spec fn ord_is(ord: Seq<usize>, i: int) -> bool {
    &&& ord.len() == i
    &&& forall|p: int| 0 <= p < ord.len() ==> (#[trigger] ord[p]) < i
    &&& forall|x: int| 0 <= x < i ==> #[trigger] in_ord(ord, x)
}

/// `x` is listed in `ord`.
pub open spec fn in_ord(ord: Seq<usize>, x: int) -> bool {
    exists|p: int| 0 <= p < ord.len() && #[trigger] ord[p] == x
}

/// Text order is irreflexive and asymmetric.
proof fn lemma_lt_asym(a: Seq<u8>, b: Seq<u8>)
    ensures !(text_lt(a, b) && text_lt(b, a)), !text_lt(a, a),
{
    lemma_lex_cmp_antisym(a, b);
    lemma_lex_cmp_zero(a, a);
}

/// The rank of the text at position `p` of a sorted permutation is `p`.
proof fn lemma_sorted_rank(keys: Seq<Seq<u8>>, ord: Seq<usize>, p: int)
    requires distinct_texts(keys), sorted_ord(keys, ord), ord_is(ord, keys.len() as int), 0 <= p < ord.len(),
    ensures below_texts(keys, ord[p] as int).len() == p,
{
    let x = ord[p] as int;
    let f = |q: int| ord[q] as int;
    let dom = set_int_range(0, p);
    vstd::set_lib::lemma_int_range(0, p);
    assert(below_texts(keys, x) =~= dom.map(f)) by {
        assert forall|z: int| below_texts(keys, x).contains(z) implies dom.map(f).contains(z) by {
            vstd::set_lib::lemma_int_range(0, keys.len() as int);
            assert(in_ord(ord, z));
            let q = choose|q: int| 0 <= q < ord.len() && #[trigger] ord[q] == z;
            if q >= p {
                if q == p { lemma_lt_asym(keys[x], keys[x]); }
                else { lemma_lt_asym(keys[x], keys[z]); }
            }
            assert(dom.contains(q) && f(q) == z);
        }
        assert forall|z: int| dom.map(f).contains(z) implies below_texts(keys, x).contains(z) by {
            let q = choose|q: int| dom.contains(q) && f(q) == z;
            vstd::set_lib::lemma_int_range(0, keys.len() as int);
            assert(text_lt(keys[ord[q] as int], keys[ord[p] as int]));
        }
    }
    assert forall|a: int, b: int| dom.contains(a) && dom.contains(b) && f(a) == f(b) implies a == b by {
        if a < b { lemma_lt_asym(keys[ord[a] as int], keys[ord[b] as int]); }
        if b < a { lemma_lt_asym(keys[ord[a] as int], keys[ord[b] as int]); }
    }
    vstd::set_lib::lemma_map_size(dom, dom.map(f), f);
}

/// The ranks of distinct texts `keys[i] = bytes[off[i]..off[i + 1]]`: their sorted order by merge sort (in parallel
/// tasks for many texts), then each text's position in it.
pub fn text_ranks(bytes: &Arc<Vec<u8>>, off: &Arc<Vec<usize>>, Ghost(keys): Ghost<Seq<Seq<u8>>>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Vec<usize>)
    requires
        off@.len() == keys.len() + 1, distinct_texts(keys), 1 <= workers,
        forall|i: int| 0 <= i < keys.len() ==> off@[i] <= #[trigger] off@[i + 1] <= bytes@.len()
            && bytes@.subrange(off@[i] as int, off@[i + 1] as int) == keys[i],
    ensures r@.len() == keys.len(), forall|i: int| 0 <= i < keys.len() ==> #[trigger] r@[i] == below_texts(keys, i).len(),
{
    let n = off.len() - 1;
    let ord = if n >= PAR_SORT_MIN && workers > 1 {
        par_sort_ord(bytes, off, Ghost(keys), workers, dispatch)
    } else {
        sort_ord(bytes, off, 0, n, Ghost(keys))
    };
    proof { assert(ord_is(ord@, n as int)); }
    let mut r: Vec<usize> = vec![0usize; n];
    let mut p: usize = 0;
    while p < n
        invariant
            n == keys.len(), p <= n, r@.len() == n, distinct_texts(keys), sorted_ord(keys, ord@), ord_is(ord@, n as int),
            forall|q: int| 0 <= q < p ==> #[trigger] r@[ord@[q] as int] == q,
        decreases n - p,
    {
        let x = ord[p];
        let ghost r0 = r@;
        r.set(x, p);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] r@[ord@[q] as int] == q by {
                if q < p {
                    if ord@[q] == x { lemma_lt_asym(keys[x as int], keys[x as int]); }
                    assert(r@[ord@[q] as int] == r0[ord@[q] as int]);
                }
            }
        }
        p = p + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] r@[i] == below_texts(keys, i).len() by {
            assert(in_ord(ord@, i));
            let q = choose|q: int| 0 <= q < ord@.len() && #[trigger] ord@[q] == i;
            lemma_sorted_rank(keys, ord@, q);
        }
    }
    r
}

/// `ord` lists the positions of `keys` in increasing text order, and `r` is its inverse (the rank of each key).
pub open spec fn ord_ok(keys: Seq<Seq<u8>>, ord: Seq<usize>, r: Seq<usize>) -> bool {
    &&& sorted_ord(keys, ord) && ord.len() == keys.len()
    &&& forall|p: int| 0 <= p < ord.len() ==> (#[trigger] ord[p]) < keys.len()
    &&& r.len() == keys.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] r[i] < keys.len() && ord[r[i] as int] == i
}

/// The sorted order of distinct texts `keys[i] = bytes[off[i]..off[i + 1]]` and its inverse (see `text_ranks`).
pub fn text_order(bytes: &Arc<Vec<u8>>, off: &Arc<Vec<usize>>, Ghost(keys): Ghost<Seq<Seq<u8>>>, workers: usize, dispatch: &mut Dispatch)
    -> (r: (Vec<usize>, Vec<usize>))
    requires
        off@.len() == keys.len() + 1, distinct_texts(keys), 1 <= workers,
        forall|i: int| 0 <= i < keys.len() ==> off@[i] <= #[trigger] off@[i + 1] <= bytes@.len()
            && bytes@.subrange(off@[i] as int, off@[i + 1] as int) == keys[i],
    ensures ord_ok(keys, r.0@, r.1@),
{
    let n = off.len() - 1;
    let ord = if n >= PAR_SORT_MIN && workers > 1 {
        par_sort_ord(bytes, off, Ghost(keys), workers, dispatch)
    } else {
        sort_ord(bytes, off, 0, n, Ghost(keys))
    };
    proof { assert(ord_is(ord@, n as int)); }
    let mut r: Vec<usize> = vec![0usize; n];
    let mut p: usize = 0;
    while p < n
        invariant
            n == keys.len(), p <= n, r@.len() == n, distinct_texts(keys), sorted_ord(keys, ord@), ord_is(ord@, n as int),
            forall|q: int| 0 <= q < p ==> #[trigger] r@[ord@[q] as int] == q,
        decreases n - p,
    {
        let x = ord[p];
        let ghost r0 = r@;
        r.set(x, p);
        proof {
            assert forall|q: int| 0 <= q < p + 1 implies #[trigger] r@[ord@[q] as int] == q by {
                if q < p {
                    if ord@[q] == x { lemma_lt_asym(keys[x as int], keys[x as int]); }
                    assert(r@[ord@[q] as int] == r0[ord@[q] as int]);
                }
            }
        }
        p = p + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] r@[i] < keys.len() && ord@[r@[i] as int] == i by {
            assert(in_ord(ord@, i));
            let q = choose|q: int| 0 <= q < ord@.len() && #[trigger] ord@[q] == i;
            assert(r@[ord@[q] as int] == q);
        }
    }
    (ord, r)
}

} // verus!
