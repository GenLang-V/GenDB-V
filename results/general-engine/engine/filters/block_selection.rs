//! Block selection of the fused single-table scan (`fused_scan_aggregation`): the rows of a block `[b, e)` of a base table on which
//! an optional compiled filter (`scan_kernels::Kern`; `None`: no WHERE) is `True`, written in increasing order to a
//! preallocated buffer (no allocation: callable inside worker tasks).
//!
//! The integer ranges of the kernel's conjunction spine (`scan_kernels::IRange`, collected here as `scan_kernels` does for its
//! own scans) run first: one tight pass over the block's rows for the first range (the first two when both are 32-bit
//! columns, compared in `i32` over `split_at` slices without per-row bounds tests), then one compacting pass over the
//! survivors per further range; the whole kernel is evaluated per survivor only when the ranges are not exactly the
//! kernel. Meaning: the buffer's first `c` entries are `fsel_rows(kn, b, e)`, the block's rows filtered (vstd
//! `Seq::filter`) by `scan_kernels::acc_true`, the kernel's truth.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::scalar::*;
use crate::gendb_entry::work::put;
use crate::agent::relations::inputs_and_tuples::NULL_ID;
use crate::agent::filters::scan_kernels::{
    Kern, acc_true, IRange, rhold, seg_hold, rng, RPlan, kern_wf, has_like, plan_ok, lemma_rng_split, ranges_wf,
    coll_row, Leaf, range_of, ord_half, kv, lemma_rng_push, icol_get, kern_true, filt
};
use crate::agent::storage_access::typed_column_reads::{NCol, ncol_len, ncol_val, ncol_copy};
use crate::agent::support::bit_words::{lemma_mbit_and, lemma_mbit_or, lemma_mbit_xor, lemma_mbit_zero, low_bits, mbit};

verus! {

// ------------------------------------------------------------------------------------------- meaning

pub open spec fn fpass(kn: Option<Kern>) -> spec_fn(u32) -> bool {
    |x: u32| acc_true(kn, x)
}

pub open spec fn rpass(r: IRange) -> spec_fn(u32) -> bool {
    |x: u32| rhold(r, x as int)
}

pub open spec fn mpass(rs: Seq<IRange>, m: int) -> spec_fn(u32) -> bool {
    |x: u32| seg_hold(rs, 0, m, x as int)
}

pub open spec fn fsel_rows(kn: Option<Kern>, lo: int, hi: int) -> Seq<u32> {
    rng(lo, hi).filter(fpass(kn))
}

/// The optional kernel and its range plan over `n` rows (the kernel never fails: no LIKE / SUBSTRING leaf).
pub open spec fn sel_wf(kn: Option<Kern>, rp: RPlan, n: nat) -> bool {
    match kn {
        None => true,
        Some(k) => kern_wf(k, n) && !has_like(k) && plan_ok(rp, k, n),
    }
}

// ------------------------------------------------------------------------------------------- filter laws

pub proof fn lemma_filter_push<A>(s: Seq<A>, x: A, p: spec_fn(A) -> bool)
    ensures s.push(x).filter(p) == if p(x) { s.filter(p).push(x) } else { s.filter(p) },
{
    reveal(Seq::filter);
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

pub proof fn lemma_filter_ext<A>(s: Seq<A>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i]) == q(s[i]),
    ensures s.filter(p) == s.filter(q),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies p(#[trigger] d[i]) == q(d[i]) by {
            assert(d[i] == s[i]);
        }
        lemma_filter_ext(d, p, q);
        assert(p(s[s.len() - 1]) == q(s[s.len() - 1]));
    }
}

pub proof fn lemma_filter_and<A>(s: Seq<A>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool, pq: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < s.len() ==> pq(#[trigger] s[i]) == (p(s[i]) && q(s[i])),
    ensures s.filter(p).filter(q) == s.filter(pq),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        let x = s[s.len() - 1];
        assert forall|i: int| 0 <= i < d.len() implies pq(#[trigger] d[i]) == (p(d[i]) && q(d[i])) by {
            assert(d[i] == s[i]);
        }
        lemma_filter_and(d, p, q, pq);
        assert(s =~= d.push(x));
        lemma_filter_push(d, x, p);
        lemma_filter_push(d, x, pq);
        if p(x) {
            lemma_filter_push(d.filter(p), x, q);
        }
    }
}

pub proof fn lemma_fsel_split(kn: Option<Kern>, a: int, b: int, c: int)
    requires a <= b <= c,
    ensures fsel_rows(kn, a, b) + fsel_rows(kn, b, c) == fsel_rows(kn, a, c),
{
    lemma_rng_split(a, b, c);
    Seq::filter_distributes_over_add(rng(a, b), rng(b, c), fpass(kn));
}

pub proof fn lemma_fsel_empty(kn: Option<Kern>, a: int)
    ensures fsel_rows(kn, a, a) == Seq::<u32>::empty(),
{
    reveal(Seq::filter);
    assert(rng(a, a) =~= Seq::<u32>::empty());
}

pub proof fn lemma_filter_all<A>(s: Seq<A>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < s.len() ==> q(#[trigger] s[i]),
    ensures forall|i: int| 0 <= i < s.filter(p).len() ==> q(#[trigger] s.filter(p)[i]) && p(s.filter(p)[i]),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies q(#[trigger] d[i]) by {
            assert(d[i] == s[i]);
        }
        lemma_filter_all(d, p, q);
        let f = s.filter(p);
        let fd = d.filter(p);
        assert forall|i: int| 0 <= i < f.len() implies q(#[trigger] f[i]) && p(f[i]) by {
            if i < fd.len() {
                assert(f[i] == fd[i]);
            } else {
                assert(f[i] == s[s.len() - 1]);
            }
        }
    }
}

pub open spec fn inr(a: int, b: int) -> spec_fn(u32) -> bool {
    |x: u32| a <= x < b
}

pub proof fn lemma_fsel_props(kn: Option<Kern>, a: int, b: int)
    requires 0 <= a <= b <= NULL_ID,
    ensures
        forall|i: int| 0 <= i < fsel_rows(kn, a, b).len() ==> a <= (#[trigger] fsel_rows(kn, a, b)[i] as int) < b
            && acc_true(kn, fsel_rows(kn, a, b)[i]),
        forall|x: u32| a <= x < b && acc_true(kn, x) ==> #[trigger] fsel_rows(kn, a, b).contains(x),
{
    let s = rng(a, b);
    #[allow(deprecated)]
    s.filter_lemma(fpass(kn));
    lemma_filter_all(s, fpass(kn), inr(a, b));
    assert forall|x: u32| a <= x < b && acc_true(kn, x) implies #[trigger] fsel_rows(kn, a, b).contains(x) by {
        let j = x - a;
        assert(s[j] == x);
    }
}

// ------------------------------------------------------------------------------------------- range plans

proof fn lemma_seg_join(r1: Seq<IRange>, r2: Seq<IRange>, a: int, b: int, j: int)
    requires 0 <= a <= b <= r1.len(), b <= r2.len(), r2.subrange(0, b) == r1.subrange(0, b),
    ensures
        seg_hold(r2, a, b, j) == seg_hold(r1, a, b, j),
        seg_hold(r2, a, r2.len() as int, j) == (seg_hold(r2, a, b, j) && seg_hold(r2, b, r2.len() as int, j)),
{
    assert forall|q: int| a <= q < b implies r2[q] == r1[q] by {
        let s1 = r1.subrange(0, b);
        let s2 = r2.subrange(0, b);
        assert(s2[q] == r2[q]);
        assert(s1[q] == r1[q]);
    }
    if seg_hold(r2, a, b, j) {
        assert forall|q: int| a <= q < b implies #[trigger] rhold(r1[q], j) by {
            assert(rhold(r2[q], j));
        }
    }
    if seg_hold(r1, a, b, j) {
        assert forall|q: int| a <= q < b implies #[trigger] rhold(r2[q], j) by {
            assert(rhold(r1[q], j));
        }
    }
}

/// Collects the integer ranges of the conjunction spine of `k` after the ranges already in `rs`; `true` when they are
/// the whole kernel.
fn collect(k: &Kern, rs: &mut Vec<IRange>, Ghost(n): Ghost<nat>) -> (exact: bool)
    requires kern_wf(*k, n), ranges_wf(old(rs)@, n),
    ensures
        final(rs)@.len() >= old(rs)@.len(),
        final(rs)@.subrange(0, old(rs)@.len() as int) == old(rs)@,
        ranges_wf(final(rs)@, n),
        forall|j: int| 0 <= j < n ==> #[trigger] coll_row(*k, final(rs)@, old(rs)@.len() as int, exact, j),
    decreases k,
{
    let ghost r0 = rs@;
    match k {
        Kern::Leaf(Leaf::IntK { op, col, c, half }) => {
            let (a, b, inv) = range_of(*op, *c, *half);
            rs.push(IRange { col: ncol_copy(col), lo: a, hi: b, inv });
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
                assert forall|j: int| 0 <= j < n implies #[trigger] coll_row(*k, rs@, r0.len() as int, true, j) by {
                    let x: i128 = ncol_val(*col, j) as i128;
                    assert(x as int == ncol_val(*col, j));
                    assert(cmp_holds(*op, ord_half(x as int, *c as int, *half)) == ((a <= x && x <= b) != inv));
                    let rr = rs@[r0.len() as int];
                    if seg_hold(rs@, r0.len() as int, rs@.len() as int, j) {
                        assert(rhold(rr, j));
                    }
                    if kv(*k, j) == Truth::True {
                        assert forall|q: int| r0.len() <= q < rs@.len() implies #[trigger] rhold(rs@[q], j) by {
                            assert(q == r0.len());
                        }
                    }
                }
            }
            true
        },
        Kern::Leaf(Leaf::Const(Truth::True)) => {
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
            }
            true
        },
        Kern::And(ka, kb) => {
            let ea = collect(ka, rs, Ghost(n));
            let ghost r1 = rs@;
            let eb = collect(kb, rs, Ghost(n));
            let ghost r2 = rs@;
            let ghost ex = ea && eb;
            proof {
                assert(r2.subrange(0, r0.len() as int) =~= r0) by {
                    assert forall|q: int| 0 <= q < r0.len() implies r2.subrange(0, r0.len() as int)[q] == r0[q] by {
                        assert(r2.subrange(0, r1.len() as int)[q] == r1[q]);
                        assert(r1.subrange(0, r0.len() as int)[q] == r0[q]);
                    }
                }
                assert forall|j: int| 0 <= j < n implies #[trigger] coll_row(*k, r2, r0.len() as int, ex, j) by {
                    assert(coll_row(**ka, r1, r0.len() as int, ea, j));
                    assert(coll_row(**kb, r2, r1.len() as int, eb, j));
                    assert(r2.subrange(0, r1.len() as int) == r1.subrange(0, r1.len() as int)) by {
                        assert(r1.subrange(0, r1.len() as int) =~= r1);
                    }
                    lemma_seg_join(r1, r2, r0.len() as int, r1.len() as int, j);
                }
            }
            ea && eb
        },
        _ => {
            proof {
                assert(rs@.subrange(0, r0.len() as int) =~= r0);
            }
            false
        },
    }
}

pub fn sel_plan(kn: &Option<Kern>, Ghost(n): Ghost<nat>) -> (p: RPlan)
    requires *kn matches Some(k) ==> kern_wf(k, n),
    ensures *kn matches Some(k) ==> plan_ok(p, k, n),
{
    let mut rs: Vec<IRange> = Vec::new();
    match kn {
        Some(k) => {
            let exact = collect(k, &mut rs, Ghost(n));
            proof {
                assert(rs@.subrange(0, 0) =~= rs@.subrange(0, 0));
            }
            RPlan { rs, exact }
        },
        None => RPlan { rs, exact: true },
    }
}

// ------------------------------------------------------------------------------------------- passes

fn pass_all(b: usize, e: usize, sel: &mut Vec<u32>) -> (c: usize)
    requires b <= e < NULL_ID, e - b <= old(sel)@.len(),
    ensures final(sel)@.len() == old(sel)@.len(), c == e - b, final(sel)@.subrange(0, c as int) == rng(b as int, e as int),
    no_unwind
{
    let _sl = sel.len();
    let mut i: usize = b;
    while i < e
        invariant
            b <= i <= e < NULL_ID,
            e - b <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            sel@.subrange(0, i - b) == rng(b as int, i as int),
        decreases e - i,
    {
        let ghost s0 = sel@;
        put(sel, i - b, i as u32);
        proof {
            lemma_rng_push(b as int, i as int);
            assert(sel@.subrange(0, i - b + 1) =~= s0.subrange(0, i - b).push(i as u32));
        }
        i = i + 1;
    }
    e - b
}

/// (32-bit column) The rows of `[b, e)` in range `r`, into `sel[0 .. c]` (one test per row, no branch on its outcome).
fn pass_first32(v: &'static [i32], r: &IRange, n: usize, b: usize, e: usize, sel: &mut Vec<u32>) -> (c: usize)
    requires r.col == NCol::I32(v), v@.len() == n, b <= e <= n, n < NULL_ID, e - b <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        c <= e - b,
        final(sel)@.subrange(0, c as int) == rng(b as int, e as int).filter(rpass(*r)),
    no_unwind
{
    let _sl = sel.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    if lo > hi {
        // an empty range: every row or none
        if inv {
            let c = pass_all(b, e, sel);
            proof {
                lemma_filter_true(rng(b as int, e as int));
                lemma_filter_ext(rng(b as int, e as int), tpass(), rpass(*r));
            }
            return c;
        } else {
            proof {
                lemma_filter_none(rng(b as int, e as int), rpass(*r));
            }
            return 0;
        }
    }
    let (lo32, hi32) = bounds32(r);
    // the block's rows as a slice of the block's length (no per-row bounds test)
    let (h, _) = v.split_at(e);
    let (_, sv) = h.split_at(b);
    let len = e - b;
    let mut w: usize = 0;
    let mut j: usize = 0;
    proof {
        lemma_fsel_empty(None, b as int);
        reveal(Seq::filter);
        assert(rng(b as int, b as int) =~= Seq::<u32>::empty());
    }
    while j < len
        invariant
            r.col == NCol::I32(v),
            v@.len() == n,
            sv@ == v@.subrange(b as int, e as int),
            len == e - b,
            lo == r.lo,
            hi == r.hi,
            lo <= hi,
            forall|x: i32| #[trigger] in32(lo32, hi32, x) == inrg(*r, x),
            inv == r.inv,
            j <= len,
            b <= e <= n < NULL_ID,
            w <= j,
            e - b <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            sel@.subrange(0, w as int) == rng(b as int, (b + j) as int).filter(rpass(*r)),
        decreases len - j,
    {
        let x32 = sv[j];
        let pass = ((lo32 <= x32) == (x32 <= hi32)) != inv;
        let i = b + j;
        let ghost x = x32 as i128;
        let ghost s0 = sel@;
        put(sel, w, i as u32);
        proof {
            assert(x32 == v@[i as int]);
            assert(in32(lo32, hi32, x32) == inrg(*r, x32));
            lemma_rng_push(b as int, i as int);
            lemma_filter_push(rng(b as int, i as int), i as u32, rpass(*r));
            assert(ncol_val(r.col, i as int) == x as int);
            assert(rpass(*r)(i as u32) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0.subrange(0, w as int).push(i as u32));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0.subrange(0, w as int));
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        j = j + 1;
    }
    w
}

/// `lo <= x <= hi` for `lo <= hi + 1`, written without a branch.
pub open spec fn in32(lo: i32, hi: i32, x: i32) -> bool {
    (lo <= x) == (x <= hi)
}

pub open spec fn inrg(r: IRange, x: i32) -> bool {
    r.lo <= x as i128 && x as i128 <= r.hi
}

/// `i32` bounds `(lo, hi)` of a range over `i32` values: `lo <= x <= hi` iff `r.lo <= x <= r.hi` (`(1, 0)`: empty).
fn bounds32(r: &IRange) -> (b: (i32, i32))
    ensures
        b.0 as int <= b.1 as int + 1,
        forall|x: i32| #[trigger] in32(b.0, b.1, x) == inrg(*r, x),
    no_unwind
{
    if r.lo > r.hi || r.lo > 0x7fff_ffff || r.hi < -0x8000_0000 {
        (1, 0)
    } else {
        let lo: i32 = if r.lo < -0x8000_0000 { -0x8000_0000 } else { r.lo as i32 };
        let hi: i32 = if r.hi > 0x7fff_ffff { 0x7fff_ffff } else { r.hi as i32 };
        (lo, hi)
    }
}

pub open spec fn pass2(r0: IRange, r1: IRange) -> spec_fn(u32) -> bool {
    |x: u32| rhold(r0, x as int) && rhold(r1, x as int)
}

/// (two 32-bit columns) The rows of `[b, e)` in both ranges `r0` and `r1`, into `sel[0 .. c]` (both tests per row,
/// no branch on their outcome).
fn pass_first2_32(v0: &'static [i32], r0: &IRange, v1: &'static [i32], r1: &IRange, n: usize, b: usize, e: usize,
    sel: &mut Vec<u32>) -> (c: usize)
    requires
        r0.col == NCol::I32(v0), r1.col == NCol::I32(v1), v0@.len() == n, v1@.len() == n,
        b <= e <= n, n < NULL_ID, e - b <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        c <= e - b,
        final(sel)@.subrange(0, c as int) == rng(b as int, e as int).filter(pass2(*r0, *r1)),
    no_unwind
{
    let _sl = sel.len();
    let (lo0, hi0) = bounds32(r0);
    let (lo1, hi1) = bounds32(r1);
    let inv0 = r0.inv;
    let inv1 = r1.inv;
    // the block's rows of both columns as slices of the block's length (no per-row bounds test)
    let (h0, _) = v0.split_at(e);
    let (_, s0) = h0.split_at(b);
    let (h1, _) = v1.split_at(e);
    let (_, s1) = h1.split_at(b);
    let len = e - b;
    let mut w: usize = 0;
    let mut j: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(rng(b as int, b as int) =~= Seq::<u32>::empty());
    }
    while j < len
        invariant
            r0.col == NCol::I32(v0),
            r1.col == NCol::I32(v1),
            v0@.len() == n,
            v1@.len() == n,
            s0@ == v0@.subrange(b as int, e as int),
            s1@ == v1@.subrange(b as int, e as int),
            len == e - b,
            forall|x: i32| #[trigger] in32(lo0, hi0, x) == inrg(*r0, x),
            forall|x: i32| #[trigger] in32(lo1, hi1, x) == inrg(*r1, x),
            inv0 == r0.inv,
            inv1 == r1.inv,
            b <= e <= n < NULL_ID,
            j <= len,
            w <= j,
            e - b <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            sel@.subrange(0, w as int) == rng(b as int, (b + j) as int).filter(pass2(*r0, *r1)),
        decreases len - j,
    {
        let x0 = s0[j];
        let x1 = s1[j];
        let p0 = ((lo0 <= x0) == (x0 <= hi0)) != inv0;
        let p1 = ((lo1 <= x1) == (x1 <= hi1)) != inv1;
        // both tests counted without a branch on the first one's outcome
        let both: u32 = (if p0 { 1u32 } else { 0u32 }) + (if p1 { 1u32 } else { 0u32 });
        let pass = both == 2;
        let i = b + j;
        let ghost s0v = sel@;
        put(sel, w, i as u32);
        proof {
            assert(x0 == v0@[i as int]);
            assert(x1 == v1@[i as int]);
            assert(in32(lo0, hi0, x0) == inrg(*r0, x0));
            assert(in32(lo1, hi1, x1) == inrg(*r1, x1));
            lemma_rng_push(b as int, i as int);
            lemma_filter_push(rng(b as int, i as int), i as u32, pass2(*r0, *r1));
            assert(ncol_val(r0.col, i as int) == x0 as int);
            assert(ncol_val(r1.col, i as int) == x1 as int);
            assert(pass2(*r0, *r1)(i as u32) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0v.subrange(0, w as int).push(i as u32));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0v.subrange(0, w as int));
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        j = j + 1;
    }
    w
}

/// The rows of `[b, e)` in range `r`, into `sel[0 .. c]` (one test per row, no branch on its outcome).
fn pass_first(r: &IRange, n: usize, b: usize, e: usize, sel: &mut Vec<u32>) -> (c: usize)
    requires ncol_len(r.col) == n, b <= e <= n, n < NULL_ID, e - b <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        c <= e - b,
        final(sel)@.subrange(0, c as int) == rng(b as int, e as int).filter(rpass(*r)),
    no_unwind
{
    match &r.col {
        NCol::I32(v) => { return pass_first32(*v, r, n, b, e, sel); },
        _ => {},
    }
    let _sl = sel.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    let mut w: usize = 0;
    let mut i: usize = b;
    proof {
        lemma_fsel_empty(None, b as int);
        reveal(Seq::filter);
        assert(rng(b as int, b as int) =~= Seq::<u32>::empty());
    }
    while i < e
        invariant
            ncol_len(r.col) == n,
            lo == r.lo,
            hi == r.hi,
            inv == r.inv,
            b <= i <= e,
            e <= n < NULL_ID,
            w <= i - b,
            e - b <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            sel@.subrange(0, w as int) == rng(b as int, i as int).filter(rpass(*r)),
        decreases e - i,
    {
        let x = icol_get(&r.col, i);
        let pass = (lo <= x && x <= hi) != inv;
        let ghost s0 = sel@;
        put(sel, w, i as u32);
        proof {
            lemma_rng_push(b as int, i as int);
            lemma_filter_push(rng(b as int, i as int), i as u32, rpass(*r));
            assert(rpass(*r)(i as u32) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0.subrange(0, w as int).push(i as u32));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0.subrange(0, w as int));
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
    w
}

/// (32-bit column) The rows `ls = sel[0 .. c]` in range `r`, compacted in place to `sel[0 .. w]`.
fn pass_next32(v: &'static [i32], r: &IRange, n: usize, sel: &mut Vec<u32>, c: usize, Ghost(ls): Ghost<Seq<u32>>) -> (w: usize)
    requires
        r.col == NCol::I32(v),
        v@.len() == n,
        c <= old(sel)@.len(),
        old(sel)@.subrange(0, c as int) == ls,
        forall|i: int| 0 <= i < c ==> (#[trigger] ls[i] as int) < n,
    ensures
        final(sel)@.len() == old(sel)@.len(),
        w <= c,
        final(sel)@.subrange(0, w as int) == ls.filter(rpass(*r)),
    no_unwind
{
    let _sl = sel.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    if lo > hi {
        // an empty range: every row or none
        if inv {
            proof {
                lemma_filter_true(ls);
                lemma_filter_ext(ls, tpass(), rpass(*r));
                assert(sel@.subrange(0, c as int) == ls);
            }
            return c;
        } else {
            proof {
                lemma_filter_none(ls, rpass(*r));
                assert(sel@.subrange(0, 0) =~= Seq::<u32>::empty());
            }
            return 0;
        }
    }
    let (lo32, hi32) = bounds32(r);
    let mut w: usize = 0;
    let mut i: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(ls.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while i < c
        invariant
            r.col == NCol::I32(v),
            v@.len() == n,
            lo == r.lo,
            hi == r.hi,
            lo <= hi,
            forall|x: i32| #[trigger] in32(lo32, hi32, x) == inrg(*r, x),
            inv == r.inv,
            ls.len() == c,
            forall|q: int| 0 <= q < c ==> (#[trigger] ls[q] as int) < n,
            i <= c,
            w <= i,
            c <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            forall|q: int| i <= q < c ==> #[trigger] sel@[q] == ls[q],
            sel@.subrange(0, w as int) == ls.subrange(0, i as int).filter(rpass(*r)),
        decreases c - i,
    {
        let id = sel[i];
        proof {
            assert(id == ls[i as int]);
        }
        let x32 = v[id as usize];
        let pass = ((lo32 <= x32) == (x32 <= hi32)) != inv;
        let ghost x = x32 as i128;
        let ghost s0 = sel@;
        put(sel, w, id);
        proof {
            assert(in32(lo32, hi32, x32) == inrg(*r, x32));
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_filter_push(ls.subrange(0, i as int), id, rpass(*r));
            assert(ncol_val(r.col, id as int) == x as int);
            assert(rpass(*r)(id) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0.subrange(0, w as int).push(id));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0.subrange(0, w as int));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] sel@[q] == ls[q] by {
                assert(s0[q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
    proof {
        assert(ls.subrange(0, c as int) =~= ls);
    }
    w
}

/// The rows `ls = sel[0 .. c]` in range `r`, compacted in place to `sel[0 .. w]`.
fn pass_next(r: &IRange, n: usize, sel: &mut Vec<u32>, c: usize, Ghost(ls): Ghost<Seq<u32>>) -> (w: usize)
    requires
        ncol_len(r.col) == n,
        c <= old(sel)@.len(),
        old(sel)@.subrange(0, c as int) == ls,
        forall|i: int| 0 <= i < c ==> (#[trigger] ls[i] as int) < n,
    ensures
        final(sel)@.len() == old(sel)@.len(),
        w <= c,
        final(sel)@.subrange(0, w as int) == ls.filter(rpass(*r)),
    no_unwind
{
    match &r.col {
        NCol::I32(v) => { return pass_next32(*v, r, n, sel, c, Ghost(ls)); },
        _ => {},
    }
    let _sl = sel.len();
    let lo = r.lo;
    let hi = r.hi;
    let inv = r.inv;
    let mut w: usize = 0;
    let mut i: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(ls.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while i < c
        invariant
            ncol_len(r.col) == n,
            lo == r.lo,
            hi == r.hi,
            inv == r.inv,
            ls.len() == c,
            forall|q: int| 0 <= q < c ==> (#[trigger] ls[q] as int) < n,
            i <= c,
            w <= i,
            c <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            forall|q: int| i <= q < c ==> #[trigger] sel@[q] == ls[q],
            sel@.subrange(0, w as int) == ls.subrange(0, i as int).filter(rpass(*r)),
        decreases c - i,
    {
        let id = sel[i];
        proof {
            assert(id == ls[i as int]);
        }
        let x = icol_get(&r.col, id as usize);
        let pass = (lo <= x && x <= hi) != inv;
        let ghost s0 = sel@;
        put(sel, w, id);
        proof {
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_filter_push(ls.subrange(0, i as int), id, rpass(*r));
            assert(rpass(*r)(id) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0.subrange(0, w as int).push(id));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0.subrange(0, w as int));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] sel@[q] == ls[q] by {
                assert(s0[q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
    proof {
        assert(ls.subrange(0, c as int) =~= ls);
    }
    w
}

/// The rows `ls = sel[0 .. c]` on which the kernel is `True`, compacted in place to `sel[0 .. w]`.
fn pass_kern(k: &Kern, n: usize, sel: &mut Vec<u32>, c: usize, Ghost(ls): Ghost<Seq<u32>>) -> (w: usize)
    requires
        kern_wf(*k, n as nat),
        !has_like(*k),
        c <= old(sel)@.len(),
        old(sel)@.subrange(0, c as int) == ls,
        forall|i: int| 0 <= i < c ==> (#[trigger] ls[i] as int) < n,
    ensures
        final(sel)@.len() == old(sel)@.len(),
        w <= c,
        final(sel)@.subrange(0, w as int) == ls.filter(fpass(Some(*k))),
    no_unwind
{
    let _sl = sel.len();
    let mut w: usize = 0;
    let mut i: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(ls.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while i < c
        invariant
            kern_wf(*k, n as nat),
            !has_like(*k),
            ls.len() == c,
            forall|q: int| 0 <= q < c ==> (#[trigger] ls[q] as int) < n,
            i <= c,
            w <= i,
            c <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            forall|q: int| i <= q < c ==> #[trigger] sel@[q] == ls[q],
            sel@.subrange(0, w as int) == ls.subrange(0, i as int).filter(fpass(Some(*k))),
        decreases c - i,
    {
        let id = sel[i];
        proof {
            assert(id == ls[i as int]);
        }
        let pass = kern_true(k, id as usize, Ghost(n as nat));
        let ghost s0 = sel@;
        put(sel, w, id);
        proof {
            assert(ls.subrange(0, i + 1) =~= ls.subrange(0, i as int).push(id));
            lemma_filter_push(ls.subrange(0, i as int), id, fpass(Some(*k)));
            assert(fpass(Some(*k))(id) == pass);
            if pass {
                assert(sel@.subrange(0, w + 1) =~= s0.subrange(0, w as int).push(id));
            } else {
                assert(sel@.subrange(0, w as int) =~= s0.subrange(0, w as int));
            }
            assert forall|q: int| i + 1 <= q < c implies #[trigger] sel@[q] == ls[q] by {
                assert(s0[q] == ls[q]);
            }
        }
        w = w + if pass { 1usize } else { 0usize };
        i = i + 1;
    }
    proof {
        assert(ls.subrange(0, c as int) =~= ls);
    }
    w
}

proof fn lemma_filter_below(s: Seq<u32>, p: spec_fn(u32) -> bool, n: int)
    requires forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i] as int) < n,
    ensures forall|i: int| 0 <= i < s.filter(p).len() ==> (#[trigger] s.filter(p)[i] as int) < n,
{
    lemma_filter_all(s, p, inr(0, n));
}

// ------------------------------------------------------------------------------------------- 64-row pass masks

pub open spec fn all32(rs: Seq<IRange>) -> bool {
    forall|q: int| 0 <= q < rs.len() ==> (#[trigger] rs[q].col matches NCol::I32(_))
}

pub open spec fn mask_seg(m: u64, rs: Seq<IRange>, r: int, s: int, len: int) -> bool {
    forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < len && seg_hold(rs, 0, r, s + q))
}

/// (32-bit column) Bit `q` of the result: row `s + q` (`q < len`) lies in `r`; one compare pair per row and no
/// branch, over a slice of the piece (64 rows: a constant trip count the compiler vectorizes).
fn range_mask32(v: &'static [i32], r: &IRange, n: usize, s: usize, len: usize) -> (m: u64)
    requires r.col == NCol::I32(v), v@.len() == n, 1 <= len <= 64, s + len <= n,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < len && rhold(*r, s + q)),
    no_unwind
{
    let (lo32, hi32) = bounds32(r);
    let (h, _) = v.split_at(s + len);
    let (_, piece) = h.split_at(s);
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies !#[trigger] mbit(m, q) by {
            lemma_mbit_zero(q as u64);
        }
    }
    if len == 64 {
        while j < 64
            invariant
                piece@ == v@.subrange(s as int, (s + len) as int),
                v@.len() == n, s + len <= n,
                len == 64,
                j <= 64,
                forall|x: i32| #[trigger] in32(lo32, hi32, x) == inrg(*r, x),
                forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && in32(lo32, hi32, piece@[q])),
            decreases 64 - j,
        {
            let x = piece[j];
            let p = (lo32 <= x) == (x <= hi32);
            let ghost m0 = m;
            m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && in32(lo32, hi32, piece@[q])) by {
                    if p {
                        lemma_mbit_or(m0, j as u64, q as u64);
                    } else {
                        assert(m == m0) by (bit_vector) requires m == m0 | (0u64 << (j as u64));
                    }
                }
            }
            j = j + 1;
        }
    } else {
        while j < len
            invariant
                piece@ == v@.subrange(s as int, (s + len) as int),
                v@.len() == n, s + len <= n,
                len < 64,
                j <= len,
                forall|x: i32| #[trigger] in32(lo32, hi32, x) == inrg(*r, x),
                forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && in32(lo32, hi32, piece@[q])),
            decreases len - j,
        {
            let x = piece[j];
            let p = (lo32 <= x) == (x <= hi32);
            let ghost m0 = m;
            m = m | ((if p { 1u64 } else { 0u64 }) << (j as u64));
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && in32(lo32, hi32, piece@[q])) by {
                    if p {
                        lemma_mbit_or(m0, j as u64, q as u64);
                    } else {
                        assert(m == m0) by (bit_vector) requires m == m0 | (0u64 << (j as u64));
                    }
                }
            }
            j = j + 1;
        }
    }
    // the complement inside the piece for an inverted range
    let low = low_bits(len);
    let out = if r.inv { (m ^ 0xffff_ffff_ffff_ffffu64) & low } else { m };
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(out, q) == (q < len && rhold(*r, s + q)) by {
            if q < len {
                assert(piece@[q] == v@[s + q]);
                assert(in32(lo32, hi32, piece@[q]) == inrg(*r, piece@[q]));
                assert(ncol_val(r.col, s + q) == v@[s + q] as int);
            }
            if r.inv {
                lemma_mbit_and(m ^ 0xffff_ffff_ffff_ffffu64, low, q as u64);
                lemma_mbit_xor(m, 0xffff_ffff_ffff_ffffu64, q as u64);
                let c = q as u64;
                assert(((0xffff_ffff_ffff_ffffu64 >> c) & 1u64 == 1u64)) by (bit_vector) requires c < 64;
            }
        }
    }
    out
}

/// Bits `[0, 64)` of the result: row `s + q` holds both ranges `r0` and `r1` (32-bit columns), in one pass over the
/// 64 rows (both columns read side by side: one loop, one mask).
fn range_mask2_32(v0: &'static [i32], r0: &IRange, v1: &'static [i32], r1: &IRange, n: usize, s: usize) -> (m: u64)
    requires r0.col == NCol::I32(v0), r1.col == NCol::I32(v1), v0@.len() == n, v1@.len() == n, s + 64 <= n,
    ensures forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (rhold(*r0, s + q) && rhold(*r1, s + q)),
    no_unwind
{
    let (a0, b0) = bounds32(r0);
    let (a1, b1) = bounds32(r1);
    let i0 = r0.inv;
    let i1 = r1.inv;
    let (h0, _) = v0.split_at(s + 64);
    let (_, p0) = h0.split_at(s);
    let (h1, _) = v1.split_at(s + 64);
    let (_, p1) = h1.split_at(s);
    proof {
        assert(p0@ =~= v0@.subrange(s as int, (s + 64) as int));
        assert(p1@ =~= v1@.subrange(s as int, (s + 64) as int));
    }
    let mut m: u64 = 0;
    let mut j: usize = 0;
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < 0 && rhold(*r0, s + q) && rhold(*r1, s + q)) by {
            lemma_mbit_zero(q as u64);
        }
    }
    while j < 64
        invariant
            p0@ == v0@.subrange(s as int, (s + 64) as int),
            p1@ == v1@.subrange(s as int, (s + 64) as int),
            r0.col == NCol::I32(v0), r1.col == NCol::I32(v1),
            v0@.len() == n, v1@.len() == n, s + 64 <= n,
            j <= 64,
            i0 == r0.inv, i1 == r1.inv,
            forall|x: i32| #[trigger] in32(a0, b0, x) == inrg(*r0, x),
            forall|x: i32| #[trigger] in32(a1, b1, x) == inrg(*r1, x),
            forall|q: int| 0 <= q < 64 ==> #[trigger] mbit(m, q) == (q < j && rhold(*r0, s + q) && rhold(*r1, s + q)),
        decreases 64 - j,
    {
        let x0 = p0[j];
        let x1 = p1[j];
        let c0 = ((a0 <= x0) == (x0 <= b0)) != i0;
        let c1 = ((a1 <= x1) == (x1 <= b1)) != i1;
        let u0: u64 = if c0 { 1u64 } else { 0u64 };
        let u1: u64 = if c1 { 1u64 } else { 0u64 };
        let ghost c = c0 && c1;
        let ghost m0 = m;
        proof {
            assert((u0 & u1) == (if c { 1u64 } else { 0u64 })) by (bit_vector)
                requires (u0 == 1u64 || u0 == 0u64), (u1 == 1u64 || u1 == 0u64), (u0 == 1u64) == c0, (u1 == 1u64) == c1, c == (c0 && c1);
        }
        m = m | ((u0 & u1) << (j as u64));
        proof {
            assert(x0 == v0@[s + j]);
            assert(x1 == v1@[s + j]);
            assert(in32(a0, b0, x0) == inrg(*r0, x0));
            assert(in32(a1, b1, x1) == inrg(*r1, x1));
            assert(c0 == rhold(*r0, s + j));
            assert(c1 == rhold(*r1, s + j));
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < j + 1 && rhold(*r0, s + q) && rhold(*r1, s + q)) by {
                if c {
                    assert(m == m0 | (1u64 << (j as u64)));
                    lemma_mbit_or(m0, j as u64, q as u64);
                } else {
                    assert(m == m0 | (0u64 << (j as u64)));
                    assert(m == m0) by (bit_vector) requires m == m0 | (0u64 << (j as u64));
                }
            }
        }
        j = j + 1;
    }
    m
}

/// Bit `q` of the result: row `s + q` (`q < len`) holds every range of the plan (all on 32-bit columns); the later
/// ranges are read only while some row of the piece survives.
fn piece_mask(rs: &Vec<IRange>, n: usize, s: usize, len: usize) -> (m: u64)
    requires rs@.len() >= 1, all32(rs@), ranges_wf(rs@, n as nat), 1 <= len <= 64, s + len <= n,
    ensures mask_seg(m, rs@, rs@.len() as int, s as int, len as int),
    no_unwind
{
    let nr = rs.len();
    let mut k: usize = 0;
    // the chain starts from every row of the piece
    let mut m: u64 = low_bits(len);
    proof {
        assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < len && seg_hold(rs@, 0, 0, s + q)) by {}
    }
    if nr >= 2 && len == 64 {
        // two ranges over a full piece: one fused pass
        proof {
            assert(rs@[0].col matches NCol::I32(_));
            assert(rs@[1].col matches NCol::I32(_));
            assert(ncol_len(rs@[0].col) == n);
            assert(ncol_len(rs@[1].col) == n);
        }
        match (&rs[0].col, &rs[1].col) {
            (NCol::I32(v0), NCol::I32(v1)) => {
                let m2 = range_mask2_32(*v0, &rs[0], *v1, &rs[1], n, s);
                proof {
                    assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m2, q) == (q < len && seg_hold(rs@, 0, 2, s + q)) by {
                        if rhold(rs@[0], s + q) && rhold(rs@[1], s + q) {
                            assert forall|z: int| 0 <= z < 2 implies #[trigger] rhold(rs@[z], s + q) by {
                                if z == 0 {} else {}
                            }
                        }
                        if seg_hold(rs@, 0, 2, s + q) {
                            assert(rhold(rs@[0], s + q));
                            assert(rhold(rs@[1], s + q));
                        }
                    }
                }
                m = m2;
                k = 2;
            },
            _ => {},
        }
    }
    while k < nr
        invariant
            nr == rs@.len(),
            all32(rs@),
            ranges_wf(rs@, n as nat),
            1 <= len <= 64,
            s + len <= n,
            k <= nr,
            mask_seg(m, rs@, k as int, s as int, len as int),
        decreases nr - k,
    {
        if m == 0 {
            proof {
                assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < len && seg_hold(rs@, 0, nr as int, s + q)) by {
                    lemma_mbit_zero(q as u64);
                    if q < len && seg_hold(rs@, 0, nr as int, s + q) {
                        assert(seg_hold(rs@, 0, k as int, s + q));
                    }
                }
            }
            return m;
        }
        proof {
            assert(rs@[k as int].col matches NCol::I32(_));
            assert(ncol_len(rs@[k as int].col) == n);
        }
        let mk = match &rs[k].col {
            NCol::I32(v) => range_mask32(*v, &rs[k], n, s, len),
            _ => { proof { assert(false); } 0u64 },
        };
        let ghost m0 = m;
        m = m & mk;
        proof {
            assert forall|q: int| 0 <= q < 64 implies #[trigger] mbit(m, q) == (q < len && seg_hold(rs@, 0, k + 1, s + q)) by {
                lemma_mbit_and(m0, mk, q as u64);
                assert(mbit(m0, q) == (q < len && seg_hold(rs@, 0, k as int, s + q)));
                assert(mbit(mk, q) == (q < len && rhold(rs@[k as int], s + q)));
                if seg_hold(rs@, 0, k + 1, s + q) {
                    assert(rhold(rs@[k as int], s + q));
                    assert forall|z: int| 0 <= z < k implies #[trigger] rhold(rs@[z], s + q) by {
                        assert(rhold(rs@[z], s + q));
                    }
                }
                if seg_hold(rs@, 0, k as int, s + q) && rhold(rs@[k as int], s + q) {
                    assert forall|z: int| 0 <= z < k + 1 implies #[trigger] rhold(rs@[z], s + q) by {
                        if z < k {
                            assert(rhold(rs@[z], s + q));
                        }
                    }
                }
            }
        }
        k = k + 1;
    }
    m
}

proof fn lemma_byte(m: u64, sh: u64, c: u64)
    requires sh < 64, c < 64, sh <= c, c < sh + 8,
    ensures
        (m >> sh) & 0xffu64 == 0u64 ==> !mbit(m, c as int),
        (m >> sh) & 0xffu64 == 0xffu64 ==> mbit(m, c as int),
{
    assert((m >> sh) & 0xffu64 == 0u64 ==> (m >> c) & 1u64 == 0u64) by (bit_vector)
        requires sh < 64, c < 64, sh <= c, c < sh + 8;
    assert((m >> sh) & 0xffu64 == 0xffu64 ==> (m >> c) & 1u64 == 1u64) by (bit_vector)
        requires sh < 64, c < 64, sh <= c, c < sh + 8;
}

/// `x` with its lowest set bit cleared (0 stays 0).
fn clear_lowest(x: u64) -> (r: u64)
    no_unwind
{
    if x == 0 { 0 } else { x & (x - 1) }
}

/// The rows of the piece `[s, s + len)` set in `m` (`mask_seg` of the plan's ranges), appended in increasing
/// order at `sel[w ..]`. A piece with at least 5 rows is compacted without a branch per row; a sparser one byte by
/// byte: an empty byte is skipped, a full byte writes its 8 rows, any other byte is compacted without a branch.
fn emit_mask(m: u64, rs: Ghost<Seq<IRange>>, s: usize, len: usize, sel: &mut Vec<u32>, w: usize) -> (w2: usize)
    requires
        mask_seg(m, rs@, rs@.len() as int, s as int, len as int),
        1 <= len <= 64,
        s + len < NULL_ID,
        w + len <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        w <= w2 <= w + len,
        final(sel)@.subrange(0, w as int) == old(sel)@.subrange(0, w as int),
        final(sel)@.subrange(w as int, w2 as int) == rng(s as int, (s + len) as int).filter(mpass(rs@, rs@.len() as int)),
    no_unwind
{
    let _sl = sel.len();
    let ghost rr = rs@;
    let ghost p = mpass(rr, rr.len() as int);
    let ghost s0 = sel@;
    let mut o = w;
    let mut k: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(rng(s as int, s as int) =~= Seq::<u32>::empty());
        assert(sel@.subrange(w as int, o as int) =~= Seq::<u32>::empty());
    }
    // at least 5 set bits: the whole piece in one branch-free pass
    let dense = clear_lowest(clear_lowest(clear_lowest(clear_lowest(m)))) != 0;
    while k < len
        invariant
            mask_seg(m, rr, rr.len() as int, s as int, len as int),
            p == mpass(rr, rr.len() as int),
            1 <= len <= 64,
            s + len < NULL_ID,
            w + len <= s0.len(),
            sel@.len() == s0.len(),
            _sl == s0.len(),
            k <= len,
            w <= o,
            o - w <= k,
            sel@.subrange(0, w as int) == s0.subrange(0, w as int),
            sel@.subrange(w as int, o as int) == rng(s as int, (s + k) as int).filter(p),
        decreases len - k,
    {
        let hi = if dense || len - k < 8 { len } else { k + 8 };
        let byte = (m >> (k as u64)) & 0xffu64;
        if !dense && byte == 0 {
            proof {
                let a = s as int;
                let mid = rng(a + k, a + hi);
                assert forall|i: int| 0 <= i < mid.len() implies !p(#[trigger] mid[i]) by {
                    let q = k + i;
                    assert(mid[i] as int == a + q);
                    lemma_byte(m, k as u64, q as u64);
                    assert(mbit(m, q) == (q < len && seg_hold(rr, 0, rr.len() as int, a + q)));
                }
                lemma_filter_none(mid, p);
                lemma_rng_split(a, a + k, a + hi);
                Seq::filter_distributes_over_add(rng(a, a + k), mid, p);
                assert(rng(a, a + k).filter(p) + Seq::<u32>::empty() =~= rng(a, a + k).filter(p));
            }
        } else if !dense && byte == 0xffu64 && hi == k + 8 {
            // every row of the byte passes
            let mut i: usize = k;
            while i < hi
                invariant
                    mask_seg(m, rr, rr.len() as int, s as int, len as int),
                    p == mpass(rr, rr.len() as int),
                    (m >> (k as u64)) & 0xffu64 == 0xffu64,
                    hi == k + 8, hi <= len, len <= 64,
                    s + len < NULL_ID,
                    w + len <= s0.len(),
                    sel@.len() == s0.len(),
                    _sl == s0.len(),
            _sl == s0.len(),
                    k <= i <= hi,
                    w <= o, o - w <= k,
                    sel@.subrange(0, w as int) == s0.subrange(0, w as int),
                    sel@.subrange(w as int, (o + (i - k)) as int) == rng(s as int, (s + i) as int).filter(p),
                decreases hi - i,
            {
                let ghost sb = sel@;
                put(sel, o + (i - k), (s + i) as u32);
                proof {
                    let a = s as int;
                    lemma_byte(m, k as u64, i as u64);
                    assert(mbit(m, i as int) == ((i as int) < len && seg_hold(rr, 0, rr.len() as int, a + i)));
                    assert(p((a + i) as u32));
                    lemma_rng_push(a, a + i);
                    lemma_filter_push(rng(a, a + i), (a + i) as u32, p);
                    assert(sel@.subrange(w as int, (o + (i - k) + 1) as int)
                        =~= sb.subrange(w as int, (o + (i - k)) as int).push((a + i) as u32));
                    assert(sel@.subrange(0, w as int) =~= sb.subrange(0, w as int));
                }
                i = i + 1;
            }
            o = o + 8;
        } else {
            // one write per row, the position advanced by the row's bit
            let mut j: usize = k;
            while j < hi
                invariant
                    mask_seg(m, rr, rr.len() as int, s as int, len as int),
                    p == mpass(rr, rr.len() as int),
                    hi <= len, len <= 64,
                    s + len < NULL_ID,
                    w + len <= s0.len(),
                    sel@.len() == s0.len(),
                    _sl == s0.len(),
            _sl == s0.len(),
                    k <= j <= hi,
                    w <= o, o - w <= j,
                    sel@.subrange(0, w as int) == s0.subrange(0, w as int),
                    sel@.subrange(w as int, o as int) == rng(s as int, (s + j) as int).filter(p),
                decreases hi - j,
            {
                let ghost sb = sel@;
                put(sel, o, (s + j) as u32);
                let pass = (m >> (j as u64)) & 1u64 == 1u64;
                proof {
                    let a = s as int;
                    assert(mbit(m, j as int) == pass);
                    assert(mbit(m, j as int) == ((j as int) < len && seg_hold(rr, 0, rr.len() as int, a + j)));
                    assert(p((a + j) as u32) == pass);
                    lemma_rng_push(a, a + j);
                    lemma_filter_push(rng(a, a + j), (a + j) as u32, p);
                    if pass {
                        assert(sel@.subrange(w as int, o + 1) =~= sb.subrange(w as int, o as int).push((a + j) as u32));
                    } else {
                        assert(sel@.subrange(w as int, o as int) =~= sb.subrange(w as int, o as int));
                    }
                    assert(sel@.subrange(0, w as int) =~= sb.subrange(0, w as int));
                }
                o = o + if pass { 1usize } else { 0usize };
                j = j + 1;
            }
        }
        k = hi;
    }
    o
}

/// (every range on a 32-bit column) The rows of `[b, e)` holding every range, into `sel[0 .. c]`: per 64-row piece
/// one pass mask per range (vectorized compares, later ranges skipped once the piece is empty), then its set bits.
fn mask_select(rs: &Vec<IRange>, n: usize, b: usize, e: usize, sel: &mut Vec<u32>) -> (c: usize)
    requires
        rs@.len() >= 1, all32(rs@), ranges_wf(rs@, n as nat),
        b <= e <= n, n < NULL_ID, e - b <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        c <= e - b,
        final(sel)@.subrange(0, c as int) == rng(b as int, e as int).filter(mpass(rs@, rs@.len() as int)),
    no_unwind
{
    let ghost p = mpass(rs@, rs@.len() as int);
    let mut s: usize = b;
    let mut w: usize = 0;
    proof {
        reveal(Seq::filter);
        assert(rng(b as int, b as int) =~= Seq::<u32>::empty());
        assert(sel@.subrange(0, 0) =~= Seq::<u32>::empty());
    }
    while s < e
        invariant
            rs@.len() >= 1, all32(rs@), ranges_wf(rs@, n as nat),
            p == mpass(rs@, rs@.len() as int),
            b <= s <= e <= n, n < NULL_ID,
            e - b <= sel@.len(),
            sel@.len() == old(sel)@.len(),
            w <= s - b,
            sel@.subrange(0, w as int) == rng(b as int, s as int).filter(p),
        decreases e - s,
    {
        let len = if e - s < 64 { e - s } else { 64 };
        let m = piece_mask(rs, n, s, len);
        let ghost sb = sel@;
        let w2 = emit_mask(m, Ghost(rs@), s, len, sel, w);
        proof {
            lemma_rng_split(b as int, s as int, (s + len) as int);
            Seq::filter_distributes_over_add(rng(b as int, s as int), rng(s as int, (s + len) as int), p);
            assert(sel@.subrange(0, w as int) == sb.subrange(0, w as int));
            assert(sel@.subrange(0, w2 as int) =~= sel@.subrange(0, w as int) + sel@.subrange(w as int, w2 as int));
        }
        w = w2;
        s = s + len;
    }
    w
}

fn plan_all32(rs: &Vec<IRange>) -> (r: bool)
    ensures r == all32(rs@),
    no_unwind
{
    let mut k: usize = 0;
    while k < rs.len()
        invariant
            k <= rs@.len(),
            forall|q: int| 0 <= q < k ==> (#[trigger] rs@[q].col matches NCol::I32(_)),
        decreases rs@.len() - k,
    {
        match &rs[k].col {
            NCol::I32(_) => {},
            _ => { return false; },
        }
        k = k + 1;
    }
    true
}

pub fn select(kn: &Option<Kern>, rp: &RPlan, n: usize, b: usize, e: usize, sel: &mut Vec<u32>) -> (c: usize)
    requires
        sel_wf(*kn, *rp, n as nat),
        b <= e <= n,
        n < NULL_ID,
        e - b <= old(sel)@.len(),
    ensures
        final(sel)@.len() == old(sel)@.len(),
        c <= e - b,
        final(sel)@.subrange(0, c as int) == fsel_rows(*kn, b as int, e as int),
    no_unwind
{
    let ghost src = rng(b as int, e as int);
    proof {
        assert forall|i: int| 0 <= i < src.len() implies (#[trigger] src[i] as int) < n by {}
    }
    match kn {
        None => {
            let c = pass_all(b, e, sel);
            proof {
                lemma_filter_true(src);
                lemma_filter_ext(src, tpass(), fpass(*kn));
            }
            c
        },
        Some(k) => {
            if !rp.exact && crate::agent::filters::kernel_bitmasks::kern_maskable(k) {
                // the ranges are not the whole kernel: 64-row pass masks of the whole kernel
                let c = crate::agent::filters::kernel_bitmasks::kmask_block(k, n, b, e, sel, 0);
                proof {
                    lemma_filt_filter(*k, src);
                    assert(sel@.subrange(0, c as int) == sel@.subrange(0 as int, 0 + c));
                }
                return c;
            }
            let nr = rp.rs.len();
            let mut c: usize;
            let mut m0: usize = 0;
            if nr == 0 {
                c = pass_all(b, e, sel);
                proof {
                    lemma_filter_true(src);
                    lemma_filter_ext(src, tpass(), mpass(rp.rs@, 0));
                }
            } else if plan_all32(&rp.rs) {
                // every range on a 32-bit column: 64-row pass masks
                c = mask_select(&rp.rs, n, b, e, sel);
                m0 = nr;
            } else {
                proof {
                    assert(ncol_len(rp.rs@[0].col) == n);
                }
                let mut two = false;
                c = 0;
                if nr >= 2 {
                    match (&rp.rs[0].col, &rp.rs[1].col) {
                        (NCol::I32(v0), NCol::I32(v1)) => {
                            proof {
                                assert(ncol_len(rp.rs@[1].col) == n);
                            }
                            c = pass_first2_32(*v0, &rp.rs[0], *v1, &rp.rs[1], n, b, e, sel);
                            two = true;
                            proof {
                                assert forall|i: int| 0 <= i < src.len() implies pass2(rp.rs@[0], rp.rs@[1])(#[trigger] src[i])
                                    == mpass(rp.rs@, 2)(src[i]) by {
                                    let x = src[i] as int;
                                    if seg_hold(rp.rs@, 0, 2, x) {
                                        assert(rhold(rp.rs@[0], x));
                                        assert(rhold(rp.rs@[1], x));
                                    }
                                    if rhold(rp.rs@[0], x) && rhold(rp.rs@[1], x) {
                                        assert forall|q: int| 0 <= q < 2 implies #[trigger] rhold(rp.rs@[q], x) by {
                                            if q == 0 {} else {}
                                        }
                                    }
                                }
                                lemma_filter_ext(src, pass2(rp.rs@[0], rp.rs@[1]), mpass(rp.rs@, 2));
                            }
                        },
                        _ => {},
                    }
                }
                if !two {
                    c = pass_first(&rp.rs[0], n, b, e, sel);
                    proof {
                        lemma_filter_ext(src, rpass(rp.rs@[0]), mpass(rp.rs@, 1));
                        assert forall|i: int| 0 <= i < src.len() implies rpass(rp.rs@[0])(#[trigger] src[i]) == mpass(rp.rs@, 1)(src[i]) by {
                            let x = src[i] as int;
                            if seg_hold(rp.rs@, 0, 1, x) {
                                assert(rhold(rp.rs@[0], x));
                            }
                        }
                    }
                }
                m0 = if two { 2 } else { 1 };
            }
            let mut m: usize = m0;
            while m < nr
                invariant
                    sel_wf(*kn, *rp, n as nat),
                    *kn == Some(*k),
                    nr == rp.rs@.len(),
                    m <= nr,
                    b <= e <= n,
                    n < NULL_ID,
                    src == rng(b as int, e as int),
                    forall|i: int| 0 <= i < src.len() ==> (#[trigger] src[i] as int) < n,
                    e - b <= sel@.len(),
                    sel@.len() == old(sel)@.len(),
                    c <= e - b,
                    sel@.subrange(0, c as int) == src.filter(mpass(rp.rs@, m as int)),
                decreases nr - m,
            {
                let ghost ls = sel@.subrange(0, c as int);
                proof {
                    lemma_filter_below(src, mpass(rp.rs@, m as int), n as int);
                    assert(ncol_len(rp.rs@[m as int].col) == n);
                }
                let w = pass_next(&rp.rs[m], n, sel, c, Ghost(ls));
                proof {
                    lemma_filter_and(src, mpass(rp.rs@, m as int), rpass(rp.rs@[m as int]), mpass(rp.rs@, m + 1));
                    assert forall|i: int| 0 <= i < src.len() implies mpass(rp.rs@, m + 1)(#[trigger] src[i])
                        == (mpass(rp.rs@, m as int)(src[i]) && rpass(rp.rs@[m as int])(src[i])) by {
                        let x = src[i] as int;
                        if seg_hold(rp.rs@, 0, m as int, x) && rhold(rp.rs@[m as int], x) {
                            assert forall|q: int| 0 <= q < m + 1 implies #[trigger] rhold(rp.rs@[q], x) by {
                                if q < m {
                                    assert(rhold(rp.rs@[q], x));
                                }
                            }
                        }
                        if seg_hold(rp.rs@, 0, m + 1, x) {
                            assert(rhold(rp.rs@[m as int], x));
                            assert forall|q: int| 0 <= q < m implies #[trigger] rhold(rp.rs@[q], x) by {
                                assert(rhold(rp.rs@[q], x));
                            }
                        }
                    }
                }
                c = w;
                m = m + 1;
            }
            // every passing row lies in every range; exactly when the ranges are the whole kernel
            proof {
                assert forall|i: int| 0 <= i < src.len() implies
                    (fpass(*kn)(#[trigger] src[i]) ==> mpass(rp.rs@, nr as int)(src[i]))
                    && (rp.exact ==> (mpass(rp.rs@, nr as int)(src[i]) ==> fpass(*kn)(src[i]))) by {
                    let x = src[i] as int;
                    assert(coll_row(*k, rp.rs@, 0, rp.exact, x));
                }
            }
            if rp.exact {
                proof {
                    lemma_filter_ext(src, mpass(rp.rs@, nr as int), fpass(*kn));
                }
                c
            } else {
                let ghost ls = sel@.subrange(0, c as int);
                proof {
                    lemma_filter_below(src, mpass(rp.rs@, nr as int), n as int);
                }
                let w = pass_kern(k, n, sel, c, Ghost(ls));
                proof {
                    lemma_filter_and(src, mpass(rp.rs@, nr as int), fpass(Some(*k)), fpass(*kn));
                }
                w
            }
        },
    }
}

pub proof fn lemma_filt_filter(k: Kern, s: Seq<u32>)
    ensures filt(k, s) == s.filter(fpass(Some(k))),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        lemma_filt_filter(k, d);
        lemma_filter_push(d, s.last(), fpass(Some(k)));
        assert(d.push(s.last()) =~= s);
    }
}

pub proof fn lemma_filter_none(s: Seq<u32>, p: spec_fn(u32) -> bool)
    requires forall|i: int| 0 <= i < s.len() ==> !p(#[trigger] s[i]),
    ensures s.filter(p) == Seq::<u32>::empty(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !p(#[trigger] d[i]) by {
            assert(d[i] == s[i]);
        }
        lemma_filter_none(d, p);
        assert(!p(s[s.len() - 1]));
    }
}

pub open spec fn tpass() -> spec_fn(u32) -> bool {
    |x: u32| true
}

pub proof fn lemma_filter_true(s: Seq<u32>)
    ensures s.filter(tpass()) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_filter_true(s.drop_last());
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

} // verus!
