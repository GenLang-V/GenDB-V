//! Parts shared by the tasks over `orders` row ranges (`jtask::JTask`, `runmark::RunTask`, `keytab::PartTask`), on
//! batches of at most `BATCH` rows:
//! 1. the rows in the date window (`batch_window`: branch-free append of the row, then a gather of their keys);
//! 2. for each of them, the run `[s, e)` of its key in `l_orderkey` and whether it has a late row (`batch_runs_found`):
//!    the run start is searched from a hint `p` (the end of the previous run): when the key before `p` is below the
//!    key, at most 16 steps of 8 rows, then galloping steps and a binary search; else a binary search below `p`
//!    (`run_start`); the found rows are kept;
//! 3. the adjacent pairs of `l_orderkey` the runs passed, checked by a branch-free pass that vectorizes
//!    (`check_pairs`), while those rows are still cached.
//!
//! The run search reads only run boundaries (`run_ok`), so it is correct on any data; when `l_orderkey` is sorted a
//! run holds every row of its key (`cols::lemma_run`). The callers establish sortedness with `check_pairs` over all
//! rows and use the runs only then.
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;

verus! {

/// Orders rows per batch.
pub const BATCH: usize = 4096;

/// End of the pairs a task checks: the row after `hi`, or `nl`.
pub open spec fn chunk_end(l: LCols, hi: int) -> int {
    if hi < l.nl { hi + 1 } else { l.nl as int }
}

/// Stage 1: the rows of `[i0, i1)` in the window, into `bi` (rows) and `bk` (keys).
#[inline(always)]
pub fn batch_window(o: &OCols, w: Win, i0: usize, i1: usize, bi: &mut Vec<usize>, bk: &mut Vec<i64>) -> (nq: usize)
    requires
        ocols_wf(*o),
        i0 <= i1 <= o.no,
        i1 - i0 <= old(bi)@.len(),
        i1 - i0 <= old(bk)@.len(),
    ensures
        final(bi)@.len() == old(bi)@.len(),
        final(bk)@.len() == old(bk)@.len(),
        nq <= i1 - i0,
        final(bi)@.subrange(0, nq as int) == win_list(*o, w, i0 as int, i1 as int),
        forall|q: int| 0 <= q < nq ==> #[trigger] final(bk)@[q] == o.okey@[final(bi)@[q] as int],
    no_unwind
{
    let mut nq: usize = 0;
    let mut i = i0;
    while i < i1
        invariant
            ocols_wf(*o),
            i0 <= i <= i1 <= o.no,
            i1 - i0 <= bi@.len(),
            i1 - i0 <= bk@.len(),
            bi@.len() == old(bi)@.len(),
            bk@.len() == old(bk)@.len(),
            nq <= i - i0,
            bi@.subrange(0, nq as int) == win_list(*o, w, i0 as int, i as int),
        decreases i1 - i,
    {
        let d = o.odate[i] as i64;
        let ghost b0 = bi@;
        bi[nq] = i;
        proof {
            lemma_win_list_step(*o, w, i0 as int, i as int);
            assert(bi@.subrange(0, nq as int) =~= b0.subrange(0, nq as int));
        }
        // Branch-free: the window test of one row is unpredictable.
        let lo_ok: usize = if d >= w.dlo { 1 } else { 0 };
        let hi_ok: usize = if d < w.dhi { 1 } else { 0 };
        let inc = lo_ok & hi_ok;
        proof {
            assert(inc == 0 || inc == 1) by (bit_vector)
                requires inc == lo_ok & hi_ok, lo_ok == 0 || lo_ok == 1, hi_ok == 0 || hi_ok == 1;
            assert(inc == 1 <==> (lo_ok == 1 && hi_ok == 1)) by (bit_vector)
                requires inc == lo_ok & hi_ok, lo_ok == 0 || lo_ok == 1, hi_ok == 0 || hi_ok == 1;
            if inc == 1 {
                assert(bi@.subrange(0, nq + 1) =~= b0.subrange(0, nq as int).push(i));
            }
        }
        nq = nq + inc;
        i = i + 1;
    }
    // The keys of the window rows only (a gather: most lines of `o_orderkey` hold no window row).
    proof {
        lemma_win_list(*o, w, i0 as int, i1 as int);
    }
    let ghost rows = bi@.subrange(0, nq as int);
    let mut q: usize = 0;
    while q < nq
        invariant
            ocols_wf(*o),
            i1 <= o.no,
            nq <= bi@.len(),
            nq <= bk@.len(),
            bk@.len() == old(bk)@.len(),
            rows == bi@.subrange(0, nq as int),
            rows == win_list(*o, w, i0 as int, i1 as int),
            within(rows, i0 as int, i1 as int),
            q <= nq,
            forall|x: int| 0 <= x < q ==> #[trigger] bk@[x] == o.okey@[bi@[x] as int],
        decreases nq - q,
    {
        assert(rows[q as int] == bi@[q as int]);
        let r = bi[q];
        let ghost k0 = bk@;
        bk[q] = o.okey[r];
        proof {
            assert forall|x: int| 0 <= x < q + 1 implies #[trigger] bk@[x] == o.okey@[bi@[x] as int] by {
                if x < q {
                    assert(bk@[x] == k0[x]);
                }
            }
        }
        q = q + 1;
    }
    nq
}

/// The first `nq` window rows of a batch and their keys.
pub open spec fn rows_ok(o: OCols, bi: Seq<usize>, bk: Seq<i64>, nq: int) -> bool {
    forall|q: int| 0 <= q < nq ==> #[trigger] bk[q] == o.okey@[bi[q] as int] && bi[q] < o.no
}

/// First row `s` of the run of key `k`. When the key before the hint `p` is below `k`: up to 16 steps of 8 rows from
/// `p` (inside `[p, hi)`), then single rows; beyond that, galloping steps from 128 rows and a binary search, so a far
/// key costs a logarithmic number of reads. Else a binary search below `p`. The result is a run boundary on any data;
/// only its speed depends on the keys being sorted.
#[inline(always)]
pub fn run_start(l: &LCols, k: i64, p: usize, hi: usize) -> (s: usize)
    requires
        lcols_wf(*l),
        p <= hi <= l.nl,
    ensures
        s <= l.nl,
        s == 0 || l.lk@[s - 1] < k,
        s == l.nl || l.lk@[s as int] >= k,
    no_unwind
{
    if p == 0 || l.lk[p - 1] < k {
        let mut x = p;
        let mut n: usize = 0;
        while n < 16 && hi - x >= 8 && l.lk[x + 7] < k
            invariant
                lcols_wf(*l),
                x <= hi <= l.nl,
                n <= 16,
                x == 0 || l.lk@[x - 1] < k,
            decreases 16 - n,
        {
            x = x + 8;
            n = n + 1;
        }
        if n < 16 && hi - x >= 8 {
            // `lk[x + 7] >= k`: the start lies in `[x, x + 7]`.
            let mut y = x;
            while y < x + 7 && l.lk[y] < k
                invariant
                    lcols_wf(*l),
                    x <= y <= x + 7,
                    x + 7 < l.nl,
                    l.lk@[x + 7] >= k,
                    y == 0 || l.lk@[y - 1] < k,
                decreases x + 7 - y,
            {
                y = y + 1;
            }
            return y;
        }
        let mut step: usize = 128;
        while hi - x >= step && l.lk[x + step - 1] < k
            invariant
                lcols_wf(*l),
                x <= hi <= l.nl,
                step >= 1,
                x == 0 || l.lk@[x - 1] < k,
            decreases hi - x,
        {
            x = x + step;
            if step < 0x1000_0000 {
                step = step * 2;
            }
        }
        if hi - x >= step {
            lower_bound_in(l, k, x, x + step - 1)
        } else {
            lower_bound(l, k, x)
        }
    } else {
        lower_bound_in(l, k, 0, p - 1)
    }
}

/// First row `s` in `[a, b]` whose key is at least `k`, given `lk[a - 1] < k` and `lk[b] >= k` (or `b == nl`): a
/// binary search; the result is a run boundary on any data.
#[inline(always)]
pub fn lower_bound_in(l: &LCols, k: i64, a: usize, b: usize) -> (s: usize)
    requires
        lcols_wf(*l),
        a <= b <= l.nl,
        a == 0 || l.lk@[a - 1] < k,
        b == l.nl || l.lk@[b as int] >= k,
    ensures
        a <= s <= b,
        s == 0 || l.lk@[s - 1] < k,
        s == l.nl || l.lk@[s as int] >= k,
    no_unwind
{
    let mut lo = a;
    let mut hi = b;
    while lo < hi
        invariant
            lcols_wf(*l),
            a <= lo <= hi <= b <= l.nl,
            lo == 0 || l.lk@[lo - 1] < k,
            hi == l.nl || l.lk@[hi as int] >= k,
        decreases hi - lo,
    {
        let m = lo + (hi - lo) / 2;
        if l.lk[m] < k {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    lo
}

/// Stage 2: for each window row `q < nq`, the run of its key in `l_orderkey` (`run_start`, `run_end`) and whether it has
/// a late row (`run_has_late`); the rows of the found orders, in order, into `bf`. The hint `p` moves to the end of
/// each run (at most `hi`).
#[inline(always)]
pub fn batch_runs_found(l: &LCols, o: &OCols, hi: usize, nq: usize, bi: &Vec<usize>, bk: &Vec<i64>, bf: &mut Vec<usize>,
    p: &mut usize) -> (nf: usize)
    requires
        lcols_wf(*l),
        ocols_wf(*o),
        *old(p) <= hi <= l.nl,
        nq <= bi@.len(),
        nq <= bk@.len(),
        nq <= old(bf)@.len(),
        rows_ok(*o, bi@, bk@, nq as int),
    ensures
        final(bf)@.len() == old(bf)@.len(),
        *final(p) <= hi,
        nf <= nq,
        forall|f: int| 0 <= f < nf ==> #[trigger] final(bf)@[f] < o.no,
        sorted(*l) ==> final(bf)@.subrange(0, nf as int) == has_filter(*l, *o, bi@.subrange(0, nq as int)),
    no_unwind
{
    // The hint in a local (register) for the loop; written back at the end.
    let mut pp = *p;
    let mut nf: usize = 0;
    let mut q: usize = 0;
    while q < nq
        invariant
            lcols_wf(*l),
            ocols_wf(*o),
            pp <= hi <= l.nl,
            nq <= bi@.len(),
            nq <= bk@.len(),
            nq <= bf@.len(),
            bf@.len() == old(bf)@.len(),
            rows_ok(*o, bi@, bk@, nq as int),
            q <= nq,
            nf <= q,
            forall|f: int| 0 <= f < nf ==> #[trigger] bf@[f] < o.no,
            sorted(*l) ==> bf@.subrange(0, nf as int) == has_filter(*l, *o, bi@.subrange(0, q as int)),
        decreases nq - q,
    {
        let k = bk[q];
        let s = run_start(l, k, pp, hi);
        let e = run_end(l, k, s);
        proof {
            assert(run_ok(*l, k as int, s as int, e as int));
        }
        pp = if e < hi { e } else { hi };
        let found = run_has_late(l, Ghost(k as int), s, e);
        let r = bi[q];
        let ghost f0 = bf@;
        bf[nf] = r;
        proof {
            assert(bi@.subrange(0, q + 1) =~= bi@.subrange(0, q as int).push(r));
            lemma_has_filter_push(*l, *o, bi@.subrange(0, q as int), r);
            if sorted(*l) {
                lemma_run(*l, k as int, s as int, e as int);
                assert(bf@.subrange(0, nf as int) =~= f0.subrange(0, nf as int));
                if found {
                    assert(bf@.subrange(0, nf + 1) =~= f0.subrange(0, nf as int).push(r));
                }
            }
            assert forall|f: int| 0 <= f < nf + 1 implies #[trigger] bf@[f] < o.no by {
                if f < nf {
                    assert(bf@[f] == f0[f]);
                }
            }
        }
        nf = nf + if found { 1usize } else { 0usize };
        q = q + 1;
    }
    *p = pp;
    nf
}

/// The pairs `(j - 1, j)`, `a <= j < b`, `j > lo`, are in key order unless `r > 0`: a branch-free pass (it vectorizes)
/// that extends the checked prefix `[lo, a)` (when `bad == 0`) to `[lo, b)`.
#[inline(always)]
pub fn check_pairs(l: &LCols, lo: usize, a: usize, b: usize, bad: u64) -> (r: u64)
    requires
        lcols_wf(*l),
        lo <= a <= b <= l.nl,
        bad == 0 ==> pairs_ok(*l, lo as int, a as int),
    ensures r == 0 ==> pairs_ok(*l, lo as int, b as int),
    no_unwind
{
    if a >= b {
        return bad;
    }
    let mut acc = bad;
    let mut j = if a > lo { a } else { lo + 1 };
    proof {
        if acc == 0 && j == lo + 1 {
            assert forall|x: int| lo < x < j implies #[trigger] pair_ok(*l, x) by {}
        }
    }
    while j < b
        invariant
            lcols_wf(*l),
            lo < j,
            b <= l.nl,
            acc == 0 ==> pairs_ok(*l, lo as int, j as int),
        decreases b - j,
    {
        let x: u64 = if l.lk[j - 1] > l.lk[j] { 1 } else { 0 };
        let acc1 = acc | x;
        proof {
            assert(acc1 == 0 ==> acc == 0 && x == 0) by (bit_vector)
                requires acc1 == acc | x;
            if acc1 == 0 {
                assert forall|y: int| lo < y < j + 1 implies #[trigger] pair_ok(*l, y) by {
                    if y < j {
                        assert(pairs_ok(*l, lo as int, j as int));
                    }
                }
            }
        }
        acc = acc1;
        j = j + 1;
    }
    proof {
        if acc == 0 {
            assert forall|y: int| lo < y < b implies #[trigger] pair_ok(*l, y) by {
                if j <= b {
                    assert(pairs_ok(*l, lo as int, j as int));
                }
            }
        }
    }
    acc
}

} // verus!
