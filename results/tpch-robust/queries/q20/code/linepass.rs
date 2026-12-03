//! The lineitem pass: the lineitem rows whose shipdate lies in the window and whose part key is a matching part's
//! (`lrecs`), each appended as the triple (part key, supplier key, quantity coefficient) to a flat list
//! (`line_collect`); the scan task then splits the list into part-key buckets (`common::buckets::partition`).
//!
//! Kernel, per chunk of `CH` rows: first the candidates (`chunk_cands`): per block of 64 rows a mask of the rows in
//! the date window (`block_mask`, the 4-byte shipdate column read in order), then only for the mask's rows, lowest
//! first, the coarse key bitmap, the passing rows' offsets compacted into a buffer without a branch on the outcome.
//! Then the candidates together (`chunk_recs`): the exact key bitmap, and the record of each row that passes.
//! Testing the exact bitmap for a whole chunk's candidates at once lets its cache misses overlap instead of each
//! stalling the mask work. Nothing here looks up partsupp: the records are matched to partsupp rows later, per
//! part-key range (`decide`).
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::agent::tables::*;
use crate::agent::normal::*;
use crate::agent::keys::*;
use crate::agent::common::bitset::*;
use crate::agent::common::selection::*;
use crate::agent::common::tz::tz64;
use crate::agent::common::buckets::*;
use crate::agent::bucket::*;
use crate::agent::pspass::{kset_ok, kall_ok};

verus! {

/// Lineitem row `l`'s shipdate lies in `[dlo, dhi)`.
pub open spec fn in_win(sv: StoresView, dlo: int, dhi: int, l: int) -> bool { dlo <= lsd(sv)[l] && lsd(sv)[l] < dhi }

/// Lineitem row `l` is in the window, its part key is one of `keys` and its supplier key is in `fsup`.
pub open spec fn lrec(sv: StoresView, ps: Seq<Literal>, dlo: int, dhi: int, keys: Seq<int>) -> spec_fn(int) -> bool {
    |l: int| in_win(sv, dlo, dhi, l) && keys.contains(lpk(sv)[l] as int) && fsup(sv, ps, lsk(sv)[l] as int)
}

/// The recorded rows of `[lo, hi)`, ascending.
pub open spec fn lrecs(sv: StoresView, ps: Seq<Literal>, dlo: int, dhi: int, keys: Seq<int>, lo: int, hi: int) -> Seq<int> {
    range_filter(lo, hi, lrec(sv, ps, dlo, dhi, keys))
}

/// `rec[0 .. 3 n]` records the rows `rs`: record `t` is `rec[3 t]` (part key), `rec[3 t + 1]` (supplier key) and
/// `rec[3 t + 2]` (quantity coefficient) of row `rs[t]`.
pub open spec fn recs_ok(rec: Seq<i64>, n: int, sv: StoresView, rs: Seq<int>) -> bool {
    &&& n == rs.len() && 3 * n <= rec.len()
    &&& forall|t: int| 0 <= t < n ==> rec[3 * t] == lpk(sv)[#[trigger] rs[t]] && rec[3 * t + 1] == lsk(sv)[rs[t]]
            && rec[3 * t + 2] as int == lqt(sv)[rs[t]] as int
}

/// No row of `[a, b)` satisfies `f`: the filter is unchanged.
pub proof fn lemma_range_filter_skip(lo: int, a: int, b: int, f: spec_fn(int) -> bool)
    requires lo <= a <= b, forall|l: int| a <= l < b ==> !#[trigger] f(l),
    ensures range_filter(lo, b, f) == range_filter(lo, a, f),
    decreases b - a,
{
    if b > a {
        lemma_range_filter_skip(lo, a, b - 1, f);
        assert(!f(b - 1));
    }
}

/// Whether day `d` lies in `[dlo, dlo + w)` by one unsigned compare: `d - dlo` below `dlo` wraps above every width.
pub open spec fn in_width(d: i32, dlo: i32, w: u64) -> bool { ((d as i64 - dlo as i64) as u64) < w }

/// The width test is the window test when `w` is the window's width (`0` for an empty window).
pub proof fn lemma_in_width(d: i32, dlo: i32, dhi: i32, w: u64)
    requires w as int == if dlo < dhi { dhi - dlo } else { 0 },
    ensures in_width(d, dlo, w) == (dlo <= d && d < dhi),
{
    let x: i64 = (d as i64 - dlo as i64) as i64;
    assert(x as int == d as int - dlo as int);
    if x >= 0 {
        assert((x as u64) as int == x as int);
    } else {
        assert((x as u64) >= 0x8000_0000_0000_0000u64) by (bit_vector) requires x < 0i64;
        assert(w < 0x8000_0000_0000_0000u64);
    }
}

/// One more row of a window mask: `m` holds the window bits of rows `i .. i + t`; the result also the bit of row
/// `i + t` (day `d`), set without a branch.
#[inline(always)]
fn mask_step(m: u64, d: i32, t: usize, i: usize, dlo: i32, dhi: i32, w: u64, Ghost(sv): Ghost<StoresView>) -> (r: u64)
    requires
        t < 64, i + t < crate::agent::tables::lsd(sv).len(), d == crate::agent::tables::lsd(sv)[i + t],
        w as int == if dlo < dhi { dhi - dlo } else { 0 },
        forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && in_win(sv, dlo as int, dhi as int, i + u)),
    ensures
        forall|u: u64| u < 64 ==> #[trigger] bit(r, u) == ((u as int) < t + 1 && in_win(sv, dlo as int, dhi as int, i + u)),
{
    let c = (((d as i64 - dlo as i64) as u64) < w) as u64;
    proof {
        lemma_in_width(d, dlo, dhi, w);
        assert(c == (in_win(sv, dlo as int, dhi as int, i + t) as u64));
    }
    let tt = t as u64;
    let b = c << tt;
    let r = m | b;
    proof {
        let inw = in_win(sv, dlo as int, dhi as int, i + t);
        assert forall|u: u64| u < 64 implies #[trigger] bit(r, u) == ((u as int) < t + 1 && in_win(sv, dlo as int, dhi as int, i + u)) by {
            if inw {
                assert(b == 1u64 << tt);
                lemma_bit_or(m, tt, u);
            } else {
                assert(b == 0u64) by (bit_vector) requires b == (0u64 << tt), tt < 64;
                assert(r == m) by (bit_vector) requires r == m | b, b == 0u64;
                if u as int == t {
                    assert(!in_win(sv, dlo as int, dhi as int, i + t));
                }
            }
        }
    }
    r
}

/// The window mask of rows `i .. bend` (at most 64): bit `u` is set exactly for row `i + u` in the window. Each row's
/// test is one unsigned compare (`in_width`) on a slice of the block, written without a branch; a whole block takes
/// a loop with a constant bound, which the compiler unrolls and vectorizes.
pub fn block_mask(lsd: &[i32], nl: usize, i: usize, bend: usize, dlo: i32, dhi: i32, Ghost(sv): Ghost<StoresView>) -> (m: u64)
    requires lsd@ == crate::agent::tables::lsd(sv), lsd@.len() == nl, i <= bend <= nl, bend - i <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < bend - i && in_win(sv, dlo as int, dhi as int, i + u)),
{
    let w: u64 = if dlo < dhi { (dhi as i64 - dlo as i64) as u64 } else { 0 };
    let blk = &lsd[i..bend];
    let n = bend - i;
    let mut m: u64 = 0;
    let mut t: usize = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == ((u as int) < t && in_win(sv, dlo as int, dhi as int, i + u)) by {
            lemma_bit_zero(u);
        }
    }
    if n == 64 {
        while t < 64
            invariant
                lsd@ == crate::agent::tables::lsd(sv), lsd@.len() == nl, i <= bend <= nl, n == bend - i, n == 64, t <= 64,
                blk@ == lsd@.subrange(i as int, bend as int), w as int == if dlo < dhi { dhi - dlo } else { 0 },
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && in_win(sv, dlo as int, dhi as int, i + u)),
            decreases 64 - t,
        {
            m = mask_step(m, blk[t], t, i, dlo, dhi, w, Ghost(sv));
            t = t + 1;
        }
    } else {
        while t < n
            invariant
                lsd@ == crate::agent::tables::lsd(sv), lsd@.len() == nl, i <= bend <= nl, n == bend - i, n <= 64, t <= n,
                blk@ == lsd@.subrange(i as int, bend as int), w as int == if dlo < dhi { dhi - dlo } else { 0 },
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ((u as int) < t && in_win(sv, dlo as int, dhi as int, i + u)),
            decreases n - t,
        {
            m = mask_step(m, blk[t], t, i, dlo, dhi, w, Ghost(sv));
            t = t + 1;
        }
    }
    m
}

/// Rows per chunk of a lineitem task: the candidates of a chunk are collected first, then tested together.
pub const CH: usize = 65536;

/// Row `l` is in the window and the lead key passes its coarse bitmap: the supplier key in `fkb` (`flead`), else the
/// part key in `kb`.
pub open spec fn cpred(sv: StoresView, dlo: int, dhi: int, kb: KeyBits, fkb: KeyBits, flead: bool) -> spec_fn(int) -> bool {
    |l: int| in_win(sv, dlo, dhi, l)
        && (if flead { coarse_hit(fkb, lsk(sv)[l] as int) } else { coarse_hit(kb, lpk(sv)[l] as int) })
}

/// The candidates of the rows `[i, e)` (`cpred`) as offsets from `i` in `cand[0..nc]` (`no_unwind`): per block of
/// 64 rows the window mask, then for its rows the lead key's coarse test, written without a branch on its outcome.
/// Inlined with a constant `flead`, so the mode costs no test per row.
#[inline(always)]
fn chunk_cands(lsd: &[i32], lpk: &[i64], lsk: &[i64], nl: usize, kb: &KeyBits, fkb: &KeyBits, flead: bool, i: usize, e: usize,
    dlo: i32, dhi: i32, cand: &mut Vec<u32>, Ghost(sv): Ghost<StoresView>) -> (nc: usize)
    requires
        lsd@ == crate::agent::tables::lsd(sv), lpk@ == crate::agent::tables::lpk(sv), lsd@.len() == nl, lpk@.len() == nl,
        lsk@ == crate::agent::tables::lsk(sv), lsk@.len() == nl,
        i <= e <= nl, e - i <= CH, old(cand)@.len() >= e - i, kb_wf(*kb), kb_wf(*fkb),
    ensures
        final(cand)@.len() == old(cand)@.len(),
        sel_matches(final(cand)@, nc as int, i as int, range_filter(i as int, e as int, cpred(sv, dlo as int, dhi as int, *kb, *fkb, flead))),
{
    let ghost p = cpred(sv, dlo as int, dhi as int, *kb, *fkb, flead);
    let mut nc: usize = 0;
    let mut j = i;
    while j < e
        invariant
            lsd@ == crate::agent::tables::lsd(sv), lpk@ == crate::agent::tables::lpk(sv), lsd@.len() == nl, lpk@.len() == nl,
            lsk@ == crate::agent::tables::lsk(sv), lsk@.len() == nl,
            i <= j <= e <= nl, e - i <= CH, cand@.len() == old(cand)@.len(), cand@.len() >= e - i,
            kb_wf(*kb), kb_wf(*fkb), p == cpred(sv, dlo as int, dhi as int, *kb, *fkb, flead),
            nc <= j - i,
            sel_matches(cand@, nc as int, i as int, range_filter(i as int, j as int, p)),
        decreases e - j,
    {
        let bend = if e - j >= 64 { j + 64 } else { e };
        let mut m = block_mask(lsd, nl, j, bend, dlo, dhi, Ghost(sv));
        let ghost mut pos: int = 0;
        while m != 0
            invariant
                lsd@ == crate::agent::tables::lsd(sv), lpk@ == crate::agent::tables::lpk(sv), lsd@.len() == nl, lpk@.len() == nl,
                lsk@ == crate::agent::tables::lsk(sv), lsk@.len() == nl,
                i <= j < bend <= e <= nl, e - i <= CH, bend - j <= 64, cand@.len() == old(cand)@.len(), cand@.len() >= e - i,
                kb_wf(*kb), kb_wf(*fkb), p == cpred(sv, dlo as int, dhi as int, *kb, *fkb, flead),
                0 <= pos <= bend - j, nc <= j + pos - i,
                forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (pos <= u && (u as int) < bend - j && in_win(sv, dlo as int, dhi as int, j + u)),
                sel_matches(cand@, nc as int, i as int, range_filter(i as int, j + pos, p)),
            decreases bend - j - pos,
        {
            proof { lemma_first_bit(m); }
            let t = tz64(m);
            let r = j + t as usize;
            proof {
                // the rows from `pos` to `t` are outside the window
                assert forall|l: int| j + pos <= l < r implies !#[trigger] p(l) by {
                    let u = (l - j) as u64;
                    assert(u < t);
                    assert(!bit(m, u));
                }
                lemma_range_filter_skip(i as int, j + pos, r as int, p);
                assert(bit(m, t as u64));
                assert(in_win(sv, dlo as int, dhi as int, r as int));
            }
            let keep = if flead { kb_coarse(fkb, lsk[r]) } else { kb_coarse(kb, lpk[r]) };
            let off = (r - i) as u32;
            proof {
                lemma_sel_write(cand@, nc as int, i as int, range_filter(i as int, r as int, p), off, keep);
                assert(p(r as int) == keep);
                assert(range_filter(i as int, r as int + 1, p)
                    == if keep { range_filter(i as int, r as int, p).push(r as int) } else { range_filter(i as int, r as int, p) });
            }
            cand[nc] = off;
            nc = nc + if keep { 1usize } else { 0usize };
            let ghost m0 = m;
            m = m & (m - 1);
            proof {
                pos = t as int + 1;
                assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (pos <= u && (u as int) < bend - j && in_win(sv, dlo as int, dhi as int, j + u)) by {
                    lemma_clear_lowest(m0, t as u64, u);
                }
            }
        }
        proof {
            assert forall|l: int| j + pos <= l < bend implies !#[trigger] p(l) by {
                let u = (l - j) as u64;
                lemma_bit_zero(u);
            }
            lemma_range_filter_skip(i as int, j + pos, bend as int, p);
        }
        j = bend;
    }
    nc
}

/// The records of the candidates `cand[0..nc]` of the rows `[i, e)` appended to the flat list of the records of
/// `[lo, i)` (`n` triples): the exact tests, the lead key's first (`flead`: the supplier key; then the part key
/// unless `kall`), then the record. Returns the new count.
#[inline(always)]
fn chunk_recs(lpk: &[i64], lsk: &[i64], lqt: &[i128], nl: usize, kb: &KeyBits, kall: bool, flead: bool, fkb: &KeyBits, cand: &Vec<u32>, nc: usize,
    i: usize, e: usize, flat: &mut Vec<i64>, n: usize, lo: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>, Ghost(fks): Ghost<Seq<int>>,
    Ghost(dlo): Ghost<int>, Ghost(dhi): Ghost<int>) -> (r: usize)
    requires
        lpk@ == crate::agent::tables::lpk(sv), lsk@ == crate::agent::tables::lsk(sv), lqt@ == crate::agent::tables::lqt(sv),
        nl as int == n_l(sv), lpk@.len() == n_l(sv), lsk@.len() == n_l(sv), lqt@.len() == n_l(sv), domains_ok(sv),
        kset_ok(*kb, keys, kall, sv), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), lo <= i <= e <= nl, kall ==> flead,
        sel_matches(cand@, nc as int, i as int, range_filter(i as int, e as int, cpred(sv, dlo, dhi, *kb, *fkb, flead))),
        old(flat)@.len() == 3 * n, n <= i - lo,
        trip_at(old(flat)@, 0, n as int, crate::agent::tables::lpk(sv), crate::agent::tables::lsk(sv), lq_c(sv), lrecs(sv, ps, dlo, dhi, keys, lo as int, i as int)),
    ensures
        final(flat)@.len() == 3 * r, r <= e - lo,
        trip_at(final(flat)@, 0, r as int, crate::agent::tables::lpk(sv), crate::agent::tables::lsk(sv), lq_c(sv), lrecs(sv, ps, dlo, dhi, keys, lo as int, e as int)),
{
    let ghost f = lrec(sv, ps, dlo, dhi, keys);
    let ghost p = cpred(sv, dlo, dhi, *kb, *fkb, flead);
    let ghost cs = range_filter(i as int, e as int, p);
    let ghost base = lrecs(sv, ps, dlo, dhi, keys, lo as int, i as int);
    let ghost (ka, kb2, kc) = (crate::agent::tables::lpk(sv), crate::agent::tables::lsk(sv), lq_c(sv));
    proof {
        lemma_range_filter_members(i as int, e as int, p);
        lemma_range_filter_len(i as int, e as int, p);
        assert(cs.take(0) =~= Seq::<int>::empty());
        assert(base + seq_filter(cs.take(0), f) =~= base);
    }
    let mut m = n;
    let mut q: usize = 0;
    while q < nc
        invariant
            lpk@ == crate::agent::tables::lpk(sv), lsk@ == crate::agent::tables::lsk(sv), lqt@ == crate::agent::tables::lqt(sv),
            nl as int == n_l(sv), lpk@.len() == n_l(sv), lsk@.len() == n_l(sv), lqt@.len() == n_l(sv), domains_ok(sv),
            kset_ok(*kb, keys, kall, sv), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), f == lrec(sv, ps, dlo, dhi, keys),
            p == cpred(sv, dlo, dhi, *kb, *fkb, flead), cs == range_filter(i as int, e as int, p), kall ==> flead,
            lo <= i <= e <= nl, q <= nc, nc == cs.len(), nc <= e - i, m <= i - lo + q,
            sel_matches(cand@, nc as int, i as int, cs),
            forall|t: int| 0 <= t < cs.len() ==> i <= #[trigger] cs[t] < e && p(cs[t]),
            flat@.len() == 3 * m,
            ka == crate::agent::tables::lpk(sv), kb2 == crate::agent::tables::lsk(sv), kc == lq_c(sv),
            trip_at(flat@, 0, m as int, ka, kb2, kc, base + seq_filter(cs.take(q as int), f)),
        decreases nc - q,
    {
        let r = i + cand[q] as usize;
        let hit = if flead {
            kb_exact(fkb, lsk[r], Ghost(fks)) && (kall || kb_exact(kb, lpk[r], Ghost(keys)))
        } else {
            kb_exact(kb, lpk[r], Ghost(keys)) && kb_has(fkb, lsk[r], Ghost(fks))
        };
        proof {
            if kall { assert(keys.contains(lpk@[r as int] as int)); }
            assert(r as int == cs[q as int]);
            assert(p(r as int));
            lemma_take_step(cs, q as int);
            lemma_seq_filter_push(cs.take(q as int), r as int, f);
            assert(hit == f(r as int));
            assert((base + seq_filter(cs.take(q as int), f)).push(r as int) =~= base + seq_filter(cs.take(q as int), f).push(r as int));
        }
        if hit {
            proof { assert(num15(lqt@[r as int])); }
            trip_push(flat, m, lpk[r], lsk[r], lqt[r] as i64, Ghost(ka), Ghost(kb2), Ghost(kc),
                Ghost(base + seq_filter(cs.take(q as int), f)), Ghost(r as int));
            m = m + 1;
        }
        q = q + 1;
    }
    proof {
        assert(cs.take(nc as int) =~= cs);
        lemma_filter_range_filter(i as int, e as int, p, f);
        assert forall|l: int| i <= l < e implies #[trigger] and_pred(p, f)(l) == f(l) by {
            if f(l) {
                if flead {
                    lemma_key_coarse(*fkb, fks, crate::agent::tables::lsk(sv)[l] as int);
                } else {
                    lemma_key_coarse(*kb, keys, crate::agent::tables::lpk(sv)[l] as int);
                }
            }
        }
        lemma_range_filter_ext(i as int, e as int, and_pred(p, f), f);
        lemma_range_filter_concat(lo as int, i as int, e as int, f);
    }
    m
}

/// The lineitem columns and the window a lineitem range is scanned with.
pub open spec fn line_cols_ok(lpk: &[i64], lsk: &[i64], lsd: &[i32], lqt: &[i128], nl: usize, sv: StoresView) -> bool {
    &&& lpk@ == crate::agent::tables::lpk(sv) && lsk@ == crate::agent::tables::lsk(sv)
    &&& lsd@ == crate::agent::tables::lsd(sv) && lqt@ == crate::agent::tables::lqt(sv)
    &&& nl as int == n_l(sv) && lpk@.len() == n_l(sv) && lsk@.len() == n_l(sv) && lsd@.len() == n_l(sv) && lqt@.len() == n_l(sv)
    &&& domains_ok(sv)
}

/// The records of the lineitem rows `lo..hi` as a flat list of triples (part key, supplier key, quantity), chunk by
/// chunk (`chunk_cands`, then `chunk_recs`).
pub fn line_collect(lpk: &[i64], lsk: &[i64], lsd: &[i32], lqt: &[i128], nl: usize, kb: &KeyBits, kall: bool, flead: bool, fkb: &KeyBits, dlo: i32, dhi: i32,
    lo: usize, hi: usize, cand: &mut Vec<u32>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(keys): Ghost<Seq<int>>,
    Ghost(fks): Ghost<Seq<int>>) -> (r: (Vec<i64>, usize))
    requires
        line_cols_ok(lpk, lsk, lsd, lqt, nl, sv), kset_ok(*kb, keys, kall, sv), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), lo <= hi <= nl,
        old(cand)@.len() >= CH || old(cand)@.len() >= hi - lo, kall ==> flead,
    ensures
        final(cand)@.len() == old(cand)@.len(), r.0@.len() == 3 * r.1,
        trip_at(r.0@, 0, r.1 as int, crate::agent::tables::lpk(sv), crate::agent::tables::lsk(sv), lq_c(sv),
            lrecs(sv, ps, dlo as int, dhi as int, keys, lo as int, hi as int)),
{
    let ghost (ka, kb2, kc) = (crate::agent::tables::lpk(sv), crate::agent::tables::lsk(sv), lq_c(sv));
    let mut flat: Vec<i64> = Vec::new();
    let mut n: usize = 0;
    let mut i = lo;
    proof { assert(lrecs(sv, ps, dlo as int, dhi as int, keys, lo as int, lo as int) =~= Seq::<int>::empty()); }
    while i < hi
        invariant
            line_cols_ok(lpk, lsk, lsd, lqt, nl, sv), kset_ok(*kb, keys, kall, sv), kb_ok(*fkb, fks), fkeys_decide(fks, sv, ps), lo <= i <= hi <= nl, n <= i - lo,
            kall ==> flead,
            cand@.len() == old(cand)@.len(), cand@.len() >= CH || cand@.len() >= hi - lo, flat@.len() == 3 * n,
            ka == crate::agent::tables::lpk(sv), kb2 == crate::agent::tables::lsk(sv), kc == lq_c(sv),
            trip_at(flat@, 0, n as int, ka, kb2, kc, lrecs(sv, ps, dlo as int, dhi as int, keys, lo as int, i as int)),
        decreases hi - i,
    {
        let e = if hi - i >= CH { i + CH } else { hi };
        // one specialized kernel per mode (constant flags)
        if kall {
            let nc = chunk_cands(lsd, lpk, lsk, nl, kb, fkb, true, i, e, dlo, dhi, cand, Ghost(sv));
            n = chunk_recs(lpk, lsk, lqt, nl, kb, true, true, fkb, cand, nc, i, e, &mut flat, n, lo, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks), Ghost(dlo as int), Ghost(dhi as int));
        } else if flead {
            let nc = chunk_cands(lsd, lpk, lsk, nl, kb, fkb, true, i, e, dlo, dhi, cand, Ghost(sv));
            n = chunk_recs(lpk, lsk, lqt, nl, kb, false, true, fkb, cand, nc, i, e, &mut flat, n, lo, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks), Ghost(dlo as int), Ghost(dhi as int));
        } else {
            let nc = chunk_cands(lsd, lpk, lsk, nl, kb, fkb, false, i, e, dlo, dhi, cand, Ghost(sv));
            n = chunk_recs(lpk, lsk, lqt, nl, kb, false, false, fkb, cand, nc, i, e, &mut flat, n, lo, Ghost(sv), Ghost(ps), Ghost(keys), Ghost(fks), Ghost(dlo as int), Ghost(dhi as int));
        }
        i = e;
    }
    (flat, n)
}

} // verus!
