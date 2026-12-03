//! Phase B in map mode (the general path): one task per equal range of lineitem rows `[ca, cb)`, in blocks of
//! `MBLOCK` rows. Per block, the rows whose order key passes the order map's filter are listed in `hrow`: a direct
//! filter first tests each run of `ZONE` rows as a whole against the range of its keys (rows that lie together in
//! key order skip at once; zone tests stay on while at least a quarter of them skip, and are retried every `RETRY`
//! blocks); otherwise the filter results go to `flags` first (independent probes, so their cache misses overlap)
//! and the passing rows are listed after. Then the code of each listed row's order is read from the map (the
//! previous row's code is reused when the key repeats), and a row whose order qualifies becomes an entry with that
//! code (`rows`). Rows the filter rejects, or whose order does not qualify, contribute nothing. Nothing depends on
//! the stored row order or on the key values.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::work::put;
use crate::agent::model::*;
use crate::agent::contrib::*;
use crate::agent::plan::*;
use crate::agent::rows::*;
use crate::agent::scan::*;
use crate::agent::driver::zeros;
use crate::agent::common::exact_sum::*;
use crate::agent::common::codemap::*;

verus! {

/// Lineitem rows per block of the map scan (the block buffers stay in the L1 cache).
pub const MBLOCK: usize = 1024;
/// Rows per zone: a zone whose keys' range holds no listed key is skipped as a whole.
pub const ZONE: usize = 16;
/// Blocks after which zone tests are tried again once they stopped paying off.
pub const RETRY: usize = 16;

/// A row whose order key the order map does not list contributes nothing.
proof fn lemma_unlisted(sh: Shared, x: Ctx, r: int)
    requires shared_ok(sh, x), sh.fast, 0 <= r < nl(x.sv), !listed(ofun(x), l_ok(x.sv)[r]),
    ensures !cand(x.sv, x.rp, x.pd, x.t, r),
{
    let sv = x.sv;
    let k = l_ok(sv)[r];
    assert forall|j: int| 0 <= j < no(sv) && #[trigger] o_ok(sv)[j] == k implies ord_code(sv, x.slots, x.pd, x.t, j) == NONE by {
        let j2 = choose|j2: int| 0 <= j2 < no(sv) && #[trigger] o_ok(sv)[j2] == k;
        assert(j2 == j);
        assert(ofun(x)(k) == wide(okey_code(x, k)));
    }
    lemma_no_code_order(sv, x.rp, x.pd, x.t, sh.gids@, x.slots, sh.gos@, r);
}

/// A row whose order key the order map lists with a code below `NONE` is an entry with that code.
proof fn lemma_listed(sh: Shared, x: Ctx, r: int, code: u32)
    requires shared_ok(sh, x), 0 <= r < nl(x.sv), ofun(x)(l_ok(x.sv)[r]) == code, code < NONE as u32,
    ensures entry_ok(x, r, code as u8),
{
    let k = l_ok(x.sv)[r];
    let oc = okey_code(x, k);
    assert(ofun(x)(k) == wide(oc));
    assert(oc != NONE);
    assert(oc as u32 == code);
    assert(exists|j: int| 0 <= j < no(x.sv) && #[trigger] o_ok(x.sv)[j] == k);
    let j = choose|j: int| 0 <= j < no(x.sv) && #[trigger] o_ok(x.sv)[j] == k;
    assert(oc == ord_code(x.sv, x.slots, x.pd, x.t, j));
    assert(ord_code(x.sv, x.slots, x.pd, x.t, j) == code as u8);
}

/// A candidate's supplier key has a slot (its supplier lies in an in-region nation).
proof fn lemma_cand_supp(sh: Shared, x: Ctx, r: int)
    requires shared_ok(sh, x), sh.fast, 0 <= r < nl(x.sv), cand(x.sv, x.rp, x.pd, x.t, r),
    ensures listed(sfun(x.sv, x.slots), l_sk(x.sv)[r]),
{
    let sv = x.sv;
    lemma_cand_facts(sv, x.rp, x.pd, x.t, r);
    let u = ctuple(sv, x.rp, x.pd, x.t, r);
    let (d, e) = (u.2, u.3);
    let k = l_sk(sv)[r];
    assert(s_sk(sv)[d] == k);
    assert(exists|d2: int| 0 <= d2 < ns(sv) && #[trigger] s_sk(sv)[d2] == k);
    let d2 = choose|d2: int| 0 <= d2 < ns(sv) && #[trigger] s_sk(sv)[d2] == k;
    assert(d2 == d);
    lemma_nslot_of(sv, x.rp, x.slots, e);
    assert(s_nk(sv)[d] == n_nk(sv)[e]);
    assert(x.slots[e] != NONE);
    assert(supp_code(sv, x.slots, k) == x.slots[e]);
}

/// Row `y` may contribute: its order key is listed, and in supplier-first mode (`sf`) its supplier key too.
pub open spec fn keep(x: Ctx, sf: bool, y: int) -> bool {
    listed(ofun(x), l_ok(x.sv)[y]) && (sf ==> listed(sfun(x.sv, x.slots), l_sk(x.sv)[y]))
}

/// A row that is not kept contributes nothing.
proof fn lemma_unkept(sh: Shared, x: Ctx, sf: bool, r: int)
    requires shared_ok(sh, x), sh.fast, 0 <= r < nl(x.sv), !keep(x, sf, r),
    ensures !cand(x.sv, x.rp, x.pd, x.t, r),
{
    if !listed(ofun(x), l_ok(x.sv)[r]) {
        lemma_unlisted(sh, x, r);
    } else if cand(x.sv, x.rp, x.pd, x.t, r) {
        lemma_cand_supp(sh, x, r);
    }
}

/// Rows `[p, r)` that are not kept extend the group sums.
proof fn lemma_skip_unkept(sh: Shared, x: Ctx, sf: bool, ent: Seq<usize>, ca: int, p: int, r: int)
    requires
        shared_ok(sh, x), sh.fast, sums_rel(x, sh.gids@, sh.ng, ent, ca, p), 0 <= ca <= p <= r <= nl(x.sv),
        forall|y: int| p <= y < r ==> !#[trigger] keep(x, sf, y),
    ensures sums_rel(x, sh.gids@, sh.ng, ent, ca, r),
    decreases r - p,
{
    if p < r {
        assert(!keep(x, sf, p));
        lemma_unkept(sh, x, sf, p);
        lemma_sums_skip(x, sh.gids@, sh.ng, ent, ca, p);
        lemma_skip_unkept(sh, x, sf, ent, ca, p + 1, r);
    }
}

/// The smallest and largest order key of the rows `[r0, r1)` (`r0 < r1`; a loop the compiler vectorizes).
#[inline(always)]
fn zone_range(lok: &[i64], r0: usize, r1: usize, Ghost(n): Ghost<int>) -> (r: (i64, i64))
    requires r0 < r1 <= n, n == lok@.len(),
    ensures forall|y: int| r0 <= y < r1 ==> r.0 <= #[trigger] lok@[y] <= r.1,
    no_unwind
{
    let mut lo = lok[r0];
    let mut hi = lo;
    let mut r = r0 + 1;
    while r < r1
        invariant r0 < r <= r1 <= n, n == lok@.len(), forall|y: int| r0 <= y < r ==> lo <= #[trigger] lok@[y] <= hi,
        decreases r1 - r,
    {
        let k = lok[r];
        lo = if k < lo { k } else { lo };
        hi = if k > hi { k } else { hi };
        r = r + 1;
    }
    (lo, hi)
}

/// `hrow[0..m)` lists, increasing, rows of `[rb, row)`, and every row there whose key the map lists.
pub open spec fn hits_ok(x: Ctx, sf: bool, hrow: Seq<usize>, m: int, rb: int, row: int) -> bool {
    &&& 0 <= m <= hrow.len()
    &&& forall|q: int| 0 <= q < m ==> rb <= #[trigger] hrow[q] < row
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < m ==> #[trigger] hrow[q1] < #[trigger] hrow[q2]
    &&& forall|y: int| rb <= y < row && #[trigger] keep(x, sf, y) ==> exists|q: int| 0 <= q < m && hrow[q] == y
}

/// Appending row `r` (or skipping an unlisted row `r`) keeps `hits_ok`.
proof fn lemma_hits_push(x: Ctx, sf: bool, h0: Seq<usize>, h: Seq<usize>, m: int, rb: int, r: usize)
    requires hits_ok(x, sf, h0, m, rb, r as int), h == h0.update(m, r), m < h0.len(), rb <= r,
    ensures hits_ok(x, sf, h, m + 1, rb, r + 1),
{
    assert forall|y: int| rb <= y < r + 1 && #[trigger] keep(x, sf, y) implies exists|q: int| 0 <= q < m + 1 && h[q] == y by {
        if y < r {
            let q = choose|q: int| 0 <= q < m && h0[q] == y;
            assert(h[q] == y);
        } else {
            assert(h[m] == y);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < m + 1 implies #[trigger] h[q1] < #[trigger] h[q2] by {
        assert(h[q1] == h0[q1]);
        if q2 < m { assert(h0[q1] < h0[q2]); } else { assert(h0[q1] < r); }
    }
}

proof fn lemma_hits_skip(x: Ctx, sf: bool, h: Seq<usize>, m: int, rb: int, r: int)
    requires hits_ok(x, sf, h, m, rb, r), !keep(x, sf, r), rb <= r,
    ensures hits_ok(x, sf, h, m, rb, r + 1),
{
    assert forall|y: int| rb <= y < r + 1 && #[trigger] keep(x, sf, y) implies exists|q: int| 0 <= q < m && h[q] == y by {
        if y < r {
            let q = choose|q: int| 0 <= q < m && h[q] == y;
        }
    }
}

/// The rows of `[rb, re)` whose order key passes the map's filter, listed in `hrow`; returns their count and the
/// next state of the zone tests.
fn block_hits(omap: &CodeMap, lok: &'static [i64], rb: usize, re: usize, hrow: &mut Vec<usize>, flags: &mut Vec<u8>,
    zones_on: bool, Ghost(x): Ghost<Ctx>) -> (r: (usize, bool))
    requires
        map_means(*omap, ofun(x)), lok@ == l_ok(x.sv), rb < re <= lok@.len(), re - rb <= MBLOCK,
        old(hrow)@.len() == MBLOCK, old(flags)@.len() == MBLOCK,
    ensures final(hrow)@.len() == MBLOCK, final(flags)@.len() == MBLOCK, hits_ok(x, false, final(hrow)@, r.0 as int, rb as int, re as int),
    no_unwind
{
    let ghost of = ofun(x);
    let shape = omap.shape;
    let groups = &omap.groups;
    let (direct, base, span, gshift) = (shape.direct, shape.base, shape.span, shape.gshift);
    let mut m: usize = 0;
    if direct && zones_on {
        let mut zones: usize = 0;
        let mut clear: usize = 0;
        let mut row = rb;
        while row < re
            invariant
                map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups, direct, direct == shape.direct,
                base == shape.base, span == shape.span, gshift == shape.gshift,
                lok@ == l_ok(x.sv), rb <= row <= re <= lok@.len(), re - rb <= MBLOCK, hrow@.len() == MBLOCK, flags@.len() == MBLOCK,
                m <= row - rb, hits_ok(x, false, hrow@, m as int, rb as int, row as int),
                clear <= zones, zones <= row - rb,
            decreases re - row,
        {
            let ze = if re - row >= ZONE { row + ZONE } else { re };
            let (lo, hi) = zone_range(lok, row, ze, Ghost(lok@.len() as int));
            zones = zones + 1;
            if direct_range_clear(base, span, gshift, groups, lo, hi, Ghost(*omap), Ghost(of)) {
                clear = clear + 1;
                let mut r = row;
                while r < ze
                    invariant
                        map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups, direct, direct == shape.direct,
                        base == shape.base, span == shape.span, gshift == shape.gshift,
                        lok@ == l_ok(x.sv), rb <= row < ze <= re <= lok@.len(), re - rb <= MBLOCK, hrow@.len() == MBLOCK, flags@.len() == MBLOCK,
                        clear <= zones, zones <= ze - rb,
                        row <= r <= ze, m <= row - rb, hits_ok(x, false, hrow@, m as int, rb as int, r as int),
                        forall|y: int| row <= y < ze ==> lo <= #[trigger] lok@[y] <= hi,
                        forall|k: i64| lo <= k <= hi ==> !#[trigger] listed(of, k), of == ofun(x),
                    decreases ze - r,
                {
                    proof { assert(lo <= lok@[r as int] <= hi); lemma_hits_skip(x, false, hrow@, m as int, rb as int, r as int); }
                    r = r + 1;
                }
            } else {
                let mut r = row;
                while r < ze
                    invariant
                        map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups, direct, direct == shape.direct,
                        base == shape.base, span == shape.span, gshift == shape.gshift,
                        lok@ == l_ok(x.sv), rb <= row < ze <= re <= lok@.len(), re - rb <= MBLOCK, hrow@.len() == MBLOCK, flags@.len() == MBLOCK,
                        clear <= zones, zones <= ze - rb,
                        row <= r <= ze, m <= r - rb, hits_ok(x, false, hrow@, m as int, rb as int, r as int),
                    decreases ze - r,
                {
                    let ghost h0 = hrow@;
                    if direct_bit(base, span, gshift, groups, lok[r], Ghost(*omap), Ghost(of)) {
                        put(hrow, m, r);
                        proof { lemma_hits_push(x, false, h0, hrow@, m as int, rb as int, r); }
                        m = m + 1;
                    } else {
                        proof { lemma_hits_skip(x, false, hrow@, m as int, rb as int, r as int); }
                    }
                    r = r + 1;
                }
            }
            row = ze;
        }
        (m, clear * 4 >= zones)
    } else {
        let n = re - rb;
        let mut i: usize = 0;
        while i < n
            invariant
                map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups, direct == shape.direct,
                base == shape.base, span == shape.span, gshift == shape.gshift,
                lok@ == l_ok(x.sv), n == re - rb, re <= lok@.len(), n <= MBLOCK, flags@.len() == MBLOCK, i <= n,
                forall|y: int| 0 <= y < i && #[trigger] flags@[y] == 0 ==> !listed(of, l_ok(x.sv)[rb + y]),
            decreases n - i,
        {
            let k = lok[rb + i];
            let hit = if direct {
                direct_bit(base, span, gshift, groups, k, Ghost(*omap), Ghost(of))
            } else {
                filter_in(&shape, groups, k, Ghost(*omap), Ghost(of))
            };
            put(flags, i, if hit { 1u8 } else { 0u8 });
            i = i + 1;
        }
        i = 0;
        while i < n
            invariant
                lok@ == l_ok(x.sv), n == re - rb, n <= MBLOCK, flags@.len() == MBLOCK, hrow@.len() == MBLOCK, i <= n, m <= i,
                forall|y: int| 0 <= y < n && #[trigger] flags@[y] == 0 ==> !listed(ofun(x), l_ok(x.sv)[rb + y]),
                hits_ok(x, false, hrow@, m as int, rb as int, rb + i),
            decreases n - i,
        {
            let ghost h0 = hrow@;
            if flags[i] != 0 {
                put(hrow, m, rb + i);
                proof { lemma_hits_push(x, false, h0, hrow@, m as int, rb as int, (rb + i) as usize); }
                m = m + 1;
            } else {
                proof { lemma_hits_skip(x, false, hrow@, m as int, rb as int, rb + i); }
            }
            i = i + 1;
        }
        (m, false)
    }
}

/// Supplier first: the rows of `[rb, re)` whose supplier key passes the supplier map's filter (a small structure,
/// tested for every row), then of those the rows whose order key passes the order map's filter, listed in `hrow`.
fn block_hits_sf(omap: &CodeMap, smap: &CodeMap, lok: &'static [i64], lsk: &'static [i64], rb: usize, re: usize,
    hrow: &mut Vec<usize>, flags: &mut Vec<u8>, Ghost(x): Ghost<Ctx>) -> (m: usize)
    requires
        map_means(*omap, ofun(x)), map_means(*smap, sfun(x.sv, x.slots)), lok@ == l_ok(x.sv), lsk@ == l_sk(x.sv),
        rb < re <= lok@.len(), lsk@.len() == lok@.len(), re - rb <= MBLOCK,
        old(hrow)@.len() == MBLOCK, old(flags)@.len() == MBLOCK,
    ensures final(hrow)@.len() == MBLOCK, final(flags)@.len() == MBLOCK, hits_ok(x, true, final(hrow)@, m as int, rb as int, re as int),
    no_unwind
{
    let ghost of = ofun(x);
    let ghost sf = sfun(x.sv, x.slots);
    let n = re - rb;
    // Pass 1: the supplier filter of every row.
    let ss = smap.shape;
    let sg = &smap.groups;
    let (sdir, sbase, sspan, sgs) = (ss.direct, ss.base, ss.span, ss.gshift);
    let mut i: usize = 0;
    while i < n
        invariant
            map_means(*smap, sf), sf == sfun(x.sv, x.slots), ss == smap.shape, *sg == smap.groups, sdir == ss.direct,
            sbase == ss.base, sspan == ss.span, sgs == ss.gshift,
            lsk@ == l_sk(x.sv), n == re - rb, re <= lsk@.len(), n <= MBLOCK, flags@.len() == MBLOCK, i <= n,
            forall|y: int| 0 <= y < i && #[trigger] flags@[y] == 0 ==> !listed(sf, l_sk(x.sv)[rb + y]),
        decreases n - i,
    {
        let k = lsk[rb + i];
        let hit = if sdir {
            direct_bit(sbase, sspan, sgs, sg, k, Ghost(*smap), Ghost(sf))
        } else {
            filter_in(&ss, sg, k, Ghost(*smap), Ghost(sf))
        };
        put(flags, i, if hit { 1u8 } else { 0u8 });
        i = i + 1;
    }
    // Pass 2: the rows that passed, listed without a branch.
    let mut m0: usize = 0;
    i = 0;
    while i < n
        invariant
            n == re - rb, n <= MBLOCK, re <= lsk@.len(), lsk@ == l_sk(x.sv), sf == sfun(x.sv, x.slots),
            flags@.len() == MBLOCK, hrow@.len() == MBLOCK, i <= n, m0 <= i,
            forall|y: int| 0 <= y < n && #[trigger] flags@[y] == 0 ==> !listed(sf, l_sk(x.sv)[rb + y]),
            forall|q: int| 0 <= q < m0 ==> rb <= #[trigger] hrow@[q] < rb + i,
            forall|q1: int, q2: int| 0 <= q1 < q2 < m0 ==> #[trigger] hrow@[q1] < #[trigger] hrow@[q2],
            forall|y: int| rb <= y < rb + i && listed(sf, #[trigger] l_sk(x.sv)[y]) ==> exists|q: int| 0 <= q < m0 && hrow@[q] == y,
        decreases n - i,
    {
        let ghost h0 = hrow@;
        put(hrow, m0, rb + i);
        let pass = flags[i] != 0;
        proof {
            assert forall|y: int| rb <= y < rb + i + 1 && listed(sf, #[trigger] l_sk(x.sv)[y]) implies
                exists|q: int| 0 <= q < m0 + (if pass { 1int } else { 0int }) && hrow@[q] == y by {
                if y < rb + i {
                    let q = choose|q: int| 0 <= q < m0 && h0[q] == y;
                    assert(hrow@[q] == y);
                } else {
                    assert(flags@[i as int] != 0);
                    assert(hrow@[m0 as int] == y);
                }
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < m0 + (if pass { 1int } else { 0int }) implies
                #[trigger] hrow@[q1] < #[trigger] hrow@[q2] by {
                assert(hrow@[q1] == h0[q1]);
                if q2 < m0 { assert(h0[q1] < h0[q2]); }
            }
        }
        m0 = if pass { m0 + 1 } else { m0 };
        i = i + 1;
    }
    // Pass 3: the order filter of the listed rows.
    let os = omap.shape;
    let og = &omap.groups;
    let (odir, obase, ospan, ogs) = (os.direct, os.base, os.span, os.gshift);
    let mut q: usize = 0;
    while q < m0
        invariant
            map_means(*omap, of), of == ofun(x), os == omap.shape, *og == omap.groups, odir == os.direct,
            obase == os.base, ospan == os.span, ogs == os.gshift,
            lok@ == l_ok(x.sv), re <= lok@.len(), m0 <= n, n == re - rb, n <= MBLOCK, flags@.len() == MBLOCK,
            hrow@.len() == MBLOCK, q <= m0,
            forall|p: int| 0 <= p < m0 ==> rb <= #[trigger] hrow@[p] < re,
            forall|p: int| 0 <= p < q && #[trigger] flags@[p] == 0 ==> !listed(of, l_ok(x.sv)[hrow@[p] as int]),
        decreases m0 - q,
    {
        let k = lok[hrow[q]];
        let hit = if odir {
            direct_bit(obase, ospan, ogs, og, k, Ghost(*omap), Ghost(of))
        } else {
            filter_in(&os, og, k, Ghost(*omap), Ghost(of))
        };
        put(flags, q, if hit { 1u8 } else { 0u8 });
        q = q + 1;
    }
    // Pass 4: the rows that passed both, compacted in place.
    let ghost h1 = hrow@;
    let mut m: usize = 0;
    q = 0;
    while q < m0
        invariant
            m <= q <= m0, m0 <= MBLOCK, hrow@.len() == MBLOCK, flags@.len() == MBLOCK, h1.len() == MBLOCK,
            of == ofun(x), sf == sfun(x.sv, x.slots),
            forall|p: int| 0 <= p < m0 ==> rb <= #[trigger] h1[p] < re,
            forall|q1: int, q2: int| 0 <= q1 < q2 < m0 ==> #[trigger] h1[q1] < #[trigger] h1[q2],
            forall|p: int| 0 <= p < m0 && #[trigger] flags@[p] == 0 ==> !listed(of, l_ok(x.sv)[h1[p] as int]),
            forall|y: int| rb <= y < re && listed(sf, #[trigger] l_sk(x.sv)[y]) ==> exists|p: int| 0 <= p < m0 && h1[p] == y,
            forall|p: int| q <= p < m0 ==> #[trigger] hrow@[p] == h1[p],
            forall|p: int| 0 <= p < m ==> rb <= #[trigger] hrow@[p] < re,
            forall|q1: int, q2: int| 0 <= q1 < q2 < m ==> #[trigger] hrow@[q1] < #[trigger] hrow@[q2],
            m > 0 ==> q > 0 && hrow@[m - 1] <= h1[q - 1],
            forall|p: int| 0 <= p < q && #[trigger] flags@[p] != 0 ==> exists|p2: int| 0 <= p2 < m && hrow@[p2] == h1[p],
        decreases m0 - q,
    {
        let ghost h2 = hrow@;
        let r = hrow[q];
        put(hrow, m, r);
        let pass = flags[q] != 0;
        proof {
            assert(r == h1[q as int]);
            assert forall|p: int| q + 1 <= p < m0 implies #[trigger] hrow@[p] == h1[p] by {
                assert(hrow@[p] == h2[p]);
            }
            if m > 0 {
                assert(h2[m - 1] <= h1[q - 1]);
                assert(h1[q - 1] < h1[q as int]);
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < m + (if pass { 1int } else { 0int }) implies
                #[trigger] hrow@[q1] < #[trigger] hrow@[q2] by {
                assert(hrow@[q1] == h2[q1]);
                if q2 < m { assert(h2[q1] < h2[q2]); } else { assert(h2[q1] <= h2[m - 1]); }
            }
            assert forall|p: int| 0 <= p < q + 1 && #[trigger] flags@[p] != 0 implies
                exists|p2: int| 0 <= p2 < m + (if pass { 1int } else { 0int }) && hrow@[p2] == h1[p] by {
                if p < q {
                    let p2 = choose|p2: int| 0 <= p2 < m && h2[p2] == h1[p];
                    assert(hrow@[p2] == h1[p]);
                } else {
                    assert(hrow@[m as int] == h1[p]);
                }
            }
        }
        m = if pass { m + 1 } else { m };
        q = q + 1;
    }
    proof {
        assert forall|y: int| rb <= y < re && #[trigger] keep(x, true, y) implies exists|p2: int| 0 <= p2 < m && hrow@[p2] == y by {
            let p = choose|p: int| 0 <= p < m0 && h1[p] == y;
            if flags@[p] == 0 {
                assert(!listed(of, l_ok(x.sv)[h1[p] as int]));
            }
        }
    }
    m
}

/// Scans the lineitem rows `[ca, cb)` against the order map.
fn scan_rows(sh: &Shared, omap: &CodeMap, sf: bool, ca: usize, cb: usize, hrow: &mut Vec<usize>, flags: &mut Vec<u8>,
    b: &mut Buf, accs: &mut Vec<Acc>, Ghost(x): Ghost<Ctx>, Ghost(ent): Ghost<Seq<usize>>) -> (ent2: Ghost<Seq<usize>>)
    requires
        shared_ok(*sh, x), sh.fast, map_means(*omap, ofun(x)), ca <= cb <= sh.c.nl, sf ==> sh.maps,
        old(hrow)@.len() == MBLOCK, old(flags)@.len() == MBLOCK,
        buf_ok(*old(b), *sh, x, ent),
        accs_rel(old(accs)@, x, sh.gids@, sh.ng, ent, ent.len() - old(b).nr),
        sums_rel(x, sh.gids@, sh.ng, ent, ca as int, ca as int),
    ensures
        buf_ok(*final(b), *sh, x, ent2@),
        accs_rel(final(accs)@, x, sh.gids@, sh.ng, ent2@, ent2@.len() - final(b).nr),
        sums_rel(x, sh.gids@, sh.ng, ent2@, ca as int, cb as int),
    no_unwind
{
    let ghost mut e = ent;
    let ghost of = ofun(x);
    let lok = sh.c.lok;
    let lsk = sh.c.lsk;
    let shape = omap.shape;
    let groups = &omap.groups;
    let mut lastk: i64 = 0;
    let mut lastc: u32 = ABSENT;
    let mut have_last = false;
    let mut zones_on = shape.direct;
    let mut idle: usize = 0;
    let mut rb = ca;
    while rb < cb
        invariant
            shared_ok(*sh, x), sh.fast, map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups,
            lok@ == l_ok(x.sv), lok@.len() == sh.c.nl, lsk@ == l_sk(x.sv), lsk@.len() == sh.c.nl, ca <= rb <= cb <= sh.c.nl,
            hrow@.len() == MBLOCK, flags@.len() == MBLOCK, sf ==> sh.maps,
            have_last ==> lastc == of(lastk),
            buf_ok(*b, *sh, x, e),
            accs_rel(accs@, x, sh.gids@, sh.ng, e, e.len() - b.nr),
            sums_rel(x, sh.gids@, sh.ng, e, ca as int, rb as int),
        decreases cb - rb,
    {
        let re = if cb - rb > MBLOCK { rb + MBLOCK } else { cb };
        // Zone tests while they skip; otherwise supplier first when it is allowed.
        let bsf = sf && !zones_on;
        let (m, zon) = if bsf {
            (block_hits_sf(omap, &sh.smap, lok, lsk, rb, re, hrow, flags, Ghost(x)), false)
        } else {
            block_hits(omap, lok, rb, re, hrow, flags, zones_on, Ghost(x))
        };
        if zones_on {
            zones_on = zon;
            idle = 0;
        } else {
            idle = if idle < RETRY { idle + 1 } else { idle };
            if shape.direct && idle >= RETRY {
                zones_on = true;
                idle = 0;
            }
        }
        // Pass 2: the listed rows' order codes; qualifying rows become entries, the rows between contribute nothing.
        let ghost mut pos: int = rb as int;
        let mut q: usize = 0;
        while q < m
            invariant
                shared_ok(*sh, x), sh.fast, map_means(*omap, of), of == ofun(x), shape == omap.shape, *groups == omap.groups,
                lok@ == l_ok(x.sv), lok@.len() == sh.c.nl, ca <= rb < re <= cb <= sh.c.nl,
                hrow@.len() == MBLOCK, q <= m, hits_ok(x, bsf, hrow@, m as int, rb as int, re as int),
                rb <= pos <= re, q > 0 ==> pos == hrow@[q - 1] + 1, q == 0 ==> pos == rb,
                have_last ==> lastc == of(lastk),
                buf_ok(*b, *sh, x, e),
                accs_rel(accs@, x, sh.gids@, sh.ng, e, e.len() - b.nr),
                sums_rel(x, sh.gids@, sh.ng, e, ca as int, pos),
            decreases m - q,
        {
            let row = hrow[q];
            proof {
                // The rows between the previous listed row and this one are not kept.
                assert forall|y: int| pos <= y < row ==> !#[trigger] keep(x, bsf, y) by {
                    if pos <= y < row && keep(x, bsf, y) {
                        let q2 = choose|q2: int| 0 <= q2 < m && hrow@[q2] == y;
                        if q2 < q { if q2 < q - 1 { assert(hrow@[q2] < hrow@[q - 1]); } }
                        else if q2 > q { assert(hrow@[q as int] < hrow@[q2]); }
                    }
                }
                lemma_skip_unkept(*sh, x, bsf, e, ca as int, pos, row as int);
            }
            let k = lok[row];
            let code = if have_last && k == lastk { lastc } else { map_get(&shape, groups, k, Ghost(*omap), Ghost(of)) };
            lastk = k;
            lastc = code;
            have_last = true;
            if code < NONE as u32 {
                proof {
                    lemma_listed(*sh, x, row as int, code);
                    lemma_sums_push(x, sh.gids@, sh.ng, e, ca as int, row);
                }
                push_entry(sh, b, accs, row, code as u8, Ghost(x), Ghost(e));
                proof { e = e.push(row); }
            } else {
                proof {
                    lemma_unlisted(*sh, x, row as int);
                    lemma_sums_skip(x, sh.gids@, sh.ng, e, ca as int, row as int);
                }
            }
            proof { pos = row as int + 1; }
            q = q + 1;
        }
        proof {
            assert forall|y: int| pos <= y < re ==> !#[trigger] keep(x, bsf, y) by {
                if pos <= y < re && keep(x, bsf, y) {
                    let q2 = choose|q2: int| 0 <= q2 < m && hrow@[q2] == y;
                    if q2 < m - 1 { assert(hrow@[q2] < hrow@[m - 1]); }
                }
            }
            lemma_skip_unkept(*sh, x, bsf, e, ca as int, pos, re as int);
        }
        rb = re;
    }
    Ghost(e)
}

/// One range of lineitem rows probing the order map; the task allocates its block buffers, its pending buffer and
/// its accumulators.
pub struct MapTask {
    pub sh: Arc<Shared>,
    pub omap: Arc<CodeMap>,
    /// Supplier first (`block_hits_sf`).
    pub sf: bool,
    pub ca: usize,
    pub cb: usize,
    pub x: Ghost<Ctx>,
}

pub struct MapOut {
    pub accs: Vec<Acc>,
}

/// The task's result: every accumulator holds its group's sums over `[ca, cb)`.
pub open spec fn map_post(sh: Shared, x: Ctx, ca: int, cb: int, accs: Seq<Acc>) -> bool {
    &&& accs.len() == sh.ng
    &&& forall|g: int| 0 <= g < sh.ng ==> acc_ok(#[trigger] accs[g],
        gsum_r(x.sv, x.rp, x.pd, x.t, sh.gids@, g, ca, cb), gabs_r(x.sv, x.rp, x.pd, x.t, sh.gids@, g, ca, cb),
        gcnt_r(x.sv, x.rp, x.pd, x.t, sh.gids@, g, ca, cb))
}

impl WorkerTask for MapTask {
    type Output = MapOut;

    open spec fn pre(&self) -> bool {
        &&& shared_ok(*self.sh, self.x@)
        &&& self.sh.fast
        &&& self.sf ==> self.sh.maps
        &&& map_means(*self.omap, ofun(self.x@))
        &&& self.ca <= self.cb <= self.sh.c.nl
    }

    open spec fn post(&self, out: MapOut) -> bool {
        map_post(*self.sh, self.x@, self.ca as int, self.cb as int, out.accs@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.ca as u64, self.cb as u64)
    }

    fn run(self) -> (out: MapOut) {
        hide(buf_ok);
        hide(sums_rel);
        let MapTask { sh, omap, sf, ca, cb, x } = self;
        let mut hrow: Vec<usize> = vec![0usize; MBLOCK];
        let mut flags: Vec<u8> = vec![0u8; MBLOCK];
        let shr: &Shared = &*sh;
        let om: &CodeMap = &*omap;
        let mut buf = new_buf();
        let mut accs = zeros(shr.ng);
        let ghost xv = x@;
        let ghost sv = xv.sv;
        let ghost ent: Seq<usize> = Seq::empty();
        proof {
            assert forall|g: int| 0 <= g < shr.ng implies acc_ok(#[trigger] accs@[g], esum(xv, shr.gids@, g, ent, 0),
                eabs(xv, shr.gids@, g, ent, 0), ecnt(xv, shr.gids@, g, ent, 0)) by {}
            assert(sums_rel(xv, shr.gids@, shr.ng, ent, ca as int, ca as int)) by {
                reveal(sums_rel);
                assert forall|g: int| 0 <= g < shr.ng implies {
                    &&& #[trigger] esum(xv, shr.gids@, g, ent, ent.len() as int) == gsum_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, ca as int)
                    &&& eabs(xv, shr.gids@, g, ent, ent.len() as int) == gabs_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, ca as int)
                    &&& ecnt(xv, shr.gids@, g, ent, ent.len() as int) == gcnt_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, ca as int)
                } by {}
            }
        }
        assert(buf_ok(buf, *shr, xv, ent)) by { reveal(buf_ok); }
        let g2 = scan_rows(shr, om, sf, ca, cb, &mut hrow, &mut flags, &mut buf, &mut accs, Ghost(xv), Ghost(ent));
        let ghost e = g2@;
        proof { reveal(buf_ok); }
        flush(shr, &mut buf, &mut accs, Ghost(xv), Ghost(e));
        proof {
            reveal(sums_rel);
            assert forall|g: int| 0 <= g < shr.ng implies acc_ok(#[trigger] accs@[g],
                gsum_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, cb as int), gabs_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, cb as int),
                gcnt_r(sv, xv.rp, xv.pd, xv.t, shr.gids@, g, ca as int, cb as int)) by {
                assert(acc_ok(accs@[g], esum(xv, shr.gids@, g, e, e.len() as int), eabs(xv, shr.gids@, g, e, e.len() as int),
                    ecnt(xv, shr.gids@, g, e, e.len() as int)));
            }
        }
        MapOut { accs }
    }
}

} // verus!
