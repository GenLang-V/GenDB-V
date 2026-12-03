//! Phase A of the general path: the qualifying orders (dated in the year, customer in the region) as (order key,
//! code) pairs. Each task takes one chunk of order rows and lists its pairs batch by batch (`batch_pairs`), with the
//! smallest and largest listed key; the lists become the order map (`gdriver`), which answers `ofun`. Nothing
//! depends on the order of the stored rows or on the key values.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::model::*;
use crate::agent::contrib::*;
use crate::agent::rows::*;
use crate::agent::sem_pred::*;
use crate::agent::batch::{BATCH, window_dates, dlist_ok};
use crate::agent::codes::{part_lo, part_hi, lemma_part};
use crate::agent::common::codemap::*;
use crate::agent::common::codemap_build::*;
use crate::agent::common::zeroed::*;

verus! {

/// The order map code of an order dated in the year is its customer's code; keys are unique.
proof fn lemma_order_code(x: Ctx, j: int)
    requires keys_ok(x.sv), 0 <= j < no(x.sv), date_in(o_date(x.sv)[j], x.pd, x.t),
    ensures ofun(x)(o_ok(x.sv)[j]) == cfun(x.sv, x.slots)(o_ck(x.sv)[j]),
        wide(ord_code(x.sv, x.slots, x.pd, x.t, j)) == cfun(x.sv, x.slots)(o_ck(x.sv)[j]),
{
    let j2 = choose|j2: int| 0 <= j2 < no(x.sv) && #[trigger] o_ok(x.sv)[j2] == o_ok(x.sv)[j];
    assert(j2 == j);
}

/// A customer code is `ABSENT` or below `NONE`.
proof fn lemma_code_small(x: Ctx, sh: Shared, k: i64)
    requires shared_ok(sh, x), sh.fast,
    ensures cfun(x.sv, x.slots)(k) == ABSENT || cfun(x.sv, x.slots)(k) < NONE as u32,
{
    let c = cust_code(x.sv, x.slots, k);
    if c != NONE {
        let i = choose|i: int| 0 <= i < nc(x.sv) && #[trigger] c_ck(x.sv)[i] == k;
        lemma_nslot_some(x.sv, x.rp, sh.gids@, x.slots, sh.gos@, c_nk(x.sv)[i]);
    }
}

/// The pairs `keys/codes[n0..n)` of the order rows `[jb, je)`: every pair is a qualifying order's key with its
/// code, and every qualifying order of the rows is listed.
pub open spec fn batch_ok(x: Ctx, keys: Seq<i64>, codes: Seq<u32>, n0: int, n: int, jb: int, je: int) -> bool {
    &&& n0 <= n <= keys.len() && n <= codes.len()
    &&& forall|p: int| n0 <= p < n ==> listed(ofun(x), #[trigger] keys[p]) && ofun(x)(keys[p]) == codes[p]
    &&& forall|j: int| jb <= j < je && #[trigger] ord_code(x.sv, x.slots, x.pd, x.t, j) != NONE ==>
        exists|p: int| n0 <= p < n && keys[p] == o_ok(x.sv)[j]
}

/// Joining the pairs of rows `[a, jb)` (positions `[0, n0)`) with those of rows `[jb, je)` (positions `[n0, n)`).
proof fn lemma_batch_join(x: Ctx, k0: Seq<i64>, c0: Seq<u32>, keys: Seq<i64>, codes: Seq<u32>, n0: int, n: int, a: int, jb: int, je: int)
    requires
        batch_ok(x, k0, c0, 0, n0, a, jb), batch_ok(x, keys, codes, n0, n, jb, je), 0 <= n0,
        forall|p: int| 0 <= p < n0 ==> #[trigger] keys[p] == k0[p] && codes[p] == c0[p],
    ensures batch_ok(x, keys, codes, 0, n, a, je),
{
    assert forall|p: int| 0 <= p < n implies listed(ofun(x), #[trigger] keys[p]) && ofun(x)(keys[p]) == codes[p] by {
        if p < n0 {
            assert(0 <= p < n0);
            assert(keys[p] == k0[p]);
            assert(codes[p] == c0[p]);
        }
    }
    assert forall|j: int| a <= j < je && #[trigger] ord_code(x.sv, x.slots, x.pd, x.t, j) != NONE implies
        exists|p: int| 0 <= p < n && keys[p] == o_ok(x.sv)[j] by {
        if j < jb {
            let p = choose|p: int| 0 <= p < n0 && k0[p] == o_ok(x.sv)[j];
            assert(keys[p] == k0[p]);
        } else {
            let p = choose|p: int| n0 <= p < n && keys[p] == o_ok(x.sv)[j];
        }
    }
}

/// The dated orders `idx[0..nd)` whose customer key passes the customer map's filter, listed in `qj[0..m)` (filter
/// results into `flags` first, then the rows that passed).
fn pass_filter(cmap: &CodeMap, ock: &'static [i64], idx: &Vec<usize>, nd: usize, flags: &mut Vec<u8>, qj: &mut Vec<usize>,
    Ghost(x): Ghost<Ctx>, Ghost(cf): Ghost<spec_fn(i64) -> u32>) -> (r: (usize, Ghost<Seq<int>>))
    requires
        map_means(*cmap, cf), ock@ == o_ck(x.sv), idx@.len() == BATCH, nd <= BATCH,
        forall|p: int| 0 <= p < nd ==> #[trigger] idx@[p] < ock@.len(),
        old(flags)@.len() == BATCH, old(qj)@.len() == BATCH,
    ensures
        final(flags)@.len() == BATCH, final(qj)@.len() == BATCH, r.0 <= nd, r.1@.len() == r.0,
        forall|i: int| 0 <= i < r.0 ==> 0 <= #[trigger] r.1@[i] < nd && final(qj)@[i] == idx@[r.1@[i]],
        forall|p: int| 0 <= p < nd && listed(cf, o_ck(x.sv)[#[trigger] idx@[p] as int]) ==>
            exists|i: int| 0 <= i < r.0 && final(qj)@[i] == idx@[p],
    no_unwind
{
    let shape = cmap.shape;
    let groups = &cmap.groups;
    let (direct, cbase, span, gshift) = (shape.direct, shape.base, shape.span, shape.gshift);
    let mut q: usize = 0;
    while q < nd
        invariant
            map_means(*cmap, cf), ock@ == o_ck(x.sv), idx@.len() == BATCH, nd <= BATCH, q <= nd,
            forall|p: int| 0 <= p < nd ==> #[trigger] idx@[p] < ock@.len(),
            shape == cmap.shape, *groups == cmap.groups, direct == shape.direct, cbase == shape.base,
            span == shape.span, gshift == shape.gshift,
            flags@.len() == BATCH, qj@.len() == BATCH,
            forall|p: int| 0 <= p < q && listed(cf, o_ck(x.sv)[#[trigger] idx@[p] as int]) ==> flags@[p] != 0,
        decreases nd - q,
    {
        let ck = ock[idx[q]];
        let hit = if direct {
            direct_bit(cbase, span, gshift, groups, ck, Ghost(*cmap), Ghost(cf))
        } else {
            filter_in(&shape, groups, ck, Ghost(*cmap), Ghost(cf))
        };
        put(flags, q, if hit { 1u8 } else { 0u8 });
        q = q + 1;
    }
    let mut m: usize = 0;
    // `wit[r]`: the dated order listed at `qj[r]`; `pos[p]`: where the dated order `p` that passed is listed.
    let ghost mut wit: Seq<int> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::new(nd as nat, |i: int| 0int);
    q = 0;
    while q < nd
        invariant
            idx@.len() == BATCH, flags@.len() == BATCH, qj@.len() == BATCH, nd <= BATCH, q <= nd, m <= q,
            forall|p: int| 0 <= p < nd && listed(cf, o_ck(x.sv)[#[trigger] idx@[p] as int]) ==> flags@[p] != 0,
            wit.len() == m, pos.len() == nd,
            forall|r: int| 0 <= r < m ==> 0 <= #[trigger] wit[r] < nd && qj@[r] == idx@[wit[r]],
            forall|p: int| 0 <= p < q && #[trigger] flags@[p] != 0 ==> 0 <= pos[p] < m && qj@[pos[p]] == idx@[p],
        decreases nd - q,
    {
        if flags[q] != 0 {
            let ghost qj0 = qj@;
            put(qj, m, idx[q]);
            proof {
                wit = wit.push(q as int);
                pos = pos.update(q as int, m as int);
                assert forall|r: int| 0 <= r < m + 1 implies 0 <= #[trigger] wit[r] < nd && qj@[r] == idx@[wit[r]] by {
                    if r < m { assert(qj@[r] == qj0[r]); }
                }
                assert forall|p: int| 0 <= p < q + 1 && #[trigger] flags@[p] != 0 implies 0 <= pos[p] < m + 1 && qj@[pos[p]] == idx@[p] by {
                    if p < q { assert(qj@[pos[p]] == qj0[pos[p]]); }
                }
            }
            m = m + 1;
        }
        q = q + 1;
    }
    proof {
        assert forall|p: int| 0 <= p < nd && listed(cf, o_ck(x.sv)[#[trigger] idx@[p] as int]) implies
            exists|r: int| 0 <= r < m && qj@[r] == idx@[p] by {
            assert(flags@[p] != 0);
            assert(qj@[pos[p]] == idx@[p]);
        }
    }
    (m, Ghost(wit))
}

/// The orders `qj[0..m)` (each dated in the year, an order row of the batch) whose customer has a code: their keys
/// and codes appended to `keys`/`codes` from position `n`.
fn pass_codes(sh: &Shared, qj: &Vec<usize>, m: usize, keys: &mut Vec<i64>, codes: &mut Vec<u32>, n: usize,
    Ghost(x): Ghost<Ctx>) -> (n2: usize)
    requires
        shared_ok(*sh, x), sh.fast, sh.maps, qj@.len() == BATCH, m <= BATCH,
        forall|r: int| 0 <= r < m ==> #[trigger] qj@[r] < no(x.sv) && date_in(o_date(x.sv)[qj@[r] as int], x.pd, x.t),
        n + m <= old(keys)@.len(), n + m <= old(codes)@.len(), n + m <= usize::MAX,
    ensures
        final(keys)@.len() == old(keys)@.len(), final(codes)@.len() == old(codes)@.len(), n <= n2 <= n + m,
        forall|p: int| 0 <= p < n ==> #[trigger] final(keys)@[p] == old(keys)@[p] && final(codes)@[p] == old(codes)@[p],
        forall|p: int| n <= p < n2 ==> listed(ofun(x), #[trigger] final(keys)@[p]) && ofun(x)(final(keys)@[p]) == final(codes)@[p],
        forall|r: int| 0 <= r < m && listed(cfun(x.sv, x.slots), o_ck(x.sv)[#[trigger] qj@[r] as int]) ==>
            exists|p: int| n <= p < n2 && final(keys)@[p] == o_ok(x.sv)[qj@[r] as int],
    no_unwind
{
    hide(shared_ok);
    let ghost sv = x.sv;
    let ghost cf = cfun(x.sv, x.slots);
    let ock = sh.c.ock;
    let ook = sh.c.ook;
    let shape = sh.cmap.shape;
    let groups = &sh.cmap.groups;
    assert(ock@ == o_ck(sv) && ook@ == o_ok(sv) && ock@.len() == no(sv) && ook@.len() == no(sv) && map_means(sh.cmap, cf)
        && keys_ok(sv)) by { reveal(shared_ok); }
    let mut n2 = n;
    let ghost keys0 = keys@;
    let ghost codes0 = codes@;
    let mut q: usize = 0;
    while q < m
        invariant
            shared_ok(*sh, x), sh.fast, sh.maps, ock@ == o_ck(sv), ook@ == o_ok(sv), ock@.len() == no(sv), ook@.len() == no(sv),
            keys_ok(sv), sv == x.sv, cf == cfun(x.sv, x.slots), shape == sh.cmap.shape, *groups == sh.cmap.groups, map_means(sh.cmap, cf),
            qj@.len() == BATCH, m <= BATCH, q <= m, n <= n2 <= n + q, n + m <= usize::MAX,
            forall|r: int| 0 <= r < m ==> #[trigger] qj@[r] < no(x.sv) && date_in(o_date(x.sv)[qj@[r] as int], x.pd, x.t),
            keys@.len() == keys0.len(), codes@.len() == codes0.len(), n + m <= keys0.len(), n + m <= codes0.len(),
            forall|p: int| 0 <= p < n ==> #[trigger] keys@[p] == keys0[p],
            forall|p: int| 0 <= p < n ==> #[trigger] codes@[p] == codes0[p],
            forall|p: int| n <= p < n2 ==> listed(ofun(x), #[trigger] keys@[p]) && ofun(x)(keys@[p]) == codes@[p],
            forall|r: int| 0 <= r < q && listed(cf, o_ck(sv)[#[trigger] qj@[r] as int]) ==>
                exists|p: int| n <= p < n2 && keys@[p] == o_ok(sv)[qj@[r] as int],
        decreases m - q,
    {
        let j = qj[q];
        proof {
            assert(qj@[q as int] < no(x.sv) && date_in(o_date(x.sv)[qj@[q as int] as int], x.pd, x.t));
            lemma_order_code(x, j as int);
            lemma_code_small(x, *sh, o_ck(sv)[j as int]);
        }
        let ck = ock[j];
        let code = map_get(&shape, groups, ck, Ghost(sh.cmap), Ghost(cf));
        let ghost (k1, c1) = (keys@, codes@);
        if code < NONE as u32 {
            put(keys, n2, ook[j]);
            put(codes, n2, code);
            proof {
                assert forall|p: int| 0 <= p < n implies #[trigger] keys@[p] == keys0[p] by {
                    assert(keys@[p] == k1[p]);
                }
                assert forall|p: int| 0 <= p < n implies #[trigger] codes@[p] == codes0[p] by {
                    assert(codes@[p] == c1[p]);
                }
                assert forall|p: int| n <= p < n2 + 1 implies listed(ofun(x), #[trigger] keys@[p]) && ofun(x)(keys@[p]) == codes@[p] by {
                    if p < n2 { assert(keys@[p] == k1[p] && codes@[p] == c1[p]); }
                }
                assert forall|r: int| 0 <= r < q + 1 && listed(cf, o_ck(sv)[#[trigger] qj@[r] as int]) implies
                    exists|p: int| n <= p < n2 + 1 && keys@[p] == o_ok(sv)[qj@[r] as int] by {
                    if r < q {
                        let p = choose|p: int| n <= p < n2 && k1[p] == o_ok(sv)[qj@[r] as int];
                        assert(keys@[p] == k1[p]);
                    } else {
                        assert(keys@[n2 as int] == o_ok(sv)[j as int]);
                    }
                }
            }
            n2 = n2 + 1;
        } else {
            proof {
                assert(!listed(cf, ck));
            }
        }
        q = q + 1;
    }
    n2
}

/// The qualifying orders of the batch `[jb, je)` as pairs (order key, code) appended to `keys`/`codes` from
/// position `n`; returns the new length. Three passes over the batch buffers: the orders dated in the year, the
/// customer filter test of their customer keys (into `flags`, then the rows that passed into `qj`), and the codes
/// of the orders that passed.
fn batch_pairs(sh: &Shared, jb: usize, je: usize, idx: &mut Vec<usize>, qj: &mut Vec<usize>, flags: &mut Vec<u8>,
    keys: &mut Vec<i64>, codes: &mut Vec<u32>, n: usize, Ghost(x): Ghost<Ctx>) -> (n2: usize)
    requires
        shared_ok(*sh, x), sh.fast, sh.maps, jb <= je <= sh.c.no, je - jb <= BATCH, n <= jb,
        old(idx)@.len() == BATCH, old(qj)@.len() == BATCH, old(flags)@.len() == BATCH,
        n + (je - jb) <= old(keys)@.len(), n + (je - jb) <= old(codes)@.len(),
    ensures
        final(idx)@.len() == BATCH, final(qj)@.len() == BATCH, final(flags)@.len() == BATCH,
        final(keys)@.len() == old(keys)@.len(), final(codes)@.len() == old(codes)@.len(),
        n <= n2 <= n + (je - jb),
        forall|p: int| 0 <= p < n ==> #[trigger] final(keys)@[p] == old(keys)@[p] && final(codes)@[p] == old(codes)@[p],
        batch_ok(x, final(keys)@, final(codes)@, n as int, n2 as int, jb as int, je as int),
    no_unwind
{
    hide(shared_ok);
    let ghost sv = x.sv;
    let ghost cf = cfun(x.sv, x.slots);
    assert(sh.c.ock@ == o_ck(sv) && sh.c.no == no(sv) && sh.c.ock@.len() == no(sv) && map_means(sh.cmap, cf) && keys_ok(sv))
        by { reveal(shared_ok); }
    // Pass 1: the orders dated in the year.
    let mut nd: usize = 0;
    let mut base = jb;
    while base < je
        invariant
            shared_ok(*sh, x), jb <= base <= je <= sh.c.no, je - jb <= BATCH,
            idx@.len() == BATCH, nd <= base - jb,
            dlist_ok(x, idx@, nd as int, jb as int, base as int),
        decreases je - base,
    {
        let wend = if je - base < 64 { je } else { base + 64 };
        nd = window_dates(sh, jb, base, wend, idx, nd, Ghost(x));
        base = wend;
    }
    // Pass 2: the customer filter of their customer keys (the map's fields held in registers), then the rows that
    // passed.
    proof {
        assert forall|p: int| 0 <= p < nd implies #[trigger] idx@[p] < sh.c.ock@.len() by {}
    }
    let (m, Ghost(wit)) = pass_filter(&sh.cmap, sh.c.ock, idx, nd, flags, qj, Ghost(x), Ghost(cf));
    proof {
        assert forall|r: int| 0 <= r < m implies #[trigger] qj@[r] < no(x.sv) && date_in(o_date(x.sv)[qj@[r] as int], x.pd, x.t) by {
            assert(qj@[r] == idx@[wit[r]]);
        }
    }
    // Pass 3: the codes of the orders that passed, with their order keys.
    let n2 = pass_codes(sh, qj, m, keys, codes, n, Ghost(x));
    proof {
        assert forall|j: int| jb <= j < je && #[trigger] ord_code(sv, x.slots, x.pd, x.t, j) != NONE implies
            exists|p: int| n <= p < n2 && keys@[p] == o_ok(sv)[j] by {
            assert(date_in(o_date(sv)[j], x.pd, x.t));
            let p = choose|p: int| 0 <= p < nd && idx@[p] == j;
            lemma_order_code(x, j);
            assert(listed(cf, o_ck(sv)[idx@[p] as int]));
            let r = choose|r: int| 0 <= r < m && qj@[r] == idx@[p];
            assert(listed(cf, o_ck(sv)[qj@[r] as int]));
        }
    }
    n2
}

/// One chunk of order rows `[a, b)`; the task allocates its batch buffers and its lists (one slot per row).
pub struct GOrderTask {
    pub sh: Arc<Shared>,
    pub a: usize,
    pub b: usize,
    pub x: Ghost<Ctx>,
}

/// The pairs of the order rows `[a, b)`: a well-formed list of qualifying orders' keys with their codes, listing
/// every qualifying order of the rows.
pub open spec fn order_list_ok(x: Ctx, l: PairList, a: int, b: int) -> bool {
    &&& list_wf(l)
    &&& forall|p: int| 0 <= p < l.n ==> listed(ofun(x), #[trigger] l.keys@[p]) && ofun(x)(l.keys@[p]) == l.codes@[p]
    &&& forall|j: int| a <= j < b && #[trigger] ord_code(x.sv, x.slots, x.pd, x.t, j) != NONE ==>
        exists|p: int| 0 <= p < l.n && l.keys@[p] == o_ok(x.sv)[j]
}

impl WorkerTask for GOrderTask {
    type Output = PairList;

    open spec fn pre(&self) -> bool {
        &&& shared_ok(*self.sh, self.x@)
        &&& self.sh.fast && self.sh.maps
        &&& self.a <= self.b <= self.sh.c.no
    }

    open spec fn post(&self, out: PairList) -> bool {
        order_list_ok(self.x@, out, self.a as int, self.b as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.a as u64, self.b as u64)
    }

    fn run(self) -> (out: PairList) {
        hide(shared_ok);
        let GOrderTask { sh, a, b, x } = self;
        let shr: &Shared = &*sh;
        let ghost xv = x@;
        let mut idx: Vec<usize> = vec![0usize; BATCH];
        let mut qj: Vec<usize> = vec![0usize; BATCH];
        let mut flags: Vec<u8> = vec![0u8; BATCH];
        let mut keys = zeroed_i64(b - a);
        let mut codes = zeroed_u32(b - a);
        let mut n: usize = 0;
        let mut kmin: i64 = i64::MAX;
        let mut kmax: i64 = i64::MIN;
        let mut jb = a;
        while jb < b
            invariant
                shared_ok(*shr, xv), xv == x@, shr.fast, shr.maps, a <= jb <= b <= shr.c.no, n <= jb - a,
                idx@.len() == BATCH, qj@.len() == BATCH, flags@.len() == BATCH,
                keys@.len() >= b - a, codes@.len() >= b - a,
                batch_ok(xv, keys@, codes@, 0, n as int, a as int, jb as int),
                forall|p: int| 0 <= p < n ==> kmin <= #[trigger] keys@[p] <= kmax,
            decreases b - jb,
        {
            let je = if b - jb > BATCH { jb + BATCH } else { b };
            let n0 = n;
            let ghost (k0, c0) = (keys@, codes@);
            n = batch_pairs(shr, jb, je, &mut idx, &mut qj, &mut flags, &mut keys, &mut codes, n, x);
            proof { lemma_batch_join(xv, k0, c0, keys@, codes@, n0 as int, n as int, a as int, jb as int, je as int); }
            proof {
                assert forall|p: int| 0 <= p < n0 implies kmin <= #[trigger] keys@[p] <= kmax by {
                    assert(keys@[p] == k0[p]);
                }
            }
            let mut p = n0;
            while p < n
                invariant n0 <= p <= n, n <= keys@.len(),
                    forall|p2: int| 0 <= p2 < p ==> kmin <= #[trigger] keys@[p2] <= kmax,
                    shared_ok(*shr, xv), xv == x@, shr.fast, shr.maps, a <= jb < je <= b <= shr.c.no, n <= je - a,
                    idx@.len() == BATCH, qj@.len() == BATCH, flags@.len() == BATCH,
                    keys@.len() >= b - a, codes@.len() >= b - a,
                    batch_ok(xv, keys@, codes@, 0, n as int, a as int, je as int),
                decreases n - p,
            {
                let k = keys[p];
                if k < kmin { kmin = k; }
                if k > kmax { kmax = k; }
                p = p + 1;
            }
            jb = je;
        }
        PairList { keys, codes, n, kmin, kmax }
    }
}

/// Phase A of the general path with `nt` tasks over equal chunks of order rows: the lists of the qualifying orders.
pub fn order_pairs(sh: &Arc<Shared>, nt: usize, dispatch: &mut Dispatch, Ghost(x): Ghost<Ctx>)
    -> (r: Result<Vec<PairList>, WorkerFailure>)
    requires shared_ok(**sh, x), sh.fast, sh.maps, 1 <= nt <= MAX_WORKERS,
    ensures r matches Ok(ls) ==> lists_ok(ls@, ofun(x), (NONE - 1) as u32),
{
    let shr: &Shared = &**sh;
    let nor = shr.c.no;
    let ch = nor / nt;
    proof { assert(nt * ch <= nor) by (nonlinear_arith) requires ch == nor / nt, nt >= 1; }
    let mut tasks: Vec<GOrderTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            shared_ok(*shr, x), shr == &**sh, shr.fast, shr.maps, 1 <= nt <= MAX_WORKERS, t <= nt, nor == shr.c.no, nt * ch <= nor,
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].x@ == x
                && tasks@[u].a == part_lo(u, ch as int) && tasks@[u].b == part_hi(u, nor as int, nt as int, ch as int),
        decreases nt - t,
    {
        proof { lemma_part(t as int, nor as int, nt as int, ch as int); }
        let a = t * ch;
        let b = if t + 1 == nt { nor } else { (t + 1) * ch };
        tasks.push(GOrderTask { sh: sh.clone(), a, b, x: Ghost(x) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    proof {
        let ls = outs@;
        assert forall|t2: int| 0 <= t2 < ls.len() implies list_wf(#[trigger] ls[t2]) by {
            assert(tv[t2].post(ls[t2]));
        }
        assert forall|t2: int, i: int| 0 <= t2 < ls.len() && 0 <= i < ls[t2].n implies
            listed(ofun(x), #[trigger] ls[t2].keys@[i]) && ofun(x)(ls[t2].keys@[i]) == ls[t2].codes@[i] by {
            assert(tv[t2].post(ls[t2]));
        }
        assert forall|k: i64| #[trigger] listed(ofun(x), k) implies ofun(x)(k) <= (NONE - 1) as u32
            && exists|t2: int, i: int| 0 <= t2 < ls.len() && 0 <= i < ls[t2].n && #[trigger] ls[t2].keys@[i] == k by {
            if !(exists|j: int| 0 <= j < no(x.sv) && #[trigger] o_ok(x.sv)[j] == k) {
                assert(okey_code(x, k) == NONE);
            }
            let j = choose|j: int| 0 <= j < no(x.sv) && #[trigger] o_ok(x.sv)[j] == k;
            assert(ofun(x)(k) == wide(ord_code(x.sv, x.slots, x.pd, x.t, j)));
            assert(ord_code(x.sv, x.slots, x.pd, x.t, j) != NONE);
            assert(date_in(o_date(x.sv)[j], x.pd, x.t));
            lemma_order_code(x, j);
            lemma_code_small(x, *shr, o_ck(x.sv)[j]);
            // The task holding order row `j`.
            let chi = ch as int;
            let nti = nt as int;
            let u: int = if chi == 0 { nti - 1 } else if j / chi < nti { j / chi } else { nti - 1 };
            assert(part_lo(u, chi) <= j < part_hi(u, nor as int, nti, chi)) by {
                lemma_part(u, nor as int, nti, chi);
                if chi > 0 {
                    assert(j / chi * chi <= j) by (nonlinear_arith) requires chi > 0, j >= 0;
                    assert(j < (j / chi + 1) * chi) by (nonlinear_arith) requires chi > 0, j >= 0;
                    if j / chi >= nti {
                        assert(u * chi <= j) by (nonlinear_arith) requires u == nti - 1, j / chi >= nti, chi > 0, j >= 0;
                    }
                }
            }
            assert(tv[u].post(ls[u]));
            let i = choose|i: int| 0 <= i < ls[u].n && ls[u].keys@[i] == o_ok(x.sv)[j];
        }
    }
    Ok(outs)
}

} // verus!
