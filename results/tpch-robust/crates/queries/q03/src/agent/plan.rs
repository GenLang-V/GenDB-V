//! The parallel passes of a call over consecutive row ranges (`split_at`, several tasks per worker): the customer
//! pass, the block scan (walk tasks redo the ranges of failed scan tasks), the customer set by key and the walk;
//! the tasks' runs are then combined (`combine`). Each task allocates the buffers it fills.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::runs::*;
use crate::agent::scan::*;
use crate::agent::scan_parts::*;
use crate::agent::customers::*;
use crate::agent::merge::*;
use crate::agent::common::bits::*;
use crate::agent::combine::{combine, fast_ok};
use crate::agent::walk::*;
use crate::agent::common::keymap::*;
use crate::spec::ast::Literal;

verus! {

/// Start of part `k` when `n` items are split into `w` parts: `k * (n / w) + min(k, n % w)`.
pub open spec fn split_at(n: int, w: int, k: int) -> int {
    k * (n / w) + if k < n % w { k } else { n % w }
}

/// The part boundaries are non-decreasing and end at `n`.
pub proof fn lemma_split(n: int, w: int, k: int)
    requires 0 <= n, 1 <= w, 0 <= k < w,
    ensures
        split_at(n, w, k + 1) == split_at(n, w, k) + n / w + if k < n % w { 1int } else { 0int },
        0 <= split_at(n, w, k) <= split_at(n, w, k + 1) <= n,
        split_at(n, w, 0) == 0,
        split_at(n, w, w) == n,
{
    let (q, r) = (n / w, n % w);
    assert(n == w * q + r && 0 <= r < w && 0 <= q) by (nonlinear_arith) requires q == n / w, r == n % w, 0 <= n, 1 <= w;
    assert((k + 1) * q == k * q + q) by (nonlinear_arith);
    assert(w * q == q * w) by (nonlinear_arith);
    assert(0 <= k * q) by (nonlinear_arith) requires 0 <= k, 0 <= q;
    assert((k + 1) * q <= w * q) by (nonlinear_arith) requires k + 1 <= w, 0 <= q;
    assert(0 * q == 0);
}

/// Lineitem rows per scan task at least, and scan tasks per worker at most: several tasks per worker balance ranges
/// of uneven cost (the rows that pass both date filters can lie together, for example when keys follow time).
pub const SCAN_MIN_ROWS: usize = 16384;
pub const SCAN_TASKS_PER_WORKER: usize = 8;

/// The number of scan tasks over `nl` rows for `workers` workers.
pub fn scan_tasks(nl: usize, workers: usize) -> (nt: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= nt <= SCAN_TASKS_PER_WORKER * MAX_WORKERS,
{
    let want = nl / SCAN_MIN_ROWS + 1;
    if want < SCAN_TASKS_PER_WORKER * workers { want } else { SCAN_TASKS_PER_WORKER * workers }
}

/// Every customer key of rows `lo..hi` lies in `mn..=mx`.
pub open spec fn keys_between(sv: StoresView, lo: int, hi: int, mn: int, mx: int) -> bool {
    forall|r: int| lo <= r < hi && r < n_c(sv) ==> mn <= #[trigger] ck(sv)[r] as int && ck(sv)[r] as int <= mx
}

/// The customer pass: the segment bitmap of all customer rows, and whether `c_custkey` is positional. Also the least and
/// greatest customer key.
pub fn customer_pass(cc: CustCols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>)
    -> (r: Result<(Vec<u64>, bool, i64, i64), WorkerFailure>)
    requires cust_cols_ok(cc, sv, seg), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok((bits, pos, mn, mx)) ==> {
        &&& pos ==> cust_bits_ok(bits@, sv, seg, cc.base as int, cc.nc as int)
        &&& cc.nc <= 64 * bits@.len()
        &&& forall|r: int| 0 <= r < cc.nc ==> #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg)
        &&& forall|r: int| 0 <= r < cc.nc ==> mn <= #[trigger] ck(sv)[r] && ck(sv)[r] <= mx
    },
{
    let nw = cc.nc / 64 + if cc.nc % 64 != 0 { 1 } else { 0 };
    // at least 256 words (16384 customers, some 100 us of work) per task; up to 4 tasks per worker (balance)
    let want = nw / 256 + 1;
    let workers = if want < 4 * workers { want } else { 4 * workers };
    let q = nw / workers;
    let rm = nw % workers;
    let mut tasks: Vec<CustTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            cust_cols_ok(cc, sv, seg), 1 <= workers <= 4 * MAX_WORKERS, k <= workers,
            nw == cc.nc / 64 + if cc.nc % 64 != 0 { 1int } else { 0int }, q == nw / workers, rm == nw % workers,
            tasks@.len() == k,
            w_lo == split_at(nw as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].cols == cc && tasks@[t].sv@ == sv && tasks@[t].seg@ == seg
                && tasks@[t].w_lo == split_at(nw as int, workers as int, t)
                && tasks@[t].w_hi == split_at(nw as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(nw as int, workers as int, k as int); }
        let w_hi = w_lo + q + if k < rm { 1 } else { 0 };
        assert(64 * w_hi <= cc.nc + 63);
        let task = CustTask { cols: cc, w_lo, w_hi, sv: Ghost(sv), seg: Ghost(seg) };
        tasks.push(task);
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < workers implies cust_words_ok(#[trigger] outs0[u].0@, outs0[u].1, cc, sv, seg,
            split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1))
 by {
            assert(tasks0[u].post(outs0[u]));
        }
        assert forall|u: int| 0 <= u < workers implies keys_between(sv, 64 * split_at(nw as int, workers as int, u),
            64 * split_at(nw as int, workers as int, u + 1), (#[trigger] outs0[u]).2 as int, outs0[u].3 as int) by {
            assert(tasks0[u].post(outs0[u]));
            assert(tasks0[u].w_lo == split_at(nw as int, workers as int, u) && tasks0[u].w_hi == split_at(nw as int, workers as int, u + 1));
        }
    }
    let mut outs = outs;
    let mut bits: Vec<u64> = Vec::with_capacity(nw);
    let mut pos = true;
    let mut mn: i64 = i64::MAX;
    let mut mx: i64 = i64::MIN;
    let mut t: usize = 0;
    proof { lemma_split(nw as int, workers as int, 0); }
    while t < workers
        invariant
            cust_cols_ok(cc, sv, seg), 1 <= workers, t <= workers, outs0.len() == workers,
            nw == cc.nc / 64 + if cc.nc % 64 != 0 { 1int } else { 0int },
            outs@ == outs0.subrange(t as int, workers as int),
            bits@.len() == split_at(nw as int, workers as int, t as int),
            forall|u: int| 0 <= u < workers ==> cust_words_ok(#[trigger] outs0[u].0@, outs0[u].1, cc, sv, seg,
                split_at(nw as int, workers as int, u), split_at(nw as int, workers as int, u + 1)),
            forall|r: int| 0 <= r < 64 * split_at(nw as int, workers as int, t as int) && r < n_c(sv) ==>
                #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg),
            pos ==> forall|r: int| 0 <= r < 64 * split_at(nw as int, workers as int, t as int) && r < n_c(sv) ==>
                #[trigger] ck(sv)[r] as int == cc.base + r,
            forall|u: int| 0 <= u < workers ==> keys_between(sv, 64 * split_at(nw as int, workers as int, u),
                64 * split_at(nw as int, workers as int, u + 1), (#[trigger] outs0[u]).2 as int, outs0[u].3 as int),
            forall|r: int| 0 <= r < 64 * split_at(nw as int, workers as int, t as int) && r < n_c(sv) ==> mn <= #[trigger] ck(sv)[r] && ck(sv)[r] <= mx,
        decreases workers - t,
    {
        proof { lemma_split(nw as int, workers as int, t as int); }
        let ghost (wl, wh) = (split_at(nw as int, workers as int, t as int), split_at(nw as int, workers as int, t + 1));
        let (mut w, p, tmn, tmx) = outs.remove(0);
        assert((w@, p, tmn, tmx) == (outs0[t as int].0@, outs0[t as int].1, outs0[t as int].2, outs0[t as int].3));
        let ghost bits0 = bits@;
        let ghost w0 = w@;
        assert(cust_words_ok(w0, p, cc, sv, seg, wl, wh));
        bits.append(&mut w);
        proof {
            assert(bits@ == bits0 + w0);
            assert forall|r: int| 0 <= r < 64 * wh && r < n_c(sv) implies #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg) by {
                if r < 64 * wl {
                    assert(word_bit(bits0, r) == (cseg(sv, r) == seg));
                    assert(r / 64 < wl);
                    assert(bits@[r / 64] == bits0[r / 64]);
                } else {
                    assert(r / 64 >= wl);
                    assert(bits@[r / 64] == w0[r / 64 - wl]);
                    assert(bit(w0[r / 64 - wl], (r % 64) as u64) == (cseg(sv, r) == seg));
                }
            }
            if pos && p {
                assert forall|r: int| 0 <= r < 64 * wh && r < n_c(sv) implies #[trigger] ck(sv)[r] as int == cc.base + r by {
                    if r >= 64 * wl {
                        assert(ck(sv)[r] as int == cc.base + r);
                    }
                }
            }
            assert(outs@ == outs0.subrange(t + 1, workers as int));
            assert forall|r: int| 0 <= r < 64 * wh && r < n_c(sv) implies
                (if tmn < mn { tmn } else { mn }) <= #[trigger] ck(sv)[r] && ck(sv)[r] <= (if tmx > mx { tmx } else { mx }) by {
                if r >= 64 * wl {
                    assert(keys_between(sv, 64 * wl, 64 * wh, outs0[t as int].2 as int, outs0[t as int].3 as int));
                    assert(outs0[t as int].2 <= ck(sv)[r] && ck(sv)[r] <= outs0[t as int].3);
                }
            }
        }
        if tmn < mn { mn = tmn; }
        if tmx > mx { mx = tmx; }
        pos = pos && p;
        t = t + 1;
    }
    proof {
        lemma_split(nw as int, workers as int, (workers - 1) as int);
        assert(cc.nc <= 64 * nw);
        assert forall|r: int| 0 <= r < cc.nc implies #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg) by {
            assert(r < 64 * nw);
        }
        if pos {
            assert forall|r: int| 0 <= r < cc.nc implies #[trigger] ck(sv)[r] as int == cc.base + r && r / 64 < bits@.len() by {
                assert(r < 64 * nw);
            }
            assert forall|r: int| 0 <= r < cc.nc implies #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg) by {
                assert(r < 64 * nw);
            }
        }
        assert forall|r: int| 0 <= r < cc.nc implies mn <= #[trigger] ck(sv)[r] && ck(sv)[r] <= mx by {
            assert(r < 64 * nw);
        }
    }
    Ok((bits, pos, mn, mx))
}

/// The lineitem scan in `workers` tasks (each with the top 10 of its interior runs) and their combination into the
/// top 10 groups: `Some` when every task's checks held, or the walk redid the rows of each task whose checks failed,
/// and the runs were in order.
pub fn scan_pass(c: ScanCols, shared: Arc<Vec<u64>>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(Vec<usize>, Vec<i128>)>, WorkerFailure>)
    requires
        scan_cols_ok(c, sv, seg, dl), cust_bits_ok(shared@, sv, seg, c.cbase as int, c.nc as int),
        1 <= workers <= MAX_WORKERS,
        seg == seg_of(ps), dl == dl_of(ps),
    ensures r matches Ok(Some((sel, ss))) ==> fast_ok(sel@, ss@, sv, ps),
{
    let nl = c.nl;
    let nt = scan_tasks(nl, workers);
    let q = nl / nt;
    let rm = nl % nt;
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut bnd: Vec<usize> = Vec::new();
    bnd.push(0);
    proof { lemma_split(nl as int, nt as int, 0); }
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            scan_cols_ok(c, sv, seg, dl), cust_bits_ok(shared@, sv, seg, c.cbase as int, c.nc as int),
            1 <= nt, k <= nt, nl == c.nl, q == nl / nt, rm == nl % nt,
            tasks@.len() == k,
            lo == split_at(nl as int, nt as int, k as int),
            bnd@.len() == k + 1,
            forall|u: int| 0 <= u <= k ==> #[trigger] bnd@[u] == split_at(nl as int, nt as int, u),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].seg@ == seg && tasks@[t].dl@ == dl
                && tasks@[t].lo == split_at(nl as int, nt as int, t)
                && tasks@[t].hi == split_at(nl as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nl as int, nt as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        let task = ScanTask {
            cols: c, bits: shared.clone(), lo, hi,
            // one worker is latency bound: read the customer keys of a block in order; more nt are bandwidth
            // bound: read only the candidates' keys
            seqc: workers == 1,
            sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl),
        };
        tasks.push(task);
        bnd.push(hi);
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost bounds = Seq::new((nt + 1) as nat, |t: int| split_at(nl as int, nt as int, t));
    let mut outs = outs;
    assert forall|u: int| 0 <= u < nt implies (#[trigger] outs@[u]).ok
        ==> scan_out_ok(outs@[u], sv, seg, dl, bounds[u], bounds[u + 1]) && ltop_ok(outs@[u], sv) by {
        assert(tasks0[u].post(outs@[u]));
    }
    // a task whose checks failed (e.g. an order without lineitems in its rows): the walk redoes only its rows (orders
    // without lineitems allowed); the rows of the other tasks are not read again
    let cs = Arc::new(CustSet::Positional { bits: shared.clone(), base: c.cbase, nc: c.nc });
    let mut fidx: Vec<usize> = Vec::new();
    let mut wtasks: Vec<WalkTask> = Vec::new();
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            scan_cols_ok(c, sv, seg, dl), cs_ok(*cs, sv, seg), 1 <= nt, nl == c.nl,
            t <= outs@.len(), outs@.len() == nt, bnd@.len() == nt + 1,
            forall|u: int| 0 <= u <= nt ==> #[trigger] bnd@[u] == split_at(nl as int, nt as int, u),
            fidx@.len() == wtasks@.len(),
            forall|r: int| 0 <= r < fidx@.len() ==> (#[trigger] fidx@[r] as int) < nt,
            forall|r: int| 0 <= r < wtasks@.len() ==> (#[trigger] wtasks@[r]).pre()
                && wtasks@[r].sv@ == sv && wtasks@[r].seg@ == seg && wtasks@[r].dl@ == dl
                && wtasks@[r].lo == split_at(nl as int, nt as int, fidx@[r] as int)
                && wtasks@[r].hi == split_at(nl as int, nt as int, fidx@[r] as int + 1),
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            proof { lemma_split(nl as int, nt as int, t as int); }
            let wt = WalkTask { cols: c, cs: cs.clone(), lo: bnd[t], hi: bnd[t + 1], sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl) };
            wtasks.push(wt);
            fidx.push(t);
        }
        t = t + 1;
    }
    if wtasks.len() > 0 {
        if !(looks_sorted(c.lkey, nl) && looks_sorted(c.okey, c.no)) {
            return Ok(None);
        }
        let ghost wt0 = wtasks@;
        let mut wouts = match fork_join(dispatch, wtasks) {
            Ok(o) => o,
            Err(e) => { return Err(e); },
        };
        let mut r = wouts.len();
        while r > 0
            invariant
                r == wouts@.len(), r <= fidx@.len(), fidx@.len() == wt0.len(), outs@.len() == nt,
                bounds.len() == nt + 1,
                forall|x: int| 0 <= x <= nt ==> #[trigger] bounds[x] == split_at(nl as int, nt as int, x),
                forall|x: int| 0 <= x < fidx@.len() ==> (#[trigger] fidx@[x] as int) < nt,
                forall|x: int| 0 <= x < r ==> #[trigger] wt0[x].post(wouts@[x]),
                forall|x: int| 0 <= x < wt0.len() ==> (#[trigger] wt0[x]).sv@ == sv && wt0[x].seg@ == seg && wt0[x].dl@ == dl
                    && wt0[x].lo == split_at(nl as int, nt as int, fidx@[x] as int)
                    && wt0[x].hi == split_at(nl as int, nt as int, fidx@[x] as int + 1),
                forall|u: int| 0 <= u < nt ==> (#[trigger] outs@[u]).ok
                    ==> scan_out_ok(outs@[u], sv, seg, dl, bounds[u], bounds[u + 1]) && ltop_ok(outs@[u], sv),
            decreases r,
        {
            let ghost w0 = wouts@;
            let w = match wouts.pop() {
                Some(w) => w,
                None => { return Ok(None); },
            };
            r = r - 1;
            let u = fidx[r];
            proof {
                assert(w == w0[r as int]);
                assert(wt0[r as int].post(w));
                assert forall|x: int| 0 <= x < r implies #[trigger] wt0[x].post(wouts@[x]) by {
                    assert(wouts@[x] == w0[x]);
                }
            }
            let ghost o0 = outs@;
            let mut w = w;
            core::mem::swap(&mut outs[u], &mut w);
            proof {
                assert(bounds[u as int] == split_at(nl as int, nt as int, u as int));
                assert(bounds[u as int + 1] == split_at(nl as int, nt as int, u as int + 1));
                assert forall|x: int| 0 <= x < nt implies ((#[trigger] outs@[x]).ok
                    ==> scan_out_ok(outs@[x], sv, seg, dl, bounds[x], bounds[x + 1]) && ltop_ok(outs@[x], sv)) by {
                    if x != u as int {
                        assert(outs@[x] == o0[x]);
                    }
                }
            }
        }
    }
    // every task must have passed its checks
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return Ok(None);
        }
        t = t + 1;
    }
    proof {
        lemma_split(nl as int, nt as int, 0);
        assert forall|u: int| 0 <= u < bounds.len() - 1 implies #[trigger] bounds[u] <= bounds[u + 1] by {
            lemma_split(nl as int, nt as int, u);
        }
        assert(bounds.last() == nl as int) by {
            lemma_split(nl as int, nt as int, (nt - 1) as int);
        }
        assert forall|u: int| 0 <= u < outs@.len() implies #[trigger] outs@[u].ok
            && scan_out_ok(outs@[u], sv, seg, dl, bounds[u], bounds[u + 1]) && ltop_ok(outs@[u], sv) by {
            assert(outs@[u].ok);
        }
    }
    Ok(combine(&outs, c.odate, Ghost(bounds), Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps)))
}

/// The customer set of segment `$1`: the positional bitmap, or a hash map of the keys of the segment's customer
/// rows built in parallel (`None` when the map could not be built).
pub fn cust_set(cc: CustCols, shared: Arc<Vec<u64>>, positional: bool, mn: i64, mx: i64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>) -> (r: Result<Option<CustSet>, WorkerFailure>)
    requires
        cust_cols_ok(cc, sv, seg), 1 <= workers <= MAX_WORKERS,
        forall|r: int| 0 <= r < cc.nc ==> mn <= #[trigger] ck(sv)[r] && ck(sv)[r] <= mx,
        positional ==> cust_bits_ok(shared@, sv, seg, cc.base as int, cc.nc as int),
        cc.nc <= 64 * shared@.len(),
        forall|r: int| 0 <= r < cc.nc ==> #[trigger] word_bit(shared@, r) == (cseg(sv, r) == seg),
        keys_unique(ck(sv)),
    ensures r matches Ok(Some(cs)) ==> cs_ok(cs, sv, seg),
{
    if positional {
        return Ok(Some(CustSet::Positional { bits: shared, base: cc.base, nc: cc.nc }));
    }
    // keys in a range of at most RANGE_FACTOR times the customer count: a bitmap over the key range
    match crate::agent::custrange::range_set(cc, shared.clone(), mn, mx, workers, dispatch, Ghost(sv), Ghost(seg)) {
        Ok(Some((bits, kmin, nr))) => { return Ok(Some(CustSet::Range { bits, kmin, nr })); },
        Ok(None) => {},
        Err(e) => { return Err(e); },
    }
    // any keys: the hashed set
    let bits: &Vec<u64> = &*shared;
    let nw = bits.len();
    if nw > usize::MAX / 64 {
        return Ok(None);
    }
    proof {
        assert(sel_bits_ok(shared@, nw as int, cc.nc as int, cust_sel(sv, seg))) by {
            assert forall|r: int| 0 <= r < cc.nc implies #[trigger] word_bit(shared@, r) == cust_sel(sv, seg)(r) by {}
        }
    }
    // a segment with most customers: map the other customers' keys instead (a smaller map, and most probes stop at
    // its filter)
    let mut cnt: u64 = 0;
    let mut w: usize = 0;
    while w < nw
        invariant w <= nw, nw == bits@.len(),
        decreases nw - w,
    {
        cnt = cnt.wrapping_add(popc64(bits[w]));
        w = w + 1;
    }
    if cnt > (cc.nc / 2) as u64 {
        let nb = complement(bits, nw, Ghost(cc.nc as int), Ghost(sv), Ghost(seg));
        return match km_build_bits(cc.ckey, cc.nc, Arc::new(nb), nw, workers, if (cnt as usize) < cc.nc { cc.nc - (cnt as usize) } else { 0 }, dispatch, Ghost(cust_nsel(sv, seg))) {
            Ok(Some((tabs, filts, sh))) => Ok(Some(CustSet::Unseg { tabs, filts, sh })),
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        };
    }
    match km_build_bits(cc.ckey, cc.nc, shared.clone(), nw, workers, cnt as usize, dispatch, Ghost(cust_sel(sv, seg))) {
        Ok(Some((tabs, filts, sh))) => Ok(Some(CustSet::Hashed { tabs, filts, sh })),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

/// The number of set bits of `x` (a size estimate only).
pub fn popc64(x: u64) -> u64 {
    let a = x.wrapping_sub((x >> 1u64) & 0x5555_5555_5555_5555u64);
    let b = (a & 0x3333_3333_3333_3333u64).wrapping_add((a >> 2u64) & 0x3333_3333_3333_3333u64);
    let c = b.wrapping_add(b >> 4u64) & 0x0f0f_0f0f_0f0f_0f0fu64;
    c.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64
}

/// The complement of the segment bitmap: the rows of the other segments.
fn complement(bits: &Vec<u64>, nw: usize, Ghost(n): Ghost<int>, Ghost(sv): Ghost<StoresView>, Ghost(seg): Ghost<Seq<u8>>)
    -> (nb: Vec<u64>)
    requires
        bits@.len() == nw, n <= 64 * nw, 64 * nw <= usize::MAX,
        forall|r: int| 0 <= r < n ==> #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg),
    ensures sel_bits_ok(nb@, nw as int, n, cust_nsel(sv, seg)),
{
    let mut nb: Vec<u64> = Vec::with_capacity(nw);
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw, bits@.len() == nw, nb@.len() == w, n <= 64 * nw,
            forall|r: int| 0 <= r < n ==> #[trigger] word_bit(bits@, r) == (cseg(sv, r) == seg),
            forall|v: int| 0 <= v < w ==> #[trigger] nb@[v] == !bits@[v],
        decreases nw - w,
    {
        nb.push(!bits[w]);
        w = w + 1;
    }
    proof {
        assert forall|r: int| 0 <= r < n implies #[trigger] word_bit(nb@, r) == cust_nsel(sv, seg)(r) by {
            let v = r / 64;
            let u = (r % 64) as u64;
            assert(v < nw) by (nonlinear_arith) requires 0 <= r < n, n <= 64 * nw, v == r / 64;
            let x = bits@[v];
            assert(nb@[v] == !x);
            assert(((!x) >> u) & 1u64 == 1u64 <==> !((x >> u) & 1u64 == 1u64)) by (bit_vector) requires u < 64;
            assert(word_bit(bits@, r) == bit(x, u));
        }
    }
    nb
}

/// The walk (clustered path) in `workers` tasks and the combination of their runs: `Some` when every task's checks
/// held and the runs were in order.
pub fn walk_pass(c: ScanCols, shared: Arc<CustSet>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(seg): Ghost<Seq<u8>>, Ghost(dl): Ghost<int>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(Vec<usize>, Vec<i128>)>, WorkerFailure>)
    requires
        scan_cols_ok(c, sv, seg, dl), cs_ok(*shared, sv, seg),
        1 <= workers <= MAX_WORKERS,
        seg == seg_of(ps), dl == dl_of(ps),
    ensures r matches Ok(Some((sel, ss))) ==> fast_ok(sel@, ss@, sv, ps),
{
    let nl = c.nl;
    let nt = scan_tasks(nl, workers);
    let q = nl / nt;
    let rm = nl % nt;
    let mut tasks: Vec<WalkTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            scan_cols_ok(c, sv, seg, dl), cs_ok(*shared, sv, seg),
            1 <= nt, k <= nt, nl == c.nl, q == nl / nt, rm == nl % nt,
            tasks@.len() == k,
            lo == split_at(nl as int, nt as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].seg@ == seg && tasks@[t].dl@ == dl
                && tasks@[t].lo == split_at(nl as int, nt as int, t)
                && tasks@[t].hi == split_at(nl as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nl as int, nt as int, k as int); }
        let hi = lo + q + if k < rm { 1 } else { 0 };
        let task = WalkTask { cols: c, cs: shared.clone(), lo, hi, sv: Ghost(sv), seg: Ghost(seg), dl: Ghost(dl) };
        tasks.push(task);
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost bounds = Seq::new((nt + 1) as nat, |t: int| split_at(nl as int, nt as int, t));
    let mut t: usize = 0;
    while t < outs.len()
        invariant t <= outs@.len(), forall|u: int| 0 <= u < t ==> (#[trigger] outs@[u]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return Ok(None);
        }
        t = t + 1;
    }
    proof {
        lemma_split(nl as int, nt as int, 0);
        assert forall|u: int| 0 <= u < bounds.len() - 1 implies #[trigger] bounds[u] <= bounds[u + 1] by {
            lemma_split(nl as int, nt as int, u);
        }
        assert(bounds.last() == nl as int) by {
            lemma_split(nl as int, nt as int, (nt - 1) as int);
        }
        assert forall|u: int| 0 <= u < outs@.len() implies #[trigger] outs@[u].ok
            && scan_out_ok(outs@[u], sv, seg, dl, bounds[u], bounds[u + 1]) && ltop_ok(outs@[u], sv) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    Ok(combine(&outs, c.odate, Ghost(bounds), Ghost(sv), Ghost(seg), Ghost(dl), Ghost(ps)))
}

} // verus!
