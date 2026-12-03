//! The passes of a call and their merges.
//!
//! - `scan_pass`: the lineitem scan (`scan::ScanTask`), one task per core over interleaved blocks of `scan::BLK`
//!   rows; the blocks' sums add up in row order (`merge_block`); an absolute sum beyond `i128::MAX`, in a task or in
//!   the merge, gives `Totals::Over`;
//! - `general_pass`: the serial scan with linear key searches, correct for any data; used only when a map build
//!   falls short (`keymap::tm_build` answers `None`), which the builds do not prove impossible.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::filled;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::lines::*;
use crate::agent::scan::*;
use crate::agent::tags::*;
use crate::agent::keymap::*;
use crate::agent::oindex::*;
use crate::agent::common::bits::*;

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

// ------------------------------------------------------------------------------------------------ the scan

/// The scan's totals: the accumulators of all lineitem rows, or a group whose absolute sum exceeds `i128::MAX`.
pub enum Totals {
    Sums(Acc),
    Over(usize),
}

pub open spec fn totals_ok(r: Totals, sv: StoresView, ps: Seq<Literal>) -> bool {
    match r {
        Totals::Sums(a) => acc_ok(a, sv, ps, 0, n_l(sv)),
        Totals::Over(g) => g < 4 && lsum(sv, ps, g as int, 2, 0, n_l(sv)) > i128_max(),
    }
}

/// An absolute sum over part of `lo..hi` bounds the one over `0..n`.
pub proof fn lemma_abs_part(sv: StoresView, ps: Seq<Literal>, g: int, lo: int, x: int, n: int)
    requires 0 <= lo <= x <= n,
    ensures lsum(sv, ps, g, 2, 0, n) >= lsum(sv, ps, g, 2, lo, x),
{
    lemma_lsum_split(sv, ps, g, 2, 0, lo, n);
    lemma_lsum_split(sv, ps, g, 2, lo, x, n);
    lemma_lsum_bounds(sv, ps, g, 0, lo);
    lemma_lsum_bounds(sv, ps, g, x, n);
}

/// Add the sums of rows `mid..hi` (group `g` at `j + g`) to the accumulators of `0..mid`; `Some(g)` when group `g`'s
/// absolute sum over `0..hi` exceeds `i128::MAX`.
pub fn merge_block(total: &mut Acc, cnt: &Vec<usize>, sum: &Vec<i128>, abs: &Vec<i128>, j: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>, Ghost(mid): Ghost<int>, Ghost(hi): Ghost<int>) -> (over: Option<usize>)
    requires
        0 <= mid <= hi <= usize::MAX, j + 4 <= cnt@.len(), sum@.len() == cnt@.len(), abs@.len() == cnt@.len(),
        acc_ok(*old(total), sv, ps, 0, mid),
        grp_sums_ok(cnt@, sum@, abs@, j as int, 0, sv, ps, mid, hi), grp_sums_ok(cnt@, sum@, abs@, j as int, 1, sv, ps, mid, hi),
        grp_sums_ok(cnt@, sum@, abs@, j as int, 2, sv, ps, mid, hi), grp_sums_ok(cnt@, sum@, abs@, j as int, 3, sv, ps, mid, hi),
    ensures
        over is None ==> acc_ok(*final(total), sv, ps, 0, hi),
        over matches Some(g) ==> g < 4 && lsum(sv, ps, g as int, 2, 0, hi) > i128_max(),
{
    let len = cnt.len();
    let mut g: usize = 0;
    while g < 4
        invariant
            0 <= mid <= hi <= usize::MAX, g <= 4, j + 4 <= cnt@.len(), len == cnt@.len(), sum@.len() == cnt@.len(), abs@.len() == cnt@.len(),
            forall|h: int| 0 <= h < 4 ==> grp_sums_ok(cnt@, sum@, abs@, j as int, h, sv, ps, mid, hi),
            total.cnt@.len() == 4 && total.sum@.len() == 4 && total.abs@.len() == 4,
            forall|h: int| #![trigger total.cnt@[h]] #![trigger total.sum@[h]] #![trigger total.abs@[h]] 0 <= h < 4 ==> {
                &&& total.cnt@[h] as int == lsum(sv, ps, h, 0, 0, if h < g { hi } else { mid })
                &&& total.sum@[h] as int == lsum(sv, ps, h, 1, 0, if h < g { hi } else { mid })
                &&& total.abs@[h] as int == lsum(sv, ps, h, 2, 0, if h < g { hi } else { mid })
            },
        decreases 4 - g,
    {
        proof {
            assert(grp_sums_ok(cnt@, sum@, abs@, j as int, g as int, sv, ps, mid, hi));
            lemma_lsum_split(sv, ps, g as int, 0, 0, mid, hi);
            lemma_lsum_split(sv, ps, g as int, 1, 0, mid, hi);
            lemma_lsum_split(sv, ps, g as int, 2, 0, mid, hi);
            lemma_lsum_bounds(sv, ps, g as int, 0, mid);
            lemma_lsum_bounds(sv, ps, g as int, mid, hi);
            lemma_lsum_bounds(sv, ps, g as int, 0, hi);
            lemma_lsum_count(sv, ps, g as int, 0, hi);
        }
        let a = total.abs[g];
        let b = abs[j + g];
        if a > i128::MAX - b {
            return Some(g);
        }
        let ghost t0 = *total;
        let s = total.sum[g] + sum[j + g];
        let n = total.cnt[g] + cnt[j + g];
        total.abs[g] = a + b;
        total.sum[g] = s;
        total.cnt[g] = n;
        proof {
            assert forall|h: int| #![trigger total.cnt@[h]] #![trigger total.sum@[h]] #![trigger total.abs@[h]] 0 <= h < 4 implies {
                &&& total.cnt@[h] as int == lsum(sv, ps, h, 0, 0, if h < g + 1 { hi } else { mid })
                &&& total.sum@[h] as int == lsum(sv, ps, h, 1, 0, if h < g + 1 { hi } else { mid })
                &&& total.abs@[h] as int == lsum(sv, ps, h, 2, 0, if h < g + 1 { hi } else { mid })
            } by {
                if h != g {
                    assert(total.cnt@[h] == t0.cnt@[h] && total.sum@[h] == t0.sum@[h] && total.abs@[h] == t0.abs@[h]);
                }
            }
        }
        g = g + 1;
    }
    None
}

/// The blocks of `n` rows.
pub open spec fn nblk_of(n: int) -> int { n / (BLK as int) + if n % (BLK as int) > 0 { 1int } else { 0int } }

/// The lineitem scan, one task per core over interleaved blocks, and the merge of the blocks' sums in row order.
/// `None` when a search failed (search mode).
pub fn scan_pass(c: ScanCols, smap: Arc<TagMap>, cmap: Arc<TagMap>, omap: Arc<TagMap>, oix: Arc<OIndex>, orow: Arc<Vec<u64>>,
    userow: bool, search: bool, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<Totals>, WorkerFailure>)
    requires
        line_cols_ok(c, sv), looks_ok(*smap, *cmap, *omap, search, sv, ps), oix_ok(*oix, c.no as int),
        userow ==> orow_ok(orow@, sv, ps), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(t)) ==> totals_ok(t, sv, ps),
{
    let n = c.nl;
    let nblk = n / BLK + if n % BLK > 0 { 1usize } else { 0usize };
    proof {
        assert(nblk as int * BLK < n + BLK) by (nonlinear_arith)
            requires nblk as int == (n as int) / (BLK as int) + if (n as int) % (BLK as int) > 0 { 1int } else { 0int };
        assert(nblk <= n) by (nonlinear_arith)
            requires nblk as int == (n as int) / (BLK as int) + if (n as int) % (BLK as int) > 0 { 1int } else { 0int };
        assert(n <= nblk as int * BLK) by (nonlinear_arith)
            requires nblk as int == (n as int) / (BLK as int) + if (n as int) % (BLK as int) > 0 { 1int } else { 0int };
    }
    // at most one task per physical core: two tasks on the hyperthreads of a core run slower than one (measured)
    let cap: usize = if workers > 32 { 32 } else { workers };
    let nt: usize = if nblk == 0 { 1 } else if nblk < cap { nblk } else { cap };
    let mut tasks: Vec<ScanTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            line_cols_ok(c, sv), looks_ok(*smap, *cmap, *omap, search, sv, ps), oix_ok(*oix, c.no as int), 1 <= nt <= 32, t <= nt,
            userow ==> orow_ok(orow@, sv, ps), tasks@.len() == t,
            nblk as int * BLK < c.nl + BLK, nblk <= c.nl,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].t == u && tasks@[u].nt == nt
                && tasks@[u].nblk == nblk && tasks@[u].cols == c && tasks@[u].sv@ == sv && tasks@[u].ps@ == ps,
        decreases nt - t,
    {
        let nb: usize = if t < nblk { (nblk - 1 - t) / nt + 1 } else { 0 };
        proof {
            assert(4 * nb <= 4 * nblk + 4) by (nonlinear_arith)
                requires nb == (if t < nblk { (nblk - 1 - t) / (nt as int) + 1 } else { 0 }), nt >= 1;
        }
        let task = ScanTask {
            cols: c, smap: smap.clone(), cmap: cmap.clone(), omap: omap.clone(), oix: oix.clone(), orow: orow.clone(), userow, search, t, nt, nblk,
            bufs: bufs_new(), acc: acc_zero(), cnt: filled(4 * nb, 0usize), sum: filled(4 * nb, 0i128), abs: filled(4 * nb, 0i128),
            sv: Ghost(sv), ps: Ghost(ps),
        };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies scan_out_ok(#[trigger] outs0[u], sv, ps, u, nt as int, nblk as int, n as int) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    // a group's overflow anywhere, then a failed search
    let mut failed = false;
    let mut u: usize = 0;
    while u < nt
        invariant
            u <= nt, outs@.len() == nt, outs@ == outs0, n as int == n_l(sv),
            forall|v: int| 0 <= v < nt ==> scan_out_ok(#[trigger] outs0[v], sv, ps, v, nt as int, nblk as int, n as int),
            !failed ==> forall|v: int| 0 <= v < u ==> !(#[trigger] outs0[v]).fail && outs0[v].over is None,
        decreases nt - u,
    {
        match outs[u].over {
            Some(h) => {
                proof {
                    assert(scan_out_ok(outs0[u as int], sv, ps, u as int, nt as int, nblk as int, n as int));
                    let (lo, x) = choose|lo: int, x: int| 0 <= lo <= x <= n && lsum(sv, ps, h as int, 2, lo, x) > i128_max();
                    lemma_abs_part(sv, ps, h as int, lo, x, n as int);
                }
                return Ok(Some(Totals::Over(h)));
            },
            None => {},
        }
        if outs[u].fail {
            failed = true;
        }
        u = u + 1;
    }
    if failed {
        return Ok(None);
    }
    // the blocks in row order: block b is entry b / nt of task b % nt
    let mut total = acc_zero();
    proof { lemma_acc_empty(total, sv, ps, 0); }
    let mut b: usize = 0;
    while b < nblk
        invariant
            b <= nblk, outs@ == outs0, outs0.len() == nt, 1 <= nt, n as int == n_l(sv), nblk as int * BLK < n + BLK,
            n <= nblk as int * BLK, nblk <= n,
            forall|v: int| 0 <= v < nt ==> scan_out_ok(#[trigger] outs0[v], sv, ps, v, nt as int, nblk as int, n as int),
            forall|v: int| 0 <= v < nt ==> !(#[trigger] outs0[v]).fail && outs0[v].over is None,
            acc_ok(total, sv, ps, 0, if b * BLK < n { b * BLK } else { n as int }),
        decreases nblk - b,
    {
        let tt = b % nt;
        let i = b / nt;
        let o = &outs[tt];
        proof {
            assert(b == tt + i * nt) by (nonlinear_arith) requires tt as int == (b as int) % (nt as int), i as int == (b as int) / (nt as int), nt >= 1;
            assert(i < nblocks(tt as int, nt as int, nblk as int)) by (nonlinear_arith)
                requires b == tt + i * nt, b < nblk, tt < nt, nt >= 1, 0 <= tt, 0 <= i;
            assert(scan_out_ok(outs0[tt as int], sv, ps, tt as int, nt as int, nblk as int, n as int));
            assert(blk_ok(o.cnt@, o.sum@, o.abs@, i as int, tt as int, nt as int, sv, ps, n as int));
            assert(4 * i + 4 <= o.cnt@.len()) by (nonlinear_arith)
                requires i < nblocks(tt as int, nt as int, nblk as int), o.cnt@.len() == 4 * nblocks(tt as int, nt as int, nblk as int);
            assert(b * BLK < n) by (nonlinear_arith) requires b < nblk, nblk as int * BLK < n + BLK, b >= 0;
        }
        let ghost lo = b * BLK;
        let ghost hi = if (b + 1) * BLK < n { (b + 1) * BLK } else { n as int };
        match merge_block(&mut total, &o.cnt, &o.sum, &o.abs, 4 * i, Ghost(sv), Ghost(ps), Ghost(lo as int), Ghost(hi)) {
            Some(g) => {
                proof { lemma_abs_part(sv, ps, g as int, 0, hi, n as int); }
                return Ok(Some(Totals::Over(g)));
            },
            None => {},
        }
        b = b + 1;
    }
    proof {
        assert(!(nblk * BLK < n));
    }
    Ok(Some(Totals::Sums(total)))
}

/// The scan's candidates (rows in the window with a non-zero supplier tag) estimated from about 1024 rows taken at
/// equal distances, and whether the order keys of neighbouring rows are close (lineitem clustered by order, so that
/// the orders rows that the candidates need come in order). They only choose how the scan finds the order tags.
pub fn est_cands(c: &ScanCols, smap: &TagMap, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (usize, bool))
    requires line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)),
{
    let n = c.nl;
    if n < 2 || n >= usize::MAX / 2 {
        return (0, false);
    }
    let step: usize = if n / 1024 > 1 { n / 1024 } else { 1 };
    let mut cnt: usize = 0;
    let mut close: usize = 0;
    let mut pairs: usize = 0;
    let mut i: usize = 0;
    while i < n - 1
        invariant line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), n == c.nl, 2 <= n < usize::MAX / 2, 1 <= step <= n,
            i <= n - 1, cnt <= i, close <= pairs, pairs <= i,
        decreases n - i,
    {
        let d = c.lship[i];
        if d >= 9131 && d <= 9861 && tm_get(smap, c.lsupp[i], Ghost(sg(sv, ps))) != 0 {
            cnt = cnt + 1;
        }
        let k0 = c.lokey[i];
        let k1 = c.lokey[i + 1];
        if k1 >= k0 && (k1 as i128) - (k0 as i128) <= 32 {
            close = close + 1;
        }
        pairs = pairs + 1;
        i = if n - 1 - i > step { i + step } else { n - 1 };
    }
    proof {
        assert((cnt as int) * (step as int) <= u128::MAX as int) by (nonlinear_arith)
            requires cnt <= usize::MAX, step <= usize::MAX, usize::MAX <= u64::MAX;
    }
    let p = (cnt as u128) * (step as u128);
    let est = if p > usize::MAX as u128 { usize::MAX } else { p as usize };
    (est, close >= pairs / 4)
}

// ------------------------------------------------------------------------------------------------ the general path

/// The columns of the general path: the scan's, the supplier and customer keys and nation keys.
#[derive(Clone, Copy)]
pub struct GenCols {
    pub cols: ScanCols,
    pub skey: &'static [i64],
    pub snat: &'static [i64],
    pub ckey: &'static [i64],
    pub cnat: &'static [i64],
}

pub open spec fn gen_cols_ok(g: GenCols, sv: StoresView) -> bool {
    &&& line_cols_ok(g.cols, sv)
    &&& g.skey@ == sk(sv) && g.snat@ == sn(sv) && g.ckey@ == ck(sv) && g.cnat@ == cn(sv)
    &&& keys_unique(sk(sv)) && keys_unique(ck(sv))
}

/// The row of key `k` in a key column (its length when there is none), by a linear search.
pub fn find_key(keys: &'static [i64], n: usize, k: i64) -> (r: usize)
    requires keys@.len() == n,
    ensures r <= n, r < n ==> keys@[r as int] == k, r == n ==> !has_key(keys@, k),
{
    let mut j: usize = 0;
    while j < n
        invariant keys@.len() == n, j <= n, forall|q: int| 0 <= q < j ==> keys@[q] != k,
        decreases n - j,
    {
        if keys[j] == k {
            return j;
        }
        j = j + 1;
    }
    n
}

/// Lineitem row `i`: whether it qualifies, and its group (every key looked up by search).
fn line_group_general(g: &GenCols, nation: &NationCols, ntag: &Vec<u8>, i: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (bool, usize))
    requires gen_cols_ok(*g, sv), nation_cols_ok(*nation, sv), ntags_ok(ntag@, sv, ps), i < g.cols.nl,
    ensures r.0 == line_qual(sv, ps, i as int), r.0 ==> r.1 < 4 && r.1 as int == line_grp(sv, ps, i as int),
{
    let ghost l = i as int;
    let c = g.cols;
    let s = find_key(g.skey, c.ns, c.lsupp[i]);
    if s == c.ns {
        return (false, 0);
    }
    proof {
        lemma_key_row(sk(sv), lsk(sv)[l]);
        assert(l_supp(sv, l) == s);
    }
    let st = nat_tag_of(nation, ntag, g.snat[s], Ghost(sv), Ghost(ps));
    let j = find_key(c.okey, c.no, c.lokey[i]);
    if j == c.no {
        return (false, 0);
    }
    proof {
        lemma_key_row(ok(sv), lok(sv)[l]);
        assert(has_key(ok(sv), lok(sv)[l]));
        assert(l_ord(sv, l) == j);
    }
    let cr = find_key(g.ckey, c.nc, c.ocust[j]);
    if cr == c.nc {
        return (false, 0);
    }
    proof {
        lemma_key_row(ck(sv), oc(sv)[j as int]);
        assert(l_cust(sv, l) == cr);
    }
    let ct = nat_tag_of(nation, ntag, g.cnat[cr], Ghost(sv), Ghost(ps));
    let d = c.lship[i];
    let q = d >= 9131 && d <= 9861 && ((st % 2 == 1 && ct >= 2) || (st >= 2 && ct % 2 == 1));
    let base: usize = if st % 2 == 1 && ct >= 2 { 0 } else { 2 };
    (q, base + if d >= 9496 { 1usize } else { 0usize })
}

/// The scan of all lineitem rows, serial, with general key lookups.
pub fn general_pass(g: &GenCols, nation: &NationCols, ntag: &Vec<u8>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Totals)
    requires gen_cols_ok(*g, sv), nation_cols_ok(*nation, sv), ntags_ok(ntag@, sv, ps),
    ensures totals_ok(r, sv, ps),
{
    let c = g.cols;
    let mut acc = acc_zero();
    proof { lemma_acc_empty(acc, sv, ps, 0); }
    let mut i: usize = 0;
    while i < c.nl
        invariant
            gen_cols_ok(*g, sv), nation_cols_ok(*nation, sv), ntags_ok(ntag@, sv, ps), c == g.cols,
            i <= c.nl, acc_ok(acc, sv, ps, 0, i as int),
        decreases c.nl - i,
    {
        let (q, grp) = line_group_general(g, nation, ntag, i, Ghost(sv), Ghost(ps));
        match acc_add(&mut acc, &c, q, grp, i, Ghost(sv), Ghost(ps), Ghost(0)) {
            Some(h) => {
                proof { lemma_abs_part(sv, ps, h as int, 0, i + 1, n_l(sv)); }
                return Totals::Over(h);
            },
            None => {},
        }
        i = i + 1;
    }
    Totals::Sums(acc)
}

} // verus!
