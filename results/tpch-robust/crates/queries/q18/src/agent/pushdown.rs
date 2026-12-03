//! The top-100 pushed below the subquery by a price cutoff. Every qualifying order priced below a cutoff `cut`
//! sorts after every order priced at least `cut` (`o_totalprice DESC` is the first ORDER BY key), so when at least
//! 100 qualifying orders are priced at least `cut`, the top-100 of those is the answer's selection and no other
//! order's quantity sum is needed (`lemma_cut_answer`). One round:
//! 1. `choose_cut`: a cutoff estimated from a strided sample of `o_totalprice` so that about `target` rows are
//!    priced at least it (only speed depends on the estimate, never the answer);
//! 2. `SelTask`: parallel scan of `o_totalprice`, the rows priced at least `cut` (ascending, per row range);
//! 3. their order keys in a key directory and a bit filter (`common::keydir`; keys unique by the primary key);
//! 4. `SumTask`: parallel scan of `l_orderkey`: per row range, the quantity sum and presence of every directory
//!    key (`ksum`, `kcount`), merged over the ranges into the keys' sums over all lineitem rows;
//! 5. the rows whose key qualifies are offered to a top-100 selection.
//! The round succeeds when it selected 100 orders (or the cutoff admitted every row). Otherwise a second round
//! uses a cutoff sized from the observed share of qualifying rows, within `PUSH_MAX` rows (its collecting tasks
//! are sized by a counting pass); it runs only when the first round found some qualifying row (none among `m`
//! rows makes 100 among `64 m` unlikely, e.g. when prices fall with quantity) and a sample of `l_orderkey` is not mostly ascending
//! (`mostly_ascending`), since the caller's run scans are cheaper than a large second round on ordered data.
//! When no round succeeds the caller computes the whole subquery. No row order, key layout or value set is
//! assumed for the answer: the samples only steer the plan, and the work is sequential column scans.
use vstd::prelude::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::subquery::*;
use crate::agent::groups::*;
use crate::agent::answer::row_cmp;
use crate::agent::common::keysum::*;
use crate::agent::common::keydir::*;
use crate::agent::topk::*;
use crate::agent::cands::*;
use crate::agent::aggjoin::{ranges_cover, start_of, lemma_ranges_order, lemma_ranges_find};
use crate::agent::split::*;
use crate::agent::probe::build_dir;

verus! {

/// Rows aimed at by the first round's cutoff.
pub const PUSH_TARGET: usize = 4096;
/// Most rows a round's cutoff may admit.
pub const PUSH_MAX: usize = 262144;
/// Most per-task sum entries of one round, all lineitem tasks together (bounds the zeroed per-task arrays).
pub const SUM_BUDGET: usize = 2097152;
/// Most sampled prices.
pub const SAMPLE_MAX: usize = 32768;

// ------------------------------------------------------------------------------------------------ cutoff

/// A price cutoff that about `target` of the `n` prices reach: the `r`-th largest of a strided sample of `s`
/// prices with `r / s` about `target / n` (at most 64 kept). `i128::MIN` (every row) when `n <= target`.
pub fn choose_cut(price: &'static [i128], n: usize, target: usize) -> (cut: i128)
    requires n <= price@.len(), 1 <= target <= PUSH_MAX,
{
    if n <= target {
        return i128::MIN;
    }
    let per = n / target;
    let s0: usize = if per >= SAMPLE_MAX / 64 { SAMPLE_MAX } else { 64 * per };
    let s: usize = if s0 > n { n } else { s0 };
    if s == 0 {
        return i128::MIN;
    }
    assert((target as u128) * (s as u128) <= 262144u128 * 32768u128) by (nonlinear_arith)
        requires target <= 262144, s <= 32768;
    let r0 = ((target as u128) * (s as u128) / (n as u128)) as usize;
    let r: usize = if r0 < 1 { 1 } else if r0 > 64 { 64 } else { r0 };
    let stride = n / s;
    if stride == 0 {
        return i128::MIN;
    }
    // the r largest sampled prices, descending (MIN fills the unused places)
    let mut best: Vec<i128> = vec![i128::MIN; r];
    let mut pos: usize = 0;
    while pos < n
        invariant pos <= n, stride >= 1, n <= price@.len(), best@.len() == r, 1 <= r <= 64,
        decreases n - pos,
    {
        let v = price[pos];
        if v > best[r - 1] {
            let mut q: usize = r - 1;
            while q > 0 && best[q - 1] < v
                invariant q < r, best@.len() == r,
                decreases q,
            {
                let y = best[q - 1];
                best[q] = y;
                q = q - 1;
            }
            best[q] = v;
        }
        pos = if n - pos <= stride { n } else { pos + stride };
    }
    best[r - 1]
}

/// Whether at most 1/16 of about 4096 sampled adjacent pairs of `keys` descend (the column is mostly in ascending
/// runs, so the run scans of the full subquery are cheap). A plan choice only: no answer depends on it.
pub fn mostly_ascending(keys: &'static [i64]) -> bool {
    let n = keys.len();
    if n < 2 {
        return true;
    }
    let step0 = (n - 1) / 4096;
    let step = if step0 < 1 { 1 } else { step0 };
    let mut pos: usize = 0;
    let mut pairs: usize = 0;
    let mut desc: usize = 0;
    while pos < n - 1
        invariant n == keys@.len(), n >= 2, step >= 1, desc <= pairs, pairs <= pos,
        decreases n - pos,
    {
        if keys[pos] > keys[pos + 1] {
            desc = desc + 1;
        }
        pairs = pairs + 1;
        pos = if n - pos <= step { n } else { pos + step };
    }
    desc <= pairs / 16
}

// ------------------------------------------------------------------------------------------------ the cut rows

/// Some entry of `rows[0..cnt]` is `x`.
pub open spec fn row_in(rows: Seq<usize>, cnt: int, x: int) -> bool {
    exists|u: int| 0 <= u < cnt && rows[u] == x
}

/// `rows[0..cnt]` are, strictly ascending, exactly the rows of `lo..hi` priced at least `cut`.
pub open spec fn cut_rows(price: Seq<i128>, cut: i128, rows: Seq<usize>, cnt: int, lo: int, hi: int) -> bool {
    &&& 0 <= cnt <= rows.len()
    &&& forall|u: int| 0 <= u < cnt ==> lo <= #[trigger] rows[u] < hi && price[rows[u] as int] >= cut
    &&& forall|u: int, w: int| 0 <= u < w < cnt ==> #[trigger] rows[u] < #[trigger] rows[w]
    &&& forall|x: int| lo <= x < hi && #[trigger] price[x] >= cut ==> row_in(rows, cnt, x)
}

/// Count the rows of `lo..hi` priced at least `cut` (sizes the collecting tasks' buffers; no claim is needed:
/// a collecting task whose buffer is short reports it).
pub struct CountTask {
    pub price: &'static [i128],
    pub lo: usize,
    pub hi: usize,
    pub cut: i128,
}

impl WorkerTask for CountTask {
    type Output = usize;

    open spec fn pre(&self) -> bool { self.lo <= self.hi <= self.price@.len() }

    open spec fn post(&self, c: usize) -> bool { true }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (c: usize) {
        let mut c: usize = 0;
        let mut a = self.lo;
        while a < self.hi
            invariant self.lo <= a <= self.hi, self.hi <= self.price@.len(), c <= a - self.lo,
            decreases self.hi - a,
        {
            if self.price[a] >= self.cut {
                c = c + 1;
            }
            a = a + 1;
        }
        c
    }
}

/// Collect the rows of `lo..hi` priced at least `cut` into `buf` (its length is the capacity).
pub struct SelTask {
    pub price: &'static [i128],
    pub lo: usize,
    pub hi: usize,
    pub cut: i128,
    pub buf: Vec<usize>,
}

/// The collected rows `buf[0..cnt]`; `full`: the capacity did not suffice (nothing is claimed then).
pub struct SelOut {
    pub buf: Vec<usize>,
    pub cnt: usize,
    pub full: bool,
}

impl WorkerTask for SelTask {
    type Output = SelOut;

    open spec fn pre(&self) -> bool { self.lo <= self.hi <= self.price@.len() }

    open spec fn post(&self, o: SelOut) -> bool {
        !o.full ==> cut_rows(self.price@, self.cut, o.buf@, o.cnt as int, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: SelOut) {
        let price = self.price;
        let (lo, hi, cut) = (self.lo, self.hi, self.cut);
        let mut buf = self.buf;
        let cap = buf.len();
        let mut cnt: usize = 0;
        let mut a = lo;
        while a < hi
            invariant
                lo <= a <= hi, hi <= price@.len(), price@ == self.price@, lo == self.lo, hi == self.hi, cut == self.cut,
                buf@.len() == cap, cut_rows(price@, cut, buf@, cnt as int, lo as int, a as int),
                forall|u: int| 0 <= u < cnt ==> (#[trigger] buf@[u]) < a,
            decreases hi - a,
        {
            if price[a] >= cut {
                if cnt == cap {
                    return SelOut { buf, cnt, full: true };
                }
                let ghost b0 = buf@;
                buf[cnt] = a;
                proof {
                    assert forall|x: int| lo <= x < a + 1 && #[trigger] price@[x] >= cut implies row_in(buf@, cnt + 1, x) by {
                        if x < a {
                            assert(row_in(b0, cnt as int, x));
                            let u = choose|u: int| 0 <= u < cnt && b0[u] == x;
                            assert(buf@[u] == x);
                        } else {
                            assert(buf@[cnt as int] == x);
                        }
                    }
                    assert forall|u: int, w: int| 0 <= u < w < cnt + 1 implies #[trigger] buf@[u] < #[trigger] buf@[w] by {
                        assert(buf@[u] == b0[u]);
                        if w < cnt { assert(buf@[w] == b0[w]); }
                    }
                }
                cnt = cnt + 1;
            } else {
                proof {
                    assert forall|x: int| lo <= x < a + 1 && #[trigger] price@[x] >= cut implies row_in(buf@, cnt as int, x) by {
                        if x < a { assert(row_in(buf@, cnt as int, x)); }
                    }
                }
            }
            a = a + 1;
        }
        SelOut { buf, cnt, full: false }
    }
}

// ------------------------------------------------------------------------------------------------ the keys' sums

/// After lineitem rows `lo..a`: entry `e`'s sum and presence over those rows.
pub open spec fn sums_ok(lk_: Seq<i64>, lq_: Seq<i128>, tk: Seq<i64>, m: int, sums: Seq<i128>, seen: Seq<bool>, lo: int, a: int) -> bool {
    &&& sums.len() == m && seen.len() == m
    &&& forall|e: int| 0 <= e < m ==> #[trigger] sums[e] as int == ksum(lk_, lq_, tk[e], lo, a)
    &&& forall|e: int| 0 <= e < m ==> #[trigger] seen[e] == (kcount(lk_, tk[e], lo, a) > 0)
}

/// The directory entries are pairwise different keys.
pub open spec fn distinct_keys(tk: Seq<i64>, m: int) -> bool {
    forall|a: int, b: int| 0 <= a < m && 0 <= b < m && a != b ==> tk[a] != tk[b]
}

/// Every lineitem quantity is a `numeric(15,2)` coefficient.
pub open spec fn qty_ok(lq_: Seq<i128>) -> bool {
    forall|i: int| 0 <= i < lq_.len() ==> num15(#[trigger] lq_[i])
}

/// A sum over at most `usize::MAX` rows of `numeric(15,2)` coefficients fits `i128` with room.
pub proof fn lemma_sum_fits(lk_: Seq<i64>, lq_: Seq<i128>, k: i64, lo: int, hi: int)
    requires qty_ok(lq_), 0 <= lo <= hi <= lq_.len(), hi - lo <= usize::MAX,
    ensures i128::MIN / 2 < ksum(lk_, lq_, k, lo, hi) < i128::MAX / 2,
{
    let b: int = 1_000_000_000_000_000;
    assert forall|j: int| lo <= j < hi implies -b <= #[trigger] lq_[j] <= b by { assert(num15(lq_[j])); }
    lemma_k_bound(lk_, lq_, k, lo, hi, b);
    let c = kcount(lk_, k, lo, hi) as int;
    assert(c * b <= 0x1_0000_0000_0000_0000 * b) by (nonlinear_arith) requires 0 <= c <= 0x1_0000_0000_0000_0000, b >= 0;
}

/// Sum the quantities of the directory's keys over lineitem rows `lo..hi`.
pub struct SumTask {
    pub lkey: &'static [i64],
    pub lqty: &'static [i128],
    pub lo: usize,
    pub hi: usize,
    pub tk: Vec<i64>,
    pub m: usize,
    pub dir: KeyDir,
    pub filter: KeyFilter,
    pub sums: Vec<i128>,
    pub seen: Vec<bool>,
}

pub struct SumOut {
    pub sums: Vec<i128>,
    pub seen: Vec<bool>,
}

pub open spec fn sum_pre(t: SumTask) -> bool {
    &&& t.lo <= t.hi <= t.lkey@.len() && t.lqty@.len() == t.lkey@.len() && qty_ok(t.lqty@)
    &&& t.m <= t.tk@.len() && distinct_keys(t.tk@, t.m as int)
    &&& dir_ok(t.dir, t.tk@, t.m as int) && filter_ok(t.filter, t.tk@, t.m as int)
    &&& t.sums@.len() == t.m && t.seen@.len() == t.m
    &&& forall|e: int| 0 <= e < t.m ==> #[trigger] t.sums@[e] == 0
    &&& forall|e: int| 0 <= e < t.m ==> #[trigger] t.seen@[e] == false
}

impl WorkerTask for SumTask {
    type Output = SumOut;

    open spec fn pre(&self) -> bool { sum_pre(*self) }

    open spec fn post(&self, o: SumOut) -> bool {
        sums_ok(self.lkey@, self.lqty@, self.tk@, self.m as int, o.sums@, o.seen@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: SumOut) {
        proof {
            assert(sum_pre(self));
            assert forall|e: int| 0 <= e < self.m implies #[trigger] self.sums@[e] as int == ksum(self.lkey@, self.lqty@, self.tk@[e], self.lo as int, self.lo as int)
                && self.seen@[e] == (kcount(self.lkey@, self.tk@[e], self.lo as int, self.lo as int) > 0) by {
                assert(self.sums@[e] == 0);
                assert(self.seen@[e] == false);
                lemma_k_empty(self.lkey@, self.lqty@, self.tk@[e], self.lo as int);
            }
        }
        let lkey = self.lkey;
        let lqty = self.lqty;
        let (lo, hi, m) = (self.lo, self.hi, self.m);
        let tk = self.tk;
        let dir = self.dir;
        let filter = self.filter;
        let mut sums = self.sums;
        let mut seen = self.seen;
        let mut a = lo;
        while a < hi
            invariant
                lo <= a <= hi, hi <= lkey@.len(), lqty@.len() == lkey@.len(), qty_ok(lqty@),
                lkey@ == self.lkey@, lqty@ == self.lqty@, lo == self.lo, hi == self.hi, m == self.m, tk@ == self.tk@,
                m <= tk@.len(), distinct_keys(tk@, m as int), dir_ok(dir, tk@, m as int), filter_ok(filter, tk@, m as int),
                sums_ok(lkey@, lqty@, tk@, m as int, sums@, seen@, lo as int, a as int),
            decreases hi - a,
        {
            let k = lkey[a];
            let e = if filter.may_hold(Ghost(tk@), Ghost(m as int), k) { dir.lookup(&tk, m, k) } else { m };
            proof {
                lemma_last_key(tk@, k, m as int);
                assert forall|g: int| 0 <= g < m && g != e implies #[trigger] tk@[g] != k by {
                    if tk@[g] == k {
                        lemma_last_key_unique(tk@, g, m as int);
                    }
                }
            }
            let ghost s0 = sums@;
            let ghost h0 = seen@;
            if e < m {
                proof {
                    lemma_k_step(lkey@, lqty@, k, lo as int, a as int);
                    lemma_sum_fits(lkey@, lqty@, k, lo as int, a + 1);
                    assert(tk@[e as int] == k);
                }
                let v = sums[e] + lqty[a];
                sums[e] = v;
                seen[e] = true;
            }
            proof {
                assert forall|g: int| 0 <= g < m implies #[trigger] sums@[g] as int == ksum(lkey@, lqty@, tk@[g], lo as int, a + 1)
                    && seen@[g] == (kcount(lkey@, tk@[g], lo as int, a + 1) > 0) by {
                    lemma_k_step(lkey@, lqty@, tk@[g], lo as int, a as int);
                    if g != e as int {
                        assert(sums@[g] == s0[g] && seen@[g] == h0[g]);
                    }
                }
            }
            a = a + 1;
        }
        SumOut { sums, seen }
    }
}

// ------------------------------------------------------------------------------------------------ the answer

/// `cs` lists, once each, the candidates of the qualifying orders rows priced at least `cut`.
pub open spec fn cut_block(cs: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, cut: i128) -> bool {
    &&& forall|u: int| 0 <= u < cs.len() ==> cand_ok(#[trigger] cs[u], sv, ps) && cs[u].price >= cut
    &&& forall|u: int, w: int| 0 <= u < w < cs.len() ==> #[trigger] cs[u].o != #[trigger] cs[w].o
    &&& forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && otp(sv)[j] >= cut ==>
            exists|u: int| 0 <= u < cs.len() && cs[u].o == j
}

/// The candidate of orders row `j`.
pub open spec fn cand_at(sv: StoresView, j: int) -> Cand {
    Cand { o: j as usize, sum: order_sum(sv, j) as i128, price: otp(sv)[j], date: od(sv)[j] }
}

/// The candidates of the qualifying orders rows `0..n` priced below `cut`, ascending.
pub open spec fn below(sv: StoresView, ps: Seq<Literal>, cut: i128, n: int) -> Seq<Cand>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if ord_ok(sv, ps, n - 1) && otp(sv)[n - 1] < cut {
        below(sv, ps, cut, n - 1).push(cand_at(sv, n - 1))
    } else {
        below(sv, ps, cut, n - 1)
    }
}

/// `below` lists, once each, the candidates of the qualifying rows `0..n` priced below `cut`.
proof fn lemma_below(sv: StoresView, ps: Seq<Literal>, cut: i128, n: int)
    requires cols_facts(sv), small(sv), n_o(sv) <= usize::MAX, 0 <= n <= n_o(sv),
    ensures ({
        let r = below(sv, ps, cut, n);
        &&& forall|u: int| 0 <= u < r.len() ==> cand_ok(#[trigger] r[u], sv, ps) && r[u].price < cut && (r[u].o as int) < n
        &&& forall|u: int, w: int| 0 <= u < w < r.len() ==> #[trigger] r[u].o < #[trigger] r[w].o
        &&& forall|j: int| 0 <= j < n && #[trigger] ord_ok(sv, ps, j) && otp(sv)[j] < cut ==>
                exists|u: int| 0 <= u < r.len() && r[u].o == j
    }),
    decreases n,
{
    if n > 0 {
        lemma_below(sv, ps, cut, n - 1);
        let r0 = below(sv, ps, cut, n - 1);
        let r = below(sv, ps, cut, n);
        if ord_ok(sv, ps, n - 1) && otp(sv)[n - 1] < cut {
            let x = cand_at(sv, n - 1);
            assert(n_l(sv) <= usize::MAX);
            assert(qty_ok(lq(sv)));
            lemma_sum_fits(lk(sv), lq(sv), ok(sv)[n - 1], 0, n_l(sv));
            assert(cand_ok(x, sv, ps));
            assert(r == r0.push(x));
            assert forall|u: int| 0 <= u < r.len() implies cand_ok(#[trigger] r[u], sv, ps) && r[u].price < cut && (r[u].o as int) < n by {
                if u < r0.len() { assert(r[u] == r0[u]); }
            }
            assert forall|u: int, w: int| 0 <= u < w < r.len() implies #[trigger] r[u].o < #[trigger] r[w].o by {
                assert(r[u] == r0[u]);
                if w < r0.len() { assert(r[w] == r0[w]); }
            }
            assert forall|j: int| 0 <= j < n && #[trigger] ord_ok(sv, ps, j) && otp(sv)[j] < cut implies
                exists|u: int| 0 <= u < r.len() && r[u].o == j by {
                if j < n - 1 {
                    let u = choose|u: int| 0 <= u < r0.len() && r0[u].o == j;
                    assert(r[u] == r0[u]);
                } else {
                    assert(r[r0.len() as int].o == j);
                }
            }
        }
    }
}

/// The top-100 of the candidates priced at least `cut` is a top-100 of all candidates when it holds 100 of them,
/// or when every row is priced at least `cut`: all candidates are those and the ones priced below `cut`, which
/// sort after every selected one.
pub proof fn lemma_cut_answer(cs: Seq<Cand>, sel: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, cut: i128)
    requires
        cols_facts(sv), small(sv), n_o(sv) <= usize::MAX,
        cut_block(cs, sv, ps, cut), topk_of(cs, sel), sel.len() == TOPK || cut == i128::MIN,
    ensures blocks_ok(cs + below(sv, ps, cut, n_o(sv)), sv, ps), topk_of(cs + below(sv, ps, cut, n_o(sv)), sel),
{
    let r = below(sv, ps, cut, n_o(sv));
    let all = cs + r;
    lemma_below(sv, ps, cut, n_o(sv));
    if cut == i128::MIN {
        assert(r.len() == 0) by {
            if r.len() > 0 { assert(r[0].price < cut); }
        }
        assert(all =~= cs);
    }
    assert forall|u: int| 0 <= u < all.len() implies cand_ok(#[trigger] all[u], sv, ps) by {
        if u < cs.len() { assert(all[u] == cs[u]); } else { assert(all[u] == r[u - cs.len()]); }
    }
    assert forall|u: int, w: int| 0 <= u < w < all.len() implies #[trigger] all[u].o != #[trigger] all[w].o by {
        if w < cs.len() {
            assert(all[u] == cs[u] && all[w] == cs[w]);
        } else if u >= cs.len() {
            assert(all[u] == r[u - cs.len()] && all[w] == r[w - cs.len()]);
        } else {
            assert(all[u] == cs[u] && all[w] == r[w - cs.len()]);
            assert(cs[u].price >= cut && r[w - cs.len()].price < cut);
            assert(cand_ok(cs[u], sv, ps) && cand_ok(r[w - cs.len()], sv, ps));
        }
    }
    assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) implies exists|u: int| 0 <= u < all.len() && all[u].o == j by {
        if otp(sv)[j] >= cut {
            let u = choose|u: int| 0 <= u < cs.len() && cs[u].o == j;
            assert(all[u] == cs[u]);
        } else {
            let u = choose|u: int| 0 <= u < r.len() && r[u].o == j;
            assert(all[cs.len() + u] == r[u]);
        }
    }
    // the selection
    assert(cs.len() >= sel.len());
    if cut != i128::MIN {
        assert(cs.len() >= TOPK);
        assert(sel.len() == kmin(all.len() as int));
        assert forall|a: int| 0 <= a < sel.len() implies all.contains(#[trigger] sel[a]) by {
            assert(cs.contains(sel[a]));
            let u = choose|u: int| 0 <= u < cs.len() && cs[u] == sel[a];
            assert(all[u] == cs[u]);
        }
        assert(all.len() <= TOPK ==> forall|x: Cand| #[trigger] all.contains(x) ==> sel.contains(x)) by {
            if all.len() <= TOPK {
                assert(r.len() == 0);
                assert(all =~= cs);
            }
        }
        assert forall|x: Cand, a: int| all.contains(x) && !sel.contains(x) && 0 <= a < sel.len() implies #[trigger] ccmp(sel[a], x) <= 0 by {
            let u = choose|u: int| 0 <= u < all.len() && all[u] == x;
            if u < cs.len() {
                assert(all[u] == cs[u]);
                assert(cs.contains(x));
            } else {
                assert(all[u] == r[u - cs.len()]);
                assert(x.price < cut);
                assert(cs.contains(sel[a]));
                let w = choose|w: int| 0 <= w < cs.len() && cs[w] == sel[a];
                assert(sel[a].price >= cut);
                assert(row_cmp(sel[a].price as int, sel[a].date as int, x.price as int, x.date as int) == -1);
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------ one round

/// The outcome of a round: the selection with its candidates, or the rows the cutoff admitted and how many of them
/// qualified (`Short`), or too many rows (`Over`).
pub enum Round {
    Done(Vec<Cand>, Ghost<Seq<Cand>>),
    Short(usize, usize),
    Over,
}

/// `trows` are, strictly ascending, exactly the rows priced at least `cut`, and `tk` their keys.
pub open spec fn cut_set(price: Seq<i128>, keys: Seq<i64>, cut: i128, trows: Seq<usize>, tk: Seq<i64>) -> bool {
    &&& tk.len() == trows.len() && price.len() == keys.len()
    &&& forall|e: int| 0 <= e < trows.len() ==> (#[trigger] trows[e] as int) < price.len() && price[trows[e] as int] >= cut
            && tk[e] == keys[trows[e] as int]
    &&& forall|e: int, f: int| 0 <= e < f < trows.len() ==> #[trigger] trows[e] < #[trigger] trows[f]
    &&& forall|x: int| 0 <= x < price.len() && #[trigger] price[x] >= cut ==> row_in(trows, trows.len() as int, x)
}

/// The rows priced at least `cut` with their keys (parallel scan, `cap` rows per task), or `None` when a task's
/// room or `PUSH_MAX` rows did not suffice.
pub fn select_rows(oprice: &'static [i128], okey: &'static [i64], cut: i128, cap: usize, exact: bool, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<Option<(Vec<usize>, Vec<i64>)>, WorkerFailure>)
    requires 1 <= workers <= MAX_WORKERS, oprice@.len() == okey@.len(),
    ensures r matches Ok(Some(p)) ==> cut_set(oprice@, okey@, cut, p.0@, p.1@),
{
    let no = oprice.len();
    let nto = task_count(no, workers, MIN_SCAN_ROWS);
    let oranges = split_ranges(no, nto);
    let ghost ors = ranges_view(oranges@);
    // room per task: `cap`, or (`exact`) the task's count, from a counting pass
    let mut caps: Vec<usize> = Vec::with_capacity(nto);
    if exact {
        let mut ctasks: Vec<CountTask> = Vec::new();
        let mut t: usize = 0;
        while t < nto
            invariant
                t <= nto, nto == oranges@.len(), nto <= MAX_WORKERS, ranges_cover(ors, no as int), ors == ranges_view(oranges@),
                no == oprice@.len(), ctasks@.len() == t, forall|u: int| 0 <= u < t ==> (#[trigger] ctasks@[u]).pre(),
            decreases nto - t,
        {
            let (lo, hi) = oranges[t];
            proof { lemma_range_bounds(ors, no as int, t as int); }
            ctasks.push(CountTask { price: oprice, lo, hi, cut });
            t = t + 1;
        }
        let counts = run_tasks(ctasks, dispatch)?;
        let mut total: usize = 0;
        let mut t: usize = 0;
        while t < nto
            invariant t <= nto, counts@.len() == nto, caps@.len() == t, total <= PUSH_MAX,
            decreases nto - t,
        {
            if counts[t] > PUSH_MAX - total {
                return Ok(None);
            }
            total = total + counts[t];
            caps.push(counts[t]);
            t = t + 1;
        }
    } else {
        let mut t: usize = 0;
        while t < nto
            invariant t <= nto, caps@.len() == t,
            decreases nto - t,
        {
            caps.push(cap);
            t = t + 1;
        }
    }
    let mut stasks: Vec<SelTask> = Vec::new();
    let mut t: usize = 0;
    while t < nto
        invariant
            t <= nto, nto == oranges@.len(), nto <= MAX_WORKERS, ranges_cover(ors, no as int), ors == ranges_view(oranges@),
            no == oprice@.len(), stasks@.len() == t, caps@.len() == nto,
            forall|u: int| 0 <= u < t ==> (#[trigger] stasks@[u]).pre() && stasks@[u].lo as int == ors[u].0
                && stasks@[u].hi as int == ors[u].1 && stasks@[u].price == oprice && stasks@[u].cut == cut,
        decreases nto - t,
    {
        let (lo, hi) = oranges[t];
        proof { lemma_range_bounds(ors, no as int, t as int); }
        stasks.push(SelTask { price: oprice, lo, hi, cut, buf: vec![0usize; caps[t]] });
        t = t + 1;
    }
    let ghost sspecs = stasks@;
    let souts = run_tasks(stasks, dispatch)?;
    // gather them in row order
    let mut total: usize = 0;
    let mut t: usize = 0;
    while t < nto
        invariant t <= nto, souts@.len() == nto, total <= PUSH_MAX, forall|u: int| 0 <= u < t ==> !(#[trigger] souts@[u]).full,
        decreases nto - t,
    {
        if souts[t].full || souts[t].cnt > PUSH_MAX - total {
            return Ok(None);
        }
        total = total + souts[t].cnt;
        t = t + 1;
    }
    let mut trows: Vec<usize> = Vec::with_capacity(total);
    let mut tk: Vec<i64> = Vec::with_capacity(total);
    let mut t: usize = 0;
    while t < nto
        invariant
            t <= nto, souts@.len() == nto, sspecs.len() == nto, ranges_cover(ors, no as int), ors.len() == nto,
            no == oprice@.len(), no == okey@.len(),
            forall|u: int| 0 <= u < nto ==> #[trigger] sspecs[u].post(souts@[u]) && !souts@[u].full,
            forall|u: int| 0 <= u < nto ==> (#[trigger] sspecs[u]).lo as int == ors[u].0 && sspecs[u].hi as int == ors[u].1
                && sspecs[u].price == oprice && sspecs[u].cut == cut,
            tk@.len() == trows@.len(),
            forall|e: int| 0 <= e < trows@.len() ==> (#[trigger] trows@[e] as int) < start_of(ors, t as int, no as int)
                && oprice@[trows@[e] as int] >= cut && tk@[e] == okey@[trows@[e] as int],
            forall|e: int, f: int| 0 <= e < f < trows@.len() ==> #[trigger] trows@[e] < #[trigger] trows@[f],
            forall|x: int| 0 <= x < start_of(ors, t as int, no as int) && #[trigger] oprice@[x] >= cut ==> row_in(trows@, trows@.len() as int, x),
        decreases nto - t,
    {
        proof {
            assert(sspecs[t as int].post(souts@[t as int]));
            lemma_range_bounds(ors, no as int, t as int);
        }
        let n_t = souts[t].cnt;
        let ghost base = trows@.len() as int;
        let ghost bt = souts@[t as int].buf@;
        let ghost (lo_t, hi_t) = ors[t as int];
        proof {
            assert(cut_rows(oprice@, cut, bt, n_t as int, lo_t, hi_t));
            assert(start_of(ors, t as int, no as int) == lo_t);
            if t + 1 < nto { assert(ors[t as int].1 == ors[t + 1].0); }
            assert(start_of(ors, t + 1, no as int) == hi_t);
        }
        let mut i: usize = 0;
        while i < n_t
            invariant
                t < nto, souts@.len() == nto, i <= n_t, n_t == souts@[t as int].cnt, bt == souts@[t as int].buf@, cut_rows(oprice@, cut, bt, n_t as int, lo_t, hi_t),
                0 <= lo_t <= hi_t <= no, no == oprice@.len(), no == okey@.len(),
                trows@.len() == base + i, tk@.len() == trows@.len(),
                forall|e: int| 0 <= e < base ==> (#[trigger] trows@[e] as int) < lo_t,
                forall|e: int| 0 <= e < trows@.len() ==> (#[trigger] trows@[e] as int) < hi_t
                    && oprice@[trows@[e] as int] >= cut && tk@[e] == okey@[trows@[e] as int],
                forall|e: int| 0 <= e < i ==> #[trigger] trows@[base + e] == bt[e],
                forall|e: int, f: int| 0 <= e < f < trows@.len() ==> #[trigger] trows@[e] < #[trigger] trows@[f],
                forall|x: int| 0 <= x < lo_t && #[trigger] oprice@[x] >= cut ==> row_in(trows@, base, x),
            decreases n_t - i,
        {
            let j = souts[t].buf[i];
            let ghost r0 = trows@;
            trows.push(j);
            tk.push(okey[j]);
            proof {
                assert(trows@[base + i] == j);
                assert forall|e: int, f: int| 0 <= e < f < trows@.len() implies #[trigger] trows@[e] < #[trigger] trows@[f] by {
                    if f == trows@.len() - 1 {
                        assert(trows@[e] == r0[e]);
                        if e >= base {
                            assert(r0[base + (e - base)] == bt[e - base]);
                            assert(bt[e - base] < bt[i as int]);
                        }
                    } else {
                        assert(trows@[e] == r0[e] && trows@[f] == r0[f]);
                    }
                }
                assert forall|x: int| 0 <= x < lo_t && #[trigger] oprice@[x] >= cut implies row_in(trows@, base, x) by {
                    let u = choose|u: int| 0 <= u < base && r0[u] == x;
                    assert(trows@[u] == x);
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|x: int| 0 <= x < hi_t && #[trigger] oprice@[x] >= cut implies row_in(trows@, trows@.len() as int, x) by {
                if x < lo_t {
                    let u = choose|u: int| 0 <= u < base && trows@[u] == x;
                } else {
                    assert(row_in(bt, n_t as int, x));
                    let u = choose|u: int| 0 <= u < n_t && bt[u] == x;
                    assert(trows@[base + u] == x);
                }
            }
        }
        t = t + 1;
    }
    proof {
        assert(start_of(ors, nto as int, no as int) == no);
    }
    Ok(Some((trows, tk)))
}

/// The quantity sum and presence of every key of `tk` (pairwise different) over all rows of the key and value
/// columns: a directory and filter of the keys, copied into every task; per row range the task sums; merged.
pub fn key_sums(lkey: &'static [i64], lqty: &'static [i128], tk: &Vec<i64>, workers: usize, dispatch: &mut Dispatch)
    -> (r: Result<(Vec<i128>, Vec<bool>), WorkerFailure>)
    requires 1 <= workers <= MAX_WORKERS, lqty@.len() == lkey@.len(), qty_ok(lqty@), distinct_keys(tk@, tk@.len() as int),
    ensures r matches Ok(p) ==> sums_ok(lkey@, lqty@, tk@, tk@.len() as int, p.0@, p.1@, 0, lkey@.len() as int),
{
    let m = tk.len();
    let nl = lkey.len();
    let dir = build_dir(tk, m);
    let filter = KeyFilter::build(tk, m, filter_count(m));
    let by_rows = task_count(nl, workers, MIN_SCAN_ROWS);
    // tasks: each copies the directory and owns zeroed sums (about 64 bytes per key) and scans its rows (about
    // 2-10 ns per row); about sqrt(rows / (2 keys)) tasks balance the two, within the row split and SUM_BUDGET
    let lim: u128 = (nl as u128) / ((m as u128) * 2 + 1);
    let mut k: usize = 1;
    while k < by_rows && (k as u128) + 1 <= lim / ((k as u128) + 1)
        invariant 1 <= k <= by_rows, by_rows <= MAX_WORKERS,
        decreases by_rows - k,
    {
        k = k + 1;
    }
    let by_room = if m == 0 { MAX_WORKERS } else { SUM_BUDGET / m };
    let ntl: usize = if by_room < 1 { 1 } else if by_room < k { by_room } else { k };
    let lranges = split_ranges(nl, ntl);
    let ghost lrs = ranges_view(lranges@);
    let mut ltasks: Vec<SumTask> = Vec::new();
    let mut t: usize = 0;
    while t < ntl
        invariant
            t <= ntl, ntl == lranges@.len(), 1 <= ntl <= MAX_WORKERS, ranges_cover(lrs, nl as int), lrs == ranges_view(lranges@),
            nl == lkey@.len(), lqty@.len() == nl, qty_ok(lqty@), m == tk@.len(), distinct_keys(tk@, m as int),
            dir_ok(dir, tk@, m as int), filter_ok(filter, tk@, m as int), ltasks@.len() == t,
            forall|u: int| 0 <= u < t ==> sum_pre(#[trigger] ltasks@[u]) && ltasks@[u].lo as int == lrs[u].0
                && ltasks@[u].hi as int == lrs[u].1 && ltasks@[u].tk@ == tk@ && ltasks@[u].m == m
                && ltasks@[u].lkey == lkey && ltasks@[u].lqty == lqty,
        decreases ntl - t,
    {
        let (lo, hi) = lranges[t];
        proof { lemma_range_bounds(lrs, nl as int, t as int); }
        let task = SumTask { lkey, lqty, lo, hi, tk: copy_i64s(tk), m, dir: dir.copy(), filter: filter.copy(),
            sums: vec![0i128; m], seen: vec![false; m] };
        ltasks.push(task);
        t = t + 1;
    }
    let ghost lspecs = ltasks@;
    let louts = run_tasks(ltasks, dispatch)?;
    // merge: per entry, the sum over the ranges in order
    let mut tot: Vec<i128> = Vec::with_capacity(m);
    let mut hit: Vec<bool> = Vec::with_capacity(m);
    let mut e: usize = 0;
    while e < m
        invariant
            e <= m, louts@.len() == ntl, lspecs.len() == ntl, ranges_cover(lrs, nl as int), lrs.len() == ntl,
            nl == lkey@.len(), lqty@.len() == nl, qty_ok(lqty@), m == tk@.len(), tot@.len() == e, hit@.len() == e,
            forall|u: int| 0 <= u < ntl ==> #[trigger] lspecs[u].post(louts@[u]),
            forall|u: int| 0 <= u < ntl ==> (#[trigger] lspecs[u]).lo as int == lrs[u].0 && lspecs[u].hi as int == lrs[u].1
                && lspecs[u].tk@ == tk@ && lspecs[u].m == m && lspecs[u].lkey == lkey && lspecs[u].lqty == lqty,
            forall|g: int| #![trigger tot@[g]] #![trigger hit@[g]] 0 <= g < e ==> tot@[g] as int == ksum(lkey@, lqty@, tk@[g], 0, nl as int)
                && hit@[g] == (kcount(lkey@, tk@[g], 0, nl as int) > 0),
        decreases m - e,
    {
        let ghost k = tk@[e as int];
        let mut acc: i128 = 0;
        let mut any = false;
        proof { lemma_k_empty(lkey@, lqty@, k, 0); }
        let mut t: usize = 0;
        while t < ntl
            invariant
                t <= ntl, e < m, k == tk@[e as int], louts@.len() == ntl, lspecs.len() == ntl, ranges_cover(lrs, nl as int), lrs.len() == ntl,
                nl == lkey@.len(), lqty@.len() == nl, qty_ok(lqty@), m == tk@.len(),
                forall|u: int| 0 <= u < ntl ==> #[trigger] lspecs[u].post(louts@[u]),
                forall|u: int| 0 <= u < ntl ==> (#[trigger] lspecs[u]).lo as int == lrs[u].0 && lspecs[u].hi as int == lrs[u].1
                    && lspecs[u].tk@ == tk@ && lspecs[u].m == m && lspecs[u].lkey == lkey && lspecs[u].lqty == lqty,
                acc as int == ksum(lkey@, lqty@, k, 0, start_of(lrs, t as int, nl as int)),
                any == (kcount(lkey@, k, 0, start_of(lrs, t as int, nl as int)) > 0),
            decreases ntl - t,
        {
            proof {
                assert(lspecs[t as int].post(louts@[t as int]));
                lemma_range_bounds(lrs, nl as int, t as int);
                if t + 1 < ntl { assert(lrs[t as int].1 == lrs[t + 1].0); }
                let lo_t = lrs[t as int].0;
                let hi_t = lrs[t as int].1;
                assert(start_of(lrs, t as int, nl as int) == lo_t);
                assert(start_of(lrs, t + 1, nl as int) == hi_t);
                assert(sums_ok(lkey@, lqty@, tk@, m as int, louts@[t as int].sums@, louts@[t as int].seen@, lo_t, hi_t));
                assert(louts@[t as int].sums@[e as int] as int == ksum(lkey@, lqty@, k, lo_t, hi_t));
                assert(louts@[t as int].seen@[e as int] == (kcount(lkey@, k, lo_t, hi_t) > 0));
                lemma_k_split(lkey@, lqty@, k, 0, lo_t, hi_t);
                lemma_sum_fits(lkey@, lqty@, k, 0, hi_t);
            }
            acc = acc + louts[t].sums[e];
            any = any || louts[t].seen[e];
            t = t + 1;
        }
        proof { assert(start_of(lrs, ntl as int, nl as int) == nl); }
        tot.push(acc);
        hit.push(any);
        e = e + 1;
    }
    Ok((tot, hit))
}

/// The candidates `added` offered from cut entries `0..e`: qualifying, ascending below the next entry's row,
/// every qualifying entry among them.
pub open spec fn offered_ok(added: Seq<Cand>, sv: StoresView, ps: Seq<Literal>, cut: i128, trows: Seq<usize>, m: int, e: int) -> bool {
    &&& forall|u: int| 0 <= u < added.len() ==> cand_ok(#[trigger] added[u], sv, ps) && added[u].price >= cut
    &&& forall|u: int, w: int| 0 <= u < w < added.len() ==> #[trigger] added[u].o < #[trigger] added[w].o
    &&& e < m ==> forall|u: int| 0 <= u < added.len() ==> (#[trigger] added[u].o) < trows[e]
    &&& forall|g: int| 0 <= g < e && #[trigger] ord_ok(sv, ps, trows[g] as int) ==> exists|u: int| 0 <= u < added.len() && added[u].o == trows[g]
}

/// Offer the cut rows whose key qualifies to a top-100 selection; returns it, the number offered and the offered
/// candidates (every qualifying row priced at least `cut`, once).
#[verifier::loop_isolation(false)]
pub fn offer(trows: &Vec<usize>, tk: &Vec<i64>, tot: &Vec<i128>, hit: &Vec<bool>, thr: i128, oprice: &'static [i128], odate: &'static [i32],
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(cut): Ghost<i128>) -> (r: (Vec<Cand>, usize, Ghost<Seq<Cand>>))
    requires
        cols_facts(sv), small(sv), oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps),
        cut_set(otp(sv), ok(sv), cut, trows@, tk@), sums_ok(lk(sv), lq(sv), tk@, tk@.len() as int, tot@, hit@, 0, n_l(sv)),
    ensures cut_block(r.2@, sv, ps, cut), topk_of(r.2@, r.0@),
{
    let m = trows.len();
    let mut tb = TopBuf::new();
    let ghost mut added: Seq<Cand> = Seq::empty();
    proof { lemma_topk_empty(); }
    let mut q: usize = 0;
    let mut e: usize = 0;
    while e < m
        invariant
            e <= m, m == tk@.len(), m == trows@.len(), tot@.len() == m, hit@.len() == m, q <= e,
            tb_wf(tb), topk_of(added, tb_view(tb)),
            offered_ok(added, sv, ps, cut, trows@, m as int, e as int),
        decreases m - e,
    {
        let o = trows[e];
        let offered = hit[e] && tot[e] > thr;
        let x = Cand { o, sum: tot[e], price: oprice[o], date: odate[o] };
        proof {
            assert(tk@[e as int] == ok(sv)[o as int]);
            assert(tot@[e as int] as int == ksum(lk(sv), lq(sv), tk@[e as int], 0, n_l(sv)));
            assert(hit@[e as int] == (kcount(lk(sv), tk@[e as int], 0, n_l(sv)) > 0));
            if offered {
                assert(in_sub(sv, ps, ok(sv)[o as int] as int));
                assert(has_key(ck(sv), oc(sv)[o as int]));
                assert(cand_ok(x, sv, ps));
            } else {
                assert(!in_sub(sv, ps, ok(sv)[o as int] as int));
            }
        }
        let ghost a0 = added;
        if offered {
            proof {
                assert(!added.contains(x)) by {
                    if added.contains(x) {
                        let u = choose|u: int| 0 <= u < added.len() && added[u] == x;
                    }
                }
            }
            tb.insert(x, Ghost(added));
            proof { added = added.push(x); }
            q = q + 1;
        }
        proof {
            if e + 1 < m { assert(trows@[e as int] < trows@[e + 1]); }
            assert forall|u: int| 0 <= u < added.len() implies cand_ok(#[trigger] added[u], sv, ps) && added[u].price >= cut by {
                if u < a0.len() { assert(added[u] == a0[u]); }
            }
            assert forall|u: int, w: int| 0 <= u < w < added.len() implies #[trigger] added[u].o < #[trigger] added[w].o by {
                assert(added[u] == a0[u]);
                if w < a0.len() { assert(added[w] == a0[w]); }
            }
            assert(e + 1 < m ==> forall|u: int| 0 <= u < added.len() ==> (#[trigger] added[u].o) < trows@[e + 1]) by {
                if e + 1 < m {
                    assert forall|u: int| 0 <= u < added.len() implies (#[trigger] added[u].o) < trows@[e + 1] by {
                        if u < a0.len() { assert(added[u] == a0[u]); }
                    }
                }
            }
            assert forall|g: int| 0 <= g < e + 1 && #[trigger] ord_ok(sv, ps, trows@[g] as int) implies
                exists|u: int| 0 <= u < added.len() && added[u].o == trows@[g] by {
                if g < e {
                    let u = choose|u: int| 0 <= u < a0.len() && a0[u].o == trows@[g];
                    assert(added[u] == a0[u]);
                } else {
                    assert(added[a0.len() as int].o == trows@[g]);
                }
            }
        }
        e = e + 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n_o(sv) && #[trigger] ord_ok(sv, ps, j) && otp(sv)[j] >= cut implies
            exists|u: int| 0 <= u < added.len() && added[u].o == j by {
            assert(row_in(trows@, m as int, j));
            let g = choose|g: int| 0 <= g < m && trows@[g] == j;
            assert(ord_ok(sv, ps, trows@[g] as int));
        }
        assert forall|u: int, w: int| 0 <= u < w < added.len() implies #[trigger] added[u].o != #[trigger] added[w].o by {
            assert(added[u].o < added[w].o);
        }
    }
    (tb.to_vec(), q, Ghost(added))
}

/// One round at cutoff `cut`, with room for `cap` rows per orders task.
pub fn round(lkey: &'static [i64], lqty: &'static [i128], okey: &'static [i64], oprice: &'static [i128], odate: &'static [i32],
    cut: i128, cap: usize, thr: i128, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Round, WorkerFailure>)
    requires
        1 <= workers <= MAX_WORKERS, cols_facts(sv), small(sv),
        lkey@ == lk(sv), lqty@ == lq(sv), okey@ == ok(sv), oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps),
    ensures
        r matches Ok(Round::Done(sel, all)) ==> blocks_ok(all@, sv, ps) && topk_of(all@, sel@),
{
    proof {
        assert(qty_ok(lq(sv))) by { assert forall|i: int| 0 <= i < lq(sv).len() implies num15(#[trigger] lq(sv)[i]) by {} }
    }
    let (trows, tk) = match select_rows(oprice, okey, cut, cap, cap > 4 * PUSH_TARGET, workers, dispatch) {
        Err(e) => { return Err(e); },
        Ok(None) => { return Ok(Round::Over); },
        Ok(Some(p)) => p,
    };
    let m = trows.len();
    proof {
        // distinct rows have distinct keys (primary key)
        assert(keys_unique(ok(sv)));
        assert forall|a: int, b: int| 0 <= a < m && 0 <= b < m && a != b implies tk@[a] != tk@[b] by {
            if a < b { assert(trows@[a] < trows@[b]); } else { assert(trows@[b] < trows@[a]); }
            if tk@[a] == tk@[b] {
                assert(okey@[trows@[a] as int] == okey@[trows@[b] as int]);
            }
        }
    }
    let (tot, hit) = match key_sums(lkey, lqty, &tk, workers, dispatch) {
        Err(e) => { return Err(e); },
        Ok(p) => p,
    };
    let no = okey.len();
    let (sel, q, Ghost(added)) = offer(&trows, &tk, &tot, &hit, thr, oprice, odate, Ghost(sv), Ghost(ps), Ghost(cut));
    if sel.len() == TOPK || cut == i128::MIN {
        proof {
            assert(n_o(sv) == no);
            lemma_cut_answer(added, sel@, sv, ps, cut);
        }
        return Ok(Round::Done(sel, Ghost(added + below(sv, ps, cut, n_o(sv)))));
    }
    Ok(Round::Short(m, q))
}


/// The top-100 selection by price cutoffs (module header), or `None` when two rounds did not find it.
pub fn price_pushdown(lkey: &'static [i64], lqty: &'static [i128], okey: &'static [i64], oprice: &'static [i128], odate: &'static [i32],
    thr: i128, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(Vec<Cand>, Ghost<Seq<Cand>>)>, WorkerFailure>)
    requires
        1 <= workers <= MAX_WORKERS, cols_facts(sv), small(sv),
        lkey@ == lk(sv), lqty@ == lq(sv), okey@ == ok(sv), oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps),
    ensures
        r matches Ok(Some(p)) ==> blocks_ok(p.1@, sv, ps) && topk_of(p.1@, p.0@),
{
    let no = oprice.len();
    let mut target = PUSH_TARGET;
    let mut tries: usize = 0;
    while tries < 2
        invariant 1 <= target <= PUSH_MAX, no == oprice@.len(), 1 <= workers <= MAX_WORKERS, cols_facts(sv), small(sv),
            lkey@ == lk(sv), lqty@ == lq(sv), okey@ == ok(sv), oprice@ == otp(sv), odate@ == od(sv), thr as int == thr_of(ps),
        decreases 2 - tries,
    {
        let cut = choose_cut(oprice, no, target);
        let cap = if target <= PUSH_MAX / 4 { 4 * target } else { PUSH_MAX };
        let rr = round(lkey, lqty, okey, oprice, odate, cut, cap, thr, workers, dispatch, Ghost(sv), Ghost(ps));
        match rr {
            Err(e) => { return Err(e); },
            Ok(Round::Done(sel, all)) => { return Ok(Some((sel, all))); },
            Ok(Round::Over) => { return Ok(None); },
            Ok(Round::Short(m, q)) => {
                // no qualifying row among the first round's: the share is then likely below 1 / m, so PUSH_MAX rows
                // (64 m) would likely hold fewer than TOPK qualifying ones; no second round
                if q == 0 {
                    return Ok(None);
                }
                // rows needed for 100 qualifying ones at the observed share, twice over
                let want: u128 = (m as u128 + 1) * 200 / (q as u128);
                // a second round only where the full subquery is the order-independent aggregate-join
                if want > PUSH_MAX as u128 || want <= m as u128 || mostly_ascending(lkey) {
                    return Ok(None);
                }
                target = want as usize;
            },
        }
        tries = tries + 1;
    }
    Ok(None)
}

} // verus!
